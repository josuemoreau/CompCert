Require Import Coqlib Integers ZifyPtrofs.
Require Import Memdata Memory.

Create HintDb fmem.

#[local]
Coercion Ptrofs.unsigned : ptrofs >-> Z.
Add Printing Coercion Ptrofs.unsigned.

Definition disjoint_regions (P1 P2: ptrofs -> Prop) : Prop :=
  forall o, P1 o -> P2 o -> False.

Definition unallocated_on (P: ptrofs -> Prop) (m: mem): Prop :=
  forall o, P o -> ~Mem.perm m 1%positive o Cur Nonempty.

(** * Abstract allocator *)

(** The following typeclass abstracts over the possible allocation strategies.
  It defines a [state], that contains the data the allocator needs to store
  across multiple allocations.
  The [unallocated] predicate specifies the part of the memory that the
  allocator considers as unallocated, and in which it will allocate.

  The address [a] returned by [reserve s m sz] must satisfy the following
  properties:
- [ [a]..[a+sz] ) can be indexed by the pointers of the architecture;
- only [ [a]..[a+sz] ) is reserved, the remaining memory is still
  unallocated;
- [ [a]..[a+sz] ) is disjoint from the memory that is still unallocated;
- the address [a] is suitably aligned, as specified by the C99 standard;
- the address [a] is not equal to zero.

  The [release] function gives the range [ [lo]..[hi] ) back to the
  allocator. It must satisfy the following two properties:
- any unallocated offset before [release] remains unallocated;
- the unallocated offsets after [release] either were unallocated before or
  are in the range [ [lo]..[hi] ).
*)

Class Allocator := {
  alloc_state: Type;
  unallocated: alloc_state -> ptrofs -> Prop;
  reserve: alloc_state -> mem -> ptrofs -> option (ptrofs * alloc_state);
  release: alloc_state -> ptrofs -> ptrofs -> option alloc_state;
  empty: alloc_state;

  reserve_representable: forall s m sz a s',
    reserve s m sz = Some (a, s') -> a + sz < Ptrofs.modulus;

  reserve_unallocated: forall s m sz a s',
    reserve s m sz = Some (a, s') ->
    forall (o: ptrofs),
      a <= o < a + sz \/ unallocated s' o -> unallocated s o;

  reserve_unallocated_disj: forall s m sz a s',
    reserve s m sz = Some (a, s') ->
    disjoint_regions (unallocated s') (fun o => a <= o < a + sz);

  reserve_aligned: forall s m sz a s',
    reserve s m sz = Some (a, s') -> (min_safe_alignment sz | a);

  reserve_nonnull: forall s m sz a s',
    reserve s m sz = Some (a, s') -> a <> Ptrofs.zero;

  release_unallocated_1: forall s lo hi s',
    release s lo hi = Some s' ->
    forall o, unallocated s o -> unallocated s' o;

  release_unallocated_2: forall s lo hi s',
    release s lo hi = Some s' ->
    forall o, unallocated s' o -> lo <= o < hi \/ unallocated s o
}.

Hint Resolve
  reserve_representable
  reserve_unallocated reserve_unallocated_disj
  reserve_aligned reserve_nonnull
  release_unallocated_1 release_unallocated_2 : fmem.

Section ALLOCATOR_FACTS.

Context {A: Allocator}.

Fact empty_unallocated:
  unallocated_on (unallocated empty) Mem.empty.
Proof. now intros o _; apply Mem.perm_empty. Qed.

Section RESERVE_FACTS.

Variables (s: alloc_state) (m: mem) (sz: ptrofs).
Variables (a: ptrofs) (s': alloc_state).
Hypothesis R: reserve s m sz = Some (a, s').

Fact reserve_fresh:
  forall (o: ptrofs),
    a <= o < a + sz -> unallocated s o.
Proof.
  intros o Ho.
  apply reserve_unallocated with (1 := R).
  now left.
Qed.

Fact reserve_unallocated_1:
  forall (o: ptrofs),
    unallocated s' o -> unallocated s o.
Proof.
  intros o Ho.
  apply reserve_unallocated with (1 := R).
  now right.
Qed.

Fact reserve_unallocated_2:
  forall (o: ptrofs),
    unallocated s' o -> o < a \/ a + sz <= o.
Proof.
  intros o Ho.
  specialize (reserve_unallocated_disj _ _ _ _ _ R o Ho).
  simpl; lia.
Qed.

Fact reserve_fresh_unallocated_on:
  unallocated_on (unallocated s) m ->
  unallocated_on (fun o => a <= o < a + sz) m.
Proof.
  intros U o Ho; apply U.
  now apply reserve_fresh.
Qed.

Fact reserve_unallocated_on:
  unallocated_on (unallocated s) m ->
  unallocated_on (unallocated s') m.
Proof.
  intros U o Ho; apply U.
  now apply reserve_unallocated_1.
Qed.

End RESERVE_FACTS.

Section RELEASE_FACTS.

Variables (s: alloc_state) (lo hi: ptrofs) (s': alloc_state).
Hypothesis R: release s lo hi = Some s'.

Fact release_unallocated_on:
  forall m,
    unallocated_on (fun o => lo <= o < hi) m ->
    unallocated_on (unallocated s) m ->
    unallocated_on (unallocated s') m.
Proof.
  intros m U1 U2 o Ho.
  destruct (release_unallocated_2 _ _ _ _ R o Ho).
  now apply U1. now apply U2.
Qed.

End RELEASE_FACTS.

End ALLOCATOR_FACTS.

Hint Resolve reserve_fresh reserve_unallocated_1
  reserve_unallocated_2 reserve_fresh_unallocated_on
  reserve_unallocated_on | 2 : fmem.
Hint Resolve release_unallocated_on : fmem.

(** * Allocator model *)

(** To ensure the non-emptiness of the abstract allocator definition, we
  provide a trivial bump allocator instance. *)

Module BumpAlloc.

Record state : Type := mkstate {
  ptr: ptrofs;
  not_null: ptr <> Ptrofs.zero;
}.

Definition unallocated (s: state) (o: ptrofs) := ptr s <= o.

Fact lcm_le_r:
  forall x y, 0 < x -> 0 <= y -> y <= Z.lcm x y.
Proof.
  intros * Hx Hy.
  destruct (zeq y 0) as [->|].
  now rewrite Z.lcm_0_r.
  apply Z.divide_pos_le.
- pose proof (Z.lcm_nonneg x y).
  pose proof (Z.lcm_eq_0 x y).
  lia.
- now apply Z.divide_lcm_r.
Qed.

Fact offset_nonnull:
  forall (sz: Z) (s: state) (o: ptrofs),
    Z.lcm (min_safe_alignment sz) (ptr s) + o < Ptrofs.modulus ->
    Ptrofs.repr (Z.lcm (min_safe_alignment sz) (ptr s) + o) <> Ptrofs.zero.
Proof.
  intros * Hlo H.
  assert (ptr s <= Z.lcm (min_safe_alignment sz) (ptr s)).
  { apply lcm_le_r.
    now apply Z.gt_lt, min_safe_alignment_pos.
    now apply Ptrofs.unsigned_range. }
  apply Ptrofs.samerepr_eqm, Ptrofs.eqm_small_eq in H.
  enough (1 <= Z.lcm (min_safe_alignment sz) (ptr s) + o) by lia.
  transitivity (ptr s + o).
  { apply Znot_gt_le; intro; elim (not_null s).
    rewrite <- (Ptrofs.repr_unsigned (ptr s)).
    now replace (Ptrofs.unsigned (ptr s)) with 0 by lia. }
  lia. lia. lia.
Qed.

#[program]
Definition reserve (s: state) (m: mem) (sz: ptrofs): option (ptrofs * state) :=
  let lo := Z.lcm (min_safe_alignment sz) (ptr s) in
  let hi := lo + sz in
  if zlt hi Ptrofs.modulus
  then Some (Ptrofs.repr lo, mkstate (Ptrofs.repr hi) _)
  else None.
Next Obligation. now apply offset_nonnull. Qed.

Definition release (s: state) (lo hi: ptrofs): option state := Some s.

#[program]
Definition empty: state := mkstate Ptrofs.one _.

Section RESERVE_FACTS.

Variables (s: state) (m: mem) (sz: ptrofs) (a: ptrofs) (s': state).
Hypothesis A: reserve s m sz = Some (a, s').

Fact reserve_representable:
  a + sz < Ptrofs.modulus.
Proof.
  revert A; unfold reserve; destruct zlt; [intros [= <- <-]|discriminate].
  rewrite Ptrofs.unsigned_repr. assumption.
  split. now apply Z.lcm_nonneg. lia.
Qed.

Let lo := Z.lcm (min_safe_alignment sz) (ptr s).
Let hi := lo + sz.

Fact lo_representable:
  hi < Ptrofs.modulus ->
  0 <= lo <= Ptrofs.max_unsigned.
Proof. split. now apply Z.lcm_nonneg. lia. Qed.

Fact hi_representable:
  hi < Ptrofs.modulus ->
  0 <= hi <= Ptrofs.max_unsigned.
Proof. intros H. specialize (lo_representable H). lia. Qed.

Fact reserve_unallocated:
  forall (o: ptrofs),
    a <= o < a + sz \/ unallocated s' o -> unallocated s o.
Proof.
  revert A; unfold reserve; destruct zlt; [intros [= <- <-]|discriminate].
  unfold unallocated. simpl.
  rewrite Ptrofs.unsigned_repr by now apply lo_representable.
  rewrite Ptrofs.unsigned_repr by now apply hi_representable.
  assert (ptr s <= Z.lcm (min_safe_alignment sz) (ptr s)) as Hlcm.
  { apply lcm_le_r.
    now apply Z.gt_lt, min_safe_alignment_pos.
    now apply Ptrofs.unsigned_range. }
  lia.
Qed.

Fact reserve_unallocated_disj:
  forall (o: ptrofs),
    unallocated s' o ->
    a <= o < a + sz ->
    False.
Proof.
  revert A; unfold reserve; destruct zlt; [intros [= <- <-]|discriminate].
  unfold unallocated. simpl.
  rewrite Ptrofs.unsigned_repr by now apply hi_representable.
  rewrite Ptrofs.unsigned_repr by now apply lo_representable.
  lia.
Qed.

Fact reserve_aligned:
  (min_safe_alignment sz | a).
Proof.
  revert A; unfold reserve; destruct zlt; [intros [= <- <-]|discriminate].
  rewrite Ptrofs.unsigned_repr by now apply lo_representable.
  now apply Z.divide_lcm_l.
Qed.

Fact reserve_nonnull: a <> Ptrofs.zero.
Proof.
  revert A; unfold reserve; destruct zlt; [intros [= <- <-]|discriminate].
  rewrite <- (Z.add_0_r (Z.lcm _ _)), <- Ptrofs.unsigned_zero.
  apply offset_nonnull. rewrite Ptrofs.unsigned_zero; lia.
Qed.

End RESERVE_FACTS.

Section RELEASE_FACTS.

Variables (s: state) (lo hi: ptrofs) (s': state).
Hypothesis (R: release s lo hi = Some s').

Fact release_unallocated_1:
  forall (o: ptrofs),
    unallocated s o -> unallocated s' o.
Proof. now revert R; unfold release; intros [= <-]. Qed.

Fact release_unallocated_2:
  forall (o: ptrofs),
    unallocated s' o -> lo <= o < hi \/ unallocated s o.
Proof. now revert R; unfold release; intros [= <-]; right. Qed.

End RELEASE_FACTS.

Instance BumpAlloc : Allocator := {
  alloc_state := state;
  unallocated := unallocated;
  reserve := reserve;
  release := release;
  empty := empty;
  reserve_representable := reserve_representable;
  reserve_unallocated := reserve_unallocated;
  reserve_unallocated_disj := reserve_unallocated_disj;
  reserve_aligned := reserve_aligned;
  reserve_nonnull := reserve_nonnull;
  release_unallocated_1 := release_unallocated_1;
  release_unallocated_2 := release_unallocated_2;
}.

End BumpAlloc.
