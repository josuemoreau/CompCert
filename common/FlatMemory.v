(** This file develops a finite, flat memory model that is used in the
  flat assembly languages. It is based on the memory model that is used
  in the dynamic semantics of all the others languages of the compiler.
  It defines a type [fmem] of memory states, the following 4 basic
  operations over memory states, and their properties:
- [load]: read a memory chunk at a given address;
- [store]: store a memory chunk at a given address;
- [alloc]: allocate a fresh memory block;
- [free]: invalidate a memory block.
*)

From Coq Require Import ZifyClasses.
Require Intv.
Require Archi.
Require Import Axioms Coqlib Maps Integers Floats AST Values ZifyPtrofs.
Require Export Memdata Memtype Separation.
Require Import Memabstract Memory Allocator.

Import ListNotations.

(* To avoid useless definitions of inductors in extracted code. *)
Local Unset Elimination Schemes.
Local Unset Case Analysis Schemes.

Open Scope sep_scope.
Arguments m_pred : simpl never.

Create HintDb fmem.

#[local]
Coercion Ptrofs.unsigned : ptrofs >-> Z.

(** * Helper function and lemmas. *)

Lemma unallocated_on_implies (P Q: Z -> Prop) m:
  unallocated_on P m ->
  (forall o, Q o -> P o) ->
  unallocated_on Q m.
Proof. intros U H o Ho. now apply U, H. Qed.

Lemma unallocated_on_perm (P: Z -> Prop) m1 m2:
  unallocated_on P m1 ->
  (forall o k p,
    P o ->
    ~Mem.perm m1 1%positive o k p ->
    ~Mem.perm m2 1%positive o k p) ->
  unallocated_on P m2.
Proof. intros U H o Ho. apply H. easy. now apply U. Qed.

Hint Resolve unallocated_on_implies unallocated_on_perm : fmem.

Lemma disjoint_regions_impl_l (P1 P2 Q: Z -> Prop):
  disjoint_regions P1 Q ->
  (forall o, P2 o -> P1 o) ->
  disjoint_regions P2 Q.
Proof. intros D H o p q; apply D with (2 := q); apply H; assumption. Qed.

Lemma disjoint_regions_impl_r(P Q1 Q2: Z -> Prop):
  disjoint_regions P Q1 ->
  (forall o, Q2 o -> Q1 o) ->
  disjoint_regions P Q2.
Proof. intros D H o p q; apply D with (1 := p); apply H; assumption. Qed.

Hint Resolve disjoint_regions_impl_l disjoint_regions_impl_r : fmem.

Local Notation "a # b" := (ZMap.get (Ptrofs.unsigned b) (PMap.get 1%positive a)) (at level 1).

Module FMem.

Section FMEM.

Context {A: Allocator}.

Definition not_ptr (v: val): bool :=
  match v with
  | Vptr _ _ => false
  | _ => true
  end.

Definition not_ptr_fragment (v: memval): Prop :=
  match v with
  | Fragment v _ _ => not_ptr v = true
  | _ => True
  end.

#[program]
Definition munallocated (P: Z -> Prop) : massert := {|
  m_pred := fun m => Mem.valid_block m 1%positive /\ unallocated_on P m;
  m_footprint := fun b o => b = 1%positive /\ P o
|}.
Next Obligation.
  split.
  eapply Mem.valid_block_unchanged_on; eassumption.
  intros o Ho Hp; eapply H1 with (1 := Ho).
  eapply Mem.perm_unchanged_on_2. eassumption. easy. easy. easy.
Qed.

(** We do not use the [range] assertion from the Separation.v file because
  it requires the memory to have full permissions. This contradicts the
  specification of the [drop_perm] function, which is defined later.
  We therefore state that the specified space must have some permission
  (i.e., be allocated) but no more. *)

#[program]
Definition range (lo hi: ptrofs) : massert := {|
  m_pred := fun m => forall o, lo <= o < hi -> Mem.perm m 1%positive o Cur Nonempty;
  m_footprint := fun b' ofs' => b' = 1%positive /\ lo <= ofs' < hi
|}.
Next Obligation. eapply Mem.perm_unchanged_on; eauto; simpl; eauto. Qed.
Next Obligation. eapply Mem.perm_valid_block; eauto. Qed.

Fixpoint sepconj_list (l: list massert) : massert :=
  match l with
  | [] => pure True
  | x :: l => sepconj x (sepconj_list l)
  end.

Notation "**_ I" := (sepconj_list I) (at level 50) : sep_scope.

(** * Finite memory of size <= 2^|ptr|. *)

(** A finite memory is built upon CompCert's block memory model.
  In addition to the latter, it stores
- an allocator state, to store allocator's data across allocations;
- memory regions, defined as intervals [lo, hi).

  A finite memory requires the following three properties:
- the memory has only one block;
- it does not store any [Vptr], as pointer values will now be [Vptrofs],
  and also because [Vptr] does not have any byte representation;
- the regions are separated two by two, and separated from the
  allocator's unallocated space, which is actually unallocated in the
  memory.
*)

Record mem' := mkfmem {
  fmem_mem:> Mem.mem';
  fmem_oneblock: Mem.nextblock fmem_mem = 2%positive;
  fmem_no_ptr:
    forall o, not_ptr_fragment (Mem.mem_contents fmem_mem)#o;
  fmem_allocator_state: alloc_state;
  fmem_regions: list (ptrofs * ptrofs);
  fmem_regions_sep:
    fmem_mem |=
      **_ (map (uncurry range) fmem_regions)
      ** (munallocated (unallocated fmem_allocator_state));
}.

Definition mem := mem'.

#[local]
Hint Resolve fmem_oneblock fmem_no_ptr fmem_regions_sep : fmem.

#[local]
Arguments Z.sub : simpl never.

#[program]
Definition empty : mem :=
  mkfmem (fst (Mem.alloc Mem.empty 0 0)) _ _ empty [] _.
Next Obligation. reflexivity. Qed.
Next Obligation.
  split; [|split].
- easy.
- split. easy.
  intros o Ho P.
  destruct (Mem.alloc Mem.empty 0 0) as [m b] eqn:ALLOC.
  rewrite (Mem.alloc_result _ _ _ _ _ ALLOC) in ALLOC.
  rewrite Mem.nextblock_empty in ALLOC.
  apply Mem.perm_alloc_3 with (1 := ALLOC) in P; lia.
- easy.
Qed.

(** We define a [block] type that is used to simulate (block, offset)
  load and store accesses. This allows to factorize some algorithms
  (e.g., the [init_mem] function in [Globalenvs.v]).
  Here, a [block] is simply the base address returned by [alloc]. *)
Definition block := ptrofs.

Section SEP_LEMMAS.

Lemma sep_eq:
  forall P Q1 Q2,
    massert_eqv Q1 Q2 ->
    massert_eqv (P ** Q1) (P ** Q2).
Proof.
  intros * [H1 H2]; split; split.
  intros m H; eapply sep_imp with (1 := H). easy. easy.
  intros * []. now left. now right; apply H1.
  intros m H; eapply sep_imp with (1 := H). easy. easy.
  intros * []. now left. now right; apply H2.
Qed.

Lemma sep_empty_range:
  forall (lo hi: ptrofs) P,
    hi <= lo ->
    massert_eqv (range lo hi ** P) P.
Proof.
  intros; split; split.
- now intros m [_ [?]].
- simpl; tauto.
- intros; split; [|split]. intros o; lia. assumption. intros b; simpl; lia.
- simpl; intros * []. lia. easy.
Qed.

Lemma range_preserved:
  forall m m' (lo hi: ptrofs),
    m |= range lo hi ->
    (forall o, lo <= o < hi ->
      Mem.perm m 1%positive o Cur Nonempty -> Mem.perm m' 1%positive o Cur Nonempty) ->
    m' |= range lo hi.
Proof. now intros * H P o Ho; apply P, H. Qed.

End SEP_LEMMAS.

Section SEPLIST_LEMMAS.

Lemma ptrofs_pair_dec:
  forall (a b: ptrofs * ptrofs),
    {a = b} + {a <> b}.
Proof. decide equality. now apply Ptrofs.eq_dec. now apply Ptrofs.eq_dec. Defined.
Arguments ptrofs_pair_dec : simpl never.

Lemma seplist_preserved:
  forall m m' lP,
    m |= **_lP -> (forall P, In P lP -> m |= P -> m' |= P) -> m' |= **_lP.
Proof.
  induction lP. easy. simpl.
  intros (HP & HlP & D) H. split; [|split].
- apply H. now left. assumption.
- apply IHlP. assumption. intros; apply H. now right. assumption.
- assumption.
Qed.

Lemma seplist_reorder:
  forall lP1 P lP2,
    massert_eqv ( **_(lP1 ++ P :: lP2) ) ( **_(P :: lP1 ++ lP2) ).
Proof. induction lP1. easy. intros; simpl. now rewrite sep_swap, IHlP1. Qed.

Lemma seplist_head_tail:
  forall m Q lP,
    m |= Q ** **_lP ->
    forall P, In P lP -> m |= Q ** P.
Proof.
  intros * H * I.
  destruct (in_split _ _ I) as (l1 & l2 & ->).
  rewrite seplist_reorder in H; simpl in H.
  rewrite <- sep_assoc, sep_comm in H.
  now apply sep_drop in H.
Qed.

Lemma footprint_seplist_in:
  forall P lP b o,
    In P lP -> m_footprint P b o -> m_footprint ( **_lP ) b o.
Proof.
  induction lP. easy. simpl; intros * [->|?]. now left. now right; apply IHlP.
Qed.

Lemma footprint_seplist_incl:
  forall lP1 lP2 b o,
    List.incl lP1 lP2 ->
    m_footprint ( **_lP1 ) b o ->
    m_footprint ( **_lP2 ) b o.
Proof.
  induction lP1. easy. simpl; intros * I [F|F].
- now apply footprint_seplist_in with (2 := F); apply I, in_eq.
- apply IHlP1. now apply incl_cons_inv with (1 := I). now apply IHlP1.
Qed.

Lemma footprint_seplist_range_remove:
  forall l (lo hi: ptrofs) b o,
    m_footprint (range lo hi ** **_ map (uncurry range) l) b o <->
    m_footprint (range lo hi **
      **_ map (uncurry range) (remove ptrofs_pair_dec (lo, hi) l)) b o.
Proof.
  intros l lo hi b o.
  induction l. easy. simpl in *; intros *.
  destruct ptrofs_pair_dec as [<-|?]; simpl; tauto.
Qed.

Lemma seplist_range_remove_empty:
  forall l (lo hi: ptrofs),
    hi <= lo ->
    massert_eqv ( **_(map (uncurry range) l) )
                ( **_(map (uncurry range) (remove ptrofs_pair_dec (lo, hi) l)) ).
Proof.
  induction l. easy.
  intros; simpl; destruct ptrofs_pair_dec; subst; simpl.
- rewrite sep_empty_range. now apply IHl. assumption.
- destruct a; simpl. now apply sep_eq, IHl.
Qed.

Lemma seplist_range_head_not_in_tail:
  forall l lo hi,
    In (lo, hi) l ->
    massert_imp ( **_(map (uncurry range) l) )
                ( **_(map (uncurry range)
                  ((lo, hi) :: remove ptrofs_pair_dec (lo, hi) l)) ).
Proof.
  intros * I. split.
- intros m.
  destruct (in_split _ _ I) as (l1 & l2 & ->). clear I.
  rewrite remove_app; simpl. destruct ptrofs_pair_dec; [|easy].
  rewrite map_app; simpl; rewrite seplist_reorder.
  rewrite <- map_app, <- remove_app; simpl.
  destruct (zle hi lo).
  { now rewrite <- seplist_range_remove_empty. }
  intro H.
  assert (~ In (lo, hi) (l1 ++ l2)).
  { intro I'.
    assert (C: m |= range lo hi ** range lo hi).
    { apply seplist_head_tail with (1 := H).
      now apply in_map_iff; exists (lo, hi). }
    destruct C as (_ & _ & C); eapply (C 1%positive lo); simpl; lia. }
  now rewrite notin_remove.
- intros *; apply footprint_seplist_incl; simpl.
  apply incl_cons. now apply in_map_iff; exists (lo, hi).
  intros x [[lo' hi'] [<- I']]%in_map_iff.
  apply in_map_iff; exists (lo', hi'); split. reflexivity.
  now apply (in_remove ptrofs_pair_dec _ _ _ I').
Qed.

End SEPLIST_LEMMAS.

Section MUNALLOCATED_LEMMAS.

Lemma munallocated_store:
  forall m m' P ch b o v,
    m  |= munallocated P ->
    Mem.store ch m b o v = Some m' ->
    m' |= munallocated P.
Proof.
  intros * [V U] STORE. constructor.
- eapply Mem.store_valid_block_1; eassumption.
- intros ? Ho Hp; eapply U with (1 := Ho).
  now apply Mem.perm_store_2 with (1 := STORE).
Qed.

Lemma munallocated_imp:
  forall P Q,
    (forall o, Q o -> P o) ->
    massert_imp (munallocated P) (munallocated Q).
Proof.
  intros * H; constructor.
  intros m [V U]; constructor. easy. now intros o Ho; apply U, H.
  simpl; intros * [??]; auto.
Qed.

Lemma disjoint_regions_disjoint_footprint:
  forall P Q,
    disjoint_regions P Q <->
    disjoint_footprint (munallocated P) (munallocated Q).
Proof.
  intros *; split; intro H.
- intros b ofs [-> Hp] [_ Hq]; eapply H; eassumption.
- intros ofs Hp Hq; eapply (H 1%positive ofs); easy.
Qed.

Lemma munallocated_sep_imp:
  forall P Q,
    massert_imp (munallocated P ** munallocated Q) (munallocated (fun o => P o \/ Q o)).
Proof.
  intros *; split.
- intros m (Hp & Hq & _); split.
  now destruct Hp.
  destruct Hp as [? Hp]; destruct Hq as [? Hq].
  intros o []. now apply Hp. now apply Hq.
- simpl; tauto.
Qed.

Lemma munallocated_or_eqv:
  forall P Q,
    disjoint_regions P Q ->
    massert_eqv (munallocated (fun o => P o \/ Q o)) (munallocated P ** munallocated Q).
Proof.
  intros * D; split.
- split.
  intros m [V H]; split; [|split].
  constructor. easy. intros o Ho; apply H; now left.
  constructor. easy. intros o Ho; apply H; now right.
  now apply disjoint_regions_disjoint_footprint.
  simpl; tauto.
- now apply munallocated_sep_imp.
Qed.

End MUNALLOCATED_LEMMAS.

Definition perm (m: mem) (addr: Z) (k: perm_kind) (p: permission): Prop :=
  Mem.perm m 1%positive addr k p.

Definition perm_dec:
  forall m addr k p, {perm m addr k p} + {~ perm m addr k p}.
Proof. now intros; apply Mem.perm_dec. Defined.

Definition range_perm (m: mem) (lo hi: Z) (k: perm_kind) (p: permission): Prop :=
  Mem.range_perm m 1%positive lo hi k p.

Lemma range_perm_dec:
  forall m lo hi k p, {range_perm m lo hi k p} + {~ range_perm m lo hi k p}.
Proof. now intros; apply Mem.range_perm_dec. Defined.

Definition valid_access (m: mem) (chunk: memory_chunk) (addr: ptrofs) (p: permission): Prop :=
  Mem.valid_access m chunk 1%positive addr p.

Lemma valid_access_dec:
  forall m chunk ofs p,
  {valid_access m chunk ofs p} + {~ valid_access m chunk ofs p}.
Proof. now intros; apply Mem.valid_access_dec. Defined.

Definition match_ptrofs (v: val) : option ptrofs :=
  match v with
  | Vint n => if Archi.ptr64 then None else Some (Ptrofs.of_int n)
  | Vlong n => if Archi.ptr64 then Some (Ptrofs.of_int64 n) else None
  | _ => None
  end.

Definition load (chunk: memory_chunk) (m: mem) (addr: ptrofs): option val :=
  if zle (addr + size_chunk chunk) Ptrofs.modulus then
    Mem.load chunk m 1%positive addr
  else None.

Definition loadv (chunk: memory_chunk) (m: mem) (addr: val): option val :=
  match match_ptrofs addr with
  | Some a => load chunk m a
  | _ => None
  end.

#[local] Obligation Tactic := idtac.

#[program]
Definition store (chunk: memory_chunk) (m: mem) (addr: ptrofs) (v: val): option mem :=
  match not_ptr v with
  | false => None
  | true =>
    if zle (addr + size_chunk chunk) Ptrofs.modulus then
      match Mem.store chunk m 1%positive addr v with
      | Some m' => Some (mkfmem m' _ _ (fmem_allocator_state m) (fmem_regions m) _)
      | None => None
      end
    else None
  end.
Next Obligation.
  simpl; intros * Hv * ? * H%eq_sym.
  rewrite Mem.nextblock_store with (1 := H).
  now apply fmem_oneblock.
Qed.
Next Obligation.
  simpl; intros * Hv * ? * H%eq_sym o.
  rewrite Mem.store_mem_contents with (1 := H).
  rewrite PMap.gss.
  destruct (zlt o addr).
  { rewrite Mem.setN_outside. now apply fmem_no_ptr. lia. }
  destruct (zle (addr + Z.of_nat (length (encode_val chunk v))) o).
  { rewrite Mem.setN_outside. now apply fmem_no_ptr. lia. }
  rewrite <- (Zplus_minus addr o).
  rewrite Mem.setN_same by lia.
  assert (Hvl: Forall not_ptr_fragment (encode_val chunk v)).
  { destruct v; try discriminate; now destruct chunk; repeat constructor. }
  apply (proj1 (Forall_nth _ _) Hvl (Z.to_nat (o - addr))).
  lia.
Qed.
Next Obligation.
  simpl; intros * ? * ? * STORE%eq_sym.
  apply sep_preserved with (1 := fmem_regions_sep m).
- intro H; eapply seplist_preserved with (1 := H).
  intros * [[lo hi] [-> ?]]%list_in_map_inv.
  eauto using range_preserved with mem.
- intro; eapply munallocated_store; eassumption.
Qed.

Definition storev (chunk: memory_chunk) (m: mem) (addr v: val): option mem :=
  match match_ptrofs addr with
  | Some a => store chunk m a v
  | _ => None
  end.

#[program]
Definition alloc_frame (m: Mem.mem) (lo hi: Z): Mem.mem :=
  Mem.mkmem
    (Mem.mem_contents m)
    (PMap.set 1
      (fun ofs k =>
        if zle lo ofs && zlt ofs hi
        then Some Freeable
        else (Mem.mem_access m) !! 1 ofs k)
      (Mem.mem_access m))
    (if plt 1 (Mem.nextblock m) then Mem.nextblock m else 2%positive)
    _ _ _.
Next Obligation.
  intros; rewrite PMap.gsspec; case peq as [->|?].
  case (zle _ _ && zlt _ _). now simpl; apply perm_refl.
  now apply Mem.access_max. now apply Mem.access_max.
Qed.
Next Obligation.
  intros; rewrite PMap.gsspec; case peq as [->|?].
- destruct plt in H. contradiction. now elim H.
- apply Mem.nextblock_noaccess.
  destruct plt in H. easy. unfold Plt in *; lia.
Qed.
Next Obligation.
  intros; now apply Mem.contents_default.
Qed.

Lemma alloc_frame_perm_1:
  forall m lo hi o,
    lo <= o < hi ->
    Mem.perm (alloc_frame m lo hi) 1%positive o Cur Freeable.
Proof.
  intros.
  unfold alloc_frame, Mem.perm; simpl; rewrite PMap.gss.
  destruct zle; [|lia]. destruct zlt; [|lia]. simpl.
  now apply perm_refl.
Qed.

Lemma alloc_frame_unallocated_disj:
  forall m lo hi o,
    ~Mem.perm (alloc_frame m lo hi) 1%positive o Max Nonempty ->
    o < lo \/ hi <= o.
Proof.
  intros * H.
  destruct (zle lo o); [|lia]. destruct (zlt o hi); [|lia].
  elim H; apply Mem.perm_cur_max, Mem.perm_implies with (p1 := Freeable).
  now apply (alloc_frame_perm_1 m lo hi o). constructor.
Qed.

Lemma alloc_frame_perm_2:
  forall m b lo hi o k p,
    b <> 1%positive \/ o < lo \/ hi <= o ->
    Mem.perm m b o k p <->
    Mem.perm (alloc_frame m lo hi) b o k p.
Proof.
  intros.
  unfold alloc_frame, Mem.perm; simpl.
  rewrite PMap.gsspec; destruct peq as [->|?].
  destruct zle; [destruct zlt|]; simpl. lia. easy. easy. easy.
Qed.

Hint Resolve alloc_frame_perm_1 alloc_frame_perm_2 : fmem.

Lemma alloc_frame_rule:
  forall m (lo hi: ptrofs) P,
    m |= P ** munallocated (fun o => lo <= o < hi) ->
    alloc_frame m lo hi |= range lo hi ** P.
Proof.
  intros * (HP & HU & D); split.
- intros o Ho; unfold Mem.perm; simpl; rewrite PMap.gss.
  destruct zle; [|easy]. destruct zlt; [|easy]. simpl.
  constructor.
- split.
  { apply (m_invar P m). assumption.
    constructor.
    simpl; destruct plt. easy. unfold Plt, Ple in *; lia.
    intros * F V; apply alloc_frame_perm_2. apply D in F; simpl in F; lia.
    reflexivity. }
  intros b ofs ??; apply (D b ofs); assumption.
Qed.

Lemma unchecked_free_rule:
  forall m lo hi P,
    Mem.valid_block m 1%positive ->
    m |= range lo hi ** P ->
    Mem.unchecked_free m 1%positive lo hi |= P ** munallocated (fun o => lo <= o < hi).
Proof.
  intros * V (HR & HP & D). split; [|split].
- apply (m_invar P m). assumption.
  constructor. easy.
  intros b' o' * F ?. specialize (fun H => D b' o' H F). simpl in D.
  unfold Mem.perm, Mem.unchecked_free; simpl.
  rewrite PMap.gsspec; destruct peq; [|easy]. subst.
  destruct zle; [|easy]. destruct zlt; [|easy]. simpl.
  now elim D.
  reflexivity.
- constructor. assumption.
  intros o Ho; unfold Mem.perm; simpl; rewrite PMap.gss.
  destruct zle; [|easy]. destruct zlt; [|easy]. easy.
- intros b o H1 H2; eapply D; eassumption.
Qed.

#[program]
Definition alloc (m: mem) (sz: ptrofs): option (mem * ptrofs) :=
  match reserve (fmem_allocator_state m) m sz with
  | None => None
  | Some (a, s) =>
    Some (mkfmem
      (alloc_frame m a (Ptrofs.add a sz)) _ _ s ((a, Ptrofs.add a sz) :: fmem_regions m) _,
      a)
  end.
Next Obligation. now intros; simpl; rewrite fmem_oneblock. Qed.
Next Obligation. now intros; apply fmem_no_ptr. Qed.
Next Obligation.
  simpl; intros * R%eq_sym.
  pose proof (reserve_representable _ _ _ _ _ R).
  rewrite sep_assoc; apply alloc_frame_rule.
  assert (B: Ptrofs.unsigned (Ptrofs.add a sz) = a + sz).
  { unfold Ptrofs.add; rewrite Ptrofs.unsigned_repr; lia. }
  rewrite sep_assoc.
  destruct (fmem_regions_sep m) as [? [U D]].
  split; [|split].
- assumption.
- rewrite B, <- munallocated_or_eqv
    by now apply reserve_unallocated_disj with (1 := R).
  apply munallocated_imp with (2 := U).
  intros o Ho; apply reserve_unallocated with (1 := R); tauto.
- intros b ofs; rewrite B; intros; eapply D. eassumption.
  simpl in *; split. tauto.
  apply reserve_unallocated with (1 := R); tauto.
Qed.

#[program]
Definition free (m: mem) (addr: ptrofs): option mem :=
  (* if the pointer was previously returned by an allocation *)
  match find (fun (p: ptrofs * ptrofs) => let (lo, hi) := p in
    zeq addr lo || zeq (addr - size_chunk Mptr) lo) (fmem_regions m)
  with
  | None => None
  | Some (lo, hi) =>
    if range_perm_dec m lo hi Cur Freeable then
      match release (fmem_allocator_state m) lo hi with
      | None => None
      | Some s' =>
        Some (mkfmem
          (Mem.unchecked_free m 1%positive lo hi)
          _ _ s' (remove ptrofs_pair_dec (lo, hi) (fmem_regions m)) _)
      end
    else None
  end.
Next Obligation. now intros; simpl; apply fmem_oneblock. Qed.
Next Obligation. now intros; simpl; apply fmem_no_ptr. Qed.
Next Obligation.
  simpl; intros m addr lo hi F%eq_sym P s' R%eq_sym.
  apply find_some in F; destruct F as [I EQ].
  apply sep_imp with (2 := massert_imp_refl _)
                     (Q := munallocated (fun o => lo <= o < hi)
                        ** munallocated (unallocated (fmem_allocator_state m))).
- rewrite (sep_comm _ (munallocated _)), <- sep_assoc.
  apply unchecked_free_rule.
  { now unfold Mem.valid_block; rewrite fmem_oneblock. }
  rewrite <- sep_assoc.
  apply sep_imp with (1 := fmem_regions_sep m).
  now apply seplist_range_head_not_in_tail.
  now apply massert_imp_refl.
- etransitivity. now apply munallocated_sep_imp.
  now apply munallocated_imp, release_unallocated_2.
Qed.

#[program]
Definition drop_perm (m: mem) (lo hi: ptrofs) (p: permission): option mem :=
  match Mem.drop_perm m 1%positive lo hi p with
  | None => None
  | Some m' =>
    Some (mkfmem m' _ _ (fmem_allocator_state m) (fmem_regions m) _)
  end.
Next Obligation.
  simpl; intros * D%eq_sym; rewrite Mem.nextblock_drop with (1 := D).
  now apply fmem_oneblock.
Qed.
Next Obligation.
  simpl; intros *; unfold Mem.drop_perm.
  destruct Mem.range_perm_dec; [|easy]. intros [= ->]; simpl.
  now apply fmem_no_ptr.
Qed.
Next Obligation.
  simpl; intros * D%eq_sym.
  apply sep_preserved with (1 := fmem_regions_sep m).
- intro H; apply seplist_preserved with (1 := H).
  intros * [[lo' hi'] [<-]]%in_map_iff; simpl.
  intro R; apply range_preserved with (1 := R).
  intros.
  case (zle lo o && zlt o hi) eqn:?.
+ destruct zle; [|easy]. destruct zlt; [|easy].
  eapply Mem.perm_implies with (p1 := p); [|constructor].
  now apply Mem.perm_drop_1 with (1 := D).
+ apply Mem.perm_drop_3 with (1 := D).
  right; destruct zle; destruct zlt; discriminate || lia.
  assumption.
- intros [V U]; split.
  now apply Mem.drop_perm_valid_block_1 with (1 := D).
  intros o Ho P; eapply U with (1 := Ho).
  now apply Mem.perm_drop_4 with (1 := D).
Qed.

Definition range_in_region (m: mem) (lo hi: ptrofs) : Prop :=
  exists lo' hi', In (lo', hi') (fmem_regions m) /\
    lo' <= lo /\ lo <= hi /\ hi <= hi'.

Lemma range_in_region_dec:
  forall m lo hi, {range_in_region m lo hi} + {~range_in_region m lo hi}.
Proof.
  intros; unfold range_in_region.
  induction (fmem_regions m); simpl. now right; intros (? & ? & ? & _).
  destruct a as [lo1 hi1].
  destruct (zle lo1 lo && zle lo hi && zle hi hi1) eqn:T.
- do 3 destruct zle; try discriminate.
  left; exists lo1, hi1. split. now left. easy.
- destruct IHl as [H|H].
  left. destruct H as (lo2 & hi2 & ? & ?). exists lo2, hi2. split. now right. easy.
  right. intros (lo2 & hi2 & [[= <- <-]|I] & ?).
  now do 3 destruct zle. now apply H; exists lo2, hi2.
Defined.

End FMEM.

End FMem.

(** * Compatibility layer between the flat memory model and some parts of
  CompCert. *)

Module FMemCompat.
Import FMem.
Section FMEM_COMPAT.

Context {A: Allocator}.

Definition alloc (m: mem) (lo hi: Z) : option (mem * block) :=
  if zeq lo 0 && zlt hi Ptrofs.modulus then alloc m (Ptrofs.repr hi)
  else None.

Definition load (chunk: memory_chunk) (m: mem) (b: block) (ofs: Z): option val :=
  if zlt (b + ofs) Ptrofs.modulus then
    load chunk m (Ptrofs.repr (b + ofs))
  else None.

Definition store (chunk: memory_chunk) (m: mem) (b: block) (ofs: Z) (v: val): option mem :=
  if zlt (b + ofs) Ptrofs.modulus then
    store chunk m (Ptrofs.repr (b + ofs)) v
  else None.

Definition drop_perm (m: mem) (b: block) (lo hi: Z) (p: permission) : option mem :=
  let lo' := b + lo in let hi' := b + hi in
  if zlt lo' Ptrofs.modulus && zle hi' Ptrofs.modulus then
    drop_perm m (Ptrofs.repr lo') (Ptrofs.repr hi') p
  else None.

End FMEM_COMPAT.
End FMemCompat.

#[global]
Instance FMem_AbstractMem {A: Allocator} : AbstractMem :=
  mk_abstractmem FMem.mem ptrofs FMem.empty FMemCompat.alloc
    FMemCompat.load FMem.loadv FMemCompat.store FMem.storev FMemCompat.drop_perm.

(* Makes this memory model canonical, so that unification problems of the
   form [AMem.mem ?X = Mem.mem] succeeds. *)
Canonical FMem_AbstractMem.