From Coq Require Import ZifyClasses.
Require Import Coqlib Integers.

(** * Simple extension of [lia] for pointer offsets. *)

#[program, global]
Instance InjPtrofs : InjTyp ptrofs Z := {|
  inj  := Ptrofs.unsigned;
  pred := (fun x => 0 <= x < Ptrofs.modulus);
|}.
Next Obligation. intros; simpl. apply Ptrofs.unsigned_range. Qed.
Add Zify InjTyp InjPtrofs.

#[program, global]
Instance InjPtrofs_unsigned : UnOp Ptrofs.unsigned :=
  {| TUOp x := x; TUOpInj := _ |}.
Add Zify UnOp InjPtrofs_unsigned.

#[program, global]
Instance InjPtrofs_max_unsigned : CstOp Ptrofs.max_unsigned :=
  {| TCst := Ptrofs.modulus - 1 |}.
Add Zify CstOp InjPtrofs_max_unsigned.