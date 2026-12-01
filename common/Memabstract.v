Require Import Coqlib AST Values Memdata Memtype.

Module AMem.

(** Completely useless in theory. This [Mem] submodules mimics the [Mem]
  module defined in [Memory.v] to reduce the diff. *)
Module Mem.

Class AbstractMem := mk_abstractmem {
  mem: Type;
  valid_pointer: mem -> block -> Z -> bool;
  loadv: memory_chunk -> mem -> val -> option val;
  storev: memory_chunk -> mem -> val -> val -> option mem;
}.

End Mem.
End AMem.

#[global]
Notation mk_abstractmem := AMem.Mem.mk_abstractmem.
#[global]
Notation AbstractMem := AMem.Mem.AbstractMem.
