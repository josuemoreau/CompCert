Require Import Coqlib Integers.
Require Import AST Values Memdata Memtype.

Module AMem.

(** Completely useless in theory. This [Mem] submodules mimics the [Mem]
  module defined in [Memory.v] to reduce the diff. *)
Module Mem.

Class AbstractMem := mk_abstractmem {
  mem: Type;
  block: Type;
  empty: mem;
  alloc: mem -> Z -> Z -> option (mem * block);
  load: memory_chunk -> mem -> block -> Z -> option val;
  loadv: memory_chunk -> mem -> val -> option val;
  store: memory_chunk -> mem -> block -> Z -> val -> option mem;
  storev: memory_chunk -> mem -> val -> val -> option mem;
  drop_perm: mem -> block -> Z -> Z -> permission -> option mem;
}.

End Mem.

Notation mem := Mem.mem.
Notation block := Mem.block.
End AMem.

#[global]
Notation mk_abstractmem := AMem.Mem.mk_abstractmem.
#[global]
Notation AbstractMem := AMem.Mem.AbstractMem.
