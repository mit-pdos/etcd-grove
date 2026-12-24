/-
**A fully owned slice of `mvcc.KeyValueHash` has fewer than `maxAddr` (`2^47`) elements** (#99 boot10, 2026-12-20;
`uncheckedRevisions`' `slices.SortFunc` takes `≤ 2^62` elements of the slice `Hashes()` returns). Lean-first.

Perennial's `ownSlice_length_lt_maxAddr_of_cells` (`Golang/Theory/SliceBounds.lean`) needs each element to be one heap
cell holding the element's value; a struct is several cells. `ownSlice_length_lt_maxAddr_of_cellsF`
(`SliceCellsBound.lean`) is its statement for a cell at an address and value computed from the element's (here: the
first byte of the `Hash` field).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SliceCellsBound
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CorruptionCheckerDefs

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode BigSepL

section kv
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics] [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- A `KeyValueHash`'s points-to holds the first byte of its `Hash` field, a heap cell. -/
theorem kvHash_firstCell (l : Loc) (v : go_etcd_io.etcd.server.v3.storage.mvcc.KeyValueHash) :
    typedPointsto (GF := GF) l v (DFrac.own 1) ⊢
      (heapPointsto (structFieldRef go_etcd_io.etcd.server.v3.storage.mvcc.KeyValueHash go!"Hash" l) (DFrac.own 1)
        (LitV (LitByte (BitVec.ofNat 8 v.Hash'.toNat))) : IProp GF) := by
  refine (typedPointsto_split l v _).trans ?_
  simp only [TypedPointsto.typedPointstoDef]
  iintro H
  icases H with ⟨H1, -⟩
  ihave H1 := typedPointsto_split _ _ _ $$ H1
  ihave H1 : bytesPointsto (structFieldRef go_etcd_io.etcd.server.v3.storage.mvcc.KeyValueHash go!"Hash" l)
      (DFrac.own 1) (BitVec.ofNat 8 v.Hash'.toNat :: natBytes 3 (v.Hash'.toNat / 256)) $$ [H1]
  · iExactEq H1; rfl
  iunfold bytesPointsto at H1
  icases H1 with ⟨H1, -⟩
  iexact H1

/-- **A fully owned slice of hashes has fewer than `2^47` elements.** -/
theorem kvHashSlice_length_lt (s : GoSlice) (vs : List go_etcd_io.etcd.server.v3.storage.mvcc.KeyValueHash) :
    (s ↦* vs : IProp GF) ⊢ ⌜(vs.length : Int) < maxAddr⌝ :=
  ownSlice_length_lt_maxAddr_of_cellsF _ _ kvHash_firstCell s vs

end kv

end EtcdGrove
end Perennial

end
