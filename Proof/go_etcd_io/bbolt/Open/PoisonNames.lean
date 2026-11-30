/-
`Open`'s poisoning in crash mode (T1b): the database's names (`openNames`) follow the committed state
from `C` to the poisoned `C.setSlot (pzSlot C) pg`, which holds the same data at the same txid.
-/
module

public import Proof.go_etcd_io.bbolt.Open.Core

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt

section names
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.bbolt.Assumptions]

/-- **The names at another committed state of the same data and txid** (the current state's
ghost variable `cur` updated). -/
theorem openNames_cur (B : BNs) (C C' : CommitSt) (hd : treeData C' = treeData C)
    (ht : C'.txid = C.txid) : openNames (GF := GF) B C ==∗ openNames B C' := by
  unfold openNames
  rw [hd, ht]
  iintro ⟨Hst, Hcur, Hrest⟩
  imod ghostVar_update C' B.cur C $$ Hcur with Hcur
  imodintro
  iframe

end names

end bbolt
end EtcdGrove
end Perennial
