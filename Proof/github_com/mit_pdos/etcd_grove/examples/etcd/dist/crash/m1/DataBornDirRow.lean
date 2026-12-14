/- Lean-first (no Rocq counterpart).

**P0's client at the born store** (I-S; data-r5 lead 11, ledger "P0: one snapshot-directory invariant at a first
start"): the born store's open handle `isDataStoreOB` gives the directory row `dataU.serverRows.law` hands the server,
at `FDB`'s new fields: the floor `γd` pins (`pinF := bornPinD`) and the snapshot directory's invariant at the removal
facts there (`Rm _ γf := rmTB γf (walLbF walOf γf)`), the invariant the restart mode's `restartDMB.Rm` names. Defs tier.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornFreshUI

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open Perennial.EtcdGrove.Robust (atCtxD WalAbs)

section dirRow
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- (I-S, P0) **The born store's directory row** (`dataU.serverRows.law`'s, at `FDB`): the open handle keeps itself and
gives the floor its names pin with the snapshot directory's invariant at `FDB.Rm` there. -/
theorem FDB_dirRow (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (p : BackendPU GF) (L : GooseLocalGS GF) (γd : GName)
    (WLb : GName → Nat → IProp GF := fun γf => letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; walLbF (P := skelP) walOf γf) :
    (FDB c img eqD p L WLb).isDataStoreO γd ⊢
      (FDB c img eqD p L WLb).isDataStoreO γd ∗ ∃ γf : GName, (FDB c img eqD p L WLb).pinF γd γf ∗
        □ snapDirInvH (hG := ⟨G, atCtxD L⟩) (config.snapDirOf c.dd) c.γsd (img L) ((FDB c img eqD p L WLb).Rm γd γf) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  simp only [FDB]
  iintro H
  iunfold isDataStoreOB at H
  icases H with ⟨%γf, %g, #Hpin, %hg, Hst, #Hsd⟩
  isplitl [Hst]
  · iunfold isDataStoreOB
    iexists γf, g
    iframe Hpin Hst Hsd
    ipureintro; exact hg
  iexists γf
  iframe Hpin
  imodintro
  iexact Hsd

end dirRow

end Skel
end etcd_dist
end EtcdGrove
end Perennial
