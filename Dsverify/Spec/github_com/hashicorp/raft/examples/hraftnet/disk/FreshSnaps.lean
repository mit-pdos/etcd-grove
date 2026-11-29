/-
(hraft_robust R3) The spec of `disk.FreshSnaps` (`snap.go`).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.disk.SinkDefs

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section sec
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.hraftnet.disk.Assumptions]
variable [dur_sem : github_com.mit_pdos.etcd_grove.examples.lib.durable.Assumptions]

open github_com.hashicorp.raft proto github_com.hashicorp.raft.examples.hraftnet.disk EtcdGrove

/-- `FreshSnaps(dir)` on the store `g` the caller booted (`snap_boot_fresh`, from any state of the file and the
caller's `Wf`: the invariant with no snapshot in the `fresh` window, and the record's other half): a `*Snaps` of
`g`, its write of the empty image synced, and `Wf` back (held by the invariant while the write may not have
survived a crash: `snapsCrash`'s third case). The caller keeps the crash token and the client view from the
boot. -/
abbrev github_com.hashicorp.raft.examples.hraftnet.disk.FreshSnaps.spec : Prop :=
  ∀ (g : SnapGen) (qc : Qp) (dir : GoString) (Qc : SnapshotMeta → List w8 → IProp GF) (Wf : IProp GF),
  g.f.Ok → g.f.name = dir ++ go!"/snap" →
  ⊢ ∀ Φ : val → IProp GF,
    isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet.disk -∗
    Fs.osInv -∗ Fs.osSharedInv g.R -∗ DurFs.durInv g.γd g.f -∗ snapsInv g Qc Wf -∗
    ghostVar g.γw (1 : Qp).half ((none, none, SnapWin.fresh false) : SnapRec) -∗
    DurFs.durHandle g.γd g.f g.R -∗ Fs.osCallPerm (Fs.callKey g.R g.f.d) qc -∗
    (∀ s : Loc, isSnaps g s Qc Wf -∗ Wf -∗ Φ #s) -∗
    WP (App (Val (@! github_com.hashicorp.raft.examples.hraftnet.disk.FreshSnaps)) (Val #dir)) {{ Φ }}

end sec

end Perennial
