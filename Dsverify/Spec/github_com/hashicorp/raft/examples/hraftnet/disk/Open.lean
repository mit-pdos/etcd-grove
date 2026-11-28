/-
(hraft_robust R3) The spec of `disk.Open` (`disk.go`): the `*Disk` of the generation the caller booted at the image `dir/raft` holds.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.disk.Inv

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

/-- `Open(dir)` on the store `g` the caller booted at the image `I` (`disk_boot`, or `disk_boot_img` from what
`diskCrash` gives: the invariant idle at `I`, which `dir/raft` holds, and the record's other half, for the lock
invariant): a `*Disk` of `g`. The caller keeps the crash token and the client views from the boot, so a crash
during the call is the boot's. -/
abbrev github_com.hashicorp.raft.examples.hraftnet.disk.Open.spec : Prop :=
  ∀ (g : DiskGen) (qc : Qp) (dir : GoString)
    (Wl : LogOp → IProp GF) (Ws : StableOp → IProp GF) (Wf : IProp GF) (I : DiskImg),
  g.f.Ok → g.f.name = dir ++ go!"/raft" → I.Ok →
  ⊢ ∀ Φ : val → IProp GF,
    isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet.disk -∗
    Fs.osInv -∗ Fs.osSharedInv g.R -∗ DurFs.durInv g.γd g.f -∗ diskInv g Wl Ws Wf -∗
    ghostVar g.γw (1 : Qp).half ((I, W64 0, DiskWin.idle) : DiskRec) -∗
    DurFs.durHandle g.γd g.f g.R -∗ Fs.osCallPerm (Fs.callKey g.R g.f.d) qc -∗
    (∀ d : Loc, isDisk g d Wl Ws Wf -∗ Φ (PairV #d #interface.nil)) -∗
    WP (App (Val (@! github_com.hashicorp.raft.examples.hraftnet.disk.Open)) (Val #dir)) {{ Φ }}

end sec

end Perennial
