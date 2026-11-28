/-
(hraft_robust R3) The spec of `disk.Fresh` (`disk.go`): the first start's empty `*Disk` (of the generation the caller booted), written to `dir/raft` whatever it held.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.disk.BootLemmas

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

/-- `Fresh(dir)` on the store `g` the caller booted (`disk_boot_fresh`, from any state of the file and the caller's
`Wf`: the invariant at the empty image in the `fresh` window, and the record's other half): a `*Disk` of `g`, its
write of the empty image synced, and `Wf` back (held by the invariant while the write may not have survived a
crash: `diskCrash`'s third case). The caller keeps the crash token and the client views from the boot. -/
abbrev github_com.hashicorp.raft.examples.hraftnet.disk.Fresh.spec : Prop :=
  ∀ (g : DiskGen) (qc : Qp) (dir : GoString)
    (Wl : LogOp → IProp GF) (Ws : StableOp → IProp GF) (Wf : IProp GF),
  g.f.Ok → g.f.name = dir ++ go!"/raft" →
  ⊢ ∀ Φ : val → IProp GF,
    isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.hraftnet.disk -∗
    Fs.osInv -∗ Fs.osSharedInv g.R -∗ DurFs.durInv g.γd g.f -∗ diskInv g Wl Ws Wf -∗
    ghostVar g.γw (1 : Qp).half ((emptyImg, W64 0, DiskWin.fresh false) : DiskRec) -∗
    DurFs.durHandle g.γd g.f g.R -∗ Fs.osCallPerm (Fs.callKey g.R g.f.d) qc -∗
    (∀ d : Loc, isDisk g d Wl Ws Wf -∗ Wf -∗ Φ #d) -∗
    WP (App (Val (@! github_com.hashicorp.raft.examples.hraftnet.disk.Fresh)) (Val #dir)) {{ Φ }}

end sec

end Perennial
