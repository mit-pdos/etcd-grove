/- I-L. (2026-12-14, #92 7708936939) **The live lock's row as a data family, for `lpCl_link`**. The pre-save lock of
`SaveRtCert.hooks_rtHeld` places the last-write share `batchWrites lw π.q π.m0.1` inside the `Ir` slot of `rtMeta` (and
of the guarded fresh `freshRtMeta`). `rtClaimRow` and `freshClaimRow` are those rows as `TMFam`s, with the caller's
backend-indexed `IrB`/`QB` fixed. Each has the claim write's law: at `True` for restart (`rtMeta_claimLaw_direct`) and
at `latePublished lw` for fresh (`freshRtMeta_claimLaw_direct`), whose guard comes from `srvLatePub lw γr E`. Each also
has the accessor that lends `batchWrites` to the close: `rtMeta_batchWrites_access`, and its fresh counterpart
`freshRtMeta_batchWrites_access`. Defs tier. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FreshRtMeta

@[expose] public section

set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]

/-- The restart live lock's row (`hooks_rtHeld`'s pre-save lock) as a data family. -/
def rtClaimRow (cl : Cluster) (r : Option Nat) (lw : GName) (IrB : BNames → IProp GF)
    (QB : BNames → w64 → IProp GF) : TMFam GF :=
  fun π γB P _ _ => rtMeta cl r π γB P iprop(IrB γB ∗ batchWrites lw π.q π.m0.1) (QB γB)

/-- The fresh live lock's row (the guarded `freshRtMeta`) as a data family. -/
def freshClaimRow (cl : Cluster) (r : Option Nat) (lw : GName) (IrB : BNames → IProp GF)
    (QB : BNames → w64 → IProp GF) : TMFam GF :=
  fun π γB P _ _ => freshRtMeta cl r lw π γB P iprop(IrB γB ∗ batchWrites lw π.q π.m0.1) (QB γB)

theorem rtClaimRow_claimLaw (cl : Cluster) (r : Option Nat) (lw : GName) (IrB : BNames → IProp GF)
    (QB : BNames → w64 → IProp GF) :
    tmClaimLaw (GF := GF) (rtClaimRow cl r lw IrB QB) iprop(True) := by
  intro π γB P _ _ hP b st mm
  exact rtMeta_claimLaw_direct cl r π γB P iprop(IrB γB ∗ batchWrites lw π.q π.m0.1) (QB γB) hP b st mm

theorem freshClaimRow_claimLaw (cl : Cluster) (r : Option Nat) (lw : GName) (IrB : BNames → IProp GF)
    (QB : BNames → w64 → IProp GF) :
    tmClaimLaw (GF := GF) (freshClaimRow cl r lw IrB QB) (latePublished lw) := by
  intro π γB P _ _ hP b st mm
  exact freshRtMeta_claimLaw_direct cl r lw π γB P iprop(IrB γB ∗ batchWrites lw π.q π.m0.1) (QB γB) hP b st mm

/-- The fresh live lock lends its last-write share (`rtMeta_batchWrites_access`'s counterpart). -/
theorem freshRtMeta_batchWrites_access (cl : Cluster) (r : Option Nat) (γA : ApplyNames) (lw : GName)
    (γ : BNames) (P : BParams) (Ir : IProp GF) (Q : w64 → IProp GF) (mm : MetaCI) :
    let I := batchWrites (GF := GF) lw γA.ph.q γA.ph.m0.1
    let TM := freshRtMeta cl r lw γA.ph γ P iprop(Ir ∗ I) Q
    TM mm ⊢ I ∗ (I -∗ TM mm) := by
  intro I TM
  unfold TM freshRtMeta
  iintro ⟨Hkey, ⟨HIr, HI⟩, HQ⟩
  iframe HI
  iintro HI
  iframe Hkey HIr HI HQ

/-- The accessor at `lpCl_link`'s row (`Ir := True`, `Q := fun _ => True` ignored by the family), restart. -/
theorem rtClaimRow_access (cl : Cluster) (r : Option Nat) (lw : GName) (IrB : BNames → IProp GF)
    (QB : BNames → w64 → IProp GF) (γ : ApplyNames) (γB : BNames) (P : BParams) (Ir : IProp GF)
    (Q : w64 → IProp GF) (mm : MetaCI) :
    rtClaimRow cl r lw IrB QB γ.ph γB P Ir Q mm ⊢
      batchWrites lw γ.ph.q γ.ph.m0.1 ∗
        (batchWrites lw γ.ph.q γ.ph.m0.1 -∗ rtClaimRow cl r lw IrB QB γ.ph γB P Ir Q mm) :=
  rtMeta_batchWrites_access cl r γ lw γB P (IrB γB) (QB γB) mm

/-- The accessor at `lpCl_link`'s row, fresh. -/
theorem freshClaimRow_access (cl : Cluster) (r : Option Nat) (lw : GName) (IrB : BNames → IProp GF)
    (QB : BNames → w64 → IProp GF) (γ : ApplyNames) (γB : BNames) (P : BParams) (Ir : IProp GF)
    (Q : w64 → IProp GF) (mm : MetaCI) :
    freshClaimRow cl r lw IrB QB γ.ph γB P Ir Q mm ⊢
      batchWrites lw γ.ph.q γ.ph.m0.1 ∗
        (batchWrites lw γ.ph.q γ.ph.m0.1 -∗ freshClaimRow cl r lw IrB QB γ.ph γB P Ir Q mm) :=
  freshRtMeta_batchWrites_access cl r γ lw γB P (IrB γB) (QB γB) mm

/-- The fresh law's guard in `lpCl_link`'s `hR` form, from the server's `srvLatePub` (`srvLatePub_latePublished`). -/
theorem srvLatePub_latePublished_box (lw : GName) (γr : ReadNames) (E : apply.AEnv GF) :
    srvLatePub (GF := GF) lw γr E ⊢ □ latePublished lw := by
  iintro #H
  ihave #Hl := srvLatePub_latePublished lw γr E $$ H
  imodintro; iexact Hl

end Perennial.EtcdGrove.etcd_dist.Skel
