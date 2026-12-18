/- Backend resources shared by the WAL proof and the guarded server opener.
   The WAL proof can run independently of the restart and start bridges. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.BootRestartG
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.NewAlloc

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 1600000

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode backend storage
open go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.raft.v3
open mvcc.api srvApi

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- Unlocked post-`bootstrapBackend` distinct-`Pkh` backend resources after splitting `(bViewC, fkCl)`
via `mvcc.api.etcdStorage_openM.of_parts_pre` and releasing `restartOpenGateInv`. -/
def bootRestPreH (γ : BNames) (P : BParams) (W Pk Pkh K : BNames → IProp GF) (b : Loc) (D : Data)
    (t : Option Fs.Ino)
    (Pr : BNames → GMap GoString BktData → IProp GF := fun _ _ => iprop(True))
    (Hk : BNames → Data → IProp GF := fun _ _ => iprop(True)) : IProp GF :=
  iprop(isBackendS γ P (W γ) (Pk γ) (Pkh γ) iprop(True) b (Pr γ) (Hk γ) ∗
    isStopChansM γ P (W γ) (Pk γ) b t (Pr γ) ∗ K γ ∗
    plHook γ func.nil ∗ rbOwnIn γ (fun _ => True) (rbData P D) ∗
    backendReaderTokens rdSlotsN γ P b ∗ dlInit γ ∗ srSlot γ b ∗
    rbClaimToks γ P (fun _ => True) ∗ okCl γ P D)

/-- Post-`Finalize` (restart arm) distinct-`Pkh` backend resources (twin of `bootNewPostIn` minus
`(bViewC, fkCl)`). -/
def bootRestPostPreH (γ : BNames) (P : BParams) (W Pk Pkh K : BNames → IProp GF) (b : Loc) (D : Data)
    (t : Option Fs.Ino)
    (Pr : BNames → GMap GoString BktData → IProp GF := fun _ _ => iprop(True))
    (Hk : BNames → Data → IProp GF := fun _ _ => iprop(True)) : IProp GF :=
  iprop(isBackendS γ P (W γ) (Pk γ) (Pkh γ) iprop(True) b (Pr γ) (Hk γ) ∗
    isStopChansM γ P (W γ) (Pk γ) b t (Pr γ) ∗ K γ ∗
    plHook γ func.nil ∗ rbOwnIn γ (fun _ => True) (rbData P D) ∗
    backendReaderTokens rdSlotsN γ P b ∗ dlInit γ ∗ srSlot γ b ∗
    rbClaimToks γ P (fun n => ¬ membership.memberBkts n) ∗ okCl γ P D)

/-- Post-`confState` reader-pool distinct-`Pkh` backend resources (twin of `bootNewPoolM` minus
`(bViewC, fkCl)`). -/
def bootPoolPreH (γ : BNames) (P : BParams) (W Pk Pkh K : BNames → IProp GF) (b : Loc) (D : Data)
    (t : Option Fs.Ino)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True))
    (Hk : Data → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop(isBackendS γ P (W γ) (Pk γ) (Pkh γ) iprop(True) b Pr Hk ∗
    isStopChansM γ P (W γ) (Pk γ) b t Pr ∗ K γ ∗
    plHook γ func.nil ∗ rbOwn γ (rbData P D) ∗
    rdPool γ P b ∗ rdTok γ P b ∗ rdAuth γ P b ∗ rdStock γ P b ∗
    dlInit γ ∗ srSlot γ b ∗
    rbClaimToks γ P (fun n => ¬ membership.memberBkts n) ∗ rbNoClaim γ P membership.memberBkts ∗
    okCl γ P D)

end defs

end Perennial.EtcdGrove.etcd_dist.Skel
