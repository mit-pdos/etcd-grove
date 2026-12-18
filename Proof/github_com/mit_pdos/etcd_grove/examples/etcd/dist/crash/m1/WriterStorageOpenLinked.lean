/- I-B, I-L. Snapshot installation can reserve its reader slots as soon as
OpenSnapshotBackend succeeds. The swap uses the announcement K before
registration releases the guard on the new backend. -/
module
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.NewAlloc
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RdPoolM

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- Split off the apply thread's spare reader and the hook's initial flag.
The timed writer and its stop channels share the release condition. The
post-hook resource remains visible in the released backend handle. -/
theorem incomingPool (hT : threadBound GF ≤ rdPoolN) (E : CoPset)
    (G : BNames → Data → IProp GF) (γ : BNames) (P : BParams)
    (W Pk Pkh K : BNames → IProp GF) (b : Loc) (D : Data) (t : Option Fs.Ino)
    (Pr Hk : BNames → Data → IProp GF) :
    newPostKMGInH G γ P W Pk Pkh K b D t Pr Hk ⊢ |={E}=>
      K γ ∗ rbClaimToks γ P (fun _ => True) ∗ rdTok γ P b ∗ okCl γ P D ∗
      rdPool γ P b ∗ hvV γ (hvWInit P D) ∗
      (□ (∀ S, G γ S) -∗
        isBackendS γ P (W γ) (Pk γ) (Pkh γ) iprop(True) b (Pr γ) (Hk γ) ∗
        isStopChansM γ P (W γ) (Pk γ) b t (Pr γ)) ∗
      plHook γ func.nil ∗ rbOwnIn γ (fun _ => True) (rbData P D) ∗ rdAuth γ P b ∗
      bViewC γ 1 (vData P (D, ⟨∅, W64 0⟩)) true ∗ rdStock γ P b ∗
      dlInit γ ∗ fkCl γ P D ∗ srSlot γ b := by
  unfold newPostKMGInH
  iintro ⟨#Hb, #Hsc, HK, Hv, Hh, Hrb, Hrd, Hdl, Hfk, Hsr, Htok, Hok⟩
  imod rdToks_poolM hT E γ P b $$ Hrd with ⟨#Hp, Ha, Hst, H1⟩
  icases fkCl_hvV_keep γ P D $$ Hfk with ⟨Hfk, #Hhv⟩
  imodintro
  iframe HK Htok H1 Hok Hp Hhv Hh Hrb Ha Hv Hst Hdl Hfk Hsr
  iintro #Hall
  isplitr
  · iapply isBackendSG_release (G γ) γ P (W γ) (Pk γ) (Pkh γ) iprop(True) b (Pr γ) (Hk γ) $$ Hb Hall
  · iapply isStopChansMG_release (G γ) γ P (W γ) (Pk γ) b t (Pr γ) $$ Hsc Hall

end Perennial.EtcdGrove.etcd_dist.Skel
