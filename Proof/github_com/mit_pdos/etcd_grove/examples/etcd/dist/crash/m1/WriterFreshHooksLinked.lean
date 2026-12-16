/- Install the held hook on the fresh bootstrap path. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterFreshCommit
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Link

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3200000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode backend storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3
open go_etcd_io.etcd.server.v3.etcdserver.cindex
open _root_.Perennial.EtcdGrove.go_etcd_io.etcd.server.v3.storage
open mvcc.api srvApi

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [storage_sem : go_etcd_io.etcd.server.v3.storage.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [HasExt reflectExt] [HasExt idIssueExt]

/-- The guarded first save keeps the opening gate and the registration for
the commit observer, and changes the batch lock to the held row. -/
theorem openSeed_hooksGuarded_freshHeld [HasExt reflectExt] (threshold : Nat) (gBoot γb : GName)
    (cl : Cluster) (γ : ApplyNames) (π : ApplyPhys) (ci : Loc) (P : BParams) (W : IProp GF) (bh lg : Loc)
    (hP : ciKeys P) (hH : hooksParams P)
    (hc : P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true)
    (γr : ReadNames) (k0 : Nat) (lw γl g : GName) (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (hQ : ∀ γB : BNames, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q γB a ==∗ Q γB b)) :
    let Lk := writerLink (GF := GF) (gatedLink threshold γb (writeLink (revisionLink γr lw))) γr k0 γl
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      storage.isBackendHooksG (monoNatLbOwn γb threshold) bh ⟨go.GoType.PointerType consistentIndex.ty, #ci⟩ lg ∗
      isCI ci γ.ci (ciSavedFresh gBoot lw cl γ) ∗ srvTermPos cl ∗
      inv applyN (consInv γ TRow.triv Lk) ∗ srvRaftLogInv γr.raft ∗
      (⌜π.m0.1 = W64 0⌝ ∨ monoNatLbOwn γb threshold) ⊢
      hooksOkGH (fun γB => openingGate threshold γb (γ.withPh (futPhys π γB))) P (fun _ => W)
        (incomingPk γ π P (freshClaimRow cl none lw Ir Q))
        (incomingHeld (freshRtMeta cl none lw) γ π P lw Ir Q) (hooksIface bh)
        (fun _ => freshRestPr γr k0 π.ls lw g)
        (fun γB S => iprop(openedHk threshold γb γr k0 γ π P γB S ∗ applyRegd (γ.withPh (futPhys π γB)))) := by
  intro Lk
  iintro ⟨#H1,#H2,#H3,#H4,#Hbh,#Hci,#Htp,#Hinv,#Hlog,#Hseed⟩
  iunfold hooksOkGH
  iintro !> %γB %b %t #HB #Ht
  let α := γ.withPh (futPhys π γB)
  let G := openingGate (GF := GF) threshold γb α
  let Pr := freshRestPr (GF := GF) γr k0 π.ls lw g
  let Hc := fun v m => iprop(ilCert (GF := GF) γr k0 (uint.nat π.m0.1) v m ∗
    (⌜m = W64 0⌝ ∨ monoNatLbOwn γb threshold))
  let Hk := openedHk (GF := GF) threshold γb γr k0 γ π P γB
  let Hs := openedHs (GF := GF) threshold γb γr k0 γ π P γB
  let TM := freshClaimRow (GF := GF) cl none lw Ir Q
  let Pk := incomingPk γ π P TM γB
  let Pkh := incomingHeld (freshRtMeta cl none lw) γ π P lw Ir Q γB
  let I := batchWrites (GF := GF) lw π.q π.m0.1
  let J := savedWrites (GF := GF) lw π.q π.m0.1
  ihave #Hprom : ▷ □ (□ (∀ S, G S) -∗ isBackend γB P W Pk b Pr) $$ []
  · inext; iintro !> #HG
    iapply isBackendS_isBackend γB P W Pk Pkh iprop(True) b Pr (Hk := fun S => iprop(Hk S ∗ applyRegd α))
    iapply isBackendSG_release G γB P W Pk Pkh iprop(True) b Pr (fun S => iprop(Hk S ∗ applyRegd α)) $$ HB HG
  ihave #Hdirty : ▷ □ (□ monoNatLbOwn γb threshold -∗ isBackend γB P W Pk b Pr) $$ []
  · inext; iintro !> #HR
    iapply Hprom
    iapply openingGate_release threshold γb α $$ HR
  ihave #Hlive : ▷ □ (∀ v m, ⌜m ≠ W64 0⌝ -∗ □ (Hc v m ∨ applyRetired α) -∗ isBackend γB P W Pk b Pr) $$ []
  · inext; iintro !> %v %m %hne #H
    iapply Hprom
    icases H with (⟨-, (%he | #HR)⟩ | #Hr)
    · exact (hne he).elim
    · iapply openingGate_release threshold γb α $$ HR
    · iintro !> %S; unfold G openingGate; iright; iexact Hr
  ihave #Hi : inv applyN (consInv α TRow.triv Lk) $$ []
  · iExactEq Hinv; rfl
  ihave #Hrl : regdOrLink α γB $$ []
  · iunfold regdOrLink; iright; ipureintro; exact ⟨rfl,rfl⟩
  ihave #Hlc := lkCertHeld_writer_freshRest threshold α γr k0 lw γl γb g $$ [$Hlog $Hseed]
  iapply incomingHook_registered γ π Lk γB P G Pr Hk
    (TM α.ph γB P iprop(True) (fun _ => iprop(True))) Pkh iprop(True) b t bh
  iframe Hinv
  have hOn : storage.BackendHooks.OnPreCommitUnsafe.specGH (GF := GF) (hG := hG) :=
    storage.BackendHooks.OnPreCommitUnsafe.wp_proofGH schema.wp_MustUnsafeSaveConfStateToBackend
      backend.batchTxBuffered.wp_UnsafePut schema.bucket.wp_ID schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket
  ihave Hres := hooks_freshHeld (Rw := TRow.triv) cl none lw (ciSavedFreshAt gBoot lw cl)
    (ciSavedFreshAt_hCP gBoot lw cl) (ciSavedFreshAt_hPub gBoot lw cl)
    hOn consistentIndex.wp_UnsafeSave backend.batchTxBuffered.wp_UnsafePut backend.batchTxBuffered.wp_UnsafeRange
    schema.bucket.wp_ID schema.bucket.wp_Name schema.bucket.wp_IsSafeRangeBucket α ci γB P W b t
    hP hc hH Lk (Ir γB) (Q γB) (hQ γB) Pr Hc Hs
    (fun S m hm _ => by iintro ⟨-,-,H⟩; iapply opened_hHs threshold γb γr k0 γ π P γB S m hm $$ H)
    Pr I J bh lg (monoNatLbOwn γb threshold) G Hk
    (fun st st1 st' hz hp => opened_hHk threshold γb γr k0 γ π P hH γB st st1 st' hz hp) $$ []
  · iframe H1 H2 H3 H4 Hbh Ht Hci Htp Hi Hrl
    isplitr; · iExactEq Hdirty; rfl
    isplitr; · iExactEq Hlive; rfl
    iExactEq Hlc; rfl
  iExactEq Hres; rfl

end Perennial.EtcdGrove.etcd_dist.Skel
