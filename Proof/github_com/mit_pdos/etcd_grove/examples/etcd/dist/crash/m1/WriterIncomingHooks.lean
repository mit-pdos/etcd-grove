/- I-L, I-B. A received snapshot is already initialized. The server's
ordinary hook can be used immediately. A paid call proves registration,
and the commit observer receives the held row until the mutex releases. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterIncomingOpen
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterCompact
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FreshHooksHeld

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

/-- Stop and freeze must name the same held row as the snapshot opener.
The logical names identify the registry used by the retired case. -/
abbrev heldClaimRow (T : TMFam GF) (lw : GName) (Ir : BNames → IProp GF)
    (Q : BNames → w64 → IProp GF) (α : ApplyNames) : TMFam GF :=
  fun π γB P _ _ m => iprop(T π γB P (Ir γB) (Q γB) m ∗
    heldAt α (batchWrites lw π.q π.m0.1) (savedWrites lw π.q π.m0.1) m.1)

abbrev incomingHeld (T : TMFam GF) (γ : ApplyNames) (π : ApplyPhys) (P : BParams)
    (lw : GName) (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF) (γB : BNames) : IProp GF :=
  let α := γ.withPh (futPhys π γB)
  batchLockInv α (heldClaimRow T lw Ir Q α α.ph γB P iprop(True) (fun _ => iprop(True)))

abbrev incomingCert (γr : ReadNames) (k0 : Nat) (γ : ApplyNames) (π : ApplyPhys) (P : BParams)
    (γB : BNames) (S : Data) : IProp GF :=
  iprop(openSeedHkI γr k0 γ π P γB S ∗ applyRegd (γ.withPh (futPhys π γB)))

/-- The same release entailment is used at every commit of this backend. -/
theorem incomingHeld_release (fresh : Bool) (cl : Cluster) (tag : Option Nat)
    (γ : ApplyNames) (π : ApplyPhys) (P : BParams)
    (lw : GName) (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF) (γB : BNames) :
    incomingHeld (if fresh then freshRtMeta cl tag lw else rtMeta cl tag) γ π P lw Ir Q γB ⊢
      incomingPk γ π P (if fresh then freshClaimRow cl tag lw Ir Q else rtClaimRow cl tag lw Ir Q) γB := by
  cases fresh
  · exact rtHeld_release cl tag (γ.withPh (futPhys π γB)) γB P (Ir γB) (Q γB)
      _ _ (fun m => savedWrites_release lw π.q π.m0.1 m)
  · exact freshHeld_release_writes cl tag lw (γ.withPh (futPhys π γB)) γB P (Ir γB) (Q γB)

theorem incomingHooks (fresh : Bool) (g : GName)
    (hOn : storage.BackendHooks.OnPreCommitUnsafe.specGH (GF := GF) (hG := hG))
    (hSave : consistentIndex.UnsafeSave.spec (GF := GF) (hG := hG))
    (hPut : batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUR : batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γ : ApplyNames) (π : ApplyPhys) (ci : Loc) (P : BParams) (W : IProp GF) (bh lg : Loc)
    (hP : ciKeys P) (hH : hooksParams P)
    (hc : P.hk go_etcd_io.etcd.server.v3.storage.schema.metaName
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true)
    (γr : ReadNames) (k0 : Nat) (lw γil : GName) (Ir : BNames → IProp GF) (Q : BNames → w64 → IProp GF)
    (hQ : ∀ γB : BNames, ⊢ iprop(□ ∀ (a b : w64), ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q γB a ==∗ Q γB b)) :
    let cl := γr.raft.raft.cl
    let tag := some (uint.nat π.m0.1)
    let TM := if fresh then freshClaimRow cl tag lw Ir Q else rtClaimRow cl tag lw Ir Q
    let T := if fresh then freshRtMeta (GF := GF) cl tag lw else rtMeta cl tag
    let CIP := if fresh then ciSavedFreshAt (GF := GF) g lw cl else ciSavedAt g cl
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex ∗
      storage.isBackendHooks bh ⟨go.GoType.PointerType consistentIndex.ty, #ci⟩ lg ∗
      isCI ci γ.ci (CIP γ.reg γ.dn) ∗ srvTermPos cl ∗
      inv applyN (consInv γ TRow.triv (crLink γr lw k0 γil)) ∗ srvRaftLogInv γr.raft ⊢
      hooksOkGH (fun _ _ => iprop(True)) P (fun _ => W) (incomingPk γ π P TM)
        (incomingHeld T γ π P lw Ir Q) (hooksIface bh)
        (fun _ => srvPrI γr k0 π.ls) (incomingCert γr k0 γ π P) := by
  intro cl tag TM T CIP
  iintro ⟨#H1,#H2,#H3,#H4,#Hbh,#Hci,#Htp,#Hinv,#Hlog⟩
  ihave #Hh := isBackendHooksG_true bh _ lg $$ Hbh
  iunfold hooksOkGH
  iintro !> %γB %b %t #HB #Ht
  let α := γ.withPh (futPhys π γB)
  let Lk := crLink (GF := GF) γr lw k0 γil
  let Pr := srvPrI (GF := GF) γr k0 π.ls
  let Hc := ilCertI (GF := GF) γr k0 (uint.nat π.m0.1)
  let Hk := openSeedHkI (GF := GF) γr k0 γ π P γB
  let Pk := incomingPk γ π P TM γB
  let Pkh := incomingHeld T γ π P lw Ir Q γB
  let I := batchWrites (GF := GF) lw π.q π.m0.1
  let J := savedWrites (GF := GF) lw π.q π.m0.1
  ihave #Hbase : ▷ isBackend γB P W Pk b Pr $$ []
  · inext
    iapply isBackendS_isBackend γB P W Pk Pkh iprop(True) b Pr (Hk := incomingCert γr k0 γ π P γB)
    iapply isBackendSG_release (fun _ => iprop(True)) $$ HB []
    iintro !> %_; itrivial
  ihave #Hdirty : ▷ □ (□ True -∗ isBackend γB P W Pk b Pr) $$ []
  · inext; iintro !> -; iexact Hbase
  ihave #Hlive : ▷ □ (∀ v m, ⌜m ≠ W64 0⌝ -∗ □ (Hc v m ∨ applyRetired α) -∗ isBackend γB P W Pk b Pr) $$ []
  · inext; iintro !> %v %m - -; iexact Hbase
  ihave #Hi : inv applyN (consInv α TRow.triv Lk) $$ []
  · iExactEq Hinv; rfl
  ihave #Hrl : regdOrLink α γB $$ []
  · iunfold regdOrLink; iright; ipureintro; exact ⟨rfl, rfl⟩
  ihave #Hlc := incomingSaveCert α γr lw k0 γil (revisionLink γr lw) rfl $$ Hlog
  have hpost : ∀ st st1 st' : BSess, storage.saveAtZero st st1 → hookLastStep st1 st' →
      iprop(True) -∗ □ Hk st1.S -∗ (⌜st' = st1⌝ ∨ □ True) -∗ iprop(True) ∗ □ Hk st'.S := by
    intro st st1 st' _ hs
    iintro - #H -
    isplitr; · itrivial
    rcases hs with rfl | ⟨vb, rfl⟩
    · iexact H
    have hv : rbData P (st1.put mvcc.metaBI Perennial.EtcdGrove.schema.confStateKeyBytes vb false).S =
        rbData P st1.S := rbData_put_other st1 _ _ _ false hH.2.2.2.2
    have hi : bkImage.metaIdxOf
        (st1.put mvcc.metaBI Perennial.EtcdGrove.schema.confStateKeyBytes vb false).S =
        bkImage.metaIdxOf st1.S := by
      unfold bkImage.metaIdxOf; simp only [BSess.put]; rw [dget_put]
      have hk : Perennial.EtcdGrove.schema.confStateKeyBytes ≠ go_etcd_io.etcd.server.v3.storage.schema.ciKeyBytes := by decide
      simp [hk]
    imodintro; iExactEq H; unfold Hk openSeedHkI; rw [hv,hi]
  iapply incomingHook_registered γ π Lk γB P (fun _ => iprop(True)) Pr Hk
    (TM α.ph γB P iprop(True) (fun _ => iprop(True))) Pkh iprop(True) b t bh
  iframe Hinv
  have hseed : ∀ S m, metaIs S m → (iprop(□ (Hc (rbData P S) m.1 ∨ applyRetired α)) : IProp GF) ⊢ □ Hk S := by
    intro S m hm
    have he : bkImage.metaIdxOf S = m.1 := by rw [← metaIdx_of_metaIs hm]; rfl
    unfold Hk openSeedHkI; rw [he]
  cases fresh
  · ihave Hres := hooks_rtHeld (Rw := TRow.triv) cl tag (ciSavedAt g cl) (ciSavedAt_rtProj g cl)
      hOn hSave hPut hUR hID hName hSafe α ci γB P W b t hP hH Lk (Ir γB) (Q γB) (hQ γB)
      Pr Hc Hk (fun S m hm _ => by iintro ⟨-,H⟩; iapply hseed S m hm $$ H)
      Pr I J bh lg iprop(True) (fun _ => iprop(True)) Hk hpost $$ []
    · iframe #
      isplitr; · iExactEq Hdirty; rfl
      isplitr; · iExactEq Hlive; rfl
      isplitr; · iExactEq Hci; rfl
      iExactEq Hlc; rfl
    iExactEq Hres; rfl
  · ihave Hres := hooks_freshHeld (Rw := TRow.triv) cl tag lw (ciSavedFreshAt g lw cl)
      (ciSavedFreshAt_rtProj g lw cl) (ciSavedFreshAt_hPub g lw cl)
      hOn hSave hPut hUR hID hName hSafe α ci γB P W b t hP hc hH Lk (Ir γB) (Q γB) (hQ γB)
      Pr Hc Hk (fun S m hm _ => by iintro ⟨-,-,H⟩; iapply hseed S m hm $$ H)
      Pr I J bh lg iprop(True) (fun _ => iprop(True)) Hk hpost $$ []
    · iframe #
      isplitr; · iExactEq Hdirty; rfl
      isplitr; · iExactEq Hlive; rfl
      isplitr; · iExactEq Hci; rfl
      iExactEq Hlc; rfl
    iExactEq Hres; rfl

/-- The registration returned by SetBackend is persistent. It therefore
survives both a stop request and the final optional configuration put. -/
theorem incomingFreeze (γr : ReadNames) (k0 : Nat) (lw γil : GName)
    (γ : ApplyNames) (π : ApplyPhys) (γB : BNames) (P : BParams) (hH : hooksParams P) :
    let α := γ.withPh (futPhys π γB)
    inv applyN (consInv (GF := GF) γ TRow.triv (crLink γr lw k0 γil)) ∗
      srvRaftLogInv γr.raft ∗ applyRegd α ⊢
      srvFreezeCert α P (srvPrI γr k0 π.ls) (incomingCert γr k0 γ π P γB) := by
  intro α
  iintro ⟨#Hi,#Hlog,#Hreg⟩
  ihave #Hf := openSeed_freezeCert_rtI γr k0 (writeLink (revisionLink γr lw)) γil γ π γB P hH $$ []
  · iframe Hlog; iExactEq Hi; rfl
  iunfold srvFreezeCert at Hf
  icases Hf with ⟨#Hsave,#Hstep⟩
  iunfold srvFreezeCert
  isplitr
  · iintro !> %q %s %S %mm %hm Hfr Hpr
    imod Hsave $$ %q %s %S %mm %hm Hfr Hpr with ⟨Hfr,Hpr,#Hk⟩
    imodintro; iframe Hfr Hpr
    imodintro; iunfold incomingCert; iframe Hk Hreg
  iintro !> %st1 %st' %hs #Hk
  iunfold incomingCert at Hk
  icases Hk with ⟨#Hk,-⟩
  ihave #Hk' := Hstep $$ %st1 %st' %hs Hk
  imodintro; iunfold incomingCert; iframe Hk' Hreg

end Perennial.EtcdGrove.etcd_dist.Skel
