/- The active revoke writer receives a close only after both the claim
and the authorization checks have passed. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AuthApplyLatestRevoke
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.WriteLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.InvUber

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section

namespace Perennial.EtcdGrove.apply
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.apply
open mvcc.api (MvccName mvccLeases mvccBackend hookIs)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
  {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]
  [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

def revokeGate (tracked v3 : Bool) (E : AEnv GF) (rq : IRRModel) (cl : w64) : Prop :=
  if tracked then v3 = true ∧ dispatchKind rq = .leaseRevoke
  else v3 = true → dispatchKind rq = .leaseRevoke → ¬ claimSkips cl rq v3 →
    E.PrB = fun _ _ => iprop(True)

def bkToksRev (E : AEnv GF) (Ch : KChan GF) (rq : IRRModel) (log : mvcc.Log)
    (T : List w64) (X : Outcome → Prop) (Pre Q Post : IProp GF) (cl : w64)
    (BLf : mvcc.KBReal → Loc → backend.RView → IProp GF := bkRd) : IProp GF :=
  iprop(∀ B : mvcc.KBReal, E.BkTie B -∗ E.BkTie B ∗ bkRT B ∗
    mvcc.api.hookRun (E.Pk B) E.f Pre Q (BLf B) ∗
    (∀ id : w64, ⌜rq.leaseRevoke = some id⌝ -∗ ⌜¬ claimSkips cl rq true⌝ -∗
      ⌜∃ oc, X oc ∧ oc ≠ .rejected .auth⌝ -∗ revokeUpdate E Ch B id log T Q Post))

def kvOwnPreRev (tracked v3 : Bool) (E : AEnv GF) (Ch : KChan GF) (c : Chain)
    (rq : IRRModel) (log : mvcc.Log) (T : List w64) (X : Outcome → Prop) (Pre Q Post : IProp GF)
    (cl : w64) (BLf : mvcc.KBReal → Loc → backend.RView → IProp GF := bkRd) : IProp GF :=
  if tracked then iprop(kvOwn E log ∗ bkToksRev E Ch rq log T X Pre Q Post cl BLf ∗ Pre)
  else kvOwnPre v3 E Ch c rq log T X Pre Q Post cl BLf

theorem kvOwnPreRev_kvOwn {BLf : mvcc.KBReal → Loc → backend.RView → IProp GF}
    (tracked v3 : Bool) (E : AEnv GF) (Ch : KChan GF) (c : Chain) (rq : IRRModel)
    (log : mvcc.Log) (T : List w64) {X : Outcome → Prop} (Pre Q Post : IProp GF) :
    kvOwnPreRev tracked v3 E Ch c rq log T X Pre Q Post cl BLf ⊢ kvOwn E log ∗ bkRTOf E ∗ Pre := by
  cases tracked
  · exact kvOwnPre_kvOwn v3 E Ch c rq log T Pre Q Post
  simp only [kvOwnPreRev, ↓reduceIte]
  iintro ⟨Hk, Ht, HPre⟩
  iunfold kvOwn at Hk
  icases Hk with ⟨Hw, Hbk, Hll, Hrd⟩
  iunfold kvBk at Hbk
  icases Hbk with ⟨%B, Hmb, Htk, Hhk, Htie⟩
  iunfold bkToksRev at Ht
  ihave ⟨Htie, Hrt, -⟩ := Ht $$ %B Htie
  icases bkRTOf_intro E B $$ [$Htie $Hrt] with ⟨Htie, Hrt⟩
  iframe HPre Hrt
  iunfold kvOwn
  iframe Hw Hll Hrd
  iunfold kvBk
  iexists B
  iframe Hmb Htk Hhk Htie

theorem rdLend_kvOwnPreRev {BLf : mvcc.KBReal → Loc → backend.RView → IProp GF}
    (tracked v3 : Bool) (E : AEnv GF) (Ch : KChan GF) (c : Chain) (rq : IRRModel) (W : IProp GF)
    (log : mvcc.Log) (T : List w64) {X : Outcome → Prop} (Pre Q Post Y : IProp GF) :
    ⊢ rdLend E iprop(W ∗ kvOwnPreRev tracked v3 E Ch c rq log T X Pre Q Post cl BLf ∗ Y) := by
  cases tracked
  · exact rdLend_kvOwnPre v3 E Ch c rq W log T Pre Q Post Y
  simp only [kvOwnPreRev, ↓reduceIte]
  unfold rdLend
  iintro !> ⟨HX, ⟨Hk, Ht⟩, HY⟩
  iunfold kvOwn at Hk
  icases Hk with ⟨Hw, Hbk, Hll, Hrd⟩
  iframe Hrd
  iintro Hrd
  iframe HX HY Ht
  iunfold kvOwn
  iframe Hw Hbk Hll Hrd

theorem kvOwnPreRev_other (tracked : Bool) (E : AEnv GF) (Ch : KChan GF)
    (c : Chain) (rq : IRRModel) (log : mvcc.Log) (T : List w64) {X : Outcome → Prop}
    (Pre Q Post : IProp GF) (gate : revokeGate tracked true E rq cl)
    (other : dispatchKind rq ≠ .leaseRevoke) :
    kvOwnPreRev tracked true E Ch c rq log T X Pre Q Post cl bkRd ⊢
      kvOwnPre true E Ch c rq log T X Pre Q Post cl bkRd := by
  cases tracked
  · exact .rfl
  · simp only [revokeGate, ↓reduceIte] at gate
    exact absurd gate.2 other

theorem kvOwnPreRev_revokePreWAt (tracked : Bool) (E : AEnv GF) (Ch : KChan GF)
    (c : Chain) (a : GoInterface) (info : go_etcd_io.etcd.server.v3.auth.AuthInfo)
    (r : Loc) (rq : IRRModel) (id : w64) (log : mvcc.Log) (T : List w64) (rs : RestM)
    (Pre Q Post : IProp GF) (cl : w64) {X : Outcome → Prop} (X' : Outcome → Prop)
    (hs : rq.leaseRevoke = some id) (hk : dispatchKind rq = .leaseRevoke)
    (hok : E.lm = .revocable ∧ putOk log ∧ (mvcc.stateAfter log).length ≤ 2 ^ 62)
    (gate : revokeGate tracked true E rq cl) (hns : ¬ claimSkips cl rq true)
    (hm : ∀ oc, X' oc → X oc)
    (hwin : (∃ oc, X' oc ∧ oc ≠ .rejected .auth) → winTgt E.win rq log T) :
    kvOwnPreRev tracked true E Ch c rq log T X Pre Q Post cl bkRd ∗ chainRes c a info ∗
      certPreW E c rq log X ∗ leaseRevokeIs r id ∗ rdHeld E ∗
      lease.lessorRevocable (mvccLeases E.γ) ∗ ltHalf E T ∗ E.RO rs ⊢
    revokePreWAt tracked E Ch c a info r rq id log T rs Pre Q Post X' ∗ bkRTOf E := by
  iintro ⟨Hkv, Hres, #Hcp, #HR, Hrdat, #Hrev, HLt, HRO⟩
  ihave #HcpK := certPreW_mono E c rq log _ _ hm $$ Hcp
  cases tracked
  · simp only [revokeGate, Bool.false_eq_true, ↓reduceIte] at gate
    isimp only [kvOwnPreRev, Bool.false_eq_true, ↓reduceIte] at Hkv
    ihave ⟨Hmp, Hrt⟩ := kvOwnPre_mPreK E _ c _ info _ log _ Pre Q Post
      (by rw [hk]; decide) (by rw [hk]; decide) $$ [$Hkv $Hres]
    ihave Hmp := mPreKL_mPreK _ _ _ _ _ _ _ _ _ _ _ _ (by rw [hk]; decide) (by rw [hk]; decide) $$ Hmp
    ihave Hmp := mPreK_monoX _ _ _ _ _ _ _ (X' := X') Pre Q Post (fun oc _ => hm oc) $$ Hmp
    iframe Hrt
    have h : revokePreWAt false E Ch c a info r rq id log T rs Pre Q Post X' =
        revokePreW E Ch c a info r rq id log T rs Pre Q Post X' := rfl
    rw [h]
    iunfold revokePreW
    iframe HR HcpK Hmp
    isplitr
    · ipureintro; exact ⟨hs, hk, hok.2⟩
    iunfold revokeRes
    iframe Hrdat Hrev HLt HRO
    ipureintro; exact ⟨⟨hok.1, gate trivial hk hns⟩, hwin⟩
  · isimp only [kvOwnPreRev, ↓reduceIte] at Hkv
    icases Hkv with ⟨Hk, Ht, HPre⟩
    iunfold kvOwn at Hk
    icases Hk with ⟨Hw, Hbk, Hll, Hrd⟩
    iunfold kvBk at Hbk
    icases Hbk with ⟨%B, Hmb, Htk, Hhk, Htie⟩
    iunfold bkToksRev at Ht
    ihave ⟨Htie, Hrt, Htr, Hupd⟩ := Ht $$ %B Htie
    icases bkRTOf_intro E B $$ [$Htie $Hrt] with ⟨Htie, Hrt⟩
    iframe Hrt
    simp only [revokePreWAt, ↓reduceIte]
    iframe HR HcpK Hw Hll Hrd Hres Hrdat Hrev HLt HRO
    isplitr
    · ipureintro; exact ⟨hs, hk, hok.2⟩
    isplitl
    · iexists B
      iframe Hmb Htk Hhk Htie HPre Htr
      iintro %hp
      obtain ⟨oc, hoc, hne⟩ := hp
      iapply Hupd $$ %id %hs %hns %(⟨oc, hm oc hoc, hne⟩)
    ipureintro; exact ⟨hok.1, hwin⟩

end Perennial.EtcdGrove.apply
