module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AdminInstalled
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AdminReady

@[expose] public section
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
  {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions] [go_etcd_io.raft.v3.Assumptions]

/-- A replay can check the principal but cannot dispatch an admin write.
The installed writer keeps its hook. The ordinary admin proof still
handles entries in deployments without auth writes. -/
theorem adminEntryReplay (au : Bool)
    (hA : apply.Apply.spec (GF := GF) (hG := hG))
    (hD : au = true → apply.uberApplier.dispatch.callSpec (GF := GF) (hG := hG))
    (hApplyL : au = true → apply.authApplierV3.Apply.specL (GF := GF) (hG := hG))
    (hApply : au = true → apply.applierV3backend.Apply.spec (GF := GF) (hG := hG)) :
    ∀ (s : Loc) (Ch : apply.KChan GF) (lg e : Loc) (m : EntryModel) (ua w : GoInterface) (E : apply.AEnv GF) (wn : Option lease.LWin)
    (Pre Q Post : IProp GF) (x : apply.ApplyKV) (rq : apply.IRRModel) (id : w64) (RD : IProp GF)
    (K G : Option GName → w64 → IProp GF) (ot : Option GName) (γa : auth.AuthNames)
    (stl bel : Loc) (T : auth.AuthBkNames) (Pk Wb : IProp GF) (st : auth.AuthState) (rs : apply.RestM)
    (hs : List auth.AuthState) (TL : List w64) (BLf : mvcc.KBReal → Loc → backend.RView → IProp GF) (cl : w64),
    E.authMode = .on γa → apply.noSideEffect rq = false → E.Pk = (fun _ => Pk) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
        srvUberBase s ua E Ch ∗ srvAuthStoreAddr s ↦□ auth.authIface stl ∗
        (if au then iprop(True) else
          Perennial.EtcdGrove.apply.uberAdmC ua { E with win := wn } Ch (adminWC stl bel γa Pk E.f T Wb)
          (fun γa' h => iprop(auth.authOwnFu γa' h ∗ auth.tieRes stl (.on γa) h))
          (auth.latestResC stl (.on γa) T) E.adminGate) ∗
        waitOk w RD K G ∗ RD ∗ K ot id ∗ zapLoggerOk lg ∗ entryAt e m ∗
        apply.bkToks false E Ch x.chain rq x.log TL (fun _ => True) Pre Q Post cl BLf ∗ Pre ∗
        apply.applyKV { E with win := wn } Ch ua x ∗ apply.applyTok E ∗
        ⌜apply.irrDecodeLe m.data rq ∧ apply.irrId rq = some id ∧ apply.adminKindOk rq ∧
          apply.dispatchOk E.authOn rq ∧ receiptBound GF ≤ 2 ^ 48 ∧
          (apply.needAdminPermission rq = true → au = true)⌝ ∗
        ⌜x.chain = apply.baseChain E.authOn ∨ x.chain = .capped (apply.baseChain E.authOn)⌝ ∗
        (auth.authOwnFu γa hs ∗ auth.tieRes stl (.on γa) hs ∗ ⌜hs.getLast? = some st⌝) ∗
        auth.authWHeld γa T ∗ auth.tpAdmin stl (.on γa) ∗
        roLendsAuthBe E.RO stl bel ∗ E.RO rs ∗ ⧗ 1 ∗ apply.adminWTs E }}
      (App (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.apply.Apply))
        (Val #lg)) (Val #e)) (Val #ua)) (Val #w)) (Val #false))
    {{ (ar : Loc) (id' : w64), RET (PairV #ar #id'); RD ∗ apply.applyTok E ∗ apply.bkRTOf E ∗
        apply.resultErrOk ar ∗ apply.resTrace ar ∗ ⌜id' = id⌝ ∗
        ∃ (x' : apply.ApplyKV) (out : apply.ApplyOut), apply.applyKV { E with win := wn } Ch ua x' ∗
          ⌜apply.applyStep rq false x x' out ∧ x'.log = x.log ∧ x'.chain = x.chain⌝ ∗
          apply.applyResultIs rq false x.log ar out ∗ (⌜out.waived = false⌝ ∨ G ot id) ∗
          apply.adminRejErr ar out ∗
          E.RO rs ∗ auth.authWHeld γa T ∗ auth.tpAdmin stl (.on γa) ∗
          ∃ (hs' : List auth.AuthState) (st' : auth.AuthState),
            auth.authOwnFu γa hs' ∗ auth.tieRes stl (.on γa) hs' ∗
            ⌜hs'.getLast? = some st' ∧ st' = st⌝ ∗
            apply.cPost false Pre Post (st' = st) ∗
            iprop(True) ∗ iprop(True) }} := by
  intro s Ch lg e m ua w E wn Pre Q Post x rq id RD K G ot γa stl bel T Pk Wb st rs hs TL BLf cl hM hns hPk
  iintro %Φ ⟨#Hpkg, #Hb, #Hfield, #Hsteps, #Hwok, HRD, HK, #Hlg, #He, Htoks, HPre, Hkv, Htt, %Hprem,
    %Hch, Hown, HT, Htp, #Hro, HRO, Hrc, Hwb⟩ HΦ
  obtain ⟨Hdec, Hid, Hadm, Hdk, Hrb, Hag⟩ := Hprem
  have htok : apply.applyTok { E with win := wn } = apply.applyTok E := rfl
  have hwt : apply.adminWTs { E with win := wn } = apply.adminWTs E := rfl
  have hbk : apply.bkToks false { E with win := wn } Ch x.chain rq x.log TL (fun _ => True) Pre Q Post cl apply.noRd =
      apply.bkToks false E Ch x.chain rq x.log TL (fun _ => True) Pre Q Post cl apply.noRd := rfl
  cases au
  · simp only [Bool.false_eq_true, ↓reduceIte]
    ihave Htoks := apply.bkToks_false (BLf' := apply.noRd) _ _ _ _ _ _ _ _ _ _ $$ Htoks
    iapply (apply_admin_entry_on (apply.Apply.wp_adminL hA) E.adminGate lg e m ua w false
      { E with win := wn } Ch Pre Q Post x rq id RD K G ot γa stl bel T Pk Wb st rs hs TL apply.noRd cl hM hns hPk)
      $$ %Φ [HRD HK Htoks HPre Hkv Htt Hown HT Htp HRO Hrc Hwb]
    rotate_left
    · iExactEq HΦ; rfl
    simp only [Bool.false_eq_true, ↓reduceIte, htok, hwt, hbk]
    iframe Hpkg Hsteps Hwok HRD HK He Htoks HPre Hkv Htt Hown HT Htp Hro HRO Hrc Hwb
    isplitr; · iexact Hlg
    ipureintro
    exact ⟨⟨Hdec, Hid, Hadm, Hdk, Hrb, (fun h => by cases (Hag h)), fun _ => trivial⟩, Hch⟩
  · have he : srvUberBase s ua E Ch = srvUberBase s ua { E with win := wn } Ch := rfl
    isimp only [he] at Hb
    icases srvUberBase_call (hD rfl) (hApplyL rfl) (hApply rfl) s ua { E with win := wn } Ch γa stl T hM
      (adminWC stl bel γa Pk E.f T Wb) True $$ [$Hpkg $Hb $Hfield] with ⟨#Hcall, -⟩
    iunfold apply.applyKV at Hkv
    icases Hkv with ⟨%p, %Hp, Hu, Hkv, Hco⟩
    iunfold apply.kvOwn at Hkv
    icases Hkv with ⟨Hw, Hbk, Hll, Hrd⟩
    iunfold apply.kvBk at Hbk
    icases Hbk with ⟨%B, Hmb, Htk, Hhk, Htie⟩
    iunfold apply.bkToks at Htoks
    ihave ⟨Htie, -, Hrt, -⟩ := Htoks $$ %B Htie
    ihave ⟨Htie, Hrt⟩ := apply.bkRTOf_intro E B $$ [Htie Hrt]
    · iframe
    iapply (apply_admin_entry_call (apply.Apply.wp_callL hA) True lg e m ua w false
      { E with win := wn } Ch Pre Post x rq id RD K G ot γa stl bel T Pk Wb st rs hs hM hns)
      $$ %Φ [HRD HK Hu Hco Hw Hll Hrd Hmb Htk Hhk Htie Hrt HPre Htt Hown HT Htp HRO Hrc Hwb]
    rotate_left
    · iExactEq HΦ; rfl
    simp only [Bool.false_eq_true, ↓reduceIte, htok, hwt]
    iframe Hpkg Hcall Hwok HRD HK He Htt Hown HT Htp Hro HRO Hrc Hwb
    isplitr; · iexact Hlg
    isplitl [Hu Hco Hw Hll Hrd Hmb Htk Hhk Htie Hrt HPre]
    · iexists p
      iframe Hu Hco
      isplitr; · ipureintro; exact Hp
      iapply apply.adminReady_skip
      rw [show apply.bkRTOf { E with win := wn } = apply.bkRTOf E from rfl]
      iframe HPre Hrt
      iunfold apply.kvOwn
      iframe Hw Hll Hrd
      iunfold apply.kvBk
      iexists B
      iframe
    ipureintro; exact ⟨⟨Hdec, Hid, Hadm, Hdk, Hrb, fun _ => trivial⟩, Hch⟩

end Perennial.EtcdGrove
