module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AdminEntryOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.ApplyFnAdminCall

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]
variable [errors_sem : _root_.Perennial.errors.Assumptions]

/-- Apply an admin entry with a reusable permission check and a single-use
provider for the selected method. The provider owns the KV resources. -/
abbrev adminEntryCall.spec : Prop :=
  ∀ (AG : Prop) (lg e : Loc) (m : EntryModel) (ua w : GoInterface) (v3 : Bool) (E : apply.AEnv GF) (Ch : apply.KChan GF)
    (Pre Post : IProp GF) (x : apply.ApplyKV) (rq : apply.IRRModel) (id : w64) (RD : IProp GF)
    (K G : Option GName → w64 → IProp GF) (ot : Option GName) (γa : auth.AuthNames)
    (stl bel : Loc) (T : auth.AuthBkNames) (Pk Wb : IProp GF) (st : auth.AuthState) (rs : apply.RestM)
    (hs : List auth.AuthState),
    E.authMode = .on γa → apply.noSideEffect rq = false →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
        Perennial.EtcdGrove.apply.uberCallC ua E Ch (adminWC stl bel γa Pk E.f T Wb)
          (fun γa' h => iprop(auth.authOwnFu γa' h ∗ auth.tieRes stl (.on γa) h))
          (auth.latestResC stl (.on γa) T) AG ∗
        waitOk w RD K G ∗ RD ∗ K ot id ∗ zapLoggerOk lg ∗ entryAt e m ∗
        (∃ p : Loc, ⌜ua = interface.mkOk
            (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.apply.uberApplier.ty) #p⌝ ∗
          apply.uberOwn E Ch p x.chain ∗
          apply.adminReady E p rq v3 x.log Pre Post (adminWC stl bel γa Pk E.f T Wb) γa hs
            (fun γa' h => iprop(auth.authOwnFu γa' h ∗ auth.tieRes stl (.on γa) h)) AG ∗
          apply.cmpOwn E x.crev Ch.loan) ∗ apply.applyTok E ∗
        ⌜apply.irrDecode m.data = some rq ∧ apply.irrId rq = some id ∧ apply.adminKindOk rq ∧
          apply.dispatchOk E.authOn rq ∧ receiptBound GF ≤ 2 ^ 48 ∧
          (apply.needAdminPermission rq = true → AG)⌝ ∗
        ⌜x.chain = apply.baseChain E.authOn⌝ ∗
        (auth.authOwnFu γa hs ∗ auth.tieRes stl (.on γa) hs ∗ ⌜hs.getLast? = some st⌝) ∗
        auth.authWHeld γa T ∗ auth.tpAdmin stl (.on γa) ∗
        roLendsAuthBe E.RO stl bel ∗ E.RO rs ∗ ⧗ 1 ∗ apply.adminWTs E ∗
        (if v3 then apply.adminExtraG E γa rq hs Pre else iprop(True)) }}
      (App (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.apply.Apply))
        (Val #lg)) (Val #e)) (Val #ua)) (Val #w)) (Val #v3))
    {{ (ar : Loc) (id' : w64), RET (PairV #ar #id'); RD ∗ apply.applyTok E ∗ apply.bkRTOf E ∗
        apply.resultErrOk ar ∗ apply.resTrace ar ∗ ⌜id' = id⌝ ∗
        ∃ (x' : apply.ApplyKV) (out : apply.ApplyOut), apply.applyKV E Ch ua x' ∗
          ⌜apply.applyStep rq v3 x x' out ∧ x'.log = x.log ∧ x'.chain = x.chain⌝ ∗
          apply.applyResultIs rq v3 x.log ar out ∗ (⌜out.waived = false⌝ ∨ G ot id) ∗
          apply.adminRejErr ar out ∗
          (if v3 then iprop(⌜ar = null⌝ ∨ ∃ err : GoInterface,
              structFieldRef go_etcd_io.etcd.server.v3.etcdserver.apply.Result go!"Err" ar ↦□ err ∗
              notNoSpaceErr err)
           else iprop(True)) ∗
          E.RO rs ∗ auth.authWHeld γa T ∗ auth.tpAdmin stl (.on γa) ∗
          ∃ (hs' : List auth.AuthState) (st' : auth.AuthState),
            auth.authOwnFu γa hs' ∗ auth.tieRes stl (.on γa) hs' ∗
            ⌜hs'.getLast? = some st' ∧ (if v3 then adminStateR rq st st' else st' = st)⌝ ∗
            apply.cPost v3 Pre Post (st' = st) ∗
            (if v3 then adminTieAr ar rq st st' out else iprop(True)) ∗
          (if v3 then adminAuthnAr γa ar rq out else iprop(True)) }}

/-- The entry handler borrows the backend share only for this call. -/
theorem apply_admin_entry_call
    (hAL : Perennial.EtcdGrove.apply.Apply.callSpecL (GF := GF) (hG := hG)) :
    adminEntryCall.spec (GF := GF) (hG := hG) := by
  intro AG lg e m ua w v3 E Ch Pre Post x rq id RD K G ot γa stl bel T Pk Wb st rs hs hM hns
  iintro %Φ ⟨#Hpkg, #Hsteps, #Hwok, HRD, HK, #Hlg, #He, Hkv, Htt, %Hprem, %Hch,
    ⟨Hfu, Htie, %Hl⟩, HT, Htp, #Hro, HRO, Hrc, Hwb, Hx⟩ HΦ
  obtain ⟨Hdec, Hid, Hadm, Hdk, Hrb, Hag⟩ := Hprem
  ihave ⟨HW, Hback⟩ := adminEntryOn.borrow E rs γa stl bel T Pk Wb $$ Hro HRO HT Htp
  iapply (hAL AG lg e m ua w v3 E Ch Pre Post x rq id RD K G ot (adminWC stl bel γa Pk E.f T Wb) γa
      hs (fun γa' h => iprop(auth.authOwnFu γa' h ∗ auth.tieRes stl (.on γa) h))
      (auth.latestResC stl (.on γa) T) (fun h => ownFuT_lendC stl bel γa Pk E.f T Wb h))
    $$ [HRD HK Hkv Htt Hfu Htie Hrc Hwb HW Hx]
  · iframe Hpkg Hsteps Hwok HRD HK He Hkv Htt Hrc Hwb HW Hx
    isplitr
    · iexact Hlg
    isplitr
    · ipureintro; exact ⟨Hdec, Hid, Or.inl Hadm, Hdk, hM, Hrb, Hag⟩
    isplitr
    · ipureintro; exact Hch
    iframe Hfu Htie
  iintro !> %ar %id' HQ
  iapply HΦ
  iapply adminEntryOn.finish ua v3 E Ch Pre Post x rq id RD G ot γa stl bel T Pk Wb st rs hs ar id'
    hM hns Hadm Hl $$ Hpkg Hback HQ

end proof

end EtcdGrove
end Perennial

#print axioms Perennial.EtcdGrove.apply_admin_entry_call
