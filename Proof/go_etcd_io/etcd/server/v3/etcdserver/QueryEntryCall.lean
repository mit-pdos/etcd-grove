/-
**An auth query's application by the apply thread, from its call** (#102 item 5, 2026-12-22): `queryEntryOn.specOf`
(`QueryEntryOn.lean`) for the queries the auth store has a contract for (`auth.AuthQuery.served`), over
`apply.Apply.callSpecL`; and the same from any single-use provider of the method (`queryEntryCall.spec`), as
`adminEntryCall.spec` for the admin steps, for an apply thread whose batch lock is a session of its own.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.QueryEntryOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AdminEntryOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AdminQuery

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

/-- **An auth query's `apply.Apply`, with either `v3`, keeps the KV log and the chain** (as `applyStep_admin_keepV`). -/
theorem applyStep_query_keepV (rq : apply.IRRModel) (v3 : Bool) (x x' : apply.ApplyKV) (out : apply.ApplyOut)
    (hk : apply.authQueryOk rq) (h : apply.applyStep rq v3 x x' out) : x'.log = x.log ∧ x'.chain = x.chain := by
  have hq := hk.1
  unfold apply.authQueryOf at hq
  have hpv : apply.preV3Kind (apply.dispatchKind rq) = false := by
    cases hd : apply.dispatchKind rq <;> rw [hd] at hq <;> first | rfl | (simp at hq; done)
  have hsk : apply.storeKind (apply.dispatchKind rq) = false := by
    cases hd : apply.dispatchKind rq <;> rw [hd] at hq <;> first | rfl | (simp at hq; done)
  have hna : apply.dispatchKind rq ≠ .alarm := by intro hd; rw [hd] at hq; simp at hq
  have hng : apply.dispatchKind rq ≠ .leaseGrant := by intro hd; rw [hd] at hq; simp at hq
  cases out with
  | skipped => obtain ⟨-, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | rejected => obtain ⟨-, rfl⟩ := h; exact ⟨rfl, rfl⟩
  | dispatched o b =>
    obtain ⟨-, hd, hl, hc, -⟩ := h
    unfold apply.dispatchStep at hd
    cases v3 with
    | true =>
      rw [if_neg (by simp [hpv]), if_neg (by simp [hsk, hng])] at hd
      refine ⟨hl.trans hd, ?_⟩
      rcases hc with hc | ⟨-, hal, -⟩
      · exact hc
      · exact absurd hal hna
    | false =>
      rw [if_pos (Or.inr rfl)] at hd
      subst hd
      refine ⟨hl, ?_⟩
      rcases hc with hc | ⟨h, -⟩
      · exact hc
      · cases h

/-- The queries that need the admin permission are the lists. -/
theorem authQueryOk_list (rq : apply.IRRModel) (q : auth.AuthQuery) (hk : apply.authQueryOk rq)
    (hq : apply.authQueryOf rq = some q) (hn : apply.needAdminPermission rq = true) :
    q.isList ∧ ∀ st : auth.AuthState, adminStepO rq st .same := by
  unfold apply.authQueryOf at hq
  unfold adminStepO
  rcases hk.2 hn with hd | hd <;> rw [hd] at hq ⊢ <;> cases hq <;> exact ⟨trivial, fun _ => rfl⟩

theorem ite_kind_ne {c : Prop} [Decidable c] {a b k : apply.ReqKind} (h1 : c → ¬ a = k) (h2 : ¬ b = k) :
    ¬ (if c then a else b) = k := by
  split
  · exact h1 ‹_›
  · exact h2

/-- A list query needs the admin permission (`needAdminPermission` reads its field). -/
theorem authQueryOf_list_need (rq : apply.IRRModel) (q : auth.AuthQuery) (hq : apply.authQueryOf rq = some q)
    (hl : q.isList) : apply.needAdminPermission rq = true := by
  have hd : apply.dispatchKind rq = .authUserList ∨ apply.dispatchKind rq = .authRoleList := by
    unfold apply.authQueryOf at hq
    cases hk : apply.dispatchKind rq <;> rw [hk] at hq <;>
      first
        | (exact Or.inl rfl)
        | (exact Or.inr rfl)
        | (cases hq; done)
        | (cases hq; exact hl.elim)
        | (obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.mp hq; exact hl.elim)
  have hf : rq.authUserList = true ∨ rq.authRoleList = true := by
    rcases hd with hd | hd
    · left
      refine (Bool.eq_false_or_eq_true _).resolve_right fun hc => ?_
      unfold apply.dispatchKind at hd
      simp only [hc] at hd
      revert hd
      show ¬ _
      repeat' first
        | refine ite_kind_ne (fun h => absurd h Bool.false_ne_true) ?_
        | refine ite_kind_ne (fun _ => by simp) ?_
        | (simp; done)
    · right
      refine (Bool.eq_false_or_eq_true _).resolve_right fun hc => ?_
      unfold apply.dispatchKind at hd
      simp only [hc] at hd
      revert hd
      show ¬ _
      repeat' first
        | refine ite_kind_ne (fun h => absurd h Bool.false_ne_true) ?_
        | refine ite_kind_ne (fun _ => by simp) ?_
        | (simp; done)
  unfold apply.needAdminPermission
  rcases hf with h | h <;> simp [h]

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]
variable [errors_sem : _root_.Perennial.errors.Assumptions]

/-- **A query's result, whichever it is**: the authority at the history it had and, dispatched, what the method
returned. -/
theorem adminOut_queryOut (γa : auth.AuthNames) (Own : auth.AuthNames → List auth.AuthState → IProp GF)
    (hs : List auth.AuthState) (rq : apply.IRRModel) (q : auth.AuthQuery) (ar : Loc) (k : Prop) (o : apply.Outcome)
    (b : Bool) (hq : apply.authQueryOf rq = some q) :
    apply.adminOut Own γa (.on γa) hs rq true ar k (.dispatched o b) ⊢ Own γa hs ∗
      ∃ (v : go_etcd_io.etcd.server.v3.etcdserver.apply.Result) (resp : Loc) (u : GoString),
        ⌜v.Resp' = interface.mkOk (go.GoType.PointerType (apply.authQueryRespTy q)) #resp ∧
          (q = .authStatus ∨ q.isList ∨ u = (apply.principalOf rq).Username')⌝ ∗
        ar ↦□ v ∗ apply.queryOut hs u q resp v.Err' := by
  simp only [apply.adminOut, apply.adminDone, ↓reduceIte]
  iintro ⟨%v, %ad, %resp, %had, #Hv, Hres⟩
  obtain ⟨had, hresp⟩ := had
  rw [apply.adminReqOf_query rq q hq] at had
  cases had
  cases q <;> simp only [apply.adminReqOfQuery, apply.AdminReq.result] at * <;>
  · icases Hres with ⟨Ho, -, -, #Hout⟩
    iframe Ho
    iexists v, resp, _
    iframe Hv Hout
    ipureintro
    refine ⟨hresp, ?_⟩
    simp [auth.AuthQuery.isList]

/-- **A query entry's outcome at the auth state `st` it met**: the authority as it was, the answer
(`apply.authQueryAr`), the admin check's tie and an error that is not `ErrNoSpace`. -/
theorem adminOut_query (γa : auth.AuthNames) (Own : auth.AuthNames → List auth.AuthState → IProp GF)
    (hs : List auth.AuthState) (st : auth.AuthState) (rq : apply.IRRModel) (log : mvcc.Log) (ar : Loc) (k : Prop)
    (out : apply.ApplyOut) (hl : hs.getLast? = some st) (hk : apply.authQueryOk rq)
    (hrej : out = .rejected → apply.needAdminPermission rq = true ∧ apply.adminRejL (.on γa) hs rq)
    (hpass : ∀ o b, out = .dispatched o b → apply.adminPassL (.on γa) hs rq) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth ∗
      go_etcd_io.etcd.server.v3.etcdserver.apply.applyErrVars ⊢
      apply.applyResultIs rq true log ar out -∗ apply.adminOut Own γa (.on γa) hs rq true ar k out -∗
      apply.adminRejErr ar out -∗
      apply.applyResultIs rq true log ar out ∗ Own γa hs ∗ apply.authQueryAr ar rq st out ∗
      adminTieAr ar rq st st out ∗
      (⌜ar = null⌝ ∨ ∃ err : GoInterface,
        structFieldRef go_etcd_io.etcd.server.v3.etcdserver.apply.Result go!"Err" ar ↦□ err ∗ notNoSpaceErr err) := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hk.1
  iintro ⟨#Hpkg, #Hv⟩ H Hout #Hrej
  icases Hv with ⟨-, -, -, -, -, -, -, -, -, -, #Hap, -⟩
  cases out with
  | skipped =>
    simp only [apply.applyResultIs, apply.adminOut]
    icases H with %h
    icases Hout with ⟨Ho, -⟩
    iframe Ho
    isplitr
    · ipureintro; exact h
    isplitr
    · unfold apply.authQueryAr; rw [hq]; ileft; ipureintro; intro o b h; cases h
    isplitr
    · iunfold adminTieAr; ileft; ipureintro; exact Or.inr rfl
    ileft; ipureintro; exact h
  | rejected =>
    simp only [apply.adminRejErr, apply.adminOut]
    icases Hrej with ⟨%v, #Hvv, #HA⟩
    icases Hout with ⟨Ho, -⟩
    iframe H Ho
    isplitr
    · unfold apply.authQueryAr; rw [hq]; ileft; ipureintro; intro o b h; cases h
    isplitr
    · iunfold adminTieAr; iright; ileft; ipureintro; exact ⟨rfl, (hrej rfl).2 st hl⟩
    iright
    iexists v.Err'
    iunfold authApplyErrIs at HA
    icases HA with ⟨-, #HV⟩
    isplitl []
    · iapply apply.result_err_ro; iexact Hvv
    iapply authErrVarIs_notNoSpace v.Err' $$ Hap HV
  | dispatched o b =>
    ihave ⟨Ho, %v, %resp, %u, %hr, #Hvv, #Hans⟩ := adminOut_queryOut γa Own hs rq q ar k o b hq $$ Hout
    obtain ⟨hresp, hu⟩ := hr
    iframe H Ho
    have hadm : apply.needAdminPermission rq = true →
        auth.adminOk st (some (auth.authInfoM (apply.principalOf rq))) := fun hn => hpass o b rfl hn st hl
    isplitr
    · unfold apply.authQueryAr; rw [hq]; iright
      iexists v
      iframe Hvv
      iunfold apply.queryOut at Hans
      icases Hans with (⟨%he, -⟩ | ⟨%sta, %a, %ha, #Hro⟩)
      · ileft; ipureintro; exact he
      iright
      obtain ⟨-, hsta, hmay, his⟩ := ha
      rw [hl] at hsta
      cases hsta
      iexists resp, a
      iframe Hro
      ipureintro
      refine ⟨hresp, ?_, his⟩
      rcases hu with rfl | hli | rfl
      · trivial
      · have h := (auth.adminOk_rev st (apply.principalOf rq).Username' _ 0).1
          (hadm (authQueryOf_list_need rq q hq hli))
        cases q <;> first | exact hli.elim | exact h
      · by_cases hli : q.isList
        · have h := (auth.adminOk_rev st (apply.principalOf rq).Username' _ 0).1
            (hadm (authQueryOf_list_need rq q hq hli))
          cases q <;> first | exact hli.elim | exact h
        · exact hmay hli
    isplitr
    · iunfold adminTieAr
      by_cases hn : apply.needAdminPermission rq = true
      · iright; iright
        isplitr
        · ipureintro; exact ⟨o, b, rfl⟩
        iexists v
        iframe Hvv
        ipureintro
        exact ⟨fun _ => ⟨hadm hn, .same, (authQueryOk_list rq q hk hq hn).2 st, (fun e h => nomatch h), rfl⟩,
          fun _ => rfl⟩
      · ileft; ipureintro; exact Or.inl (by simpa using hn)
    iright
    iexists v.Err'
    isplitl []
    · iapply apply.result_err_ro; iexact Hvv
    ihave #HA := apply.queryOut_errVar hs u q resp v.Err' $$ Hans
    iapply authErrVarAnyIs_notNoSpace v.Err' $$ Hap HA

/-- **Give the borrowed share back and read the query's outcome** (as `adminEntryOn.finish`). -/
theorem queryEntryOn.finish (ua : GoInterface) (v3 : Bool) (E : apply.AEnv GF) (Ch : apply.KChan GF)
    (Pre Post : IProp GF) (x : apply.ApplyKV) (rq : apply.IRRModel) (id : w64) (RD : IProp GF)
    (G : Option GName → w64 → IProp GF) (ot : Option GName) (γa : auth.AuthNames)
    (stl bel : Loc) (T : auth.AuthBkNames) (Pk Wb : IProp GF) (st : auth.AuthState) (rs : apply.RestM)
    (hs : List auth.AuthState) (ar : Loc) (id' : w64)
    (hM : E.authMode = .on γa) (Hq : apply.authQueryOk rq) (Hl : hs.getLast? = some st) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ⊢
      (authBeOn stl bel -∗ E.RO rs) -∗
      (apply.applyTok E ∗ apply.bkRTOf E ∗
        RD ∗ apply.resultErrOk ar ∗ apply.resTrace ar ∗
        ⌜id' = id⌝ ∗
        ∃ (x' : apply.ApplyKV) (out : apply.ApplyOut) (k : Prop), apply.applyKV E Ch ua x' ∗
          apply.cPost v3 Pre Post k ∗
          ⌜apply.applyStep rq v3 x x' out⌝ ∗
          ⌜(out = .rejected → apply.needAdminPermission rq = true ∧ apply.adminRejL E.authMode hs rq) ∧
            (∀ o s, out = .dispatched o s → apply.adminPassL E.authMode hs rq)⌝ ∗
          apply.applyResultIs rq v3 x.log ar out ∗
          (⌜out.waived = false⌝ ∨ G ot id) ∗ adminWC stl bel γa Pk E.f T Wb ∗
          apply.adminOut (fun γa' h => iprop(auth.authOwnFu γa' h ∗ auth.tieRes stl (.on γa) h))
            γa E.authMode hs rq v3 ar k out ∗
          apply.adminRejErr ar out) -∗
      queryEntryPost ua v3 E Ch Pre Post x rq id RD G ot γa stl T st rs hs ar id' := by
  iintro #Hpkg Hback
  ihave #Pauth : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth $$ []
  · iPkgInit
  ihave Hai : (go_etcd_io.etcd.server.v3.etcdserver.apply.applyInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hai with ⟨-, -, #Hev⟩
  iintro ⟨Htt, Hrt, HRD, #Hok, Htr, %Hid', %x', %out, %k, Hkv, HPP, %Hst, %Hlat, Hres, Hwv, HW, Hout,
    #HRE⟩
  have hOut : apply.adminOut (GF := GF)
      (fun γa' h => iprop(auth.authOwnFu (GF := GF) γa' h ∗ auth.tieRes stl (.on γa) h))
      γa E.authMode hs rq v3 ar k out =
      apply.adminOut (GF := GF)
        (fun γa' h => iprop(auth.authOwnFu (GF := GF) γa' h ∗ auth.tieRes stl (.on γa) h))
        γa (.on γa) hs rq v3 ar k out := by rw [hM]
  irevert Hout
  rw [hOut]
  iintro Hout
  -- the half of `be` back to the rest
  iunfold adminWC at HW
  icases HW with ⟨HW, Hbk⟩
  iunfold adminW at HW
  icases HW with ⟨⟨%be, HWbe⟩, Htp⟩
  ihave ⟨Hbe, HT⟩ := beOn_of_adminW stl bel (auth.authWTok T) be $$ HWbe
  ihave HT : auth.authWHeld γa T $$ [HT Hbk]
  · iunfold auth.authWHeld; iframe HT Hbk
  ihave HRO := Hback $$ Hbe
  have hk := applyStep_query_keepV rq v3 x x' out Hq Hst
  iunfold queryEntryPost
  cases v3 with
  | false =>
    ihave Hown : iprop(auth.authOwnFu γa hs ∗ auth.tieRes stl (.on γa) hs) $$ [Hout]
    · cases out with
      | dispatched o b =>
        simp only [apply.adminOut, apply.adminDone, Bool.false_eq_true, ↓reduceIte]
        iexact Hout
      | _ =>
        simp only [apply.adminOut]
        icases Hout with ⟨Ho, -⟩
        iexact Ho
    icases Hown with ⟨Hfu, Htie⟩
    simp only [Bool.false_eq_true, ↓reduceIte] at *
    iframe HRD Htt Hrt Hok Htr
    isplitr
    · ipureintro; exact Hid'
    iexists x', out
    iframe Hkv Hres Hwv HRE HRO HT Htp Hfu Htie
    isplitr
    · ipureintro; exact ⟨Hst, hk⟩
    isplitl [HPP]
    · iapply (apply.cPost_mono _ _ _ _ _ (fun _ => trivial)) $$ HPP
    itrivial
  | true =>
    have hrj := Hlat.1
    have hps := Hlat.2
    rw [hM] at hrj hps
    ihave ⟨Hres, Hown, #HAr, #HtA, #Hnn⟩ := adminOut_query γa
      (fun γa' h => iprop(auth.authOwnFu γa' h ∗ auth.tieRes stl (.on γa) h)) hs st rq x.log ar k out Hl Hq hrj hps
      $$ [] Hres Hout HRE
    · iframe Pauth Hev
    icases Hown with ⟨Hfu, Htie⟩
    simp only [↓reduceIte] at *
    iframe HRD Htt Hrt Hok Htr
    isplitr
    · ipureintro; exact Hid'
    iexists x', out
    iframe Hkv Hres Hwv HRE HRO HT Htp Hfu Htie Hnn HAr HtA
    isplitr
    · ipureintro; exact ⟨Hst, hk⟩
    iapply (apply.cPost_mono _ _ _ _ _ (fun _ => trivial)) $$ HPP

/-- **An auth query's application from a single-use provider** (as `adminEntryCall.spec`): the provider
(`apply.adminReady`) owns the KV resources and the hook. -/
abbrev queryEntryCall.spec : Prop :=
  ∀ (AG : Prop) (lg e : Loc) (m : EntryModel) (ua w : GoInterface) (v3 : Bool) (E : apply.AEnv GF) (Ch : apply.KChan GF)
    (Pre Post : IProp GF) (x : apply.ApplyKV) (rq : apply.IRRModel) (id : w64) (RD : IProp GF)
    (K G : Option GName → w64 → IProp GF) (ot : Option GName) (γa : auth.AuthNames)
    (stl bel : Loc) (T : auth.AuthBkNames) (Pk Wb : IProp GF) (st : auth.AuthState) (rs : apply.RestM)
    (hs : List auth.AuthState),
    E.authMode = .on γa →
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
        ⌜apply.irrDecode m.data = some rq ∧ apply.irrId rq = some id ∧ apply.authQueryOk rq ∧
          apply.dispatchOk E.authOn rq ∧ receiptBound GF ≤ 2 ^ 48 ∧
          (apply.needAdminPermission rq = true → AG)⌝ ∗
        ⌜x.chain = apply.baseChain E.authOn⌝ ∗
        (auth.authOwnFu γa hs ∗ auth.tieRes stl (.on γa) hs ∗ ⌜hs.getLast? = some st⌝) ∗
        auth.authWHeld γa T ∗ auth.tpAdmin stl (.on γa) ∗
        roLendsAuthBe E.RO stl bel ∗ E.RO rs ∗ ⧗ 1 ∗ apply.adminWTs E }}
      (App (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.apply.Apply))
        (Val #lg)) (Val #e)) (Val #ua)) (Val #w)) (Val #v3))
    {{ (ar : Loc) (id' : w64), RET (PairV #ar #id');
        queryEntryPost ua v3 E Ch Pre Post x rq id RD G ot γa stl T st rs hs ar id' }}

/-- A query needs nothing besides (`apply.adminExtraG`). -/
theorem adminExtraG_query (E : apply.AEnv GF) (γa : auth.AuthNames) (rq : apply.IRRModel) (hs : List auth.AuthState)
    (Pre : IProp GF) (hk : apply.authQueryOk rq) : ⊢ apply.adminExtraG E γa rq hs Pre := by
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp hk.1
  unfold apply.adminExtraG apply.adminExtra
  rw [apply.adminReqOf_query rq q hq]
  iintro -
  cases q <;> simp only [apply.adminReqOfQuery, apply.AdminReq.extraPre] <;> itrivial

theorem apply_query_entry_call
    (hAL : Perennial.EtcdGrove.apply.Apply.callSpecL (GF := GF) (hG := hG)) :
    queryEntryCall.spec (GF := GF) (hG := hG) := by
  intro AG lg e m ua w v3 E Ch Pre Post x rq id RD K G ot γa stl bel T Pk Wb st rs hs hM
  iintro %Φ ⟨#Hpkg, #Hsteps, #Hwok, HRD, HK, #Hlg, #He, Hkv, Htt, %Hprem, %Hch,
    ⟨Hfu, Htie, %Hl⟩, HT, Htp, #Hro, HRO, Hrc, Hwb⟩ HΦ
  obtain ⟨Hdec, Hid, Hq, Hdk, Hrb, Hag⟩ := Hprem
  ihave ⟨HW, Hback⟩ := adminEntryOn.borrow E rs γa stl bel T Pk Wb $$ Hro HRO HT Htp
  ihave Hx : (if v3 then apply.adminExtraG E γa rq hs Pre else iprop(True)) $$ []
  · cases v3
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
    · simp only [↓reduceIte]; iapply adminExtraG_query E γa rq hs Pre Hq
  iapply (hAL AG lg e m ua w v3 E Ch Pre Post x rq id RD K G ot (adminWC stl bel γa Pk E.f T Wb) γa
      hs (fun γa' h => iprop(auth.authOwnFu γa' h ∗ auth.tieRes stl (.on γa) h))
      (auth.latestResC stl (.on γa) T) (fun h => ownFuT_lendC stl bel γa Pk E.f T Wb h))
    $$ [HRD HK Hkv Htt Hfu Htie Hrc Hwb HW Hx]
  · iframe Hpkg Hsteps Hwok HRD HK He Hkv Htt Hrc Hwb HW Hx
    isplitr
    · iexact Hlg
    isplitr
    · ipureintro; exact ⟨Hdec, Hid, Or.inr Hq, Hdk, hM, Hrb, Hag⟩
    isplitr
    · ipureintro; exact Hch
    iframe Hfu Htie
  iintro !> %ar %id' HQ
  iapply HΦ
  iapply queryEntryOn.finish ua v3 E Ch Pre Post x rq id RD G ot γa stl bel T Pk Wb st rs hs ar id'
    hM Hq Hl $$ Hpkg Hback HQ

/-- **An auth query's application with auth on** (`queryEntryOn.specOf`), of the queries the store has a contract for. -/
theorem apply_query_entry_on
    (hAL : Perennial.EtcdGrove.apply.Apply.callSpecL (GF := GF) (hG := hG))
    (hUA : Perennial.EtcdGrove.apply.uberApplier.Apply.callSpecL (GF := GF) (hG := hG))
    (hApplyL : Perennial.EtcdGrove.apply.authApplierV3.Apply.specL (GF := GF) (hG := hG))
    (hApply : Perennial.EtcdGrove.apply.applierV3backend.Apply.spec (GF := GF) (hG := hG))
    (hUG : Perennial.EtcdGrove.apply.authApplierV3.UserGet.querySpec (GF := GF) (hG := hG))
    (hUL : Perennial.EtcdGrove.apply.authApplierV3.UserList.querySpec (GF := GF) (hG := hG))
    (hRG : Perennial.EtcdGrove.apply.authApplierV3.RoleGet.querySpec (GF := GF) (hG := hG))
    (hRL : Perennial.EtcdGrove.apply.authApplierV3.RoleList.querySpec (GF := GF) (hG := hG))
    (hAS : Perennial.EtcdGrove.apply.authApplierV3.AuthStatus.querySpec (GF := GF) (hG := hG)) :
    queryEntryOn.specOf (GF := GF) (hG := hG) (fun q => q.served) := by
  intro AG BLq lg e m ua w v3 E Ch Pre Q Post x rq id RD K G ot γa stl bel T Pk Wb st rs hs TL BLf cl hM hS
  iintro %Φ ⟨#Hpkg, #Hub, #Hwok, HRD, HK, #Hlg, #He, Htoks, HPre, Hkv, Htt, %Hprem, %Hch,
    Hau, HT, Htp, #Hro, HRO, Hrc, Hwb⟩ HΦ
  obtain ⟨Hdec, Hid, Hq, Hdk, Hrb, Hag, Hbl⟩ := Hprem
  obtain ⟨q, hq⟩ := Option.isSome_iff_exists.mp Hq.1
  iunfold apply.uberQueryC at Hub
  icases Hub with ⟨%au, %le, #Hba, #HsL, #Hst⟩
  ihave #Hcall := apply.uberCallC_of_base hUA hApplyL hApply ua E (Ch := Ch) au le (adminWC stl bel γa Pk E.f T Wb)
    (fun γa' h => iprop(auth.authOwnFu γa' h ∗ auth.tieRes stl (.on γa) h)) (auth.latestResC stl (.on γa) T)
    (G := True) $$ [Hpkg Hba HsL]
  · iframe #
  iunfold apply.applyKV at Hkv
  icases Hkv with ⟨%p, %Hp, Hown, Hkv, Hco⟩
  ihave Hkp := apply.kvOwnPre_of_toks v3 E Ch x.chain rq x.log TL Pre Q Post $$ [Hkv Htoks HPre]
  · iframe Hkv Htoks HPre
  iunfold apply.uberBaseAuth at Hba
  icases Hba with ⟨%p', %opts, %Hpo, #Hu⟩
  obtain ⟨Hua, Hau', -⟩ := Hpo
  subst Hau'
  rw [Hp] at Hua
  have := apply.mkOk_ptr_inj _ _ _ Hua
  subst this
  ihave Hrdy := apply.adminReady_queryPre hUG hUL hRG hRL hAS AG True BLq v3 E Ch x.chain opts p rq q γa
    (auth.tieRes stl (.on γa)) (adminWC stl bel γa Pk E.f T Wb) (auth.latestResC stl (.on γa) T) hs x.log TL
    Pre Q Post hq (hS q hq) (fun hv => Hag hv q hq) (fun hv => (Hbl hv).imp (fun h => h) (fun h => h q hq))
    (fun h => ownFuT_lendC stl bel γa Pk E.f T Wb h) $$ [Hkp]
  · iframe Hkp; iframe #
  iapply (apply_query_entry_call hAL True lg e m ua w v3 E Ch Pre Post x rq id RD K G ot γa stl bel T Pk Wb st rs hs hM)
    $$ [HRD HK Hown Hrdy Hco Htt Hau HT Htp HRO Hrc Hwb]
  · iframe Hpkg Hcall Hwok HRD HK He Htt Hau HT Htp Hro HRO Hrc Hwb
    isplitr
    · iexact Hlg
    isplitl
    · iexists p; iframe Hown Hrdy Hco; ipureintro; exact Hp
    isplitr
    · ipureintro; exact ⟨Hdec, Hid, Hq, Hdk, Hrb, fun _ => trivial⟩
    ipureintro; exact Hch
  iexact HΦ

end proof

end EtcdGrove
end Perennial
