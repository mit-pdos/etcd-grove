/-
**An auth query's single-use call** (#102 item 5, 2026-12-22): the uber-applier's provider of the method a query entry
runs (`adminReady`), from the auth applier's query contracts (`QuerySpecs.lean`, taken as hypotheses) and the entry's
own KV resources and critical section (`queryRes`). The admin steps' provider is `adminReady_backend`.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AdminReady
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.QueryLemmas

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace apply

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.apply go_etcd_io.etcd.api.v3

/-- The method call of the query `q` of the principal `u`. -/
@[reducible] def adminReqOfQuery [GooseExts] (u : GoString) : auth.AuthQuery → AdminReq
  | .userGet n => .userGet u n
  | .userList => .userList
  | .roleGet n => .roleGet u n
  | .roleList => .roleList
  | .authStatus => .authStatus

theorem adminReqOf_query [GooseExts] (rq : IRRModel) (q : auth.AuthQuery) (h : authQueryOf rq = some q) :
    adminReqOf rq = some (adminReqOfQuery (principalOf rq).Username' q) := by
  unfold authQueryOf at h
  unfold adminReqOf
  cases hk : dispatchKind rq <;> rw [hk] at h
  all_goals first
    | (obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.mp h; simp [hx, adminReqOfQuery]; done)
    | (cases h; rfl)
    | cases h

/-- What a query does to the dispatch: nothing to the KV. -/
theorem authQueryOf_backend (rq : IRRModel) (q : auth.AuthQuery) (h : authQueryOf rq = some q) (log : mvcc.Log) :
    backendStep rq log (.applied log false) ∧ dispatchKind rq ≠ .put ∧ dispatchKind rq ≠ .txn ∧
      dispatchKind rq ≠ .leasePrimary ∧ dispatchKind rq ≠ .compaction := by
  unfold authQueryOf at h
  unfold backendStep
  cases hk : dispatchKind rq <;> rw [hk] at h <;> first | (cases h; done) | simp

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- **What the query `q` runs on of the entry's resources**: the KV resources and the critical section's precondition;
of a query that may take the batch lock (`authQueryLocks`), its critical section. -/
def queryRes (E : AEnv GF) (log : mvcc.Log) (Pre Q Post : IProp GF)
    (BLq : mvcc.KBReal → Loc → backend.RView → IProp GF) : auth.AuthQuery → IProp GF
  | .roleGet _ | .roleList => mPreRest E log Pre Q Post BLq
  | _ => iprop(kvOwn E log ∗ Pre)

/-- The critical section of an entry that is neither a lease-primary write nor a compaction, and its reader token
(`kvOwnPre_mPre` without the chain's resources). -/
theorem kvOwnPre_noLP {cl : w64} {BLf : mvcc.KBReal → Loc → backend.RView → IProp GF} (E : AEnv GF) (Ch : KChan GF)
    (c : Chain) (rq : IRRModel) (log : mvcc.Log) (T : List w64) {X : Outcome → Prop} (Pre Q Post : IProp GF)
    (hkeep : closeOk c rq log E.lg T X log)
    (hnl : dispatchKind rq ≠ .leasePrimary) (hnc : dispatchKind rq ≠ .compaction) :
    kvOwnPre true E Ch c rq log T X Pre Q Post cl BLf ⊢ mPreRest E log Pre Q Post BLf ∗ bkRTOf E := by
  iintro H
  iunfold kvOwnPre at H
  icases H with ⟨Hw, Hll, Hrd, %B, Hbk, Htk, Hhk, Htie, -, Hrt, Hc⟩
  isimp only [cmpLoanRev_other _ Ch rq hnc] at Hc
  ihave Hc := cPreKL_nonLP_le hnl $$ Hc
  icases bkRTOf_intro E B $$ [$Htie $Hrt] with ⟨Htie, Hrt⟩
  isplitr [Hrt]
  · iunfold mPreRest
    iframe Hw Hll Hrd
    iexists B
    iframe Hbk Htk Hhk Htie
    iapply csContractK_to_A _ _ _ _ _ _ _ _ _ _ _ hkeep
    iapply cPreK_true $$ Hc
  iexact Hrt

/-- `kvOwnPre` lends the auth reader's resource (`rdLend_kvOwnPre`, alone). -/
theorem rdLend_kvOwnPre1 {cl : w64} {BLf : mvcc.KBReal → Loc → backend.RView → IProp GF} (v3 : Bool) (E : AEnv GF)
    (Ch : KChan GF) (c : Chain) (rq : IRRModel) (log : mvcc.Log) (T : List w64) {X : Outcome → Prop}
    (Pre Q Post : IProp GF) : ⊢ rdLend E (kvOwnPre v3 E Ch c rq log T X Pre Q Post cl BLf) := by
  unfold rdLend
  iintro !> Hkv
  iunfold kvOwnPre at Hkv
  icases Hkv with ⟨Hw, Hll, Hrd, Hb⟩
  iframe Hrd
  iintro Hrd
  iunfold kvOwnPre
  iframe

/-- **A query's call on the base chain**, from its resources. -/
theorem adminCall_query
    (hUG : authApplierV3.UserGet.querySpec (GF := GF) (hG := hG))
    (hUL : authApplierV3.UserList.querySpec (GF := GF) (hG := hG))
    (hRG : authApplierV3.RoleGet.querySpec (GF := GF) (hG := hG))
    (hRL : authApplierV3.RoleList.querySpec (GF := GF) (hG := hG))
    (hAS : authApplierV3.AuthStatus.querySpec (GF := GF) (hG := hG))
    (G : mvcc.KBReal → Prop) (AG : Prop) (BLq : mvcc.KBReal → Loc → backend.RView → IProp GF)
    (E : AEnv GF) (Ch : KChan GF) (opts : ApplierOptions) (a : GoInterface) (rq : IRRModel)
    (q : auth.AuthQuery) (γa : auth.AuthNames) (X : List auth.AuthState → IProp GF) (W : IProp GF)
    (L : List auth.AuthState → IProp GF) (hs : List auth.AuthState) (log : mvcc.Log) (Pre Q Post : IProp GF)
    (need : Bool) (hq : authQueryOf rq = some q) (hsv : q.served) (hAG : authQueryLocks q → ∀ B, E.BkTie B ⊢ ⌜G B⌝)
    (hsplit : ∀ h, (auth.authOwnFu γa h ∗ X h) ∗ W ⊢ L h ∗ (L h -∗ (auth.authOwnFu γa h ∗ X h) ∗ W)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      baseShape opts a ∗ baseAuth E Ch opts a ∗ backendOptsOk E Ch opts ∗
      isAuthStoreL opts.AuthStore' E.RD E.authMode L ∗
      storeQueriesX E opts.AuthStore' X W G BLq ∗
      queryRes E log Pre Q Post BLq q ⊢
      adminCall E (baseChain E.authOn) a W (fun γa' h => iprop(auth.authOwnFu γa' h ∗ X h)) AG (adminReqOf rq) need
        γa hs log Pre Post := by
  iintro ⟨#Hpkg, #Hsh, #Hba, #Hopts, #HsL, #Hsx, Hq⟩
  iunfold baseShape at Hsh
  icases Hsh with ⟨%pa, %pq, %pb, %Ha, #Hpa, #Hpq, #Hpb, -⟩
  subst Ha
  iunfold baseAuth at Hba
  icases Hba with ⟨%pa', %inner, %Hpa', -, -, #Has, -⟩
  have := mkOk_ptr_inj _ _ _ Hpa'
  subst this
  ihave #Hbk : backendIs E Ch pb $$ []
  · iunfold backendIs; iexists opts; iframe Hpb Hopts
  ihave #HB : queryBase E Ch pa X W L G BLq $$ []
  · iunfold queryBase; iexists opts, pq, pb; iframe #
  iunfold adminCall
  iexists ⟨go.GoType.PointerType authApplierV3.ty, #pa⟩
  isplitr
  · ipureintro; rfl
  iintro %ar %r %info %hh
  obtain ⟨hM, -, -, -, -, har, hi⟩ := hh
  rw [adminReqOf_query rq q hq] at har
  cases har
  unfold baseChain
  cases q with
  | userGet n =>
    simp only [AdminReq.method, AdminReq.arg, AdminReq.reqIs, AdminReq.result, AdminReq.respRo, adminReqOfQuery]
    iintro %Φ ⟨Hr, ⟨Ho, HX⟩, Hrc, Hwb, HW, Htt, Hres, -⟩ HΦ
    simp only [queryRes]
    icases Hq with ⟨Hkv, HPre⟩
    ihave ⟨Hi, Hres⟩ := chainRes_auth_out (.quota .backend) pa _ info $$ Hpa Hres
    iapply (hUG G BLq E Ch γa X W L pa r n log hs info hM hsplit) $$ [Hr Htt Hkv Hi Ho HX HW]
    · iframe Hr Htt Hkv Hi Ho HX HW
      iframe #
    inext
    iintro %resp %err ⟨Htt, Hkv, ⟨%info', Hi⟩, Hown, HW, Hret⟩
    iunfold queryRet at Hret
    icases Hret with ⟨#HeI, %Hrn, #Hro, #Hout⟩
    iapply HΦ
    iframe Htt HeI HW
    isplitr
    · iunfold queryRespRo at Hro; iexact Hro
    iexists True
    iunfold mPostF
    iframe Hkv Hown
    ihave Hres := chainResAny_auth_in (.quota .backend) pa _ info' $$ Hpa Hi Hres
    iframe Hres
    isplitl [HPre]
    · iright; iframe HPre
    isplitr
    · ipureintro; exact Hrn
    isplitr
    · iexact Hro
    rw [← hi]
    iexact Hout
  | userList  =>
    simp only [AdminReq.method, AdminReq.arg, AdminReq.reqIs, AdminReq.result, AdminReq.respRo, adminReqOfQuery]
    iintro %Φ ⟨Hr, ⟨Ho, HX⟩, Hrc, Hwb, HW, Htt, Hres, -⟩ HΦ
    simp only [queryRes]
    icases Hq with ⟨Hkv, HPre⟩
    ihave ⟨Hi, Hres⟩ := chainRes_auth_out (.quota .backend) pa _ info $$ Hpa Hres
    iapply (hUL G BLq E Ch γa X W L pa r log hs info hM hsplit) $$ [Htt Hkv Hi Ho HX HW]
    · iframe Htt Hkv Hi Ho HX HW
      iframe #
    inext
    iintro %resp %err ⟨Htt, Hkv, ⟨%info', Hi⟩, Hown, HW, Hret⟩
    iunfold queryRet at Hret
    icases Hret with ⟨#HeI, %Hrn, #Hro, #Hout⟩
    iapply HΦ
    iframe Htt HeI HW
    isplitr
    · iunfold queryRespRo at Hro; iexact Hro
    iexists True
    iunfold mPostF
    iframe Hkv Hown
    ihave Hres := chainResAny_auth_in (.quota .backend) pa _ info' $$ Hpa Hi Hres
    iframe Hres
    isplitl [HPre]
    · iright; iframe HPre
    isplitr
    · ipureintro; exact Hrn
    isplitr
    · iexact Hro
    iexact Hout
  | roleGet n =>
    simp only [AdminReq.method, AdminReq.arg, AdminReq.reqIs, AdminReq.result, AdminReq.respRo, adminReqOfQuery]
    iintro %Φ ⟨Hr, ⟨Ho, HX⟩, Hrc, Hwb, HW, Htt, Hres, -⟩ HΦ
    simp only [queryRes]
    iunfold adminWTs at Hwb
    icases Hwb with ⟨Hw1, Hw2, Hw3⟩
    ihave Hm := Hq
    ihave ⟨Hi, Hres⟩ := chainRes_auth_out (.quota .backend) pa _ info $$ Hpa Hres
    iapply (hRG G BLq E Ch γa X W L pa r n log hs Pre Q Post info hM (hAG trivial) hsv hsplit) $$ [Hr Htt Hm Hw1 Hw2 Hi Ho HX HW]
    · iframe Hr Htt Hm Hw1 Hw2 Hi Ho HX HW
      iframe #
    inext
    iintro %resp %err ⟨Htt, Hkv, HPP, ⟨%info', Hi⟩, Hown, HW, Hret⟩
    iunfold queryRet at Hret
    icases Hret with ⟨#HeI, %Hrn, #Hro, #Hout⟩
    iapply HΦ
    iframe Htt HeI HW
    isplitr
    · iunfold queryRespRo at Hro; iexact Hro
    iexists True
    iunfold mPostF
    iframe Hkv Hown
    ihave Hres := chainResAny_auth_in (.quota .backend) pa _ info' $$ Hpa Hi Hres
    iframe Hres
    isplitl [HPP]
    · icases HPP with (HPP | HPP)
      · ileft; iexact HPP
      · iright; iframe HPP
    isplitr
    · ipureintro; exact Hrn
    isplitr
    · iexact Hro
    rw [← hi]
    iexact Hout
  | roleList  =>
    simp only [AdminReq.method, AdminReq.arg, AdminReq.reqIs, AdminReq.result, AdminReq.respRo, adminReqOfQuery]
    iintro %Φ ⟨Hr, ⟨Ho, HX⟩, Hrc, Hwb, HW, Htt, Hres, -⟩ HΦ
    simp only [queryRes]
    iunfold adminWTs at Hwb
    icases Hwb with ⟨Hw1, Hw2, Hw3⟩
    ihave Hm := Hq
    ihave ⟨Hi, Hres⟩ := chainRes_auth_out (.quota .backend) pa _ info $$ Hpa Hres
    iapply (hRL G BLq E Ch γa X W L pa r log hs Pre Q Post info hM (hAG trivial) hsplit) $$ [Htt Hm Hw1 Hw2 Hi Ho HX HW]
    · iframe Htt Hm Hw1 Hw2 Hi Ho HX HW
      iframe #
    inext
    iintro %resp %err ⟨Htt, Hkv, HPP, ⟨%info', Hi⟩, Hown, HW, Hret⟩
    iunfold queryRet at Hret
    icases Hret with ⟨#HeI, %Hrn, #Hro, #Hout⟩
    iapply HΦ
    iframe Htt HeI HW
    isplitr
    · iunfold queryRespRo at Hro; iexact Hro
    iexists True
    iunfold mPostF
    iframe Hkv Hown
    ihave Hres := chainResAny_auth_in (.quota .backend) pa _ info' $$ Hpa Hi Hres
    iframe Hres
    isplitl [HPP]
    · icases HPP with (HPP | HPP)
      · ileft; iexact HPP
      · iright; iframe HPP
    isplitr
    · ipureintro; exact Hrn
    isplitr
    · iexact Hro
    iexact Hout
  | authStatus  =>
    simp only [AdminReq.method, AdminReq.arg, AdminReq.reqIs, AdminReq.result, AdminReq.respRo, adminReqOfQuery]
    iintro %Φ ⟨Hr, ⟨Ho, HX⟩, Hrc, Hwb, HW, Htt, Hres, -⟩ HΦ
    simp only [queryRes]
    icases Hq with ⟨Hkv, HPre⟩
    ihave ⟨Hi, Hres⟩ := chainRes_auth_out (.quota .backend) pa _ info $$ Hpa Hres
    iapply (hAS G BLq E Ch γa X W L pa log hs info hM hsplit) $$ [Htt Hkv Hi Ho HX HW]
    · iframe Htt Hkv Hi Ho HX HW
      iframe #
    inext
    iintro %resp %err ⟨Htt, Hkv, ⟨%info', Hi⟩, Hown, HW, Hret⟩
    iunfold queryRet at Hret
    icases Hret with ⟨#HeI, %Hrn, #Hro, #Hout⟩
    iapply HΦ
    iframe Htt HeI HW
    isplitr
    · iunfold queryRespRo at Hro; iexact Hro
    iexists True
    iunfold mPostF
    iframe Hkv Hown
    ihave Hres := chainResAny_auth_in (.quota .backend) pa _ info' $$ Hpa Hi Hres
    iframe Hres
    isplitl [HPre]
    · iright; iframe HPre
    isplitr
    · ipureintro; exact Hrn
    isplitr
    · iexact Hro
    iexact Hout

/-- **A query entry's provider** (`adminReady`), from the uber-applier's store and the entry's resources `R`, which lend
the reader's resource, give back what a skipped entry returns, and hold what the query runs on. -/
theorem adminReady_query
    (hUG : authApplierV3.UserGet.querySpec (GF := GF) (hG := hG))
    (hUL : authApplierV3.UserList.querySpec (GF := GF) (hG := hG))
    (hRG : authApplierV3.RoleGet.querySpec (GF := GF) (hG := hG))
    (hRL : authApplierV3.RoleList.querySpec (GF := GF) (hG := hG))
    (hAS : authApplierV3.AuthStatus.querySpec (GF := GF) (hG := hG))
    (G : mvcc.KBReal → Prop) (AG : Prop) (BLq : mvcc.KBReal → Loc → backend.RView → IProp GF)
    (E : AEnv GF) (Ch : KChan GF) (opts : ApplierOptions) (p : Loc) (rq : IRRModel)
    (q : auth.AuthQuery) (γa : auth.AuthNames) (X : List auth.AuthState → IProp GF) (W : IProp GF)
    (L : List auth.AuthState → IProp GF) (hs : List auth.AuthState) (log : mvcc.Log) (Pre Q Post R : IProp GF)
    (hq : authQueryOf rq = some q) (hsv : q.served) (hAG : authQueryLocks q → ∀ B, E.BkTie B ⊢ ⌜G B⌝)
    (hsplit : ∀ h, (auth.authOwnFu γa h ∗ X h) ∗ W ⊢ L h ∗ (L h -∗ (auth.authOwnFu γa h ∗ X h) ∗ W))
    (hskip : R ⊢ kvOwn E log ∗ bkRTOf E ∗ Pre) (hrun : R ⊢ bkRTOf E ∗ queryRes E log Pre Q Post BLq q) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      uberIs E Ch p opts ∗ isAuthStoreL opts.AuthStore' E.RD E.authMode L ∗
      storeQueriesX E opts.AuthStore' X W G BLq ∗
      rdLend E R ∗ R ⊢
      adminReady E p rq true log Pre Post W γa hs (fun γa' h => iprop(auth.authOwnFu γa' h ∗ X h)) AG := by
  iintro ⟨#Hpkg, #Hu, #HsL, #Hsx, Hl, HR⟩
  iunfold adminReady
  iexists R
  iframe HR Hl
  isplitr
  · iintro !> HR; iapply hskip $$ HR
  iintro - HR
  ihave ⟨Hrt, Hq⟩ := hrun $$ HR
  iframe Hrt
  simp only [↓reduceIte]
  iunfold uberIs at Hu
  icases Hu with ⟨-, #Hopts, -, -, -, %base, #Hbf, -, #Hsh, #Hba, -⟩
  iexists base
  iframe Hbf
  iapply (adminCall_query hUG hUL hRG hRL hAS G AG BLq E Ch opts base rq q γa X W L hs log Pre Q Post _ hq hsv hAG hsplit)
    $$ [Hq]
  iframe Hq
  iframe #

/-- **A query entry's provider from the apply thread's own resources** (`kvOwnPre`), at either `v3`. -/
theorem adminReady_queryPre {cl : w64} {BLf : mvcc.KBReal → Loc → backend.RView → IProp GF}
    (hUG : authApplierV3.UserGet.querySpec (GF := GF) (hG := hG))
    (hUL : authApplierV3.UserList.querySpec (GF := GF) (hG := hG))
    (hRG : authApplierV3.RoleGet.querySpec (GF := GF) (hG := hG))
    (hRL : authApplierV3.RoleList.querySpec (GF := GF) (hG := hG))
    (hAS : authApplierV3.AuthStatus.querySpec (GF := GF) (hG := hG))
    (G : mvcc.KBReal → Prop) (AG : Prop) (BLq : mvcc.KBReal → Loc → backend.RView → IProp GF)
    (v3 : Bool) (E : AEnv GF) (Ch : KChan GF) (c : Chain) (opts : ApplierOptions) (p : Loc) (rq : IRRModel)
    (q : auth.AuthQuery) (γa : auth.AuthNames) (X : List auth.AuthState → IProp GF) (W : IProp GF)
    (L : List auth.AuthState → IProp GF) (hs : List auth.AuthState) (log : mvcc.Log) (T : List w64)
    (Pre Q Post : IProp GF) (hq : authQueryOf rq = some q) (hsv : q.served)
    (hAG : v3 = true → authQueryLocks q → ∀ B, E.BkTie B ⊢ ⌜G B⌝)
    (hbl : v3 = true → BLf = BLq ∨ ¬ authQueryLocks q)
    (hsplit : ∀ h, (auth.authOwnFu γa h ∗ X h) ∗ W ⊢ L h ∗ (L h -∗ (auth.authOwnFu γa h ∗ X h) ∗ W)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      uberIs E Ch p opts ∗ isAuthStoreL opts.AuthStore' E.RD E.authMode L ∗
      storeQueriesX E opts.AuthStore' X W G BLq ∗
      kvOwnPre v3 E Ch c rq log T (fun _ => True) Pre Q Post cl BLf ⊢
      adminReady E p rq v3 log Pre Post W γa hs (fun γa' h => iprop(auth.authOwnFu γa' h ∗ X h)) AG := by
  cases v3 with
  | false =>
    iintro ⟨-, -, -, -, H⟩
    iapply adminReady_skip
    icases kvOwnPre_kvOwn false E Ch c rq log T Pre Q Post $$ H with ⟨Hkv, Hrt, HPre⟩
    iframe
  | true =>
    have hbl := hbl rfl
    have hAG := hAG rfl
    obtain ⟨hbs, h1, h2, h3, h4⟩ := authQueryOf_backend rq q hq log
    have hskip : kvOwnPre true E Ch c rq log T (fun _ => True) Pre Q Post cl BLf ⊢ kvOwn E log ∗ bkRTOf E ∗ Pre :=
      kvOwnPre_kvOwn true E Ch c rq log T Pre Q Post
    have hrun : kvOwnPre true E Ch c rq log T (fun _ => True) Pre Q Post cl BLf ⊢
        bkRTOf E ∗ queryRes E log Pre Q Post BLq q := by
      have hlk : BLf = BLq → kvOwnPre true E Ch c rq log T (fun _ => True) Pre Q Post cl BLf ⊢
          bkRTOf E ∗ mPreRest E log Pre Q Post BLq := by
        intro h
        subst h
        iintro H
        icases kvOwnPre_noLP E Ch c rq log T Pre Q Post (closeOk_keep c rq log E.lg T hbs h1 h2) h3 h4 $$ H
          with ⟨H, Hrt⟩
        iframe
      have hnl : kvOwnPre true E Ch c rq log T (fun _ => True) Pre Q Post cl BLf ⊢
          bkRTOf E ∗ (kvOwn E log ∗ Pre) := by
        iintro H
        icases hskip $$ H with ⟨Hkv, Hrt, HPre⟩
        iframe
      cases q with
      | roleGet _ => exact hlk (hbl.resolve_right (fun h => h trivial))
      | roleList => exact hlk (hbl.resolve_right (fun h => h trivial))
      | userGet _ => exact hnl
      | userList => exact hnl
      | authStatus => exact hnl
    iintro ⟨#Hpkg, #Hu, #HsL, #Hsx, H⟩
    iapply (adminReady_query hUG hUL hRG hRL hAS G AG BLq E Ch opts p rq q γa X W L hs log Pre Q Post
      (kvOwnPre true E Ch c rq log T (fun _ => True) Pre Q Post cl BLf) hq hsv hAG hsplit hskip hrun) $$ [H]
    iframe H
    iframe #
    iapply rdLend_kvOwnPre1

end proof

end apply
end EtcdGrove
end Perennial
