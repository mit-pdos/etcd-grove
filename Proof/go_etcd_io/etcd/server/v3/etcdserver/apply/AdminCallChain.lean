module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AdminCall

/-! The applier wrappers forward a single admin call. Each wrapper consumes the
inner call once, so the backend can capture resources held only for this request. -/

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial.EtcdGrove.apply

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3 go_etcd_io.etcd.server.v3.etcdserver.apply
  go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]
variable {G : Prop}
variable {sel : Option AdminReq} {need : Bool} {γa : auth.AuthNames} {hs : List auth.AuthState}
variable {log : mvcc.Log} {Pre Post : IProp GF}

theorem adminCall_quota (E : AEnv GF) (c : Chain) (p : Loc) (inner : GoInterface) (W : IProp GF)
    (Own : auth.AuthNames → List auth.AuthState → IProp GF) :
    structFieldRef quotaApplierV3 go!"applierV3" p ↦□ inner ⊢
      adminCall E c inner W Own G sel need γa hs log Pre Post -∗
      adminCall E (.quota c) (interface.mkOk (go.GoType.PointerType quotaApplierV3.ty) #p) W
        Own G sel need γa hs log Pre Post := by
  iintro #Hf Hin
  iunfold adminCall at Hin
  icases Hin with ⟨%bi, %Hbi, Ht⟩
  subst Hbi
  iunfold adminCall
  iexists ⟨go.GoType.PointerType quotaApplierV3.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro %ar %r %info %hh
  cases ar <;> simp only [AdminReq.method, AdminReq.arg, AdminReq.reqIs, AdminReq.result] <;>
  · iintro %Φ ⟨Hr, Ho, Hrc, Hwb, HW, Htt, Hres, Hx⟩ HΦ
    rw [method_unfold (t := go.GoType.PointerType quotaApplierV3.ty)]
    wp_call
    wp_auto
    ihave Hres := chainRes_quota_out c p (.ok bi) info $$ Hf Hres
    iapply Ht $$ %_ %r %info %hh [Hr Ho Hrc Hwb HW Htt Hres Hx]
    · iframe Hr Ho Hrc Hwb HW Htt Hres Hx
    inext
    iintro %resp %err ⟨Htt, #HeI, HW, #Hro, %k, Hpost, HR⟩
    iapply HΦ
    iunfold mPostF at Hpost
    icases Hpost with ⟨Hkv, Hres, HPP⟩
    iframe Htt HeI HW Hro
    iexists k
    iunfold mPostF
    iframe Hkv HPP HR
    iapply chainResAny_quota_in c p (.ok bi) $$ Hf Hres

theorem adminCall_capped (E : AEnv GF) (c : Chain) (p : Loc) (inner : GoInterface) (W : IProp GF)
    (Own : auth.AuthNames → List auth.AuthState → IProp GF) :
    structFieldRef applierV3Capped go!"applierV3" p ↦□ inner ⊢
      adminCall E c inner W Own G sel need γa hs log Pre Post -∗
      adminCall E (.capped c) (interface.mkOk (go.GoType.PointerType applierV3Capped.ty) #p) W
        Own G sel need γa hs log Pre Post := by
  iintro #Hf Hin
  iunfold adminCall at Hin
  icases Hin with ⟨%bi, %Hbi, Ht⟩
  subst Hbi
  iunfold adminCall
  iexists ⟨go.GoType.PointerType applierV3Capped.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro %ar %r %info %hh
  cases ar <;> simp only [AdminReq.method, AdminReq.arg, AdminReq.reqIs, AdminReq.result] <;>
  · iintro %Φ ⟨Hr, Ho, Hrc, Hwb, HW, Htt, Hres, Hx⟩ HΦ
    rw [method_unfold (t := go.GoType.PointerType applierV3Capped.ty)]
    wp_call
    wp_auto
    ihave Hres := chainRes_capped_out c p (.ok bi) info $$ Hf Hres
    iapply Ht $$ %_ %r %info %hh [Hr Ho Hrc Hwb HW Htt Hres Hx]
    · iframe Hr Ho Hrc Hwb HW Htt Hres Hx
    inext
    iintro %resp %err ⟨Htt, #HeI, HW, #Hro, %k, Hpost, HR⟩
    iapply HΦ
    iunfold mPostF at Hpost
    icases Hpost with ⟨Hkv, Hres, HPP⟩
    iframe Htt HeI HW Hro
    iexists k
    iunfold mPostF
    iframe Hkv HPP HR
    iapply chainResAny_capped_in c p (.ok bi) $$ Hf Hres

theorem adminCall_corrupt (E : AEnv GF) (c : Chain) (p : Loc) (inner : GoInterface) (W : IProp GF)
    (Own : auth.AuthNames → List auth.AuthState → IProp GF) :
    structFieldRef applierV3Corrupt go!"applierV3" p ↦□ inner ⊢
      adminCall E c inner W Own G sel need γa hs log Pre Post -∗
      adminCall E (.corrupt c) (interface.mkOk (go.GoType.PointerType applierV3Corrupt.ty) #p) W
        Own G sel need γa hs log Pre Post := by
  iintro #Hf Hin
  iunfold adminCall at Hin
  icases Hin with ⟨%bi, %Hbi, Ht⟩
  subst Hbi
  iunfold adminCall
  iexists ⟨go.GoType.PointerType applierV3Corrupt.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro %ar %r %info %hh
  cases ar <;> simp only [AdminReq.method, AdminReq.arg, AdminReq.reqIs, AdminReq.result] <;>
  · iintro %Φ ⟨Hr, Ho, Hrc, Hwb, HW, Htt, Hres, Hx⟩ HΦ
    rw [method_unfold (t := go.GoType.PointerType applierV3Corrupt.ty)]
    wp_call
    wp_auto
    ihave Hres := chainRes_corrupt_out c p (.ok bi) info $$ Hf Hres
    iapply Ht $$ %_ %r %info %hh [Hr Ho Hrc Hwb HW Htt Hres Hx]
    · iframe Hr Ho Hrc Hwb HW Htt Hres Hx
    inext
    iintro %resp %err ⟨Htt, #HeI, HW, #Hro, %k, Hpost, HR⟩
    iapply HΦ
    iunfold mPostF at Hpost
    icases Hpost with ⟨Hkv, Hres, HPP⟩
    iframe Htt HeI HW Hro
    iexists k
    iunfold mPostF
    iframe Hkv HPP HR
    iapply chainResAny_corrupt_in c p (.ok bi) $$ Hf Hres

/-- The auth wrapper keeps its own principal and forwards the inner chain's principal. An auth query is not forwarded:
the wrapper checks `UserGet` and `RoleGet` itself (`AdminQuery.lean`). -/
theorem adminCall_auth (hq : ∀ ar, sel = some ar → ar.isStep) (E : AEnv GF) (on : Bool) (c : Chain) (p : Loc) (inner : GoInterface)
    (W : IProp GF) (Own : auth.AuthNames → List auth.AuthState → IProp GF) :
    structFieldRef authApplierV3 go!"applierV3" p ↦□ inner ⊢
      adminCall E c inner W Own G sel need γa hs log Pre Post -∗
      adminCall E (.auth on c) (interface.mkOk (go.GoType.PointerType authApplierV3.ty) #p) W
        Own G sel need γa hs log Pre Post := by
  iintro #Hf Hin
  iunfold adminCall at Hin
  icases Hin with ⟨%bi, %Hbi, Ht⟩
  subst Hbi
  iunfold adminCall
  iexists ⟨go.GoType.PointerType authApplierV3.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro %ar %r %info %hh
  have hst := hq ar hh.2.2.2.2.2.1
  have hh' : ∀ i : go_etcd_io.etcd.server.v3.auth.AuthInfo, E.authMode = .on γa ∧ receiptBound GF ≤ 2 ^ 48 ∧
      ar.nameOk ∧ ar.gate G ∧ ar.gate (need = true) ∧ sel = some ar ∧ ar.infoOk i := fun i =>
    ⟨hh.1, hh.2.1, hh.2.2.1, hh.2.2.2.1, hh.2.2.2.2.1, hh.2.2.2.2.2.1, by
      cases ar <;> first | exact absurd hst id | exact trivial⟩
  cases ar <;> (try exact absurd hst id) <;> simp only [AdminReq.method, AdminReq.arg, AdminReq.reqIs, AdminReq.result] <;>
  · iintro %Φ ⟨Hr, Ho, Hrc, Hwb, HW, Htt, Hres, Hx⟩ HΦ
    rw [method_unfold (t := go.GoType.PointerType authApplierV3.ty)]
    wp_call
    wp_auto
    ihave ⟨Hi, Hres⟩ := chainRes_auth_out c p (.ok bi) info $$ Hf Hres
    iunfold chainResAny at Hres
    icases Hres with ⟨%info', Hres⟩
    iapply Ht $$ %_ %r %info' %(hh' info') [Hr Ho Hrc Hwb HW Htt Hres Hx]
    · iframe Hr Ho Hrc Hwb HW Htt Hres Hx
    inext
    iintro %resp %err ⟨Htt, #HeI, HW, #Hro, %k, Hpost, HR⟩
    iapply HΦ
    iunfold mPostF at Hpost
    icases Hpost with ⟨Hkv, Hres, HPP⟩
    iframe Htt HeI HW Hro
    iexists k
    iunfold mPostF
    iframe Hkv HPP HR
    iapply chainResAny_auth_in c p (.ok bi) info $$ Hf Hi Hres

/-- Build a call for the base chain using a backend proof that consumes `S`. -/
theorem adminCall_baseG (hq : ∀ ar, sel = some ar → ar.isStep) (E : AEnv GF) {Ch : apply.KChan GF} (W : IProp GF)
    (Own : auth.AuthNames → List auth.AuthState → IProp GF) (S : IProp GF)
    (opts : ApplierOptions) (a : GoInterface)
    (hB : ∀ pb : Loc, isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      backendIs E Ch pb ∗ structFieldRef applierV3backend go!"options" pb ↦□ opts ∗ S ⊢
      adminCall E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #pb) W
        Own G sel need γa hs log Pre Post) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      baseShape opts a ∗ backendOptsOk E Ch opts ∗ S ⊢
      adminCall E (baseChain E.authOn) a W Own G sel need γa hs log Pre Post := by
  iintro ⟨#Hpkg, #Hsh, #Hopts, Hst⟩
  iunfold baseShape at Hsh
  icases Hsh with ⟨%pa, %pq, %pb, %Ha, #Hpa, #Hpq, #Hpb, -⟩
  subst Ha
  ihave #Hbk : backendIs E Ch pb $$ []
  · iunfold backendIs; iexists opts; iframe Hpb Hopts
  ihave Hb := hB pb $$ [Hpkg Hbk Hpb Hst]
  · iframe Hpkg Hbk Hpb Hst
  ihave Hq := adminCall_quota E .backend pq _ W Own $$ Hpq Hb
  unfold baseChain
  iapply adminCall_auth hq E E.authOn (.quota .backend) pa _ W Own $$ Hpa Hq

/-- Obtain the base field and its call from the uber applier. -/
theorem adminCall_uberG (E : AEnv GF) {Ch : apply.KChan GF} (W : IProp GF)
    (Own : auth.AuthNames → List auth.AuthState → IProp GF) (S : GoInterface → IProp GF)
    (p : Loc) (opts : ApplierOptions)
    (hB : ∀ a : GoInterface, isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      baseShape opts a ∗ backendOptsOk E Ch opts ∗ S opts.AuthStore' ⊢
      adminCall E (baseChain E.authOn) a W Own G sel need γa hs log Pre Post) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      uberIs E Ch p opts ∗ S opts.AuthStore' ⊢
      ∃ base : GoInterface, structFieldRef uberApplier go!"applyV3base" p ↦□ base ∗
        adminCall E (baseChain E.authOn) base W Own G sel need γa hs log Pre Post := by
  iintro ⟨#Hpkg, #Hu, Hst⟩
  iunfold uberIs at Hu
  icases Hu with ⟨-, #Hopts, -, -, -, %base, #Hbf, -, #Hsh, -⟩
  iexists base
  iframe Hbf
  iapply hB base $$ [Hpkg Hsh Hopts Hst]
  iframe Hpkg Hsh Hopts Hst

/-- Lift the base call through the currently installed alarm wrappers. -/
theorem adminCall_alarm (E : AEnv GF) (ns cr : Bool) (base a : GoInterface) (W : IProp GF)
    (Own : auth.AuthNames → List auth.AuthState → IProp GF) :
    alarmShape ns cr base a ⊢ adminCall E (baseChain E.authOn) base W Own G sel need γa hs log Pre Post -∗
      adminCall E (alarmChain E.authOn ns cr) a W Own G sel need γa hs log Pre Post := by
  iintro #Hsh Hb
  iunfold alarmShape at Hsh
  icases Hsh with ⟨%a1, #H1, #H2⟩
  ihave Ha1 : adminCall E (if ns then Chain.capped (baseChain E.authOn) else baseChain E.authOn)
      a1 W Own G sel need γa hs log Pre Post $$ [Hb]
  · cases ns
    · iunfold cappedShape at H1
      icases H1 with %h1
      subst h1
      simp only [Bool.false_eq_true, ↓reduceIte]
      iexact Hb
    · iunfold cappedShape at H1
      icases H1 with ⟨%pc, %h1, #Hc⟩
      subst h1
      iunfold cappedIs at Hc
      simp only [↓reduceIte]
      iapply adminCall_capped E _ pc base W Own $$ Hc Hb
  unfold alarmChain
  cases cr
  · iunfold corruptShape at H2
    icases H2 with %h2
    subst h2
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexact Ha1
  · iunfold corruptShape at H2
    icases H2 with ⟨%pr, %h2, #Hc⟩
    subst h2
    iunfold corruptIs at Hc
    simp only [↓reduceIte]
    iapply adminCall_corrupt E _ pr a1 W Own $$ Hc Ha1

/-- Match the base field against the shape of the current applier. -/
theorem adminCall_curG (E : AEnv GF) (W : IProp GF)
    (Own : auth.AuthNames → List auth.AuthState → IProp GF) (p : Loc) (c : Chain) (a : GoInterface) :
    (∃ base : GoInterface, structFieldRef uberApplier go!"applyV3base" p ↦□ base ∗
        adminCall E (baseChain E.authOn) base W Own G sel need γa hs log Pre Post) ∗ uberShape E p c a ⊢
      adminCall E c a W Own G sel need γa hs log Pre Post := by
  iintro ⟨⟨%base, #Hbf, Hb⟩, #Hsh⟩
  iunfold uberShape at Hsh
  icases Hsh with ⟨%base', %ns, %cr, %hc, #Hbf', #Has⟩
  icombine Hbf Hbf' gives %hb
  subst hb hc
  iapply adminCall_alarm E ns cr base a W Own $$ Has Hb

end Perennial.EtcdGrove.apply
