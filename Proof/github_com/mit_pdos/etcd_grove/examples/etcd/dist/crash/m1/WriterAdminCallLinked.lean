/-
The backend halves of the ten remaining auth writes. Each proof spends the
selected entry's hook and session close in the real auth store. The latest
history state determines the flag for operations whose result depends on it.

Password changes, user deletion and auth toggles also borrow the token
provider. The two toggles need the backend's ForceCommit contract.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Link
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthTie
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthUserAddSessionLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthUserDeleteSessionLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthUserChangePasswordSessionLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthUserGrantRoleSessionLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthUserRevokeRoleSessionLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthRoleGrantPermissionSessionLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthRoleRevokePermissionSessionLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthRoleDeleteSessionLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthAuthEnableSessionLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthAuthDisableSessionLinked
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AdminCall
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Link

@[expose] public section
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.apply go_etcd_io.etcd.api.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
    {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [sem : go.Semantics]
    [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt idIssueExt]

-- These proofs share the applier prologue and the two reply branches.
-- The method-specific part opens a single store session at the selected step.
set_option hygiene false in
local macro "writer_start" : tactic => `(tactic| (
  iunfold apply.adminCall
  iexists ⟨go.GoType.PointerType applierV3backend.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro %ar %r %info %hh
  obtain ⟨hM, hb, hn, _, _, hsel⟩ := hh
  obtain rfl := Option.some.inj hsel.1
  simp only [apply.AdminReq.method, apply.AdminReq.arg, apply.AdminReq.reqIs,
    apply.AdminReq.result, apply.AdminReq.respRo, apply.AdminReq.extraPre]
  iintro %Φ ⟨Hr, ⟨HOF, HX⟩, Hrc, Hwb, HW, Htt, -, #Hcap⟩ HΦ
  iunfold apply.adminWTs at Hwb
  icases Hwb with ⟨Hw1, Hw2, Hw3⟩
  ihave Hw1 := Hconv $$ Hw1
  ihave Hw2 := Hconv $$ Hw2
  rw [method_unfold (t := go.GoType.PointerType applierV3backend.ty)]
  wp_call
  iunfold auth.authOwnFu at HOF
  icases HOF with ⟨Ho, Hf⟩
  ihave Hf := auth.authFuel_charge hs $$ [Hf Hrc]
  · iframe
  icases auth.authFuelT_fuel hs hb $$ Hf with ⟨Hf, %Hk⟩
  obtain ⟨k, Hfk, Hlt⟩ := Hk
  iunfold auth.tieRes at HX
  icases HX with ⟨%b0, %sc0, Hfl, #Hev, Hca, #Hs, %Ht⟩))

set_option hygiene false in
local macro "writer_store" : tactic => `(tactic| (
  icases HW with ⟨⟨Hbe, #Hgu⟩, HT⟩
  ihave HWR : auth.authWRxU store (.on γa) T b0 sc0 be $$ [Hbe HT Hfl Hca]
  · iunfold auth.authWRxU; iframe; iframe #
  ihave #HauthPkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth $$ []
  · iPkgInit
  iStructNamed Hopts
  wp_auto
  rw [hstore]))

set_option hygiene false in
local macro "writer_close" small:term : tactic => `(tactic| (
  iunfold auth.authWRxU at HWR
  icases HWR with ⟨⟨Hbe, -⟩, HT, Hfl, #Hev', Hca, #Hs'⟩
  first
  | (ihave HW : W $$ [Hbe HT Htp]; · unfold W; iframe Hbe Hgu HT Htp)
  | (ihave HW : W $$ [Hbe HT]; · unfold W; iframe Hbe Hgu HT)
  ihave Hout := auth.adminOutP_tieRes store (.on γa) hs _ _ _ b0 sc0 b sc Ht $$ [Hfl Hca Hout]
  · iframe; iframe #
  icases apply.adminOutX_applyErrIs (.on γa) _ hs _ _ _ $$ [Hout] with ⟨Hout, #HeI⟩
  · iframe HauthPkg Hout
  ihave Hout := auth.adminOutX_fu γa (auth.tieRes store (.on γa)) hs _ _ _ $small $$ [Hf Hout]
  · iframe))

set_option hygiene false in
local macro "writer_return" : tactic => `(tactic| (
  iapply HΦ
  iframe Htt HeI HW Hro
  iexists (err ≠ GoInterface.nil)
  isplitl [Hkv HPP]
  · iapply apply.mPostF_backend; iframe
  first
  | iframe Hout
  | (rw [hM]; iexists en; iframe Hv Hout)
  iframe Hrn; ipureintro; exact id))

set_option hygiene false in
local macro "writer_reply" C:ident ty:ident freeze:ident : tactic => `(tactic| (
  iunfold auth.respOk at Hresp
  icases Hresp with ⟨%Hnn, Hhdr⟩
  ihave Hrn : ⌜err = GoInterface.nil → resp ≠ null⌝ $$ []
  · ipureintro; exact Hnn.2
  wp_if_destruct
  · -- no response
    ihave #Hro : apply.adminRespRo ($C (GF := GF)) null err $$ []
    · iunfold apply.adminRespRo; ileft; ipureintro; exact ⟨fun he => Hnn.2 he rfl, rfl⟩
    writer_return
  · -- Freeze the response after installing its header.
    icases Hhdr with (%Hn | ⟨%h0, %st0, %sc0, Hh, Hst, Hsc, Huf⟩)
    · exact absurd Hn Hif
    iapply wp_fupd
    iunfold apply.kvOwn at Hkv
    icases Hkv with ⟨⟨%cr, Hsw⟩, Hrest⟩
    wp_apply (apply.applierV3backend.wp_newHeader E Ch p log cr) $$ [Htt Hsw] as %h ⟨Htt, Hsw, %Hhn, Hhf, Hrev, -, -, -, #Hhpb⟩
    · iframe; iframe #
    imod apply.newHdr_freeze h _ _ $$ [Hhf Hrev] with ⟨%hc, #Hhc⟩
    · iframe Hhf Hrev Hhpb; ipureintro; exact Hhn
    imod apply.adminResp_pbMsg $ty resp st0 sc0 _ $$ [Hst Hsc Huf] with #Hrpb
    · iframe
    ipersist Hh
    ihave #Hro : apply.adminRespRo ($C (GF := GF)) resp err $$ []
    · iunfold apply.adminRespRo; iright
      iapply ($freeze resp h hc)
      iframe Hh Hhc Hrpb; ipureintro; exact Hif
    imodintro
    ihave Hkv : apply.kvOwn E log $$ [Hsw Hrest]
    · iunfold apply.kvOwn; iframe Hrest; iexists cr; iexact Hsw
    writer_return))

set_option hygiene false in
local macro "writer_toggle_return" old:term : tactic => `(tactic| (
  iapply HΦ
  iframe Htt HeI HW Hro
  iexists (en = $old)
  isplitl [Hkv HPP]
  · iapply apply.mPostF_backend; iframe
  rw [hM]
  iexists en
  iframe Hv Hout Hrn
  ipureintro; exact id))

set_option hygiene false in
local macro "writer_toggle_reply" C:ident ty:ident freeze:ident old:term : tactic => `(tactic| (
  iapply wp_fupd
  iunfold apply.kvOwn at Hkv
  icases Hkv with ⟨⟨%cr, Hsw⟩, Hrest⟩
  wp_apply (apply.applierV3backend.wp_newHeader E Ch p log cr) $$ [Htt Hsw] as %h ⟨Htt, Hsw, %Hhn, Hhf, Hrev, -, -, -, #Hhpb⟩
  · iframe; iframe #
  ihave Hkv : apply.kvOwn E log $$ [Hsw Hrest]
  · iunfold apply.kvOwn; iframe Hrest; iexists cr; iexact Hsw
  irename «$r0» => Hl
  generalize «$r0_ptr» = l at *
  ihave %Hlnn := typedPointsto_not_null _ _ _ $$ Hl
  -- Freeze the freshly allocated response.
  iStructNamedPrefix Hl "R"
  imod apply.newHdr_freeze h _ _ $$ [Hhf Hrev] with ⟨%hc, #Hhc⟩
  · iframe Hhf Hrev Hhpb; ipureintro; exact Hhn
  imod apply.adminResp_pbMsg $ty l _ _ _ $$ [Rstate RsizeCache RunknownFields] with #Hrpb
  · iframe
  ipersist RHeader
  ihave #Hro : apply.adminRespRo ($C (GF := GF)) l GoInterface.nil $$ []
  · iunfold apply.adminRespRo; iright
    iapply ($freeze l h hc)
    iframe RHeader Hhc Hrpb; ipureintro; exact Hlnn
  imodintro
  ihave Hrn : ⌜GoInterface.nil = GoInterface.nil → l ≠ null⌝ $$ []
  · ipureintro; intro _; exact Hlnn
  writer_toggle_return $old))

theorem apply.applierV3backend.UserAdd.wp_proofWriterAdminCall [HasExt reflectExt]
    (E : apply.AEnv GF) (Ch : apply.KChan GF) (p store : Loc) (opts : ApplierOptions)
    (hstore : opts.AuthStore' = auth.authIface store)
    (R T Wb : IProp GF) (be : go_etcd_io.etcd.server.v3.auth.AuthBackend) (B : mvcc.KBReal)
    (γa : auth.AuthNames) (hs : List auth.AuthState) (name : GoString) (nob : Bool) (final : auth.AuthState)
    (hfinal : ∀ x o, hs.getLast? = some x →
      (apply.AdminReq.userAdd name nob).capRel x o → outState x o = final)
    (log : mvcc.Log) (Pre Q Post : IProp GF) (G : Prop) (need : Bool) :
    let W := iprop((auth.aF go!"be" store ↦{DFrac.own (1 : Qp).half} be ∗ auth.authGetUserOk be (.on γa) T) ∗ T)
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      apply.backendIs E Ch p ∗ structFieldRef applierV3backend go!"options" p ↦□ opts ∗
      auth.authInv store R (.on γa) ∗ □ (apply.bkWTFor E -∗ Wb) ∗
      apply.kvOwn E log ∗ authReal.batchSessionAt be (.on γa) (E.Pk B) E.f T Wb (E.PrB B) (apply.bkRd B) ∗
      Pre ∗ mvcc.api.hookRun (E.Pk B) E.f Pre Q (apply.bkRd B) ∗
      authReal.sessionClose (E.Pk B) Q Post (E.PrB B) final ⊢
      apply.adminCall E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) W
        (fun γa' h => iprop(auth.authOwnFu γa' h ∗ auth.tieRes store (.on γa) h))
        G (some (.userAdd name nob)) need γa hs log Pre Post := by
  intro W
  iintro ⟨#Hpkg, #Hb, #Hopts, #Hinv, #Hconv, Hkv, Hbatch, Hpre, Hrun, Hclose⟩
  writer_start
  icases Hr with ⟨#Hr, #Hsure⟩
  have hok : auth.stepOk (.on γa) hs (auth.stepOf (auth.userAddF name nob)) :=
    auth.stepOk_of_fuel γa hs _ k (auth.stepSmall_userAdd name nob hn) Hfk Hlt
  writer_store
  wp_apply (authReal.userAdd_session auth.authStore.wp_refreshRangePermCache auth.authStore.wp_selectPassword
    zap.wp_String zap.Logger.wp_Info
    store R γa (E.PrB B) final (E.Pk B) E.f T Wb hs Pre Q Post r name nob b0 sc0 be (apply.bkRd B))
    $$ [$HauthPkg $Hinv $Hr $Hsure $Ho $HWR $Hw1 $Hw2 $Hbatch $Hpre $Hrun $Hclose $Hcap]
    as %resp %err ⟨%b, %sc, HPP, HWR, Hresp, Hout⟩
  · ipureintro; exact ⟨hn, (fun x hx => hfinal x _ hx rfl), hok⟩
  writer_close (auth.stepSmall_userAdd name nob hn)
  writer_reply EtcdPb.pbAuthUserAddRespC etcdserverpb.AuthUserAddResponse apply.authUserAddResp_roC

theorem apply.applierV3backend.UserDelete.wp_proofWriterAdminCall [HasExt reflectExt]
    (E : apply.AEnv GF) (Ch : apply.KChan GF) (p store : Loc) (opts : ApplierOptions)
    (hstore : opts.AuthStore' = auth.authIface store)
    (R T Wb : IProp GF) (be : go_etcd_io.etcd.server.v3.auth.AuthBackend) (B : mvcc.KBReal)
    (γa : auth.AuthNames) (hs : List auth.AuthState) (name : GoString) (final : auth.AuthState)
    (hfinal : ∀ x o, hs.getLast? = some x →
      (apply.AdminReq.userDelete name).capRel x o → outState x o = final)
    (log : mvcc.Log) (Pre Q Post : IProp GF) (G : Prop) (need : Bool) :
    let W := iprop(
      ((auth.aF go!"be" store ↦{DFrac.own (1 : Qp).half} be ∗ auth.authGetUserOk be (.on γa) T) ∗ T) ∗
      auth.tpAdmin store (.on γa))
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      apply.backendIs E Ch p ∗ structFieldRef applierV3backend go!"options" p ↦□ opts ∗
      auth.authInv store R (.on γa) ∗ □ (apply.bkWTFor E -∗ Wb) ∗
      apply.kvOwn E log ∗ authReal.batchSessionAt be (.on γa) (E.Pk B) E.f T Wb (E.PrB B) (apply.bkRd B) ∗
      Pre ∗ mvcc.api.hookRun (E.Pk B) E.f Pre Q (apply.bkRd B) ∗
      authReal.sessionClose (E.Pk B) Q Post (E.PrB B) final ⊢
      apply.adminCall E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) W
        (fun γa' h => iprop(auth.authOwnFu γa' h ∗ auth.tieRes store (.on γa) h))
        G (some (.userDelete name)) need γa hs log Pre Post := by
  intro W
  iintro ⟨#Hpkg, #Hb, #Hopts, #Hinv, #Hconv, Hkv, Hbatch, Hpre, Hrun, Hclose⟩
  writer_start
  icases HW with ⟨HW, Htp⟩
  ihave #Hcap := auth.capNextM_ownFlag_at (.on γa) hs _ b0
    (fun _ _ s hl => ((Ht s hl).1).symm) $$ Hcap
  have hok : ∀ en : Bool, auth.stepOk (.on γa) hs (auth.stepOf (auth.userDeleteF en name)) :=
    fun en => auth.stepOk_of_fuel γa hs _ k (auth.stepSmall_userDelete en name) Hfk Hlt
  writer_store
  wp_apply (authReal.userDelete_session auth.authStore.wp_refreshRangePermCache
    zap.wp_String zap.wp_Strings zap.Logger.wp_Error zap.Logger.wp_Info
    store R γa (E.PrB B) final (E.Pk B) E.f T Wb hs Pre Q Post r name b0 sc0 be (apply.bkRd B))
    $$ [$HauthPkg $Hinv $Hr $Ho $HWR $Hw1 $Hw2 $Htp $Hbatch $Hpre $Hrun $Hclose $Hcap]
    as %resp %err ⟨%b, %sc, Htp, HPP, HWR, Hresp, %en, %Hen, #Hv, Hout⟩
  · ipureintro; exact ⟨(fun x hx => hfinal x _ hx (by rw [(Ht x hx).1]; rfl)), hok⟩
  writer_close (auth.stepSmall_userDelete en name)
  ihave Hout := apply.adminOutX_rel (.on γa) _ hs _
    (apply.flagR (.on γa) en (auth.stepOf (auth.userDeleteF en name))) _ _
    (fun s o hl hR => ⟨fun _ _ => by subst Hen; exact ((Ht s hl).1).symm, hR⟩) $$ Hout
  writer_reply EtcdPb.pbAuthUserDeleteRespC etcdserverpb.AuthUserDeleteResponse apply.authUserDeleteResp_roC

theorem apply.applierV3backend.UserChangePassword.wp_proofWriterAdminCall [HasExt reflectExt]
    (E : apply.AEnv GF) (Ch : apply.KChan GF) (p store : Loc) (opts : ApplierOptions)
    (hstore : opts.AuthStore' = auth.authIface store)
    (R T Wb : IProp GF) (be : go_etcd_io.etcd.server.v3.auth.AuthBackend) (B : mvcc.KBReal)
    (γa : auth.AuthNames) (hs : List auth.AuthState) (name pw hpw : GoString) (final : auth.AuthState)
    (hfinal : ∀ x o, hs.getLast? = some x →
      (apply.AdminReq.userChangePassword name pw hpw).capRel x o → outState x o = final)
    (log : mvcc.Log) (Pre Q Post : IProp GF) (G : Prop) (need : Bool) :
    let W := iprop(
      ((auth.aF go!"be" store ↦{DFrac.own (1 : Qp).half} be ∗ auth.authGetUserOk be (.on γa) T) ∗ T) ∗
      auth.tpAdmin store (.on γa))
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      apply.backendIs E Ch p ∗ structFieldRef applierV3backend go!"options" p ↦□ opts ∗
      auth.authInv store R (.on γa) ∗ □ (apply.bkWTFor E -∗ Wb) ∗
      apply.kvOwn E log ∗ authReal.batchSessionAt be (.on γa) (E.Pk B) E.f T Wb (E.PrB B) (apply.bkRd B) ∗
      Pre ∗ mvcc.api.hookRun (E.Pk B) E.f Pre Q (apply.bkRd B) ∗
      authReal.sessionClose (E.Pk B) Q Post (E.PrB B) final ⊢
      apply.adminCall E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) W
        (fun γa' h => iprop(auth.authOwnFu γa' h ∗ auth.tieRes store (.on γa) h))
        G (some (.userChangePassword name pw hpw)) need γa hs log Pre Post := by
  intro W
  iintro ⟨#Hpkg, #Hb, #Hopts, #Hinv, #Hconv, Hkv, Hbatch, Hpre, Hrun, Hclose⟩
  writer_start
  icases HW with ⟨HW, Htp⟩
  have hkeys : auth.userKeysOk (.on γa) hs := by
    intro s hl n hn
    exact (auth.fuelOk_last γa hs k s Hfk hl).2.names n hn
  have hok : auth.stepOk (.on γa) hs (auth.stepOf (auth.userChangePasswordF name (auth.selectPwOk pw hpw) (auth.selectPwBytes pw hpw))) :=
    auth.stepOk_of_fuel γa hs _ k (auth.stepSmall_userChangePassword name (auth.selectPwOk pw hpw) (auth.selectPwBytes pw hpw)) Hfk Hlt
  writer_store
  wp_apply (authReal.userChangePassword_session auth.authStore.wp_refreshRangePermCache auth.authStore.wp_selectPassword
    zap.wp_String zap.wp_Strings zap.Logger.wp_Info
    store R γa (E.PrB B) final (E.Pk B) E.f T Wb hs Pre Q Post r name pw hpw b0 sc0 be (apply.bkRd B))
    $$ [$HauthPkg $Hinv $Hr $Ho $HWR $Hw1 $Hw2 $Htp $Hbatch $Hpre $Hrun $Hclose $Hcap]
    as %resp %err ⟨%b, %sc, Htp, HPP, HWR, Hresp, Hout⟩
  · ipureintro; exact ⟨hkeys, (fun x hx => hfinal x _ hx rfl), hok⟩
  writer_close (auth.stepSmall_userChangePassword name (auth.selectPwOk pw hpw) (auth.selectPwBytes pw hpw))
  writer_reply EtcdPb.pbAuthUserChangePasswordRespC etcdserverpb.AuthUserChangePasswordResponse apply.authUserChangePasswordResp_roC

theorem apply.applierV3backend.UserGrantRole.wp_proofWriterAdminCall [HasExt reflectExt]
    (E : apply.AEnv GF) (Ch : apply.KChan GF) (p store : Loc) (opts : ApplierOptions)
    (hstore : opts.AuthStore' = auth.authIface store)
    (R T Wb : IProp GF) (be : go_etcd_io.etcd.server.v3.auth.AuthBackend) (B : mvcc.KBReal)
    (γa : auth.AuthNames) (hs : List auth.AuthState) (user role : GoString) (final : auth.AuthState)
    (hfinal : ∀ x o, hs.getLast? = some x →
      (apply.AdminReq.userGrantRole user role).capRel x o → outState x o = final)
    (log : mvcc.Log) (Pre Q Post : IProp GF) (G : Prop) (need : Bool) :
    let W := iprop((auth.aF go!"be" store ↦{DFrac.own (1 : Qp).half} be ∗ auth.authGetUserOk be (.on γa) T) ∗ T)
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      apply.backendIs E Ch p ∗ structFieldRef applierV3backend go!"options" p ↦□ opts ∗
      auth.authInv store R (.on γa) ∗ □ (apply.bkWTFor E -∗ Wb) ∗
      apply.kvOwn E log ∗ authReal.batchSessionAt be (.on γa) (E.Pk B) E.f T Wb (E.PrB B) (apply.bkRd B) ∗
      Pre ∗ mvcc.api.hookRun (E.Pk B) E.f Pre Q (apply.bkRd B) ∗
      authReal.sessionClose (E.Pk B) Q Post (E.PrB B) final ⊢
      apply.adminCall E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) W
        (fun γa' h => iprop(auth.authOwnFu γa' h ∗ auth.tieRes store (.on γa) h))
        G (some (.userGrantRole user role)) need γa hs log Pre Post := by
  intro W
  iintro ⟨#Hpkg, #Hb, #Hopts, #Hinv, #Hconv, Hkv, Hbatch, Hpre, Hrun, Hclose⟩
  writer_start
  have hkeys : auth.userKeysOk (.on γa) hs := by
    intro s hl n hn
    exact (auth.fuelOk_last γa hs k s Hfk hl).2.names n hn
  have hok : auth.stepOk (.on γa) hs (auth.userGrantRoleR user role) :=
    auth.stepOk_of_fuel γa hs _ k (auth.stepSmall_userGrantRole user role hn) Hfk Hlt
  have hroles : ∀ (sta : auth.AuthState) (u : auth.User), auth.histLast (.on γa) hs sta →
      sta.users !! user = some u → u.length < 2 ^ 62 := by
    intro sta u hl hu
    obtain ⟨h1, h2⟩ := auth.fuelOk_last γa hs k sta Hfk hl
    have := h2.roles user u hu
    omega
  writer_store
  wp_apply (authReal.userGrantRole_session auth.authStore.wp_refreshRangePermCache
    zap.wp_String zap.wp_Strings zap.Logger.wp_Warn zap.Logger.wp_Info
    store R γa (E.PrB B) final (E.Pk B) E.f T Wb hs Pre Q Post r user role b0 sc0 be (apply.bkRd B))
    $$ [$HauthPkg $Hinv $Hr $Ho $HWR $Hw1 $Hw2 $Hbatch $Hpre $Hrun $Hclose $Hcap]
    as %resp %err ⟨%b, %sc, HPP, HWR, Hresp, Hout⟩
  · ipureintro; exact ⟨hkeys, hfinal, hroles, hok⟩
  writer_close (auth.stepSmall_userGrantRole user role hn)
  writer_reply EtcdPb.pbAuthUserGrantRoleRespC etcdserverpb.AuthUserGrantRoleResponse apply.authUserGrantRoleResp_roC

theorem apply.applierV3backend.UserRevokeRole.wp_proofWriterAdminCall [HasExt reflectExt]
    (E : apply.AEnv GF) (Ch : apply.KChan GF) (p store : Loc) (opts : ApplierOptions)
    (hstore : opts.AuthStore' = auth.authIface store)
    (R T Wb : IProp GF) (be : go_etcd_io.etcd.server.v3.auth.AuthBackend) (B : mvcc.KBReal)
    (γa : auth.AuthNames) (hs : List auth.AuthState) (name role : GoString) (final : auth.AuthState)
    (hfinal : ∀ x o, hs.getLast? = some x →
      (apply.AdminReq.userRevokeRole name role).capRel x o → outState x o = final)
    (log : mvcc.Log) (Pre Q Post : IProp GF) (G : Prop) (need : Bool) :
    let W := iprop((auth.aF go!"be" store ↦{DFrac.own (1 : Qp).half} be ∗ auth.authGetUserOk be (.on γa) T) ∗ T)
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      apply.backendIs E Ch p ∗ structFieldRef applierV3backend go!"options" p ↦□ opts ∗
      auth.authInv store R (.on γa) ∗ □ (apply.bkWTFor E -∗ Wb) ∗
      apply.kvOwn E log ∗ authReal.batchSessionAt be (.on γa) (E.Pk B) E.f T Wb (E.PrB B) (apply.bkRd B) ∗
      Pre ∗ mvcc.api.hookRun (E.Pk B) E.f Pre Q (apply.bkRd B) ∗
      authReal.sessionClose (E.Pk B) Q Post (E.PrB B) final ⊢
      apply.adminCall E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) W
        (fun γa' h => iprop(auth.authOwnFu γa' h ∗ auth.tieRes store (.on γa) h))
        G (some (.userRevokeRole name role)) need γa hs log Pre Post := by
  intro W
  iintro ⟨#Hpkg, #Hb, #Hopts, #Hinv, #Hconv, Hkv, Hbatch, Hpre, Hrun, Hclose⟩
  writer_start
  ihave #Hcap := auth.capNextM_ownFlag_at (.on γa) hs _ b0
    (fun _ _ s hl => ((Ht s hl).1).symm) $$ Hcap
  have hkeys : auth.userKeysOk (.on γa) hs := by
    intro s hl n hn
    exact (auth.fuelOk_last γa hs k s Hfk hl).2.names n hn
  have hok : ∀ en : Bool,
      auth.stepOk (.on γa) hs (auth.stepOf (auth.userRevokeRoleF en name role)) :=
    fun en => auth.stepOk_of_fuel γa hs _ k (auth.stepSmall_userRevokeRole en name role)
      Hfk Hlt
  writer_store
  wp_apply (authReal.userRevokeRole_session auth.authStore.wp_refreshRangePermCache
    zap.wp_String zap.wp_Strings zap.Logger.wp_Error zap.Logger.wp_Info
    store R γa (E.PrB B) final (E.Pk B) E.f T Wb hs Pre Q Post r name role b0 sc0 be (apply.bkRd B))
    $$ [$HauthPkg $Hinv $Hr $Ho $HWR $Hw1 $Hw2 $Hbatch $Hpre $Hrun $Hclose $Hcap]
    as %resp %err ⟨%b, %sc, HPP, HWR, Hresp, %en, %Hen, #Hv, Hout⟩
  · ipureintro; exact ⟨hkeys, (fun x hx => hfinal x _ hx (by rw [(Ht x hx).1]; rfl)), hok⟩
  writer_close (auth.stepSmall_userRevokeRole en name role)
  ihave Hout := apply.adminOutX_rel (.on γa) _ hs _
    (apply.flagR (.on γa) en (auth.stepOf (auth.userRevokeRoleF en name role))) _ _
    (fun s o hl hR => ⟨fun _ _ => by subst Hen; exact ((Ht s hl).1).symm, hR⟩) $$ Hout
  writer_reply EtcdPb.pbAuthUserRevokeRoleRespC etcdserverpb.AuthUserRevokeRoleResponse apply.authUserRevokeRoleResp_roC

theorem apply.applierV3backend.RoleGrantPermission.wp_proofWriterAdminCall [HasExt reflectExt]
    (E : apply.AEnv GF) (Ch : apply.KChan GF) (p store : Loc) (opts : ApplierOptions)
    (hstore : opts.AuthStore' = auth.authIface store)
    (R T Wb : IProp GF) (be : go_etcd_io.etcd.server.v3.auth.AuthBackend) (B : mvcc.KBReal)
    (γa : auth.AuthNames) (hs : List auth.AuthState) (name : GoString) (w : Option auth.PermW) (final : auth.AuthState)
    (hfinal : ∀ x o, hs.getLast? = some x →
      (apply.AdminReq.roleGrantPermission name w).capRel x o → outState x o = final)
    (log : mvcc.Log) (Pre Q Post : IProp GF) (G : Prop) (need : Bool) :
    let W := iprop((auth.aF go!"be" store ↦{DFrac.own (1 : Qp).half} be ∗ auth.authGetUserOk be (.on γa) T) ∗ T)
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      apply.backendIs E Ch p ∗ structFieldRef applierV3backend go!"options" p ↦□ opts ∗
      auth.authInv store R (.on γa) ∗ □ (apply.bkWTFor E -∗ Wb) ∗
      apply.kvOwn E log ∗ authReal.batchSessionAt be (.on γa) (E.Pk B) E.f T Wb (E.PrB B) (apply.bkRd B) ∗
      Pre ∗ mvcc.api.hookRun (E.Pk B) E.f Pre Q (apply.bkRd B) ∗
      authReal.sessionClose (E.Pk B) Q Post (E.PrB B) final ⊢
      apply.adminCall E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) W
        (fun γa' h => iprop(auth.authOwnFu γa' h ∗ auth.tieRes store (.on γa) h))
        G (some (.roleGrantPermission name w)) need γa hs log Pre Post := by
  intro W
  iintro ⟨#Hpkg, #Hb, #Hopts, #Hinv, #Hconv, Hkv, Hbatch, Hpre, Hrun, Hclose⟩
  writer_start
  have hkeys : auth.roleKeysOk (.on γa) hs := by
    intro s hl r hr
    exact (auth.fuelOk_last γa hs k s Hfk hl).2.roleNames r hr
  have hok : auth.stepOk (.on γa) hs (auth.roleGrantPermissionR name w) :=
    auth.stepOk_of_fuel γa hs _ k (auth.stepSmall_roleGrantPermission name w) Hfk Hlt
  writer_store
  wp_apply (authReal.roleGrantPermission_session auth.authStore.wp_refreshRangePermCache auth.wp_isValidPermissionRange
    zap.wp_String zap.wp_ByteString zap.Logger.wp_Info
    store R γa (E.PrB B) final (E.Pk B) E.f T Wb hs Pre Q Post r name w b0 sc0 be (apply.bkRd B))
    $$ [$HauthPkg $Hinv $Hr $Ho $HWR $Hw1 $Hw2 $Hbatch $Hpre $Hrun $Hclose $Hcap]
    as %resp %err ⟨%b, %sc, HPP, HWR, Hresp, Hout⟩
  · ipureintro; exact ⟨hkeys, hfinal, hok⟩
  writer_close (auth.stepSmall_roleGrantPermission name w)
  writer_reply EtcdPb.pbAuthRoleGrantPermissionRespC etcdserverpb.AuthRoleGrantPermissionResponse apply.authRoleGrantPermissionResp_roC

theorem apply.applierV3backend.RoleRevokePermission.wp_proofWriterAdminCall [HasExt reflectExt]
    (E : apply.AEnv GF) (Ch : apply.KChan GF) (p store : Loc) (opts : ApplierOptions)
    (hstore : opts.AuthStore' = auth.authIface store)
    (R T Wb : IProp GF) (be : go_etcd_io.etcd.server.v3.auth.AuthBackend) (B : mvcc.KBReal)
    (γa : auth.AuthNames) (hs : List auth.AuthState) (role key rangeEnd : GoString) (final : auth.AuthState)
    (hfinal : ∀ x o, hs.getLast? = some x →
      (apply.AdminReq.roleRevokePermission role key rangeEnd).capRel x o → outState x o = final)
    (log : mvcc.Log) (Pre Q Post : IProp GF) (G : Prop) (need : Bool) :
    let W := iprop((auth.aF go!"be" store ↦{DFrac.own (1 : Qp).half} be ∗ auth.authGetUserOk be (.on γa) T) ∗ T)
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      apply.backendIs E Ch p ∗ structFieldRef applierV3backend go!"options" p ↦□ opts ∗
      auth.authInv store R (.on γa) ∗ □ (apply.bkWTFor E -∗ Wb) ∗
      apply.kvOwn E log ∗ authReal.batchSessionAt be (.on γa) (E.Pk B) E.f T Wb (E.PrB B) (apply.bkRd B) ∗
      Pre ∗ mvcc.api.hookRun (E.Pk B) E.f Pre Q (apply.bkRd B) ∗
      authReal.sessionClose (E.Pk B) Q Post (E.PrB B) final ⊢
      apply.adminCall E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) W
        (fun γa' h => iprop(auth.authOwnFu γa' h ∗ auth.tieRes store (.on γa) h))
        G (some (.roleRevokePermission role key rangeEnd)) need γa hs log Pre Post := by
  intro W
  iintro ⟨#Hpkg, #Hb, #Hopts, #Hinv, #Hconv, Hkv, Hbatch, Hpre, Hrun, Hclose⟩
  writer_start
  have hkeys : auth.roleKeysOk (.on γa) hs := by
    intro s hl r hr
    exact (auth.fuelOk_last γa hs k s Hfk hl).2.roleNames r hr
  have hok : auth.stepOk (.on γa) hs (auth.roleRevokePermissionR role key rangeEnd) :=
    auth.stepOk_of_fuel γa hs _ k (auth.stepSmall_roleRevokePermission role key rangeEnd)
      Hfk Hlt
  writer_store
  wp_apply (authReal.roleRevokePermission_session auth.authStore.wp_refreshRangePermCache
    zap.wp_String zap.Logger.wp_Info
    store R γa (E.PrB B) final (E.Pk B) E.f T Wb hs Pre Q Post r role key rangeEnd b0 sc0 be (apply.bkRd B))
    $$ [$HauthPkg $Hinv $Hr $Ho $HWR $Hw1 $Hw2 $Hbatch $Hpre $Hrun $Hclose $Hcap]
    as %resp %err ⟨%b, %sc, HPP, HWR, Hresp, Hout⟩
  · ipureintro; exact ⟨hkeys, hfinal, hok⟩
  writer_close (auth.stepSmall_roleRevokePermission role key rangeEnd)
  writer_reply EtcdPb.pbAuthRoleRevokePermissionRespC etcdserverpb.AuthRoleRevokePermissionResponse apply.authRoleRevokePermissionResp_roC

theorem apply.applierV3backend.RoleDelete.wp_proofWriterAdminCall [HasExt reflectExt]
    (E : apply.AEnv GF) (Ch : apply.KChan GF) (p store : Loc) (opts : ApplierOptions)
    (hstore : opts.AuthStore' = auth.authIface store)
    (R T Wb : IProp GF) (be : go_etcd_io.etcd.server.v3.auth.AuthBackend) (B : mvcc.KBReal)
    (γa : auth.AuthNames) (hs : List auth.AuthState) (role : GoString) (final : auth.AuthState)
    (hfinal : ∀ x o, hs.getLast? = some x →
      (apply.AdminReq.roleDelete role).capRel x o → outState x o = final)
    (log : mvcc.Log) (Pre Q Post : IProp GF) (G : Prop) (need : Bool) :
    let W := iprop((auth.aF go!"be" store ↦{DFrac.own (1 : Qp).half} be ∗ auth.authGetUserOk be (.on γa) T) ∗ T)
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      apply.backendIs E Ch p ∗ structFieldRef applierV3backend go!"options" p ↦□ opts ∗
      auth.authInv store R (.on γa) ∗ □ (apply.bkWTFor E -∗ Wb) ∗
      apply.kvOwn E log ∗ authReal.batchSessionAt be (.on γa) (E.Pk B) E.f T Wb (E.PrB B) (apply.bkRd B) ∗
      Pre ∗ mvcc.api.hookRun (E.Pk B) E.f Pre Q (apply.bkRd B) ∗
      authReal.sessionClose (E.Pk B) Q Post (E.PrB B) final ⊢
      apply.adminCall E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) W
        (fun γa' h => iprop(auth.authOwnFu γa' h ∗ auth.tieRes store (.on γa) h))
        G (some (.roleDelete role)) need γa hs log Pre Post := by
  intro W
  iintro ⟨#Hpkg, #Hb, #Hopts, #Hinv, #Hconv, Hkv, Hbatch, Hpre, Hrun, Hclose⟩
  writer_start
  ihave #Hcap := auth.capNextM_ownFlag_at (.on γa) hs _ b0
    (fun _ _ s hl => ((Ht s hl).1).symm) $$ Hcap
  have hok : ∀ en : Bool, auth.stepOk (.on γa) hs (auth.stepOf (auth.roleDeleteF en role)) :=
    fun en => auth.stepOk_of_fuel γa hs _ k (auth.stepSmall_roleDelete en role) Hfk Hlt
  have hnames : ∀ s : auth.AuthState, auth.histLast (.on γa) hs s →
      ∀ n : GoString, (s.users !! n).isSome → n.length ≤ backend.maxKeySize := by
    intro s hl n hn
    exact (auth.fuelOk_last γa hs k s Hfk hl).2.names n hn
  writer_store
  wp_apply (authReal.roleDelete_session auth.authStore.wp_refreshRangePermCache
    zap.wp_String zap.Logger.wp_Error zap.Logger.wp_Info
    store R γa (E.PrB B) final (E.Pk B) E.f T Wb hs Pre Q Post r role b0 sc0 be (apply.bkRd B))
    $$ [$HauthPkg $Hinv $Hr $Ho $HWR $Hw1 $Hw2 $Hbatch $Hpre $Hrun $Hclose $Hcap]
    as %resp %err ⟨%b, %sc, HPP, HWR, Hresp, %en, %Hen, #Hv, Hout⟩
  · ipureintro; exact ⟨(fun x hx => hfinal x _ hx (by rw [(Ht x hx).1]; rfl)), hok, hnames⟩
  writer_close (auth.stepSmall_roleDelete en role)
  ihave Hout := apply.adminOutX_rel (.on γa) _ hs _
    (apply.flagR (.on γa) en (auth.stepOf (auth.roleDeleteF en role))) _ _
    (fun s o hl hR => ⟨fun _ _ => by subst Hen; exact ((Ht s hl).1).symm, hR⟩) $$ Hout
  writer_reply EtcdPb.pbAuthRoleDeleteRespC etcdserverpb.AuthRoleDeleteResponse apply.authRoleDeleteResp_roC

theorem apply.applierV3backend.AuthEnable.wp_proofWriterAdminCall [HasExt reflectExt]
    (E : apply.AEnv GF) (Ch : apply.KChan GF) (p store : Loc) (opts : ApplierOptions)
    (hstore : opts.AuthStore' = auth.authIface store)
    (R T Wb : IProp GF) (be : go_etcd_io.etcd.server.v3.auth.AuthBackend) (B : mvcc.KBReal)
    (γa : auth.AuthNames) (hs : List auth.AuthState) (final : auth.AuthState)
    (hfinal : ∀ x o, hs.getLast? = some x →
      (apply.AdminReq.authEnable).capRel x o → outState x o = final)
    (log : mvcc.Log) (Pre Q Post : IProp GF) (G : Prop) (need : Bool) :
    let W := iprop(
      ((auth.aF go!"be" store ↦{DFrac.own (1 : Qp).half} be ∗ auth.authGetUserOk be (.on γa) T) ∗ T) ∗
      auth.tpAdmin store (.on γa))
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      apply.backendIs E Ch p ∗ structFieldRef applierV3backend go!"options" p ↦□ opts ∗
      auth.authInv store R (.on γa) ∗ □ (apply.bkWTFor E -∗ Wb) ∗
      apply.kvOwn E log ∗ authReal.batchSessionAt be (.on γa) (E.Pk B) E.f T Wb (E.PrB B) (apply.bkRd B) ∗
      auth.forceCommitAt be T Wb ∗ Pre ∗ mvcc.api.hookRun (E.Pk B) E.f Pre Q (apply.bkRd B) ∗
      authReal.sessionClose (E.Pk B) Q Post (E.PrB B) final ⊢
      apply.adminCall E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) W
        (fun γa' h => iprop(auth.authOwnFu γa' h ∗ auth.tieRes store (.on γa) h))
        G (some (.authEnable)) need γa hs log Pre Post := by
  intro W
  iintro ⟨#Hpkg, #Hb, #Hopts, #Hinv, #Hconv, Hkv, Hbatch, Hforce, Hpre, Hrun, Hclose⟩
  writer_start
  icases HW with ⟨HW, Htp⟩
  ihave Hw3 := Hconv $$ Hw3
  ihave #Hcap := auth.capNextM_authEnableOwn_at (.on γa) hs b0
    (fun _ _ s hl => ((Ht s hl).1).symm) $$ Hcap
  have hok : ∀ en : Bool, auth.stepOk (.on γa) hs (auth.stepOf (auth.authEnableF en)) :=
    fun en => auth.stepOk_of_fuel γa hs _ k (auth.stepSmall_authEnable en) Hfk Hlt
  writer_store
  wp_apply (authReal.authEnable_session auth.authStore.wp_refreshRangePermCache auth.authStore.wp_setRevision
    auth.wp_hasRootRole zap.Logger.wp_Info
    store R γa (E.PrB B) final (E.Pk B) E.f T Wb hs Pre Q Post b0 sc0 be (apply.bkRd B))
    $$ [$HauthPkg $Hinv $Ho $HWR $Hw1 $Hw2 $Hw3 $Htp $Hforce $Hbatch $Hpre $Hrun $Hclose $Hcap]
    as %err ⟨%b, %sc, Htp, HWR, %en, %Hen, HPP, #Hv, Hout⟩
  · ipureintro; exact ⟨rfl, (fun x hx => hfinal x _ hx (by rw [(Ht x hx).1]; rfl)), hok⟩
  writer_close (auth.stepSmall_authEnable en)
  ihave Hout := apply.adminOutX_rel (.on γa) _ hs _
    (apply.authEnableR (.on γa) en) _ _
    (fun s o hl hR => ⟨fun _ _ => by subst Hen; exact ((Ht s hl).1).symm, hR⟩) $$ Hout
  rcases err with ei | _
  · -- the store's error
    wp_auto
    ihave Hrn : ⌜GoInterface.ok ei = GoInterface.nil → (null : Loc) ≠ null⌝ $$ []
    · ipureintro; intro h; cases h
    ihave #Hro : apply.adminRespRo (EtcdPb.pbAuthEnableRespC (GF := GF)) null (GoInterface.ok ei) $$ []
    · iunfold apply.adminRespRo; ileft; ipureintro; exact ⟨fun h => (by cases h), rfl⟩
    writer_toggle_return true
  · wp_auto
    writer_toggle_reply EtcdPb.pbAuthEnableRespC etcdserverpb.AuthEnableResponse apply.authEnableResp_roC true

theorem apply.applierV3backend.AuthDisable.wp_proofWriterAdminCall [HasExt reflectExt]
    (E : apply.AEnv GF) (Ch : apply.KChan GF) (p store : Loc) (opts : ApplierOptions)
    (hstore : opts.AuthStore' = auth.authIface store)
    (R T Wb : IProp GF) (be : go_etcd_io.etcd.server.v3.auth.AuthBackend) (B : mvcc.KBReal)
    (γa : auth.AuthNames) (hs : List auth.AuthState) (final : auth.AuthState)
    (hfinal : ∀ x o, hs.getLast? = some x →
      (apply.AdminReq.authDisable).capRel x o → outState x o = final)
    (log : mvcc.Log) (Pre Q Post : IProp GF) (G : Prop) (need : Bool) :
    let W := iprop(
      ((auth.aF go!"be" store ↦{DFrac.own (1 : Qp).half} be ∗ auth.authGetUserOk be (.on γa) T) ∗ T) ∗
      auth.tpAdmin store (.on γa))
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      apply.backendIs E Ch p ∗ structFieldRef applierV3backend go!"options" p ↦□ opts ∗
      auth.authInv store R (.on γa) ∗ □ (apply.bkWTFor E -∗ Wb) ∗
      apply.kvOwn E log ∗ authReal.batchSessionAt be (.on γa) (E.Pk B) E.f T Wb (E.PrB B) (apply.bkRd B) ∗
      auth.forceCommitAt be T Wb ∗ Pre ∗ mvcc.api.hookRun (E.Pk B) E.f Pre Q (apply.bkRd B) ∗
      authReal.sessionClose (E.Pk B) Q Post (E.PrB B) final ⊢
      apply.adminCall E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) W
        (fun γa' h => iprop(auth.authOwnFu γa' h ∗ auth.tieRes store (.on γa) h))
        G (some (.authDisable)) need γa hs log Pre Post := by
  intro W
  iintro ⟨#Hpkg, #Hb, #Hopts, #Hinv, #Hconv, Hkv, Hbatch, Hforce, Hpre, Hrun, Hclose⟩
  writer_start
  icases HW with ⟨HW, Htp⟩
  ihave Hw3 := Hconv $$ Hw3
  ihave #Hcap := auth.capNextM_ownFlag_at (.on γa) hs _ b0
    (fun _ _ s hl => ((Ht s hl).1).symm) $$ Hcap
  have hok : ∀ en : Bool, auth.stepOk (.on γa) hs (auth.stepOf (auth.authDisableF en)) :=
    fun en => auth.stepOk_of_fuel γa hs _ k (auth.stepSmall_authDisable en) Hfk Hlt
  writer_store
  wp_apply (authReal.authDisable_session zap.Logger.wp_Info
    store R γa (E.PrB B) final (E.Pk B) E.f T Wb hs Pre Q Post b0 sc0 be (apply.bkRd B))
    $$ [$HauthPkg $Hinv $Ho $HWR $Hw1 $Hw2 $Hw3 $Htp $Hforce $Hbatch $Hpre $Hrun $Hclose $Hcap]
    as ⟨%b, %sc, Htp, HWR, %en, %Hen, HPP, #Hv, Hout⟩
  · ipureintro; exact ⟨(fun x hx => hfinal x _ hx (by rw [(Ht x hx).1]; rfl)), hok⟩
  writer_close (auth.stepSmall_authDisable en)
  ihave Hout := apply.adminOutX_rel (.on γa) _ hs _
    (apply.flagR (.on γa) en (auth.stepOf (auth.authDisableF en))) _ _
    (fun s o hl hR => ⟨fun _ _ => by subst Hen; exact ((Ht s hl).1).symm, hR⟩) $$ Hout
  writer_toggle_reply EtcdPb.pbAuthDisableRespC etcdserverpb.AuthDisableResponse apply.authDisableResp_roC false

end Perennial.EtcdGrove.etcd_dist.Skel
