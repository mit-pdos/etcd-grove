module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthRoleAddSessionLinked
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
    [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]
    [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]

private theorem apply.applierV3backend.RoleAdd.wp_proofBackend [HasExt reflectExt]
    (E : apply.AEnv GF) (Ch : apply.KChan GF) (p store : Loc) (opts : ApplierOptions)
    (hstore : opts.AuthStore' = auth.authIface store)
    (R T Wb : IProp GF) (be : go_etcd_io.etcd.server.v3.auth.AuthBackend) (B : mvcc.KBReal)
    (γa : auth.AuthNames) (hs : List auth.AuthState) (name : GoString) (final : auth.AuthState)
    (hfinal : ∀ x, hs.getLast? = some x → outState x (auth.roleAddF name x) = final)
    (log : mvcc.Log) (Pre Q Post : IProp GF)
    (r : Loc) (hb : receiptBound GF ≤ 2 ^ 48) (hn : name.length ≤ backend.maxKeySize) :
    let W := iprop((auth.aF go!"be" store ↦{DFrac.own (1 : Qp).half} be ∗ auth.authGetUserOk be (.on γa) T) ∗ T)
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      apply.backendIs E Ch p ∗ structFieldRef applierV3backend go!"options" p ↦□ opts ∗
      auth.authInv store R (.on γa) ∗
      auth.roleAddReqIs r name ∗ auth.authOwnFu γa hs ∗ auth.tieRes store (.on γa) hs ∗
      ⧗ 1 ∗ W ∗ Wb ∗ Wb ∗ auth.capNextM (.on γa) hs (auth.stepOf (auth.roleAddF name)) ∗
      apply.applyTok E ∗
      apply.kvOwn E log ∗ authReal.batchSessionAt be (.on γa) (E.Pk B) E.f T Wb (E.PrB B) (apply.bkRd B) ∗
      Pre ∗ mvcc.api.hookRun (E.Pk B) E.f Pre Q (apply.bkRd B) ∗
      authReal.sessionClose (E.Pk B) Q Post (E.PrB B) final }}
      (App (Val (p @!! go.GoType.PointerType applierV3backend.ty @!! go!"RoleAdd")) (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
      apply.applyTok E ∗
      apply.mPostF E .backend (interface.mkOk (go.GoType.PointerType applierV3backend.ty) #p) log Pre Post (err ≠ GoInterface.nil) ∗
      applyErrIs err ∗ W ∗
      auth.adminOutX (.on γa) (fun h => iprop(auth.authOwnFu γa h ∗ auth.tieRes store (.on γa) h))
        hs (auth.stepOf (auth.roleAddF name)) auth.noExtra err ∗
      ⌜err = GoInterface.nil → resp ≠ null⌝ ∗
      apply.adminRespRo EtcdPb.pbAuthRoleAddRespC resp err }} := by
  intro W
  wp_start as ⟨#Hb, #Hopts, #Hinv, #Hr, HOF, HX, Hrc, HW, Hw1, Hw2, #Hcap, Htt, Hkv, Hbatch, Hpre, Hrun, Hclose⟩
  iunfold auth.authOwnFu at HOF
  icases HOF with ⟨Ho, Hf⟩
  ihave Hf := auth.authFuel_charge hs $$ [Hf Hrc]
  · iframe
  icases auth.authFuelT_fuel hs hb $$ Hf with ⟨Hf, %Hk⟩
  obtain ⟨k, Hfk, Hlt⟩ := Hk
  have hok : auth.stepOk (.on γa) hs (auth.stepOf (auth.roleAddF name)) :=
    auth.stepOk_of_fuel γa hs _ k (auth.stepSmall_roleAdd name hn) Hfk Hlt
  iunfold auth.tieRes at HX
  icases HX with ⟨%b0, %sc0, Hfl, #Hev, Hca, #Hs, %Ht⟩
  icases HW with ⟨⟨Hbe, #Hgu⟩, HT⟩
  ihave HWR : auth.authWRxU store (.on γa) T b0 sc0 be $$ [Hbe HT Hfl Hca]
  · iunfold auth.authWRxU; iframe; iframe #
  ihave #HauthPkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth $$ []
  · iPkgInit
  iStructNamed Hopts
  wp_auto
  rw [hstore]
  wp_apply (authReal.roleAdd_session apply.zap.wp_String apply.zap.Logger.wp_Info
    store R γa (E.PrB B) final (E.Pk B) E.f T Wb hs Pre Q Post r name b0 sc0 be (apply.bkRd B))
    $$ [$HauthPkg $Hinv $Hr $Ho $HWR $Hw1 $Hw2 $Hbatch $Hpre $Hrun $Hclose $Hcap]
    as %resp %err ⟨%b, %sc, HPP, HWR, Hresp, Hout⟩
  · isplitr
    · ipureintro; exact hn
    isplitr
    · ipureintro; exact hfinal
    ipureintro; exact hok
  iunfold auth.authWRxU at HWR
  icases HWR with ⟨⟨Hbe, -⟩, HT, Hfl, #Hev', Hca, #Hs'⟩
  ihave HW : W $$ [Hbe HT]
  · unfold W; iframe Hbe Hgu HT
  ihave Hout := auth.adminOutP_tieRes store (.on γa) hs _ _ err b0 sc0 b sc Ht $$ [Hfl Hca Hout]
  · iframe; iframe #
  icases apply.adminOutX_applyErrIs (.on γa) _ hs _ _ err $$ [$HauthPkg $Hout] with ⟨Hout, #HeI⟩
  ihave Hout := auth.adminOutX_fu γa (auth.tieRes store (.on γa)) hs _ _ err (auth.stepSmall_roleAdd name hn) $$ [Hf Hout]
  · iframe
  iunfold auth.respOk at Hresp
  icases Hresp with ⟨%Hnn, Hhdr⟩
  ihave Hrn : ⌜err = GoInterface.nil → resp ≠ null⌝ $$ []
  · ipureintro; exact Hnn.2
  wp_if_destruct
  · -- no response
    ihave #Hro : apply.adminRespRo (EtcdPb.pbAuthRoleAddRespC (GF := GF)) null err $$ []
    · iunfold apply.adminRespRo; ileft; ipureintro; exact ⟨fun he => Hnn.2 he rfl, rfl⟩
    iapply HΦ
    iframe
    iframe #
    iapply apply.mPostF_backend
    iframe
  · -- a response: its header; the reply frozen (#81 R-W D8/D9)
    icases Hhdr with (%Hn | ⟨%h0, %st0, %sc0, Hh, Hst, Hsc, Huf⟩)
    · exact absurd Hn Hif
    iapply wp_fupd
    iunfold apply.kvOwn at Hkv
    icases Hkv with ⟨⟨%cr, Hsw⟩, Hrest⟩
    wp_apply (apply.applierV3backend.wp_newHeader E Ch p log cr) $$ [$Hpkg $Hb $Htt $Hsw] as %h ⟨Htt, Hsw, %Hhn, Hhf, Hrev, -, -, -, #Hhpb⟩
    imod apply.newHdr_freeze h _ _ $$ [Hhf Hrev] with ⟨%hc, #Hhc⟩
    · iframe Hhf Hrev Hhpb; ipureintro; exact Hhn
    imod apply.adminResp_pbMsg etcdserverpb.AuthRoleAddResponse resp st0 sc0 _ $$ [Hst Hsc Huf] with #Hrpb
    · iframe
    ipersist Hh
    ihave #Hro : apply.adminRespRo (EtcdPb.pbAuthRoleAddRespC (GF := GF)) resp err $$ []
    · iunfold apply.adminRespRo; iright
      iapply apply.authRoleAddResp_roC resp h hc
      iframe Hh Hhc Hrpb; ipureintro; exact Hif
    imodintro
    ihave Hkv : apply.kvOwn E log $$ [Hsw Hrest]
    · iunfold apply.kvOwn; iframe Hrest; iexists cr; iexact Hsw
    iapply HΦ
    iframe
    iframe #
    iapply apply.mPostF_backend
    iframe

/-- One selected RoleAdd consumes one session and the hook for this entry.
The caller supplies the store's backend half, its read contract and its token. -/
theorem writerRoleAdd_adminCall [HasExt reflectExt]
    (E : apply.AEnv GF) (Ch : apply.KChan GF) (p store : Loc) (opts : ApplierOptions)
    (hstore : opts.AuthStore' = auth.authIface store)
    (R T Wb : IProp GF) (be : go_etcd_io.etcd.server.v3.auth.AuthBackend) (B : mvcc.KBReal)
    (γa : auth.AuthNames) (hs : List auth.AuthState) (name : GoString) (final : auth.AuthState)
    (hfinal : ∀ x, hs.getLast? = some x → outState x (auth.roleAddF name x) = final)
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
        G (some (.roleAdd name)) need γa hs log Pre Post := by
  intro W
  iintro ⟨#Hpkg, #Hb, #Hopts, #Hinv, #Hconv, Hkv, Hbatch, Hpre, Hrun, Hclose⟩
  iunfold apply.adminCall
  iexists ⟨go.GoType.PointerType applierV3backend.ty, #p⟩
  isplitr
  · ipureintro; rfl
  iintro %ar %r %info %hh
  obtain ⟨_, hb, hn, _, _, hsel⟩ := hh
  obtain rfl := Option.some.inj hsel.1
  simp only [apply.AdminReq.method, apply.AdminReq.arg, apply.AdminReq.reqIs,
    apply.AdminReq.result, apply.AdminReq.respRo, apply.AdminReq.extraPre]
  iintro %Φ ⟨Hr, ⟨Ho, HX⟩, Hrc, Hwb, HW, Htt, -, #Hcap⟩ HΦ
  iunfold apply.adminWTs at Hwb
  icases Hwb with ⟨Hw1, Hw2, -⟩
  ihave Hw1 := Hconv $$ Hw1
  ihave Hw2 := Hconv $$ Hw2
  iapply (apply.applierV3backend.RoleAdd.wp_proofBackend E Ch p store opts hstore R T Wb be B γa hs name final hfinal log Pre Q Post r hb hn)
    $$ [Hr Ho HX Hrc HW Hw1 Hw2 Htt Hkv Hbatch Hpre Hrun Hclose]
  · iframe; iframe #
  inext
  iintro %resp %err ⟨Htt, Hpost, #HeI, HW, Hout, %Hrn, #Hro⟩
  iapply HΦ
  iframe Htt HeI HW Hro
  iexists (err ≠ GoInterface.nil)
  iframe Hpost Hout
  ipureintro; exact ⟨Hrn, id⟩

end Perennial.EtcdGrove.etcd_dist.Skel
