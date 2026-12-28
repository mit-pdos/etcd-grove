/-
**A `Compact` through etcd's unary chain, with no refusal** (rpc-serve, hServe G4′, 2026-12-12; for
`Serve_dist.kvNRim.law`, which took it as the gap `kvNR_compact.gap` until then): `client.etcd_compactHandlerOk`
and the run chain above it (`etcd_compactMethodM`), at an auth-off member, at the owning contracts with no
refusal (`grpcHandlerOwnNRMd`, `wp_unaryHandlerOwnNRMd`): the server's error no refusal at its marshal hint
(`kvServer.Compact.spec`'s server arm, G4′; `nrL_cmpErrIs_off`, `grpcErrOut_nrL`), the admin guard's
refusal impossible (`readOff_adminWhy`). The handler's proof is its original's, the outcome's reasons kept.
A linking module. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.ReqHidden
public import Proof.go_etcd_io.etcd.client.v3.KvNRRangeLinked

@[expose] public section

set_option pp.fullNames true
set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace client

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

section proofs
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **etcd's `Compact` handler returns no refusal** (`etcd_compactHandlerOk`'s, at `grpcHandlerOwnNRMd`
and the run's metadata), at an auth-off member: the server's error is no refusal (`compactOutC`'s server
arm, G4′), the admin guard cannot refuse (`readOff_adminWhy`). -/
theorem etcd_compactHandlerNR [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl)
    (cid mid n : w64) (hρ : ρ.rd = γr) (hau : ρ.kv.au = false) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗
        v3rpc.kvServerAt p s (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) [] .none 0 none) cid mid n ∗
        □ (|==> idCred ρ.ids 1) ⊢
      grpcHandlerOwnNRMd (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty @!!
      go!"Compact") iprop(etcdRunSlot s E γr ∗ levelTok 0) (neverNoSpace (GrpcSpec.md (etcdCompactSpec E ρ.rd cid mid))) := by
  iintro ⟨#Pv, #Ps, #Hsrv, #Hsrd, #Hlb, #Hat, #HNR⟩
  unfold grpcHandlerOwnNRMd
  iintro %o %Φ %Ψe %ci %cd %r !> %Ψ ⟨Hslot, #Hctx, #Hrc, -, Hown, Hspec⟩ HΨ
  ihave Hspec := grpcSpecAt_never _ _ _ _ _ $$ Hspec
  ihave ⟨Hspec, #HΨe⟩ := grpcSpecAt_md_elim _ _ _ _ _ $$ Hspec
  ihave #Htr := ctxTraceIs_none_of_runCtx ci $$ Hrc
  rw [show (pbCompactionRequestU (GF := GF)).recvOwn r o = compactReqRecvOwnU r o from rfl]
  icases compactReqRecvOwnU_own r o $$ Hown with ⟨%req, Hreq, %Ho⟩
  obtain ⟨rfl, -, Hsz⟩ := Ho
  iunfold etcdCompactSpec, etcdCompactSpecW at Hspec
  icases Hspec with ⟨%Hpre, #Hrv, Hk⟩
  obtain ⟨Hr1, Hph⟩ := Hpre
  simp only [compactReqToM] at Hr1 Hph
  -- the guard's facts: the admin guard `aa` and the server's auth fields
  ihave #Hau := srvAuthAt_of_viewsM ρ.kv.au s E ρ γr $$ [Hsrv Hsrd]
  · iframe #
  ihave %Hon := isServerReadM_authOn ρ.kv.au s E γr $$ Hsrd
  ihave #Hdis := isServerReadM_disabledGate ρ.kv.au s E γr $$ Hsrd
  ihave #Hanil := srvAdminNilOk_of_srvAuthAt s E $$ Hau
  ihave #Hat' := Hat
  iunfold v3rpc.kvServerAt at Hat'
  icases Hat' with ⟨-, -, -, -, ⟨%aa, #Haa, %Haan, #Hag⟩, -⟩
  ihave #Haai : v3rpc.authAdminIs aa s E $$ []
  · iunfold v3rpc.authAdminIs
    iframe #
    ipureintro; exact Haan
  ihave #Hkv := v3rpc.raftKV_serverM s E ρ γr wl (W64 0) [] .none 0 none $$ []
  · iframe #; ipureintro; obtain ⟨γa, h⟩ := Hon; rw [h]; simp
  ihave #Hkis := v3rpc.kvServerIs_of_at p s _ cid mid n $$ [$Hat $Hkv]
  -- the run's slot
  icases Hslot with ⟨Hslot, Hlv0⟩
  iunfold etcdRunSlot at Hslot
  icases Hslot with ⟨Hlt, Hrq, Hlg, Hrr, Hrd⟩
  -- (#102 item 6) `KV.Rev`'s slot, at the level the interceptors lend; the gate slot stays
  iunfold srvReqReader at Hrq
  icases Hrq with ⟨Hgs, Hrs⟩
  ihave Hsr : mvcc.api.revRd (GF := GF) E.γ true $$ [Hrs Hlv0]
  · unfold mvcc.api.revRd; simp only [↓reduceIte]; iframe
  ihave #Hspan := spanCtxOk_of_runCtx ci $$ Hrc
  ihave #Hlibc := libCtxOk_of_runCtx ci $$ Hrc
  ihave #Hst := startTimeOk_of_grpcRunCtx ci $$ Hrc
  imod HNR with Hid
  ihave #Hrv' : kvRevLbZ ρ.rd.kv (sint.Z req.revision + ρ.rd.kv.cret) $$ []
  · iExactEq Hrv; rfl
  -- the server's `Compact`, guarded: the caller's readers, credit and request in, back out
  let Pin : IProp GF := iprop(srvLeadTimeReader s ∗ srvLgReader s ∗ mvcc.api.revRd E.γ true ∗
    idCred ρ.ids 1 ∗ EtcdPb.compactReqOwnC r req)
  -- (#81 S6R) with the reply's and its header's hidden cells, for the frozen send
  let Q : Loc → IProp GF := fun resp =>
    iprop(srvLeadTimeReader s ∗ srvLgReader s ∗ mvcc.api.revRd E.γ true ∗
      (⌜resp = null⌝ ∨ (pbMsg etcdserverpb.CompactionResponse resp [] ∗ ∃ h : Loc,
        structFieldRef etcdserverpb.CompactionResponse go!"Header" resp ↦□ h ∗
        pbMsg etcdserverpb.ResponseHeader h [])))
  ihave #Hcok : v3rpc.compactOk s E (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) [] .none 0 none) Pin
      (GoInterface.ok ci) r Q $$ []
  · iunfold v3rpc.compactOk
    iintro %ai !> %Ψ' ⟨⟨Hlt, Hlg, Hsr, Hid, Hreq⟩, Hrd, -⟩ HΨ'
    ihave #Hsrd' : isServerReadM ρ.kv.au s E ρ.rd $$ []
    · rw [hρ]; iexact Hsrd
    -- the server's views in its auth mode (`Compact.spec`'s, the `cmp` removal's Stage B): off here
    ihave #HsrvM : isServerReqM ρ.kv.au s E ρ $$ []
    · iexact Hsrv
    ihave #HsrdM : isServerReadM ρ.kv.au s E ρ.rd $$ []
    · iexact Hsrd'
    iapply wp_fupd
    -- `Compact` at `KV.Rev`'s slot (`revRd`)
    iapply (EtcdServer.wp_Compact s E ρ ci cd r (sint.Z req.revision) true Hr1) $$
      [Hlt Hlg Hrd Hsr Hid Hreq]
    · iframe #
      iframe Hlt Hlg Hrd Hid
      isplitl [Hsr]
      · iExactEq Hsr; rfl
      unfold compactReqIs
      iexists req
      iframe Hreq
      ipureintro; exact ⟨rfl, Hph, v3rpc.reqSize_of_grpc Hsz⟩
    inext
    iintro %resp %err ⟨Hlt, Hlg, Hrd, Hsr, Hout⟩
    iunfold compactOutIs at Hout
    icases Hout with (⟨%Herr, %h, %log, #Hhd, %Hhn, Hids, Revision, #Hpbr, #Hpbh, #Hlc, %Hl⟩ | ⟨%Herr, #HaE, #HcE⟩)
    · iunfold apply.hdrFields at Hids
      icases Hids with ⟨%c0, %m0, %t0, %l0, ClusterId, MemberId, RaftTerm, LeaderId⟩
      ipersist Revision
      -- the header's log is short: a floor of the store's committed log (`kvLogLb_len`)
      ihave #Hkvi2 := srvKVInvsU_of_readM ρ.kv.au s E ρ.rd $$ Hsrd'
      ihave #Hkvi3 := srvKVInvsM_onPart s E ρ.rd $$ Hkvi2
      iunfold srvKVInvs at Hkvi3
      icases Hkvi3 with ⟨-, -, -, -, #Hks, %Hks2, -⟩
      obtain ⟨⟨hNxP, hNxT, hCpP, hCpT⟩, -⟩ := Hks2
      imod (kvLogLb_len mvcc.api.mvccApi_persistent_law_holds
        mvcc.api.mvccApi_mvccState_reachable_law_holds E.kv E.γ E.Nx E.Cp E.γs log) $$ Hks Hlc
        with %Hlp
      imodintro
      iapply HΨ'
      iframe Hrd
      ileft
      isplitr
      · ipureintro; exact Herr
      iexists h, W64 ((log.length : Int) - 1)
      iframe Hhd
      isplitl [ClusterId MemberId RaftTerm LeaderId]
      · iunfold v3rpc.hdrW
        isplitr
        · ipureintro; exact Hhn
        iexists _, _, _, _
        iframe
      isplitr
      · iunfold v3rpc.hdrRevIn
        ileft
        isplitr
        · ipureintro
          have h2 := Hl.2
          have h3 := Hlp
          intro heq
          have := congrArg (fun w : w64 => uint.Z w) heq
          word
        iexact Revision
      simp only [Q]
      iframe
      iright
      iframe Hpbr
      iexists h
      iframe Hhd Hpbh
    · imodintro
      iapply HΨ'
      iframe Hrd
      iright
      isplitr
      · ipureintro; exact Herr.1
      isplitr
      · iapply (v3rpc.srvErrIs_applyErrIs err Herr.2)
        iexact HaE
      isplitr
      · iexact HcE
      simp only [Q]
      iframe
      try (ileft; ipureintro; trivial)
  -- `kvServer.Compact` (the auth bound `0`, `authPubLbM_zero`)
  imod (authPubLbM_zero (GF := GF) E.authMode) with #Hna0
  iapply wp_fupd
  ihave ⟨%tok, #HtokC0⟩ := auth.ctxToken_of_libCtxOk ci $$ Hlibc
  ihave #HtokC : iprop(□ (⌜ρ.kv.au = true⌝ → auth.ctxToken (GoInterface.ok ci) tok)) $$ []
  · iintro !> -; iexact HtokC0
  iapply (v3rpc.kvServer.wp_Compact p s (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) [] .none 0 none) cid mid n aa E
    ci cd tok ρ.kv.au r Pin Q 0) $$ [Hrd Hlt Hlg Hsr Hid Hreq]
  · iframe #
    iframe Hrd
    isplitr
    · iunfold mvcc.txnCtx; iright; iexact Hctx
    simp only [Pin]
    iframe
  inext
  iintro %resp %err ⟨Hrd, Hout, #HSe⟩
  ihave #HSo := srvOutOk_other (pbCompactionResponse (GF := GF)).ty (by not_logged etcdserverpb.CompactionResponse.ty) resp err $$ HSe
  -- (G4′) the outcome with its reasons: the server's error no refusal, the guard's impossible
  ihave #HsrvF : isServerReqM false s E ρ $$ []
  · rw [← hau]; iexact Hsrv
  ihave #HsrdF : isServerReadM false s E γr $$ []
  · rw [← hau]; iexact Hsrd
  iunfold v3rpc.compactOutC at Hout
  icases Hout with (⟨%Herr, %h, %rv, %rv', #Hh, Hf, Hro, Hlt, Hlg, Hsr, Hpbs⟩ |
    ⟨%Herr, (⟨⟨Hlt, Hlg, Hsr, -⟩, %e0, %He0, #HcE, #Hgo⟩ | ⟨-, %e0, %He0, #Hw, -⟩)⟩)
  · obtain ⟨rfl, Hrn⟩ := Herr
    icases Hpbs with (%Hnull | ⟨#Hpbr, %h', #Hh', #Hpbh⟩)
    · exact absurd Hnull Hrn
    ihave %eh := typedPointsto_agree_wand _ _ _ _ _ $$ Hh Hh'
    subst h'
    iunfold v3rpc.hdrFilled at Hf
    icases Hf with ⟨%Hhn, %t, %ld, Hcid, Hmid, Ht, Hld⟩
    ipersist Hcid
    ipersist Hmid
    ipersist Ht
    ipersist Hld
    ihave Hrevm : iprop(|==> structFieldRef etcdserverpb.ResponseHeader go!"Revision" h ↦□ rv')
      $$ [Hro]
    · iunfold v3rpc.hdrRevOut at Hro
      icases Hro with (⟨%Hr, #Hr'⟩ | ⟨%Hr, Hr', -⟩)
      · imodintro; rw [Hr.2]; iexact Hr'
      · ipersist Hr'; imodintro; iexact Hr'
    imod Hrevm with #Hrev
    imodintro
    ihave Hed := handlerErrOut_nil (GF := GF) Ψe
    iapply HΨ
    iframe HSo Hed
    isplitl [Hlt Hlg Hsr Hrd Hrr Hgs]
    · ihave ⟨Hrs, Hlv0⟩ : iprop(mvcc.api.mvccRevSlots E.γ 1 ∗ levelTok 0) $$ [Hsr]
      · iExactEq Hsr; rfl
      unfold etcdRunSlot srvReqReader; iframe
    isplitl
    · iintro -
      iexists ⟨⟨cid, mid, rv', t, ld⟩⟩
      isplitl []
      · simp only [pbCompactionResponse]
        ihave #Hsend := compactRespSend_of_cells resp h cid mid rv' t ld Hrn Hhn $$ Hh Hcid Hmid Hrev Ht Hld
          Hpbh Hpbr
        iexact Hsend
      · iapply Hk
        ipureintro; exact ⟨rfl, rfl⟩
    ileft; ipureintro; rfl
  · ihave #Pr : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 $$ []
    · iPkgInit
    ihave #Pa : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth $$ []
    · iPkgInit
    ihave #Pe : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
    · iPkgInit
    ihave #Pm : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc $$ []
    · iPkgInit
    ihave #Pc : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
    · iPkgInit
    imod (v3rpc.nrL_cmpErrIs_off s E ρ γr e0 He0) $$ Pr Pa Pe Pm Pc HsrvF HsrdF HcE with #Hn
    ihave #Hnd := v3rpc.grpcErrOut_nrL _ (fun _ h => h.2.1) e0 err _ Herr.2 $$ Hgo Hn
    -- (#89) never the no-space text
    ihave #Pap : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply $$ []
    · iPkgInit
    ihave #Hns := v3rpc.grpcErrOut_ne_noSpace _ (fun _ h => h.2.2) e0 err _ He0 $$ Hgo Hn
    icases Hns with (#Hns | #Hbad)
    rotate_left
    · iexfalso
      iapply cmpErrIs_noSpaceErr _ e0 $$ Pr Pa Pe Pap HcE Hbad
    imodintro
    ihave Hed := handlerErrOut_butNoSpace (GF := GF) Ψe err $$ HΨe Hns
    iapply HΨ
    iframe HSo Hed
    isplitl [Hlt Hlg Hsr Hrd Hrr Hgs]
    · ihave ⟨Hrs, Hlv0⟩ : iprop(mvcc.api.mvccRevSlots E.γ 1 ∗ levelTok 0) $$ [Hsr]
      · iExactEq Hsr; rfl
      unfold etcdRunSlot srvReqReader; iframe
    isplitl []
    · iintro %Hnil
      exact absurd Hnil Herr.2
    iright; iexact Hnd
  · imod (v3rpc.readOff_adminWhy s E γr 0 tok e0) $$ HsrdF Hw with HF
    iexfalso; iexact HF

/-- `v3rpc.quotaKV_promotedHandlerOwnOk`'s, at `grpcHandlerOwnNRMd` (`quotaKV_promotedHandlerNRMd`'s
proof). -/
theorem quotaKV_promotedHandlerOwnNRMd {Req Rep : ProtoMsg GF} (Spec : GrpcSpecMd Req Rep)
    (q s : Loc) (kv : GoInterfaceOk) (S : IProp GF) (mn : GoString)
    (hm : MethodUnfold (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) mn (LamV "$r"
      (App (Val (GoInstruction (MethodResolve etcdserverpb.KVServer.ty mn)))
        (App (Val (GoInstruction (GoLoad etcdserverpb.KVServer.ty)))
          (App (Val (GoInstruction (StructFieldRef go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty go!"KVServer")))
            (Var "$r")))))) :
    v3rpc.quotaKVServerAt (GF := GF) q kv s ∗ grpcHandlerOwnNRMd #(methods kv.ty mn kv.v) S Spec ⊢
      grpcHandlerOwnNRMd (q @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty @!! mn) S Spec := by
  iintro ⟨#Hq, #Hh⟩
  iunfold v3rpc.quotaKVServerAt at Hq
  icases Hq with ⟨%Hqn, #Hkv, -⟩
  unfold grpcHandlerOwnNRMd
  iintro %m %Φ %Ψe %ci %cd %r !> %Ψ Hpre HΨ
  rw [hm.method_unfold]
  wp_pures
  wp_auto
  iapply Hh $$ %m %Φ %Ψe %ci %cd %r Hpre
  inext
  iexact HΨ

/-- **A `Compact`, as grpc runs it, returns no refusal** (`etcd_compactMethodOk`'s, through
`wp_unaryHandlerOwnNRMd`). -/
theorem etcd_compactMethodNRMd (q : Loc) (S : IProp GF) (ics : List GoFunc) (Rs : List (IProp GF))
    (Spec : GrpcSpecMd (GF := GF) pbCompactionRequestU pbCompactionResponse) :
    grpcHandlerOwnNRMd (q @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty @!! go!"Compact")
        iprop(S ∗ [∗list] R ∈ Rs, R) Spec ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
        srvInterceptorsNR v3rpc.learnerReqOk ics Rs ⊢
      grpcMethodNRMd (@! etcdserverpb._KV_Compact_Handler)
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q)
        ics iprop(S ∗ [∗list] R ∈ Rs, R) Spec := by
  iintro ⟨#Hh, #Ppb, #Hics⟩
  unfold grpcMethodNRMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨⟨HS, HRs⟩, #Hctx, #Hrc, Hdec, #Hch, HSpec⟩ HΨ
  ihave #Hbl : iprop(□ ∀ l : Loc, l ↦ (zero_val etcdserverpb.CompactionRequest) -∗
      (pbCompactionRequestU (GF := GF)).blank l) $$ []
  · iintro !> %l Hl; simp only [pbCompactionRequestU, pbCompactionRequest]; iexact Hl
  ihave #HQr : iprop(□ ∀ l : Loc, (pbCompactionRequestU (GF := GF)).recv l m -∗
      v3rpc.learnerReqOk (interface.mkOk (go.GoType.PointerType etcdserverpb.CompactionRequest.ty) #l)) $$ []
  · iintro !> %l -
    iapply (v3rpc.learnerReqOk_ptr _ l (by simp [etcdserverpb.CompactionRequest.ty, EtcdPb.loggedReq, etcdserverpb.PutRequest.ty, etcdserverpb.RangeRequest.ty, etcdserverpb.DeleteRangeRequest.ty,
      etcdserverpb.TxnRequest.ty]))
  iapply (wp_unaryHandlerOwnNRMd (V := etcdserverpb.CompactionRequest)
    (pkg := pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb) etcdserverpb._KV_Compact_Handler
    etcdserverpb.KVServer.ty etcdserverpb.CompactionRequest.ty etcdserverpb.CompactionResponse.ty
    go!"Compact" go!"/etcdserverpb.KV/Compact" (by decide) pbCompactionRequestU
    pbCompactionResponse Spec
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty, #q⟩
    S ics Rs v3rpc.learnerReqOk m Φ Ψe ci cd dec ui rfl rfl v3rpc.QuotaKVServerIsKVServer.is_kv)
    $$ [HS HRs HSpec Hdec]
  · iframe; iframe #
  inext
  iintro %resp %err ⟨HS, HRs, Hres, Hed⟩
  iapply HΨ
  iframe

/-- **etcd's `Compact`, as grpc runs it through `[il, im, iu]`, returns no refusal** at an auth-off
member (`etcd_compactMethodM`'s, at `grpcRunNRMd`), at `etcdCompactSpec`. -/
theorem etcd_compactRunNRM [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (p q s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl)
    (cid mid n : w64) (il im iu : GoFunc) (hau : ρ.kv.au = false) (hρ : ρ.rd = γr)
    (HL : srvLevels (GF := GF)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗
        v3rpc.kvServerAt p s (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) [] .none 0 none) cid mid n ∗
        □ (|==> idCred ρ.ids 1) ∗
        v3rpc.quotaKVServerAt q ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty, #p⟩ s ∗
        srvInterceptorNR il (srvLgReader s) v3rpc.learnerReqOk ∗
        srvInterceptorNR im iprop(True) v3rpc.learnerReqOk ∗
        srvInterceptorNR iu (levelTok 0) v3rpc.learnerReqOk ∗
        srvRevokeBuilt s E ∗ srvRunPool s E γr ⊢
      □ grpcRunNRMd (Req := pbCompactionRequestU) (Rep := pbCompactionResponse)
          (@! etcdserverpb._KV_Compact_Handler)
          (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q)
          [il, im, iu] (neverNoSpace (GrpcSpec.md (etcdCompactSpec E ρ.rd cid mid))) := by
  iintro ⟨#Pv, #Ps, #Hsrv, #Hsrd, #Hlb, #Hat, #HNR, #Hq, #Hil, #Him, #Hiu, #Hb, #Hrp⟩
  ihave #Hc := etcd_compactHandlerNR p s E ρ γr wl cid mid n hρ hau $$ []
  · iframe #
  ihave #Hc1 := grpcHandlerOwnNRMd_slot _ _ iprop((etcdKVSlot s E γr ∗ levelTok 0) ∗ v3rpc.quotaRd s)
    (srvBemuReader s) _
    (by unfold v3rpc.quotaRd; iintro ⟨⟨HK, H0⟩, Hl, Hb⟩; iframe Hb H0
        iapply (etcdRunSlot_split s E γr).2; iframe)
    (by unfold v3rpc.quotaRd; iintro ⟨⟨H, H0⟩, Hb⟩
        ihave ⟨HK, Hl⟩ := (etcdRunSlot_split s E γr).1 $$ H; iframe) $$ Hc
  ihave #Hqc := quotaKV_promotedHandlerOwnNRMd (neverNoSpace (GrpcSpec.md (etcdCompactSpec E ρ.rd cid mid))) q s
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty, #p⟩
    iprop((etcdKVSlot s E γr ∗ levelTok 0) ∗ v3rpc.quotaRd s) go!"Compact" inferInstance $$ [Hq Hc1]
  · iframe #
  ihave #Hqc' := grpcHandlerOwnNRMd_slot _ iprop((etcdKVSlot s E γr ∗ levelTok 0) ∗ v3rpc.quotaRd s)
    iprop((etcdKVSlot s E γr ∗ srvBemuReader s) ∗ [∗list] R ∈ etcdIcRs s, R) iprop(True) _
    (by iintro H
        ihave H := (quotaRd_lent (etcdKVSlot s E γr) s).2 $$ H
        iframe H)
    (by iintro ⟨H, -⟩; iapply (quotaRd_lent (etcdKVSlot s E γr) s).1; iexact H) $$ Hqc
  ihave #Hics : srvInterceptorsNR (GF := GF) v3rpc.learnerReqOk [il, im, iu] (etcdIcRs s) $$ []
  · unfold etcdIcRs srvInterceptorsNR srvInterceptorsNR srvInterceptorsNR srvInterceptorsNR
    iframe #
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  ihave #Hmd := etcd_compactMethodNRMd q _ _ _ (neverNoSpace (GrpcSpec.md (etcdCompactSpec E ρ.rd cid mid)))
    $$ [Hqc' Ppb Hics]
  · iframe #
  ihave #Hmd' := etcd_runNR_of_slot (@! etcdserverpb._KV_Compact_Handler)
    (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q)
    _ s E γr _ HL $$ [Hmd]
  · unfold etcdGrpcSlot; iframe #
  imodintro
  iexact Hmd'

/-- **`etcd_compactRunNRM` at the view spec** (rpc-serve, hServe G4′, 2026-12-12; `Serve_dist.kvNRim.law`'s
`Compact` conjunct, I-N): at KV names `γk` the KV invariant cannot tell from the member's (`kvCongr`),
through `etcdCompactSpecV_plain`. -/
theorem etcd_compactRunNRV [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (p q s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl)
    (cid mid n : w64) (il im iu : GoFunc) (γk : KVNames) (hau : ρ.kv.au = false) (hρ : ρ.rd = γr)
    (hk : kvCongr γr.kv γk) (HL : srvLevels (GF := GF)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗
        v3rpc.kvServerAt p s (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) [] .none 0 none) cid mid n ∗
        □ (|==> idCred ρ.ids 1) ∗
        v3rpc.quotaKVServerAt q ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty, #p⟩ s ∗
        srvInterceptorNR il (srvLgReader s) v3rpc.learnerReqOk ∗
        srvInterceptorNR im iprop(True) v3rpc.learnerReqOk ∗
        srvInterceptorNR iu (levelTok 0) v3rpc.learnerReqOk ∗
        srvRevokeBuilt s E ∗ srvRunPool s E γr ⊢
      □ grpcRunNRMd (Req := pbCompactionRequestU) (Rep := pbCompactionResponse)
          (@! etcdserverpb._KV_Compact_Handler)
          (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q)
          [il, im, iu] (neverNoSpace (etcdCompactSpecV (GF := GF) γk)) := by
  have hk' : kvSame ρ.rd.kv γk := by rw [hρ]; exact kvSame_of_kvCongr hk
  iintro H
  ihave #Hm := etcd_compactRunNRM p q s E ρ γr wl cid mid n il im iu hau hρ HL $$ H
  imodintro
  iapply (grpcRunNRMd_mono_upd (Req := pbCompactionRequestU) (Rep := pbCompactionResponse)
    _ _ _ (neverNoSpace (GrpcSpec.md (etcdCompactSpec E ρ.rd cid mid))) (neverNoSpace (etcdCompactSpecV γk))
    (fun md o Φ Ψe => etcdCompactSpecV_plain E ρ.rd cid mid γk hk' md o Φ (butNoSpace Ψe)))
  iexact Hm

end proofs

end client
end EtcdGrove
end Perennial
