/-
**A `DeleteRange` through etcd's unary chain, with no refusal** (rpc-serve, 2026-12-12; for
`Serve_dist.kvNR.law`, which took it as the gap `kvNR_delete.gap` until then): as `KvNRRangeLinked.lean`
for `Range` (the quota wrapper passes `DeleteRange` through, `quotaKV_promotedHandlerNRMd`):
`v3rpc.deleteRange_end_to_endM`, `client.etcd_deleteHandlerM` and the run chain above them, at an
auth-off member with its TLS fallback off, at `srvKVAnsNR` (a delete's error is no refusal at its
marshal hint, `kvDeleteOk_of_serverNR`, `kvOut_nrL`). The proofs are their originals', with
`srvKVAnsNR` for `srvKVAnsM` and the extra conjunct carried. A linking module. Lean-first (no Rocq
counterpart).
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
namespace v3rpc

open Iris Iris.BI

section endToEnd
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

/-- **`deleteRange_end_to_endM` with no refusal**: as `put_end_to_endNRL`, the server's error no
refusal at its marshal hint (`srvKVAnsNR`'s `DeleteRange` row, `kvOut_nrL`). -/
theorem deleteRange_end_to_endNR [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl)
    (c : w64) (cid mid n : w64) (ctx : GoInterface) (tok : Option GoString) (r : Loc) (o : OpFull) (F : mvcc.Log)
    (d : KVDep GF) (na : Nat) (hau : ρ.kv.au = false) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        ⌜E.authMode ≠ .any⌝ ∗ isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗
        kvServerAt p s (srvKVAnsM ρ.kv.au s E ρ γr wl c F d na tok) cid mid n ∗
        srvCall s ρ ctx ∗ srvRdCall s E γr c ∗ srvApi.kvLogLb E.γs F ∗ auth.authPubLbM E.authMode na ∗
        txn.deleteRangeRequestIsU r o ∗ delRangeReqMarshalOk r o ∗
        kvDepOwnM ρ.kv.au s E ρ γr tok d ∗ ⌜kvDepPreM ρ.kv.au d (.deleteRange o)⌝ ∗
        □ (⌜ρ.kv.au = true⌝ → auth.ctxToken ctx tok) ∗
        kvWlIsM ρ.kv.au ρ.kv wl ∗ ⌜kvReqInWO wl (.deleteRange o)⌝ ∗
        (srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false : IProp GF) }}
      (App (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty @!! go!"DeleteRange")) (Val #ctx))
        (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
        (match deleteCheck o with
        | some e => checkOut e resp err ∗ srvCall s ρ ctx ∗ srvRdCall s E γr c ∗ kvDepOwnM ρ.kv.au s E ρ γr tok d
        | none =>
          (⌜err = GoInterface.nil ∧ resp ≠ null⌝ ∗ ∃ (h : Loc) (rv rv' : w64),
              structFieldRef etcdserverpb.DeleteRangeResponse go!"Header" resp ↦□ h ∗
              hdrFilled h cid mid ∗ hdrRevOut (mvcc.api.revRd E.γ true) h rv rv' ∗
              srvRdCall s E γr c ∗ deleteAppliedOk s E ρ.rd F o (opDepQ d) resp rv ∗
              (⌜ρ.kv.au = true⌝ → writeGrantOn (srvTLSId s) E ρ tok (irrDeleteRange o))) ∨
          (⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗ (∃ e : GoInterface,
            srvRdCall s E γr c ∗ deleteErrOk s E ρ F o e) ∗
            -- (#89) never the no-space text
            ∃ m : GoString, go_etcd_io.etcd.cache.v3.descIs err m ∗ ⌜m ≠ go_etcd_io.etcd.cache.v3.noSpaceDesc⌝)) ∗
        errNR err ∗ go_etcd_io.etcd.cache.v3.srvErrOk err }} := by
  iintro %Φ ⟨#Pv, #Ps, %Hany, #Hsrv, #Hsrd, #Hlb, #Hat, Hc, Hc0, #HF, #Hna, #Hr, #HrH, Hdep, %Hpre, #HtokC, #Hpin, %Hwl, #Hcca⟩ HΦ
  ihave #HKV := raftKV_of_serverNR EtcdServer.wp_Put EtcdServer.wp_DeleteRange EtcdServer.wp_Range
    EtcdServer.wp_Txn EtcdServer.wp_KV mvcc.api.mvccApi_shapes_law
    mvcc.api.mvccApi_persistent_law_holds mvcc.api.mvccApi_mvccState_reachable_law_holds
    EtcdServer.wp_Cluster
    membership.RaftCluster.wp_ID EtcdServer.wp_MemberID EtcdServer.wp_Term EtcdServer.wp_Leader
    s E ρ γr wl c F d na tok hau $$ []
  · iframe #; ipureintro; exact Hany
  rw [kvServerAt_revR p s (srvKVAnsM ρ.kv.au s E ρ γr wl c F d na tok)
    (srvKVAnsNR ρ.kv.au s E ρ γr wl c F d na tok) cid mid n rfl]
  ihave #Hks := kvServerIs_of_at p s _ cid mid n $$ [$Hat $HKV]
  ihave #Prt : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes $$ []
  · iPkgInit
  iapply (kvServer.wp_DeleteRange p s (srvKVAnsNR ρ.kv.au s E ρ γr wl c F d na tok) cid mid n ctx r o) $$ [Hc Hc0 Hdep]
  · iframe #; simp only [srvKVAnsNR, srvKVAnsM]; iframe Hc Hc0 Hdep HF Hna HtokC Hpin; ipureintro
    exact (kvDepPreML_of_M _ _ _ _ _ Hpre Hwl)
  inext
  iintro %resp %err ⟨Hpost, #HSe⟩
  cases hc : deleteCheck o with
  | some e =>
    simp only [hc]
    icases Hpost with ⟨#Hco, Hcall⟩
    ihave #Hnr := checkOut_notRefusal e resp err $$ Prt Hco
    iapply HΦ
    iframe HSe
    isplitl [Hcall]
    · simp only [srvKVAnsNR, srvKVAnsM]
      icases Hcall with ⟨Hc, Hc0, Hdep', -, -⟩
      iframe
      iexact Hco
    iright; iexact Hnr
  | none =>
    simp only [hc]
    ihave ⟨Hpost, #Hnr⟩ := kvOut_nrL (srvKVAnsNR ρ.kv.au s E ρ γr wl c F d na tok) (.deleteRange o) _
      (fun _ => rfl) (fun _ h => h.2.1) cid mid _ resp err $$ Hpost
    iapply HΦ
    iframe HSe Hnr
    simp only [kvOut, srvKVAnsNR, srvKVAnsM]
    icases Hpost with (Hok | ⟨%Herr, %e, %Hne, ⟨⟨Hc0, HA⟩, #HnL⟩, #Hgo⟩)
    · ileft; iexact Hok
    iright
    isplitr
    · ipureintro; exact Herr
    ihave #Hns := grpcErrOut_ne_noSpace _ (fun _ h => h.2.2) e err _ Hne $$ Hgo HnL
    icases Hns with (#Hns | #Hbad)
    · iframe Hns
      iexists e
      iframe
    iexfalso
    iunfold deleteErrOk at HA
    icases HA with ⟨-, HA⟩
    ihave #Pr : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 $$ []
    · iPkgInit
    ihave #Pa : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth $$ []
    · iPkgInit
    ihave #Pe : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
    · iPkgInit
    ihave #Pap : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply $$ []
    · iPkgInit
    iapply deleteErr_noSpace E ρ F o e $$ Pr Pa Pe Pap HA Hbad

end endToEnd

end v3rpc

namespace client

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

section proofs
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **etcd's `DeleteRange` handler returns no refusal** (`etcd_deleteHandlerM`'s, at
`grpcHandlerNRMd`, from `deleteRange_end_to_endNR`), at an auth-off member with its TLS fallback off. -/
theorem etcd_deleteHandlerNR [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl)
    (cid mid n : w64) (hau : ρ.kv.au = false) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        ⌜E.authMode ≠ .any⌝ ∗ isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗
        srvAuthLb s E ∗
        v3rpc.kvServerAt p s (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) [] .none 0 none) cid mid n ∗
        □ (|==> idCred ρ.ids 1) ∗
        kvWlIsM ρ.kv.au ρ.kv wl ∗
        (srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false : IProp GF) ⊢
      grpcHandlerNRMd
        (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty @!!
          go!"DeleteRange")
        (etcdRunSlot s E γr) (neverNoSpace (etcdDeleteSpecMWl ρ.kv.au (srvTLSId s) E ρ wl cid mid)) := by
  iintro ⟨#Pv, #Ps, %Hany, #Hsrv, #Hsrd, #Hlb, #Hat, #HNR, #Hpin, #Hcca⟩
  unfold grpcHandlerNRMd
  iintro %o %Φ %Ψe %ci %cd %r !> %Ψ ⟨Hslot, #Hctx, #Hrc, #Hr, Hspec⟩ HΨ
  ihave #Htr := ctxTraceIs_none_of_runCtx ci $$ Hrc
  -- the frozen request gives `txn.deleteRangeRequestIsU`, which the handler's spec takes; `Hrq` keeps it
  ihave #Hrq := Hr
  iclear Hr
  rw [show (pbDeleteRangeRequestU (GF := GF)).recv r o = delRangeReqRecvU r o from rfl]
  ihave #Hr := delRangeReqRecvU_isU r o $$ Hrq
  ihave #HrH := delRangeReqRecvU_marshalOk r o $$ Hrq
  iunfold grpcSpecAt at Hspec
  icases Hspec with ⟨%md, #Hmd, Hspec⟩
  ihave #HtokC0 := auth.ctxToken_of_ctxInMD ci md $$ Hmd
  ihave #HtokC : iprop(□ (⌜ρ.kv.au = true⌝ → auth.ctxToken (GoInterface.ok ci) (auth.mdTokenOf md))) $$ []
  · iintro !> -; iexact HtokC0
  iunfold neverNoSpace, etcdDeleteSpecMWl, etcdDeleteSpecM, etcdDeleteSpecMW at Hspec
  icases Hspec with ⟨%Hwl, #HΨe, %F, #HF, %Q, Hau, Hk⟩
  rw [v3rpc.kvServerAt_revR p s (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) [] .none 0 none)
    (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) F (.op1 (.deleteRange o) Q) 0 (auth.mdTokenOf md)) cid mid n rfl]
  iunfold etcdRunSlot, srvReqReader at Hslot
  icases Hslot with ⟨Hlt, ⟨Hsr, Hrvs⟩, Hlg, Hrd, Hard⟩
  ihave #Hspan := spanCtxOk_of_runCtx ci $$ Hrc
  ihave #Hlibc := libCtxOk_of_runCtx ci $$ Hrc
  ihave #Hst := startTimeOk_of_grpcRunCtx ci $$ Hrc
  ihave Hu := HNR
  imod Hu with Hid
  imod (monoNatLbOwn_0 (GF := GF) γr.committed) with #H0
  ihave #HcA : committedAtLeast γr (W64 0) $$ []
  · iunfold committedAtLeast; ileft
    rw [show uint.nat (W64 0) = 0 from rfl]
    iexact H0
  imod (authPubLbM_zero (GF := GF) E.authMode) with #Hna
  rw [show v3rpc.kvOpAuM (GF := GF) ρ.kv.au (srvTLSId s) E ρ (auth.mdTokenOf md) (.deleteRange o) Q =
      v3rpc.kvDepOwnM ρ.kv.au s E ρ γr (auth.mdTokenOf md) (.op1 (.deleteRange o) Q)
      from rfl]
  iapply wp_fupd
  iapply (v3rpc.deleteRange_end_to_endNR p s E ρ γr wl (W64 0) cid mid n (GoInterface.ok ci) (auth.mdTokenOf md) r o F
      (.op1 (.deleteRange o) Q) 0 hau) $$ [Hlt Hsr Hlg Hrd Hard Hid Hau]
  · iframe # Hau
    unfold v3rpc.srvCall srvRdCall
    isplitl []
    · ipureintro; exact Hany
    isplitl [Hlt Hid]
    · iexists ci, cd
      iframe
      iframe #
      ipureintro; rfl
    iframe
    iframe HcA
    isplitr
    · ipureintro; exact ⟨Q, rfl⟩
    ipureintro; exact Hwl
  inext
  iintro %resp %err ⟨Hpost, #Hnr, #HSe⟩
  cases hc : v3rpc.deleteCheck o with
  | some e =>
    icases Hpost with ⟨#Hco, Hc, Hc0, -⟩
    unfold v3rpc.srvCall
    icases Hc with ⟨%ci', %cd', -, -, -, -, -, -, -, Hlt⟩
    ihave #Hco0 := Hco
    iunfold v3rpc.checkOut at Hco
    ihave #Prt : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes $$ []
    · iPkgInit
    ihave #Hns := v3rpc.checkOut_ne_noSpace e resp err $$ Prt Hco0
    icases Hco with ⟨%Hre, #Hev⟩
    iunfold txn.errVarIs at Hev
    icases Hev with ⟨%e', -, %He'⟩
    imodintro
    ihave Hed := handlerErrOut_butNoSpace (GF := GF) Ψe err $$ HΨe Hns
    ihave #HSo : srvOutOk (pbDeleteRangeResponse (GF := GF)).ty resp err $$ []
    · rw [Hre]; iapply srvOutOk_null $$ HSe
    iapply HΨ
    iframe Hed HSo Hnr
    isplitl [Hlt Hc0 Hrvs]
    · iapply etcdRunSlot_back s E γr (W64 0)
      iframe
    iintro %Hnil
    rw [He'] at Hnil; cases Hnil
  | none =>
    icases Hpost with (⟨%Herr, %h, %rv, %rv', #Hh, Hf, -, Hc0, Hap, #Hg⟩ | ⟨%Herr, ⟨%e, Hc0, Hep⟩, #Hns⟩)
    · obtain ⟨rfl, Hrn⟩ := Herr
      iunfold v3rpc.deleteAppliedOk at Hap
      icases Hap with ⟨Hlt, Hap⟩
      iunfold v3rpc.deleteApplied at Hap
      ihave %Hew := envWitOk_of_readM ρ.kv.au s E γr $$ Hsrd
      have : ∀ l, Persistent (E.Nx l) := Hew.1
      icases Hap with ⟨%hm, %rq', %op', %x, %x', %l, %skip, %Hst, Hout, #Hrt, #Hcert, Htok, #Hwit, #Hcok,
        #Hrcpt, %Hwf, HQv⟩
      imod readM_keys ρ.kv.au s E γr x'.log $$ Hsrd Hcok with %Hkeys
      simp only [v3rpc.opDepQ] at *
      iunfold apply.deleteOutcomeIs at Hout
      icases Hout with ⟨#Hdr, -⟩
      ihave #Hdr0 := Hdr
      iunfold txn.deleteRangeResponseIs at Hdr
      icases Hdr with ⟨-, %h2, %sl, %ps, #Hh2, %Hh2n, #Hrev, #Hdel, #Hpk, #Hps, #Hkvs⟩
      icombine Hh Hh2 gives %Heq
      subst Heq
      iunfold v3rpc.hdrFilled at Hf
      icases Hf with ⟨-, %t, %ld, Hcid, Hmid, Ht, Hl⟩
      ipersist Hcid
      ipersist Hmid
      ipersist Ht
      ipersist Hl
      imodintro
      ihave Hed := handlerErrOut_nil (GF := GF) Ψe
      ihave #Hsend := delRespSend_of_server resp h _ _ _ cid mid t ld $$ Hdr0 Hrt Hh Hcid Hmid Ht Hl
      ihave #Hlg := deleteRespSend_log resp _ $$ Hsend
      ihave #HSo := srvOutOk_intro (pbDeleteRangeResponse (GF := GF)).ty resp _ $$ HSe Hlg
      iapply HΨ
      iframe Hed HSo Hnr
      isplitl [Hlt Hc0 Hrvs]
      · iapply etcdRunSlot_back s E γr (W64 0)
        iframe
      iintro -
      iexists (DelRespM.mk (HdrM.mk cid mid
          (W64 ((mvcc.writeRev x.log (txn.delChanges (mvcc.stateAfter x.log) op') : Nat) : Int))
          t ld)
        (W64 ((rangeIn (mvcc.stateAfter x.log) op').length : Int))
        (if op'.base.prevKV then rangeIn (mvcc.stateAfter x.log) op' else []))
      isplitl []
      · simp only [pbDeleteRangeResponse]
        iexact Hsend
      · iapply Hk $$ [Htok HQv] Hg
        unfold deleteReplied
        ihave #Hsc : srvLogCert E x'.log $$ []
        · unfold srvLogCert; iframe #; ipureintro; exact Hwf
        iexists hm, rq', op', x, x', l, skip
        iframe Htok HQv
        iframe #
        ipureintro
        exact ⟨⟨Hst.1, Hst.2.1, Hst.2.2.1, Hst.2.2.2.1, rfl, rfl, rfl, rfl, rfl, Hst.2.2.2.2.2⟩,
          Hkeys⟩
    · iunfold v3rpc.deleteErrOk at Hep
      icases Hep with ⟨Hlt, -⟩
      imodintro
      ihave Hed := handlerErrOut_butNoSpace (GF := GF) Ψe err $$ HΨe Hns
      ihave #HSo : srvOutOk (pbDeleteRangeResponse (GF := GF)).ty resp err $$ []
      · rw [Herr.1]; iapply srvOutOk_null $$ HSe
      iapply HΨ
      iframe Hed HSo Hnr
      isplitl [Hlt Hc0 Hrvs]
      · iapply etcdRunSlot_back s E γr (W64 0)
        iframe
      iintro %Hnil
      exact absurd Hnil Herr.2

/-- **A `DeleteRange`, as grpc runs it, returns no refusal** (`etcd_deleteMethodMd`'s, through
`wp_unaryHandlerNRMd`). -/
theorem etcd_deleteMethodNRMd (q : Loc) (S : IProp GF) (ics : List GoFunc) (Rs : List (IProp GF))
    (Spec : GrpcSpecMd (GF := GF) pbDeleteRangeRequestU pbDeleteRangeResponse) :
    grpcHandlerNRMd (q @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty @!! go!"DeleteRange")
        iprop(S ∗ [∗list] R ∈ Rs, R) Spec ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
        srvInterceptorsNR v3rpc.learnerReqOk ics Rs ⊢
      grpcMethodNRMd (@! etcdserverpb._KV_DeleteRange_Handler)
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q)
        ics iprop(S ∗ [∗list] R ∈ Rs, R) Spec := by
  iintro ⟨#Hh, #Ppb, #Hics⟩
  unfold grpcMethodNRMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨⟨HS, HRs⟩, #Hctx, #Hrc, Hdec, #Hch, HSpec⟩ HΨ
  ihave #Hbl : iprop(□ ∀ l : Loc, l ↦ (zero_val etcdserverpb.DeleteRangeRequest) -∗
      (pbDeleteRangeRequestU (GF := GF)).blank l) $$ []
  · iintro !> %l Hl; simp only [pbDeleteRangeRequestU, pbDeleteRangeRequest]; iexact Hl
  ihave #HQr : iprop(□ ∀ l : Loc, (pbDeleteRangeRequestU (GF := GF)).recv l m -∗
      v3rpc.learnerReqOk (interface.mkOk (go.GoType.PointerType etcdserverpb.DeleteRangeRequest.ty) #l)) $$ []
  · iintro !> %l #Hr
    iapply (deleteReq_learnerOk l m)
    iexact Hr
  iapply (wp_unaryHandlerNRMd (V := etcdserverpb.DeleteRangeRequest)
    (pkg := pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb) etcdserverpb._KV_DeleteRange_Handler
    etcdserverpb.KVServer.ty etcdserverpb.DeleteRangeRequest.ty etcdserverpb.DeleteRangeResponse.ty
    go!"DeleteRange" go!"/etcdserverpb.KV/DeleteRange" (by decide) pbDeleteRangeRequestU
    pbDeleteRangeResponse Spec
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty, #q⟩
    S ics Rs v3rpc.learnerReqOk m Φ Ψe ci cd dec ui rfl rfl v3rpc.QuotaKVServerIsKVServer.is_kv)
    $$ [HS HRs HSpec Hdec]
  · iframe; iframe #
  inext
  iintro %resp %err ⟨HS, HRs, Hres, Hed⟩
  iapply HΨ
  iframe

/-- **etcd's `DeleteRange`, as grpc runs it through `[il, im, iu]`, returns no refusal, in the
server's mode** (`etcd_kvRunOksM`'s `DeleteRange` conjunct, at `grpcRunNRMd`). -/
theorem etcd_deleteRunNRM [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (p q s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl)
    (cid mid n : w64) (il im iu : GoFunc) (hau : ρ.kv.au = false) (HL : srvLevels (GF := GF)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        ⌜E.authMode ≠ .any⌝ ∗ isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗
        srvAuthLb s E ∗
        v3rpc.kvServerAt p s (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) [] .none 0 none) cid mid n ∗
        □ (|==> idCred ρ.ids 1) ∗
        v3rpc.quotaKVServerAt q ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty, #p⟩ s ∗
        srvInterceptorNR il (srvLgReader s) v3rpc.learnerReqOk ∗
        srvInterceptorNR im iprop(True) v3rpc.learnerReqOk ∗
        srvInterceptorNR iu (levelTok 0) v3rpc.learnerReqOk ∗
        srvRevokeBuilt s E ∗ srvRunPool s E γr ∗
        kvWlIsM ρ.kv.au ρ.kv wl ∗
        (srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false : IProp GF) ⊢
      □ grpcRunNRMd (Req := pbDeleteRangeRequestU) (Rep := pbDeleteRangeResponse)
          (@! etcdserverpb._KV_DeleteRange_Handler)
          (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q)
          [il, im, iu] (neverNoSpace (etcdDeleteSpecMWl ρ.kv.au (srvTLSId s) E ρ wl cid mid)) := by
  iintro ⟨#Pv, #Ps, %Hany, #Hsrv, #Hsrd, #Hlb, #Hat, #HNR, #Hq, #Hil, #Him, #Hiu, #Hb, #Hrp, #Hpin, #Hcca⟩
  ihave #Hd := etcd_deleteHandlerNR p s E ρ γr wl cid mid n hau $$ []
  · iframe #; ipureintro; exact Hany
  ihave #Hd1 := grpcHandlerNRMd_slot _ _ iprop(etcdKVSlot s E γr ∗ v3rpc.quotaRd s)
    (srvBemuReader s) _
    (by unfold v3rpc.quotaRd; iintro ⟨HK, Hl, Hb⟩; iframe Hb
        iapply (etcdRunSlot_split s E γr).2; iframe)
    (by unfold v3rpc.quotaRd; iintro ⟨H, Hb⟩
        ihave ⟨HK, Hl⟩ := (etcdRunSlot_split s E γr).1 $$ H; iframe) $$ Hd
  ihave #Hqd := quotaKV_promotedHandlerNRMd (neverNoSpace (etcdDeleteSpecMWl ρ.kv.au (srvTLSId s) E ρ wl cid mid)) q s
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty, #p⟩
    iprop(etcdKVSlot s E γr ∗ v3rpc.quotaRd s) go!"DeleteRange" inferInstance $$ [Hq Hd1]
  · iframe #
  ihave #Hqd' := etcd_quotaHandlerNR_lent _ (etcdKVSlot s E γr) s _ $$ Hqd
  ihave #Hics : srvInterceptorsNR (GF := GF) v3rpc.learnerReqOk [il, im, iu] (etcdIcRs s) $$ []
  · unfold etcdIcRs srvInterceptorsNR srvInterceptorsNR srvInterceptorsNR srvInterceptorsNR
    iframe #
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  ihave #Hmd := etcd_deleteMethodNRMd q _ _ _ (neverNoSpace (etcdDeleteSpecMWl ρ.kv.au (srvTLSId s) E ρ wl cid mid))
    $$ [Hqd' Ppb Hics]
  · iframe #
  ihave #Hmd' := etcd_runNR_of_slot (@! etcdserverpb._KV_DeleteRange_Handler)
    (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q)
    _ s E γr _ HL $$ [Hmd]
  · unfold etcdGrpcSlot; iframe #
  imodintro
  iexact Hmd'

/-- **`etcd_deleteRunNRM` at the view spec** (rpc-serve, 2026-12-12; `Serve_dist.kvNR.law`'s
`DeleteRange` conjunct, I-N): at KV names `γk` the KV invariant cannot tell from the member's
(`kvCongr`), the receipts bounded, through `etcdDeleteSpecV_M`. -/
theorem etcd_deleteRunNRVW [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (p q s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl)
    (cid mid n : w64) (il im iu : GoFunc) (γk : KVNames) (hau : ρ.kv.au = false) (hρ : ρ.rd = γr)
    (hk : kvCongr γr.kv γk) (hrb : receiptBound GF ≤ 2 ^ 62) (HL : srvLevels (GF := GF)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        ⌜E.authMode ≠ .any⌝ ∗ isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗
        srvAuthLb s E ∗
        v3rpc.kvServerAt p s (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) [] .none 0 none) cid mid n ∗
        □ (|==> idCred ρ.ids 1) ∗
        v3rpc.quotaKVServerAt q ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty, #p⟩ s ∗
        srvInterceptorNR il (srvLgReader s) v3rpc.learnerReqOk ∗
        srvInterceptorNR im iprop(True) v3rpc.learnerReqOk ∗
        srvInterceptorNR iu (levelTok 0) v3rpc.learnerReqOk ∗
        srvRevokeBuilt s E ∗ srvRunPool s E γr ∗
        kvWlIsM ρ.kv.au ρ.kv wl ∗
        (srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false : IProp GF) ⊢
      □ grpcRunNRMd (Req := pbDeleteRangeRequestU) (Rep := pbDeleteRangeResponse)
          (@! etcdserverpb._KV_DeleteRange_Handler)
          (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q)
          [il, im, iu] (neverNoSpace (etcdDeleteSpecVW (GF := GF) γk wl)) := by
  have hk' : kvSame ρ.rd.kv γk := by rw [hρ]; exact kvSame_of_kvCongr hk
  have hD : ∀ md o Φ Ψe, etcdDeleteSpecVW (GF := GF) γk wl md o Φ Ψe ⊢
      |==> etcdDeleteSpecMWl ρ.kv.au (srvTLSId s) E ρ wl cid mid md o Φ Ψe := by
    intro md o Φ Ψe; unfold etcdDeleteSpecVW etcdDeleteSpecMWl
    iintro ⟨%Hw, H⟩
    imod (etcdDeleteSpecV_M ρ.kv.au (srvTLSId s) E ρ cid mid γk hk' hrb md o Φ Ψe) $$ H with H
    imodintro; iframe H; ipureintro; exact Hw
  iintro H
  ihave #Hm := etcd_deleteRunNRM p q s E ρ γr wl cid mid n il im iu hau HL $$ H
  imodintro
  iapply (grpcRunNRMd_mono_upd (Req := pbDeleteRangeRequestU) (Rep := pbDeleteRangeResponse)
    _ _ _ (neverNoSpace (etcdDeleteSpecMWl ρ.kv.au (srvTLSId s) E ρ wl cid mid)) (neverNoSpace (etcdDeleteSpecVW γk wl))
    (fun md o Φ Ψe => hD md o Φ (butNoSpace Ψe)))
  iexact Hm

end proofs

end client
end EtcdGrove
end Perennial
