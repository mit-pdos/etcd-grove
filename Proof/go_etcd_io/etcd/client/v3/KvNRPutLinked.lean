/-
**A `Put` through etcd's unary chain, with no refusal** (rpc-serve, 2026-12-12; for `Serve_dist.kvNR.law`,
which took it as the gap `kvNR_put.gap` until then): as `KvNRTxnLinked.lean` for `Txn`:
`v3rpc.put_end_to_endML`, `client.etcd_putHandlerM`, the quota wrapper (`quotaKVServer.Put`, whose
check's own error is no refusal, reproved at `grpcHandlerNRMd`) and the run chain above them, at an
auth-off member with its TLS fallback off, at `srvKVAnsNR` (a put's error is no refusal at its
marshal hint, `kvPutOk_of_serverNR`, `kvOut_nrL`). The proofs are their originals', with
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

/-- **`put_end_to_endML` with no refusal**: at an auth-off member with its TLS fallback off, the
handler's answers are `srvKVAnsNR`'s (`raftKV_of_serverNR`), so its error is no refusal (`errNR`:
a check's, `checkOut_notRefusal`; the server's, `kvOut_nrL` at the marshal hint). -/
theorem put_end_to_endNRL [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl) (c : w64)
    (cid mid n : w64) (ctx : GoInterface) (tok : Option GoString) (r : Loc) (o : OpFull) (F : mvcc.Log)
    (d : KVDep GF) (na : Nat) (hau : ρ.kv.au = false) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        ⌜E.authMode ≠ .any⌝ ∗ isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗
        kvServerAt p s (srvKVAnsM ρ.kv.au s E ρ γr wl c F d na tok) cid mid n ∗
        srvCall s ρ ctx ∗ srvRdCall s E γr c ∗ srvApi.kvLogLb E.γs F ∗ auth.authPubLbM E.authMode na ∗
        txn.putRequestIsU r o ∗ putReqMarshalOk r o ∗ kvDepOwnM ρ.kv.au s E ρ γr tok d ∗
        ⌜kvDepPreML ρ.kv.au ρ.kv.lm wl d (.put o)⌝ ∗
        □ (⌜ρ.kv.au = true⌝ → auth.ctxToken ctx tok) ∗
        kvWlIsM ρ.kv.au ρ.kv wl ∗
        (srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false : IProp GF) }}
      (App (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty @!! go!"Put")) (Val #ctx))
        (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
        (match putCheck o with
        | some e => checkOut e resp err ∗ srvCall s ρ ctx ∗ srvRdCall s E γr c ∗ kvDepOwnM ρ.kv.au s E ρ γr tok d
        | none =>
          (⌜err = GoInterface.nil ∧ resp ≠ null⌝ ∗ ∃ (h : Loc) (rv rv' : w64),
              structFieldRef etcdserverpb.PutResponse go!"Header" resp ↦□ h ∗ hdrFilled h cid mid ∗
              hdrRevOut (mvcc.api.revRd E.γ true) h rv rv' ∗ srvRdCall s E γr c ∗
              putAppliedOk s E ρ.rd F o (opDepQ d) resp rv ∗
              (⌜ρ.kv.au = true⌝ → writeGrantOn (srvTLSId s) E ρ tok (irrPut o))) ∨
          (⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗ ∃ e : GoInterface,
            srvRdCall s E γr c ∗ putErrOk s E ρ F o e ∗ putErrDesc o (opDepQ d) (fun _ => iprop(True)) err)) ∗
        errNR err ∗ go_etcd_io.etcd.cache.v3.srvErrOk err }} := by
  iintro %Φ ⟨#Pv, #Ps, %Hany, #Hsrv, #Hsrd, #Hlb, #Hat, Hc, Hc0, #HF, #Hna, #Hr, #HrH, Hdep, %Hpre, #HtokC, #Hpin, #Hcca⟩ HΦ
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
  iapply (kvServer.wp_Put p s (srvKVAnsNR ρ.kv.au s E ρ γr wl c F d na tok) cid mid n ctx r o) $$ [Hc Hc0 Hdep]
  · iframe #; simp only [srvKVAnsNR, srvKVAnsM]; iframe Hc Hc0 Hdep HF Hna HtokC Hpin; ipureintro
    exact Hpre
  inext
  iintro %resp %err ⟨Hpost, #HSe⟩
  cases hc : putCheck o with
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
    ihave ⟨Hpost, #Hnr⟩ := kvOut_nrL (srvKVAnsNR ρ.kv.au s E ρ γr wl c F d na tok) (.put o) _
      (fun _ => rfl) (fun _ h => h.2) cid mid _ resp err $$ Hpost
    iapply HΦ
    iframe HSe Hnr
    simp only [kvOut, srvKVAnsNR, srvKVAnsM]
    icases Hpost with (Hok | ⟨%Herr, %e, %Hne, ⟨⟨Hrc, Hpe, Hrr, #Hps, -⟩, -⟩, #Hgo0⟩)
    · ileft; iexact Hok
    ihave #Hgo := grpcErrOut_mono _ kvMsgOk
      (fun m h => h.1) e err _ $$ Hgo0
    iright
    isplitr
    · ipureintro; exact Herr
    iexists e
    iframe Hrc Hpe
    ihave #Pr : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 $$ []
    · iPkgInit
    ihave #Pa : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth $$ []
    · iPkgInit
    ihave #Pe : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
    · iPkgInit
    ihave #Pc : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
    · iPkgInit
    iapply putErrDesc_mono o (opDepQ d) (permDescOf e)
    isplitl []
    · iintro !> %m -; itrivial
    iapply putErrDesc_of_grpcErrOut o (opDepQ d) e err Hne $$ Pc Pr Pa Pe Hps Hrr Hgo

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

/-- **etcd's `Put` handler returns no refusal** (`etcd_putHandlerM`'s, at `grpcHandlerNRMd`, from
`put_end_to_endNRL`), at an auth-off member with its TLS fallback off. -/
theorem etcd_putHandlerNR [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl)
    (cid mid n : w64) (hρ : ρ.kv.au = false → ρ.rd = γr) (hau : ρ.kv.au = false) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        ⌜E.authMode ≠ .any⌝ ∗ isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗
        srvAuthLb s E ∗
        v3rpc.kvServerAt p s (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) [] .none 0 none) cid mid n ∗
        □ (|==> idCred ρ.ids 1) ∗ kvWlIsM ρ.kv.au ρ.kv wl ∗
        (srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false : IProp GF) ⊢
      grpcHandlerNRMd (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty @!!
      go!"Put") (etcdRunSlot s E γr) (etcdPutSpecMWl ρ.kv.au (srvTLSId s) E ρ wl cid mid) := by
  iintro ⟨#Pv, #Ps, %Hany, #Hsrv, #Hsrd, #Hlb, #Hat, #HNR, #Hpin, #Hcca⟩
  unfold grpcHandlerNRMd
  iintro %o %Φ %Ψe %ci %cd %r !> %Ψ ⟨Hslot, #Hctx, #Hrc, #Hr, Hspec⟩ HΨ
  ihave #Htr := ctxTraceIs_none_of_runCtx ci $$ Hrc
  -- the frozen request gives `txn.putRequestIsU`, which the handler's spec takes; `Hrq` keeps it
  ihave #Hrq := Hr
  iclear Hr
  rw [show (pbPutRequestU (GF := GF)).recv r o = putReqRecvU r o from rfl]
  ihave #Hr := putReqRecvU_isU r o $$ Hrq
  ihave #HrH := putReqRecvU_marshalOk r o $$ Hrq
  iunfold grpcSpecAt at Hspec
  icases Hspec with ⟨%md, #Hmd, Hspec⟩
  ihave #HtokC0 := auth.ctxToken_of_ctxInMD ci md $$ Hmd
  ihave #HtokC : iprop(□ (⌜ρ.kv.au = true⌝ → auth.ctxToken (GoInterface.ok ci) (auth.mdTokenOf md))) $$ []
  · iintro !> -; iexact HtokC0
  iunfold etcdPutSpecMWl, etcdPutSpecM, etcdPutSpecMW at Hspec
  icases Hspec with ⟨%Hwl, %L₁, #HL₁, #HΨe, %F, #HF, Hspec⟩
  ihave ⟨%d, Hdep, %Hdp, %Hl0, Hk⟩ : iprop(∃ d : v3rpc.KVDep GF,
      v3rpc.kvDepOwnM ρ.kv.au s E ρ γr (auth.mdTokenOf md) d ∗
      ⌜v3rpc.kvDepPreML ρ.kv.au ρ.kv.lm wl d (.put o)⌝ ∗ ⌜ρ.kv.au = false → o.leaseID = W64 0⌝ ∗
      ((∀ m : PutRespM, putReplied E ρ.rd F o (v3rpc.opDepQ d) cid mid m -∗
        (⌜ρ.kv.au = false⌝ → kvRevLb ρ.rd.kv m.hdr.revision) -∗
        (⌜ρ.kv.au = true⌝ → v3rpc.writeGrantOn (srvTLSId s) E ρ (auth.mdTokenOf md) (irrPut o)) -∗
        Φ m) ∧
       ((∃ σ : KVState, v3rpc.opDepQ d σ ∗ ⌜putRefusedAt o σ⌝) -∗
        Ψe go_etcd_io.etcd.cache.v3.keyNotFoundDesc)))
      $$ [Hspec]
  · icases Hspec with ⟨%Q, %Hpl, Hau, Hk⟩
    iexists (.op1 (.put o) Q)
    rw [show v3rpc.kvDepOwnM (GF := GF) ρ.kv.au s E ρ γr (auth.mdTokenOf md)
      (.op1 (.put o) Q) = v3rpc.kvOpAuM ρ.kv.au (srvTLSId s) E ρ (auth.mdTokenOf md) (.put o) Q
      from rfl]
    isplitl [Hau]
    · iexact Hau
    isplitr
    · ipureintro; exact ⟨⟨⟨Q, rfl⟩, Hpl⟩, Hwl⟩
    isplitr
    · ipureintro
      intro hoff
      rcases Hpl with h | h
      · exact h
      · rw [hoff] at h; cases h.1
    simp only [v3rpc.opDepQ]
    iexact Hk
  rw [v3rpc.kvServerAt_revR p s (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) [] .none 0 none)
    (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) F d 0 (auth.mdTokenOf md)) cid mid n rfl]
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
  iapply wp_fupd
  iapply (v3rpc.put_end_to_endNRL p s E ρ γr wl (W64 0) cid mid n (GoInterface.ok ci) (auth.mdTokenOf md) r o F d 0 hau) $$
    [Hlt Hsr Hlg Hrd Hard Hid Hdep]
  · iframe #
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
    ipureintro; exact Hdp
  inext
  iintro %resp %err ⟨Hpost, #Hnr, #HSe⟩
  cases hc : v3rpc.putCheck o with
  | some e =>
    icases Hpost with ⟨#Hco, Hc, Hc0, -⟩
    unfold v3rpc.srvCall
    icases Hc with ⟨%ci', %cd', -, -, -, -, -, -, -, Hlt⟩
    iunfold v3rpc.checkOut at Hco
    icases Hco with ⟨%Hre, #Hev⟩
    -- (kvscw P4, #84) a put's check error has no KV refusal's description
    ihave #Prt : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes $$ []
    · iPkgInit
    ihave #Hdesc := v3rpc.checkErr_descIs e err $$ Prt Hev
    iunfold txn.errVarIs at Hev
    icases Hev with ⟨%e', -, %He'⟩
    imodintro
    ihave Hed : iprop(handlerErrOut Ψe err) $$ []
    · unfold handlerErrOut
      iexists e.desc
      iframe Hdesc
      iintro -
      iapply HΨe $$ %_ %(Or.inr (v3rpc.putCheck_desc hc))
      iintro %ha
      rw [hau] at ha; cases ha.1
    ihave #HSo : srvOutOk (pbPutResponse (GF := GF)).ty resp err $$ []
    · rw [Hre]; iapply srvOutOk_null $$ HSe
    iapply HΨ
    iframe Hed HSo Hnr
    isplitl [Hlt Hc0 Hrvs]
    · iapply etcdRunSlot_back s E γr (W64 0)
      iframe
    iintro %Hnil
    rw [He'] at Hnil; cases Hnil
  | none =>
    icases Hpost with (⟨%Herr, %h, %rv, %rv', #Hh, Hf, -, Hc0, Hap, #Hg⟩ | ⟨%Herr, %e, Hc0, Hep, Hpd⟩)
    · obtain ⟨rfl, Hrn⟩ := Herr
      iunfold v3rpc.putAppliedOk at Hap
      icases Hap with ⟨Hlt, Hap⟩
      iunfold v3rpc.putApplied at Hap
      ihave %Hew := envWitOk_of_readM ρ.kv.au s E γr $$ Hsrd
      have : ∀ l, Persistent (E.Nx l) := Hew.1
      icases Hap with ⟨%hm, %x, %x', %l, %skip, %Hst, Hout, #Hrt, #Hcert, Htok, #Hwit, #Hcok, #Hrcpt, %Hwf, HQv⟩
      imod readM_keys ρ.kv.au s E γr x'.log $$ Hsrd Hcok with %Hkeys
      -- with auth off, the KV has reached the put's revision (`kvRevLb_of_srvRevLb`), as
      -- `etcd_putHandlerM` showed
      have hlog := kvs_put_applied_log o hm x x' l skip Hst.1
      ihave Hrv : iprop(|={⊤}=> (⌜ρ.kv.au = false⌝ → kvRevLb ρ.rd.kv (W64 (x.log.length : Int)))) $$ []
      · by_cases hon : ρ.kv.au = false
        · ihave #HU := srvKVInvsU_of_readM ρ.kv.au s E γr $$ Hsrd
          ihave #Hlb : srvRevLb E (sint.Z (W64 (x.log.length : Int))) $$ []
          · iunfold srvRevLb
            iexists x'.log
            iframe Hcert Hcok
            ipureintro
            rw [hlog, List.length_append]
            have : sint.Z (W64 (x.log.length : Int)) = (x.log.length : Int) := by word
            rw [this]; simp only [List.length_singleton]; omega
          imod (kvRevLb_of_srvRevLbM s E γr (W64 (x.log.length : Int))) $$ HU Hlb with #Hrv
          imodintro
          iintro -
          rw [hρ hon]
          iexact Hrv
        · imodintro
          iintro %h
          exact absurd h hon
      iunfold apply.putOutcomeIs at Hout
      icases Hout with ⟨#Hpr, -⟩
      ihave #Hpr0 := Hpr
      iunfold txn.putResponseIs at Hpr
      icases Hpr with ⟨-, %h2, %pk, #Hh2, %Hh2n, #Hrev, #Hpk, #Hprev⟩
      icombine Hh Hh2 gives %Heq
      subst Heq
      iunfold v3rpc.hdrFilled at Hf
      icases Hf with ⟨-, %t, %ld, Hcid, Hmid, Ht, Hl⟩
      ipersist Hcid
      ipersist Hmid
      ipersist Ht
      ipersist Hl
      imod Hrv with #Hrv
      imodintro
      ihave Hed := handlerErrOut_nil (GF := GF) Ψe
      ihave #Hsend := putRespSend_of_server resp h _ _ cid mid t ld $$ Hpr0 Hrt Hh Hcid Hmid Ht Hl
      ihave #Hlg := putRespSend_log resp _ $$ Hsend
      ihave #HSo := srvOutOk_intro (pbPutResponse (GF := GF)).ty resp _ $$ HSe Hlg
      iapply HΨ
      iframe Hed HSo Hnr
      isplitl [Hlt Hc0 Hrvs]
      · iapply etcdRunSlot_back s E γr (W64 0)
        iframe
      iintro -
      iexists (PutRespM.mk (HdrM.mk cid mid (W64 (x.log.length : Int)) t ld)
        (if o.base.prevKV then mvcc.findKey o.key (mvcc.stateAfter x.log) else none))
      isplitl []
      · simp only [pbPutResponse]
        iexact Hsend
      · icases Hk with ⟨Hk, -⟩
        iapply Hk $$ %(PutRespM.mk (HdrM.mk cid mid (W64 (x.log.length : Int)) t ld)
          (if o.base.prevKV then mvcc.findKey o.key (mvcc.stateAfter x.log) else none))
          [Htok HQv] Hrv Hg
        unfold putReplied
        ihave #Hsc : srvLogCert E x'.log $$ []
        · unfold srvLogCert; iframe #; ipureintro; exact Hwf
        iexists hm, x, x', l, skip
        iframe Htok HQv
        iframe #
        ipureintro
        exact ⟨⟨Hst.1, rfl, rfl, rfl, rfl, Hst.2.2⟩, Hkeys⟩
    · iunfold v3rpc.putErrOk at Hep
      icases Hep with ⟨Hlt, -⟩
      imodintro
      -- (kvscw P4, #84) key-not-found only for a refused put (`putErrDesc`)
      iunfold v3rpc.putErrDesc at Hpd
      icases Hpd with ⟨%m, #Dm, Hm, #Wm⟩
      ihave Hed : iprop(handlerErrOut Ψe err) $$ [Hm Hk]
      · unfold handlerErrOut
        iexists m
        iframe Dm
        iintro -
        icases Hm with (%Hm | ⟨%Hm, Hr⟩)
        · iapply HΨe $$ %_ %(Or.inr Hm)
          iintro %ha; rw [hau] at ha; cases ha.1
        · by_cases hon : ρ.kv.au = true
          · iapply HΨe $$ %_ %(Or.inl hon)
            iintro %ha; rw [hau] at ha; cases ha.1
          · ihave Hr := Hr $$ %(Hl0 (by simpa using hon))
            icases Hk with ⟨-, Hk⟩
            rw [Hm]
            iapply Hk $$ Hr
      ihave #HSo : srvOutOk (pbPutResponse (GF := GF)).ty resp err $$ []
      · rw [Herr.1]; iapply srvOutOk_null $$ HSe
      iapply HΨ
      iframe Hed HSo Hnr
      isplitl [Hlt Hc0 Hrvs]
      · iapply etcdRunSlot_back s E γr (W64 0)
        iframe
      iintro %Hnil
      exact absurd Hnil Herr.2

/-- **`quotaKVServer.Put` returns what its inner method returns** (`v3rpc.quotaKVServer.Put.wp_proof`,
reproved at `grpcHandlerNRMd`; the check's own error is no refusal, `quotaErr_ok`). -/
theorem v3rpc.quotaKVServer.Put.wp_proofNR {Req Rep : ProtoMsg GF} (Spec : GrpcSpecMd Req Rep) (hNS : v3rpc.noSpaceOk Spec) (q s : Loc)
    (kv : GoInterfaceOk) (S : IProp GF) (m : Req.M) (Φr : Rep.M → IProp GF)
    (Ψe : GoString → IProp GF) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (r : Loc) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      v3rpc.quotaKVServerAt q kv s ∗ grpcHandlerNRMd #(methods kv.ty go!"Put" kv.v) iprop(S ∗ srvLgReader s) Spec ∗
      S ∗ v3rpc.quotaRd s ∗ v3rpc.quotaRaiseOk s S ∗
      context.isContext ci cd ∗ grpcRunCtx ci ∗ Req.recv r m ∗
      apply.quotaReqOk (go.GoType.PointerType etcdserverpb.PutRequest.ty) r ∗ grpcSpecAt Spec ci m Φr Ψe }}
    (App (App (Val (q @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty @!! go!"Put"))
      (Val #(GoInterface.ok ci))) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); S ∗ v3rpc.quotaRd s ∗
      (⌜err = GoInterface.nil⌝ -∗ ∃ m' : Rep.M, Rep.send resp m' ∗ Φr m') ∗
      handlerErrOut Ψe err ∗ srvOutOk Rep.ty resp err ∗ errNR err }} := by
  wp_start_folded as ⟨#Hq, #Hh, HS, Hqr, #Hraise, #Hctx, #Hrc, #Hr, #Hquota, HSpec⟩
  iunfold grpcSpecAt at HSpec
  icases HSpec with ⟨%md, #Hmd, HSpec⟩
  rw [method_unfold (t := go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) (m := go!"Put")]
  wp_call
  iunfold v3rpc.quotaKVServerAt at Hq
  icases Hq with ⟨%Hqn, #Hkv, #Hqa⟩
  wp_auto
  wp_apply v3rpc.quotaAlarmer.wp_check _ s ci cd md r (go.GoType.PointerType etcdserverpb.PutRequest.ty) S
    $$ [Hqr HS] as %err ⟨#Hqe, Hqr, HS⟩
  · iframe; iframe #
  cases err with
  | ok ei =>
    -- no room: the check's error, and the service is not called
    ihave ⟨#Hnh, #Hse, #Hnr⟩ := v3rpc.quotaErr_ok ei $$ [] Hqe
    · iPkgInit
    wp_auto
    iapply HΦ
    iframe HS Hqr
    isplitl []
    · iintro %h; cases h
    isplitl [HSpec]
    · iapply v3rpc.quotaErr_out Spec hNS ei md m Φr Ψe $$ Hnh HSpec
    isplitl []
    · iapply srvOutOk_null $$ Hse
    iright; iexact Hnr
  | nil =>
    ihave HSpec : grpcSpecAt Spec ci m Φr Ψe $$ [HSpec]
    · iunfold grpcSpecAt; iexists md; iframe Hmd HSpec
    iunfold v3rpc.quotaRd at Hqr
    icases Hqr with ⟨Hlg, Hbm⟩
    wp_auto
    iunfold grpcHandlerNRMd at Hh
    wp_apply Hh $$ %m %Φr %Ψe %ci %cd %r [HS Hlg HSpec] as %resp %err' ⟨⟨HS, Hlg⟩, Hres, Hd, #Hse, #Hnr⟩
    · iframe; iframe #
    iapply HΦ
    iunfold v3rpc.quotaRd
    iframe
    iframe Hse Hnr

/-- `v3rpc.quotaKV_putHandlerOkMd_of`'s, at `grpcHandlerNRMd`. -/
theorem quotaKV_putHandlerNRMd {Req Rep : ProtoMsg GF} (Spec : GrpcSpecMd Req Rep) (hNS : v3rpc.noSpaceOk Spec) (q s : Loc)
    (kv : GoInterfaceOk) (S : IProp GF)
    (hreq : ∀ r m, Req.recv r m ⊢ apply.quotaReqOk (go.GoType.PointerType etcdserverpb.PutRequest.ty) r) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        v3rpc.quotaKVServerAt q kv s ∗ v3rpc.quotaRaiseOk s S ∗
          grpcHandlerNRMd #(methods kv.ty go!"Put" kv.v) iprop(S ∗ srvLgReader s) Spec ⊢
      grpcHandlerNRMd (q @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty @!! go!"Put")
        iprop(S ∗ v3rpc.quotaRd s) Spec := by
  iintro ⟨#Hp1, #Hp2, #Hq, #Hraise, #Hh⟩
  unfold grpcHandlerNRMd
  iintro %m %Φ %Ψe %ci %cd %r !> %Ψ ⟨⟨HS, Hqr⟩, #Hctx, #Hrc, #Hr, HSpec⟩ HΨ
  ihave #Hquota := hreq r m $$ Hr
  iapply (v3rpc.quotaKVServer.Put.wp_proofNR Spec hNS q s kv S m Φ Ψe ci cd r) $$ [HS Hqr HSpec]
  · iframe; iframe #
    unfold grpcHandlerNRMd
    iexact Hh
  inext
  iintro %resp %err ⟨HS, Hqr, Hres⟩
  iapply HΨ
  iframe

/-- **A `Put`, as grpc runs it, returns no refusal** (`etcd_putMethodMd`'s, through
`wp_unaryHandlerNRMd`). -/
theorem etcd_putMethodNRMd (q : Loc) (S : IProp GF) (ics : List GoFunc) (Rs : List (IProp GF))
    (Spec : GrpcSpecMd (GF := GF) pbPutRequestU pbPutResponse) :
    grpcHandlerNRMd (q @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty @!! go!"Put")
        iprop(S ∗ [∗list] R ∈ Rs, R) Spec ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
        srvInterceptorsNR v3rpc.learnerReqOk ics Rs ⊢
      grpcMethodNRMd (@! etcdserverpb._KV_Put_Handler)
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q)
        ics iprop(S ∗ [∗list] R ∈ Rs, R) Spec := by
  iintro ⟨#Hh, #Ppb, #Hics⟩
  unfold grpcMethodNRMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨⟨HS, HRs⟩, #Hctx, #Hrc, Hdec, #Hch, HSpec⟩ HΨ
  ihave #Hbl : iprop(□ ∀ l : Loc, l ↦ (zero_val etcdserverpb.PutRequest) -∗
      (pbPutRequestU (GF := GF)).blank l) $$ []
  · iintro !> %l Hl; simp only [pbPutRequestU, pbPutRequest]; iexact Hl
  ihave #HQr : iprop(□ ∀ l : Loc, (pbPutRequestU (GF := GF)).recv l m -∗
      v3rpc.learnerReqOk (interface.mkOk (go.GoType.PointerType etcdserverpb.PutRequest.ty) #l)) $$ []
  · iintro !> %l #Hr
    iapply (putReq_learnerOk l m)
    iexact Hr
  iapply (wp_unaryHandlerNRMd (V := etcdserverpb.PutRequest)
    (pkg := pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb) etcdserverpb._KV_Put_Handler
    etcdserverpb.KVServer.ty etcdserverpb.PutRequest.ty etcdserverpb.PutResponse.ty go!"Put"
    go!"/etcdserverpb.KV/Put" (by decide) pbPutRequestU pbPutResponse Spec
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty, #q⟩
    S ics Rs v3rpc.learnerReqOk m Φ Ψe ci cd dec ui rfl rfl v3rpc.QuotaKVServerIsKVServer.is_kv)
    $$ [HS HRs HSpec Hdec]
  · iframe; iframe #
  inext
  iintro %resp %err ⟨HS, HRs, Hres, Hed⟩
  iapply HΨ
  iframe

/-- **etcd's `Put`, as grpc runs it through `[il, im, iu]`, returns no refusal, in the server's
mode** (`etcd_kvRunOksM`'s `Put` conjunct, at `grpcRunNRMd`). -/
theorem etcd_putRunNRM [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (p q s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl)
    (cid mid n : w64) (il im iu : GoFunc) (hau : ρ.kv.au = false) (hρ : ρ.rd = γr)
    (HL : srvLevels (GF := GF)) :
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
      □ grpcRunNRMd (Req := pbPutRequestU) (Rep := pbPutResponse) (@! etcdserverpb._KV_Put_Handler)
          (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q)
          [il, im, iu] (etcdPutSpecMWl ρ.kv.au (srvTLSId s) E ρ wl cid mid) := by
  iintro ⟨#Pv, #Ps, %Hany, #Hsrv, #Hsrd, #Hlb, #Hat, #HNR, #Hq, #Hil, #Him, #Hiu, #Hb, #Hrp, #Hpin, #Hcca⟩
  ihave #Hp := etcd_putHandlerNR p s E ρ γr wl cid mid n (fun _ => hρ) hau $$ []
  · iframe #; ipureintro; exact Hany
  ihave #Hp1 := grpcHandlerNRMd_slot _ (etcdRunSlot s E γr)
    iprop(etcdKVSlot s E γr ∗ srvLgReader s) iprop(True) _
    (by iintro H; isplitl [H]
        · iapply (etcdRunSlot_split s E γr).2; iexact H
        itrivial)
    (by iintro ⟨H, -⟩; iapply (etcdRunSlot_split s E γr).1; iexact H) $$ Hp
  ihave #Hqp := quotaKV_putHandlerNRMd (etcdPutSpecMWl ρ.kv.au (srvTLSId s) E ρ wl cid mid) (etcdPutSpecMWl_noSpace _ _ _ _ _ _ _) q s
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty, #p⟩ (etcdKVSlot s E γr)
    (by intro r m
        change putReqRecvU (GF := GF) r m ⊢ _
        refine (putReqRecvU_isU r m).trans ?_
        iintro HrU
        ihave Hr := txn.putRequestIsU_base r m $$ HrU
        iunfold apply.quotaReqOk
        ileft
        isplitr
        · ipureintro; rfl
        iexists m; iexact Hr) $$ []
  · iframe #
    iapply quotaRaiseOk_kvSlot s E ρ γr
    iframe #
  ihave #Hqp' := etcd_quotaHandlerNR_lent _ (etcdKVSlot s E γr) s _ $$ Hqp
  ihave #Hics : srvInterceptorsNR (GF := GF) v3rpc.learnerReqOk [il, im, iu] (etcdIcRs s) $$ []
  · unfold etcdIcRs srvInterceptorsNR srvInterceptorsNR srvInterceptorsNR srvInterceptorsNR
    iframe #
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  ihave #Hmp := etcd_putMethodNRMd q _ _ _ (etcdPutSpecMWl ρ.kv.au (srvTLSId s) E ρ wl cid mid)
    $$ [Hqp' Ppb Hics]
  · iframe #
  ihave #Hmp' := etcd_runNR_of_slot (@! etcdserverpb._KV_Put_Handler)
    (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q)
    _ s E γr _ HL $$ [Hmp]
  · unfold etcdGrpcSlot; iframe #
  imodintro
  iexact Hmp'

/-- **`etcd_putRunNRM` at the view spec** (rpc-serve, 2026-12-12; `Serve_dist.kvNR.law`'s `Put`
conjunct, I-N): at KV names `γk` the KV invariant cannot tell from the member's (`kvCongr`), the
receipts bounded, through `etcdPutSpecV_M`. -/
theorem etcd_putRunNRVW [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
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
      □ grpcRunNRMd (Req := pbPutRequestU) (Rep := pbPutResponse) (@! etcdserverpb._KV_Put_Handler)
          (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q)
          [il, im, iu] (etcdPutSpecVW (GF := GF) γk wl) := by
  have hk' : kvSame ρ.rd.kv γk := by rw [hρ]; exact kvSame_of_kvCongr hk
  have hP0 : ∀ md o Φ Ψe, etcdPutSpecV (GF := GF) γk md o Φ Ψe ⊢
      |==> etcdPutSpecM ρ.kv.au (srvTLSId s) E ρ cid mid md o Φ Ψe := by
    rw [hau]; exact etcdPutSpecV_M (srvTLSId s) E ρ cid mid γk hk' hrb
  have hP : ∀ md o Φ Ψe, etcdPutSpecVW (GF := GF) γk wl md o Φ Ψe ⊢
      |==> etcdPutSpecMWl ρ.kv.au (srvTLSId s) E ρ wl cid mid md o Φ Ψe := by
    intro md o Φ Ψe; unfold etcdPutSpecVW etcdPutSpecMWl
    iintro ⟨%Hw, H⟩; imod (hP0 md o Φ Ψe) $$ H with H; imodintro; iframe H; ipureintro; exact Hw
  iintro H
  ihave #Hm := etcd_putRunNRM p q s E ρ γr wl cid mid n il im iu hau hρ HL $$ H
  imodintro
  iapply (grpcRunNRMd_mono_upd (Req := pbPutRequestU) (Rep := pbPutResponse) _ _ _ _ _ hP)
  iexact Hm

end proofs

end client
end EtcdGrove
end Perennial
