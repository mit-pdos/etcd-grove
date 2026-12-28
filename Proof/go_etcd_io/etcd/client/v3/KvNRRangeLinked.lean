/-
**`Range` through etcd's unary chain, with no refusal** (hServe kvnr item 3, 2026-12-10; for
`Serve_dist.kvNR.law`): `v3rpc.range_end_to_endM`, `client.etcd_rangeHandlerM` and the run chain above
them at an auth-off member with its TLS fallback off, at the server's answers `srvKVAnsNR`
(`KVAnsNR.lean`), each also giving that the error is no refusal (`errNR`; `UnaryHandlerNR.lean`).
The proofs are their originals', with `srvKVAnsNR` for `srvKVAnsM` and the extra conjunct carried.
A linking module (it applies the linked results). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.Results
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.KVAnsNR
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.NoSpaceDesc
public import Proof.go_etcd_io.etcd.client.v3.NoSpaceSpecOn
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.UnaryHandlerNR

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

/-- **`range_end_to_endM` with no refusal**: at an auth-off member with its TLS fallback off, the
handler's answers are `srvKVAnsNR`'s (`raftKV_of_serverNR`), so its error is no refusal (`errNR`:
a check's, `checkOut_notRefusal`; the server's, `kvOut_range_nr`). -/
theorem range_end_to_endNR [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl)
    (c : w64) (cid mid n : w64) (ctx : GoInterface) (tok : Option GoString) (r : Loc) (o : OpFull) (F : mvcc.Log) (d : KVDep GF) (na : Nat)
    (hau : ρ.kv.au = false) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        ⌜E.authMode ≠ .any⌝ ∗ isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗
        kvServerAt p s (srvKVAnsM ρ.kv.au s E ρ γr wl c F d na tok) cid mid n ∗
        srvCall s ρ ctx ∗ srvRdCall s E γr c ∗ srvApi.kvLogLb E.γs F ∗ auth.authPubLbM E.authMode na ∗ txn.rangeRequestIs r o ∗
        (∃ rc : EtcdPb.RangeReqC, EtcdPb.rangeReqRoC r rc) ∗
        kvDepOwnM ρ.kv.au s E ρ γr tok d ∗ ⌜kvDepPreM ρ.kv.au d (.range o)⌝ ∗
        □ (⌜ρ.kv.au = true⌝ → auth.ctxToken ctx tok) ∗
        kvWlIsM ρ.kv.au ρ.kv wl ∗
        (srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false : IProp GF) }}
      (App (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty @!! go!"Range")) (Val #ctx))
        (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
        (match rangeCheck o with
        | some e => checkOut e resp err ∗ srvCall s ρ ctx ∗ srvRdCall s E γr c ∗ kvDepOwnM ρ.kv.au s E ρ γr tok d
        | none =>
          (⌜err = GoInterface.nil ∧ resp ≠ null⌝ ∗ ∃ (h : Loc) (rv rv' : w64),
              structFieldRef etcdserverpb.RangeResponse go!"Header" resp ↦□ h ∗
              hdrFilled h cid mid ∗ hdrRevOut (mvcc.api.revRd E.γ true) h rv rv' ∗
              srvRdCall s E γr c ∗ idCred ρ.ids 1 ∗ srvLeadTimeReader s ∗
              rangeAnsOkM ρ.kv.au E γr c F o resp rv (rangeDepQM ρ.kv.au γr.kv d) ∗
              (⌜ρ.kv.au = true⌝ → rangeAuthed (srvTLSId s) E γr c na tok o)) ∨
          (⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗
            srvRdCall s E γr c ∗ idCred ρ.ids 1 ∗ srvLeadTimeReader s ∗
            rangeErrDesc E γr c F o (rangeDepQM ρ.kv.au γr.kv d)
              (fun m => iprop(⌜m ≠ go_etcd_io.etcd.cache.v3.noSpaceDesc⌝)) err)) ∗
        errNR err ∗ go_etcd_io.etcd.cache.v3.srvErrOk err }} := by
  iintro %Φ ⟨#Pv, #Ps, %Hany, #Hsrv, #Hsrd, #Hlb, #Hat, Hc, Hc0, #HF, #Hna, #Hr, #HrC, Hdep, %Hpre, #HtokC, #Hpin, #Hcca⟩ HΦ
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
  iapply (kvServer.wp_Range p s (srvKVAnsNR ρ.kv.au s E ρ γr wl c F d na tok) cid mid n ctx r o) $$ [Hc Hc0 Hdep]
  · iframe #; simp only [srvKVAnsNR, srvKVAnsM]; iframe Hc Hc0 Hdep HF Hna HtokC Hpin; ipureintro
    exact (kvDepPreML_of_M _ _ _ _ _ Hpre trivial)
  inext
  iintro %resp %err ⟨Hpost, #HSe⟩
  cases hc : rangeCheck o with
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
    ihave ⟨Hpost, #Hnr⟩ := kvOut_range_nr ρ.kv.au s E ρ γr wl c F d na tok cid mid o _ resp err $$ Hpost
    iapply HΦ
    iframe HSe Hnr
    simp only [kvOut, srvKVAnsNR, srvKVAnsM]
    icases Hpost with (Hok | ⟨%Herr, %e, %Hne, ⟨⟨Hcr, Hid, Hlt, #HrO, -⟩, -⟩, #Hgo⟩)
    · ileft; iexact Hok
    iright
    isplitr
    · ipureintro; exact Herr
    iframe Hcr Hid Hlt
    -- (k8s etcd3 7c-2 part 2, S4/S5) what the gRPC error says of the read
    ihave #Pm : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc $$ []
    · iPkgInit
    ihave #Pa : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth $$ []
    · iPkgInit
    ihave #Pe : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
    · iPkgInit
    ihave #Hgo' := grpcErrOut_mono _ rangeMsgOk (fun m h => h.1) e err _ $$ Hgo
    ihave #Pc : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
    · iPkgInit
    iapply rangeErrDesc_mono _ _ _ _ _ _ (permDescOf e)
    isplitl []
    · -- (#89) never the no-space one: a read's error is not `ErrNoSpace`
      iapply permDescOf_ne_noSpace _ _ _ _ _ _ e $$ Pm Pa Pe HrO
    iapply rangeErrDesc_of_grpcErrOut _ _ _ _ _ _ e err Hne $$ Pc Pm Pa Pe HrO Hgo'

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

/-- **etcd's `Range` handler returns no refusal** (`etcd_rangeHandlerM`'s, at `grpcHandlerNRMd`, from
`range_end_to_endNR`), at an auth-off member with its TLS fallback off. -/
theorem etcd_rangeHandlerNR [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl)
    (cid mid n : w64) (hau : ρ.kv.au = false) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        ⌜E.authMode ≠ .any⌝ ∗ isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗
        srvAuthLb s E ∗
        v3rpc.kvServerAt p s (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) [] .none 0 none) cid mid n ∗
        □ (|==> idCred ρ.ids 1) ∗
        kvWlIsM ρ.kv.au ρ.kv wl ∗
        (srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false : IProp GF) ⊢
      grpcHandlerNRMd (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty @!!
      go!"Range") (etcdRunSlot s E γr) (neverNoSpace (etcdRangeSpecM ρ.kv.au (srvTLSId s) E γr cid mid)) := by
  iintro ⟨#Pv, #Ps, %Hany, #Hsrv, #Hsrd, #Hlb, #Hat, #HNR, #Hpin, #Hcca⟩
  ihave %hEon := isServerReqM_authOn _ s E ρ $$ Hsrv
  unfold grpcHandlerNRMd
  iintro %o %Φ %Ψe %ci %cd %r !> %Ψ ⟨Hslot, #Hctx, #Hrc, #Hr, Hspec⟩ HΨ
  ihave #Htr := ctxTraceIs_none_of_runCtx ci $$ Hrc
  rw [show (pbRangeRequestU (GF := GF)).recv r o = rangeReqRecvU r o from rfl]
  ihave ⟨#Hr, #HrC⟩ := rangeReqRecvU_is r o $$ Hr
  iunfold grpcSpecAt at Hspec
  icases Hspec with ⟨%md, #Hmd, Hspec⟩
  ihave #HtokC0 := auth.ctxToken_of_ctxInMD ci md $$ Hmd
  ihave #HtokC : iprop(□ (⌜ρ.kv.au = true⌝ → auth.ctxToken (GoInterface.ok ci) (auth.mdTokenOf md))) $$ []
  · iintro !> -; iexact HtokC0
  iunfold neverNoSpace, etcdRangeSpecM, etcdRangeSpecMW at Hspec
  icases Hspec with ⟨%c, %F, %Q, %na, #Hc0, #HF, #Hna, Hdq, HΨc, #HΨo, HΨr, Hk⟩
  ihave ⟨%d, Hdep, %Hdp, %Hdd⟩ : iprop(∃ d : v3rpc.KVDep GF, v3rpc.kvDepOwn ρ γr d ∗
      ⌜v3rpc.kvDepPre d (.range o)⌝ ∗
      ⌜(d = .none ∧ Q = fun _ => iprop(True)) ∨ d = .read Q⌝) $$ [Hdq]
  · icases Hdq with (%HQ | ⟨%Hser, #Hau⟩)
    · iexists .none
      rw [show v3rpc.kvDepOwn (GF := GF) ρ γr .none = iprop(True) from rfl]
      isplitr
      · itrivial
      ipureintro
      exact ⟨(fun Q' h => by cases h), Or.inl ⟨rfl, HQ⟩⟩
    · iexists (.read Q)
      rw [show v3rpc.kvDepOwn (GF := GF) ρ γr (.read Q) = kvReadAu γr.kv Q from rfl]
      iframe Hau
      ipureintro
      exact ⟨(fun Q' h => by cases h; exact Hser), Or.inr rfl⟩
  rw [v3rpc.kvServerAt_revR p s (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) [] .none 0 none)
    (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl c F d na (auth.mdTokenOf md)) cid mid n rfl]
  iunfold etcdRunSlot, srvReqReader at Hslot
  icases Hslot with ⟨Hlt, ⟨Hsr, Hrvs⟩, Hlg, Hrd, Hard⟩
  ihave #Hspan := spanCtxOk_of_runCtx ci $$ Hrc
  ihave #Hlibc := libCtxOk_of_runCtx ci $$ Hrc
  ihave #Hst := startTimeOk_of_grpcRunCtx ci $$ Hrc
  ihave Hu := HNR
  imod Hu with Hid
  imod (v3rpc.kvDepOwnM_of_dep ρ.kv.au s E ρ γr (auth.mdTokenOf md) d
    (Or.inr (fun o' Q' h => by rcases Hdd with ⟨h', -⟩ | h' <;> rw [h'] at h <;> cases h))) $$ Hdep with Hdep
  iapply wp_fupd
  iapply (v3rpc.range_end_to_endNR p s E ρ γr wl c cid mid n (GoInterface.ok ci) (auth.mdTokenOf md) r o F d na hau) $$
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
    iframe Hc0
    ipureintro; exact Hdp
  inext
  iintro %resp %err ⟨Hpost, #Hnr, #HSe⟩
  cases hc : v3rpc.rangeCheck o with
  | some e =>
    icases Hpost with ⟨#Hco, Hc, Hcr, -⟩
    unfold v3rpc.srvCall
    icases Hc with ⟨%ci', %cd', -, -, -, -, -, -, -, Hlt⟩
    iunfold v3rpc.checkOut at Hco
    icases Hco with ⟨%Hre, #Hev⟩
    ihave #Hev0 := Hev
    iunfold txn.errVarIs at Hev
    icases Hev with ⟨%e', -, %He'⟩
    imodintro
    ihave #HΨa := HΨc $$ %(by simp)
    ihave #Prt : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes $$ []
    · iPkgInit
    ihave #Hdesc := v3rpc.checkErr_descIs e err $$ Prt Hev0
    ihave Hed : iprop(handlerErrOut Ψe err) $$ []
    · unfold handlerErrOut
      iexists e.desc
      iframe Hdesc
      iintro -
      iapply HΨa $$ %_ %(v3rpc.checkErr_descNever e) %(v3rpc.checkErr_desc_ne_noSpace e)
    ihave #HSo : srvOutOk (pbRangeResponse (GF := GF)).ty resp err $$ []
    · rw [Hre]; iapply srvOutOk_null $$ HSe
    iapply HΨ
    iframe Hed HSo Hnr
    isplitl [Hlt Hcr Hrvs]
    · iapply etcdRunSlot_back s E γr c
      iframe
    iintro %Hnil
    rw [He'] at Hnil; cases Hnil
  | none =>
    icases Hpost with (⟨%Herr, %h, %rv, %rv', #Hh, Hf, -, Hcr, -, Hlt, Hans, Hau⟩ |
      ⟨%Herr, Hcr, -, Hlt, HrD⟩)
    · obtain ⟨rfl, Hrn⟩ := Herr
      iunfold v3rpc.rangeAnsOkM at Hans
      ihave %Hew := envWitOk_of_readM ρ.kv.au s E γr $$ Hsrd
      have : ∀ l, Persistent (E.Nx l) := Hew.1
      icases Hans with ⟨%log, #Hcert, #Hcok, #Hrcpt, %Hlog, #Hrl, HQl, Hres, #Hrt⟩
      imod readM_keys ρ.kv.au s E γr log $$ Hsrd Hcok with %Hkeys
      imod kvPastLog_of_readM ρ.kv.au s E γr log $$ Hsrd Hcok with #Hpast
      ihave #HQl' := readQ_of_ansM ρ.kv.au γr d Q o.base.serializable log Hdd $$ HQl
      icases Hres with ⟨%crev, Hres⟩
      iunfold txn.rangeResult at Hres
      icases Hres with (⟨%Hx, -⟩ | ⟨%Hx, -⟩ | ⟨%Hx, %kvs, %more, #Hrr, %Hsel⟩ | ⟨%Hx, -⟩)
      · exact absurd Hx.2 Hrn
      · exact absurd Hx.2.2.2.1 Hrn
      rotate_left
      · exact absurd Hx.2.2 Hrn
      ihave #Hrr0 := Hrr
      iunfold txn.rangeResponseIs at Hrr
      icases Hrr with ⟨-, %h2, %sl, %ps, #Hh2, %Hh2n, #Hrev, #Hkvs, #Hps, #Hkv, #Hmore, #Hcount⟩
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
      ihave #Hsend := rangeRespSend_of_server resp h _ _ _ _ cid mid t ld $$ Hrr0 Hrt Hh Hcid Hmid Ht Hl
      ihave #Hlg := rangeRespSend_log resp _ $$ Hsend
      ihave #HSo := srvOutOk_intro (pbRangeResponse (GF := GF)).ty resp _ $$ HSe Hlg
      iapply HΨ
      iframe Hed HSo Hnr
      isplitl [Hlt Hcr Hrvs]
      · iapply etcdRunSlot_back s E γr c
        iframe
      iintro -
      iexists (RangeRespM.mk (HdrM.mk cid mid (W64 ((log.length : Int) - 1)) t ld) kvs more
        (txn.srvCount o (mvcc.stateAt log (sint.nat (mvcc.rangeRev (W64 ((log.length : Int) - 1))
          o.base.rev))) true))
      isplitl []
      · simp only [pbRangeResponse]
        iexact Hsend
      · iapply Hk $$ [] Hau
        unfold rangeReplyOk
        ihave #Hsc : srvLogCert E log $$ []
        · unfold srvLogCert; iframe #; ipureintro; exact ⟨Hlog.1, Hlog.2.2.1⟩
        ihave #HQl2 := HQl'
        ihave #Hrl2 : (if o.base.serializable then kvPastLog γr.kv log else readLogOk γr c log) $$ []
        · cases hsr : o.base.serializable
          · isimp only [hsr, Bool.false_eq_true, ↓reduceIte] at Hrl
            simp only [Bool.false_eq_true, ↓reduceIte]; iexact Hrl
          · simp only [↓reduceIte]; iexact Hpast
        iexists log
        iframe #
        isplitr
        · ipureintro; exact Hkeys
        ipureintro
        exact ⟨Hlog.2.1, Hlog.2.2.1, rfl, rfl, rfl, Hx.1, rfl, Hsel, Hlog.2.2.2.2⟩
    · ihave #Hcore := srvKVCoreM_of_readM ρ.kv.au s E γr $$ Hsrd
      iunfold rangeErrDesc at HrD
      icases HrD with ⟨%md', #Hmd', Hfu, Hcp, %Hkv, %Wm⟩
      imod rangeErrReply_of_errAt ρ.kv.au E γr c F o d Q _ _ Hdd hEon $$ Hcore Hfu with Hfu
      imod rangeErrReply_of_errAt ρ.kv.au E γr c F o d Q _ _ Hdd hEon $$ Hcore Hcp with Hcp
      imodintro
      ihave Hed : iprop(handlerErrOut Ψe err) $$ [HΨr Hfu Hcp]
      · unfold handlerErrOut
        iexists md'
        iframe Hmd'
        iintro %Hm
        -- (#101 item 6) the denial's or a refusal's description, with what it says (`v3rpc.rangeRefusedD`)
        by_cases hnew : md' ∈ go_etcd_io.etcd.cache.v3.noSpaceDesc :: go_etcd_io.etcd.cache.v3.permissionDeniedDesc ::
            go_etcd_io.etcd.cache.v3.refusalDescs
        · have hall : ∀ x ∈ go_etcd_io.etcd.cache.v3.noSpaceDesc :: go_etcd_io.etcd.cache.v3.permissionDeniedDesc ::
            go_etcd_io.etcd.cache.v3.refusalDescs,
              x ≠ go_etcd_io.etcd.cache.v3.futureRevDesc ∧ x ≠ go_etcd_io.etcd.cache.v3.compactedDesc ∧
                x ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs := by decide
          ihave HΨn := HΨo $$ %md' %(hall md' hnew).1 %(hall md' hnew).2.1 %(hall md' hnew).2.2 []
          · iintro %ha; rw [hau] at ha; cases ha
          iapply HΨn $$ %Wm
        have hm := handlerDescs_cases Hm.2 hnew
        rcases hm with hm | hm | hm | hm | hm | hm
        rotate_left 2
        -- (kvscw, #84) a range error has no KV refusal's description (`rangeErrDesc`), nor (#84 part 2
        -- F1) `authNotEnabledDesc`
        · exact absurd (by simp [go_etcd_io.etcd.cache.v3.kvRefusalDescs, hm]) Hkv.1
        · exact absurd (by simp [go_etcd_io.etcd.cache.v3.kvRefusalDescs, hm]) Hkv.1
        · exact absurd (by simp [go_etcd_io.etcd.cache.v3.kvRefusalDescs, hm]) Hkv.1
        · exact absurd hm Hkv.2
        · icases Hfu with (%Hfu | Hfu)
          · exact absurd hm Hfu
          icases HΨr with ⟨HΨf, -⟩
          rw [hm]
          iapply HΨf $$ Hfu %(by decide)
        · icases Hcp with (%Hcp | Hcp)
          · exact absurd hm Hcp
          icases HΨr with ⟨-, HΨp⟩
          rw [hm]
          iapply HΨp $$ Hcp %(by decide)
      ihave #HSo : srvOutOk (pbRangeResponse (GF := GF)).ty resp err $$ []
      · rw [Herr.1]; iapply srvOutOk_null $$ HSe
      iapply HΨ
      iframe Hed HSo Hnr
      isplitl [Hlt Hcr Hrvs]
      · iapply etcdRunSlot_back s E γr c
        iframe
      iintro %Hnil
      exact absurd Hnil Herr.2


/-- `v3rpc.quotaKV_promotedHandlerOkMd`'s, at `grpcHandlerNRMd`. -/
theorem quotaKV_promotedHandlerNRMd {Req Rep : ProtoMsg GF} (Spec : GrpcSpecMd Req Rep)
    (q s : Loc) (kv : GoInterfaceOk) (S : IProp GF) (mn : GoString)
    (hm : MethodUnfold (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) mn (LamV "$r"
      (App (Val (GoInstruction (MethodResolve etcdserverpb.KVServer.ty mn)))
        (App (Val (GoInstruction (GoLoad etcdserverpb.KVServer.ty)))
          (App (Val (GoInstruction (StructFieldRef go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty go!"KVServer")))
            (Var "$r")))))) :
    v3rpc.quotaKVServerAt (GF := GF) q kv s ∗ grpcHandlerNRMd #(methods kv.ty mn kv.v) S Spec ⊢
      grpcHandlerNRMd (q @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty @!! mn) S Spec := by
  iintro ⟨#Hq, #Hh⟩
  iunfold v3rpc.quotaKVServerAt at Hq
  icases Hq with ⟨%Hqn, #Hkv, -⟩
  unfold grpcHandlerNRMd
  iintro %m %Φ %Ψe %ci %cd %r !> %Ψ Hpre HΨ
  rw [hm.method_unfold]
  wp_pures
  wp_auto
  iapply Hh $$ %m %Φ %Ψe %ci %cd %r Hpre
  inext
  iexact HΨ

/-- `etcd_quotaHandler_lent`'s, at `grpcHandlerNRMd`. -/
theorem etcd_quotaHandlerNR_lent {Req Rep : ProtoMsg GF} (h : val) (K : IProp GF) (s : Loc)
    (Spec : GrpcSpecMd Req Rep) :
    grpcHandlerNRMd h iprop(K ∗ v3rpc.quotaRd s) Spec ⊢
      grpcHandlerNRMd h iprop((K ∗ srvBemuReader s) ∗ [∗list] R ∈ etcdIcRs s, R) Spec :=
  grpcHandlerNRMd_slot h iprop(K ∗ v3rpc.quotaRd s)
    iprop((K ∗ srvBemuReader s) ∗ [∗list] R ∈ etcdIcRs s, R) (levelTok 0) Spec
    (by iintro H
        icases (quotaRd_lent K s).2 $$ H with ⟨⟨HK, H0⟩, Hq⟩
        iframe)
    (by iintro ⟨⟨HK, Hq⟩, H0⟩; iapply (quotaRd_lent K s).1; iframe)

/-- **`Range`, as grpc runs it, returns no refusal** (`etcd_rangeMethodMd`'s: the generated handler
through `wp_unaryHandlerNRMd`, with interceptors that refuse nothing). -/
theorem etcd_rangeMethodNRMd (q : Loc) (S : IProp GF) (ics : List GoFunc) (Rs : List (IProp GF))
    (Spec : GrpcSpecMd (GF := GF) pbRangeRequestU pbRangeResponse) :
    grpcHandlerNRMd (q @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty @!! go!"Range")
        iprop(S ∗ [∗list] R ∈ Rs, R) Spec ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
        srvInterceptorsNR v3rpc.learnerReqOk ics Rs ⊢
      grpcMethodNRMd (@! etcdserverpb._KV_Range_Handler)
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q)
        ics iprop(S ∗ [∗list] R ∈ Rs, R) Spec := by
  iintro ⟨#Hh, #Ppb, #Hics⟩
  unfold grpcMethodNRMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨⟨HS, HRs⟩, #Hctx, #Hrc, Hdec, #Hch, HSpec⟩ HΨ
  ihave #Hbl : iprop(□ ∀ l : Loc, l ↦ (zero_val etcdserverpb.RangeRequest) -∗
      (pbRangeRequestU (GF := GF)).blank l) $$ []
  · iintro !> %l Hl; simp only [pbRangeRequestU, pbRangeRequest]; iexact Hl
  ihave #HQr : iprop(□ ∀ l : Loc, (pbRangeRequestU (GF := GF)).recv l m -∗
      v3rpc.learnerReqOk (interface.mkOk (go.GoType.PointerType etcdserverpb.RangeRequest.ty) #l)) $$ []
  · iintro !> %l #Hr
    rw [show (pbRangeRequestU (GF := GF)).recv l m = rangeReqRecvU l m from rfl]
    iapply (v3rpc.learnerReqOk_range l m)
    iapply (rangeReqRecvU_is l m)
    iexact Hr
  iapply (wp_unaryHandlerNRMd (V := etcdserverpb.RangeRequest)
    (pkg := pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb) etcdserverpb._KV_Range_Handler
    etcdserverpb.KVServer.ty etcdserverpb.RangeRequest.ty etcdserverpb.RangeResponse.ty go!"Range"
    go!"/etcdserverpb.KV/Range" (by decide) pbRangeRequestU pbRangeResponse Spec
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty, #q⟩
    S ics Rs v3rpc.learnerReqOk m Φ Ψe ci cd dec ui rfl rfl v3rpc.QuotaKVServerIsKVServer.is_kv)
    $$ [HS HRs HSpec Hdec]
  · iframe; iframe #
  inext
  iintro %resp %err ⟨HS, HRs, Hres, Hed⟩
  iapply HΨ
  iframe

/-- `srvRunOk_of_pools`'s, for `grpcMethodNRMd` and `grpcRunNRMd`. -/
theorem srvRunNR_of_pools {Req Rep : ProtoMsg GF} (s : Loc) (E : apply.AEnv GF) (γr : ReadNames)
    (mh : val) (srv : GoInterface) (ics : List GoFunc) (Spec : GrpcSpecMd Req Rep)
    (HL : srvLevels (GF := GF)) :
    □ grpcMethodNRMd mh srv ics (srvRunBundle s E γr) Spec ∗ srvRevokeBuilt s E ∗
      srvRunPool s E γr ⊢
    grpcRunNRMd mh srv ics Spec := by
  iintro ⟨#Hm, #Hb, #Hr⟩
  ihave ⟨%γ₁, %γ₂, #H1, #H2⟩ := srvRevokeBuilt_runPools s E $$ Hb
  iunfold srvRunPool at Hr
  icases Hr with ⟨%γ₃, #H3⟩
  iapply (grpcRunNRMd_of_pools mh srv ics Spec _ _ _ raftPoolN srvRevokeInnerN srvRunN γ₁ γ₂ γ₃
    (by have := HL; unfold srvLevels srvLevelK srvRevokeK at this; omega))
  unfold srvRunBundle
  iframe #

/-- `etcd_runOk_of_slot`'s, for `grpcMethodNRMd` and `grpcRunNRMd`. -/
theorem etcd_runNR_of_slot {Req Rep : ProtoMsg GF} (mh : val) (srv : GoInterface)
    (ics : List GoFunc) (s : Loc) (E : apply.AEnv GF) (γr : ReadNames) (Spec : GrpcSpecMd Req Rep)
    (HL : srvLevels (GF := GF)) :
    □ grpcMethodNRMd mh srv ics (etcdGrpcSlot s E γr) Spec ∗ srvRevokeBuilt s E ∗
      srvRunPool s E γr ⊢
    grpcRunNRMd mh srv ics Spec := by
  iintro ⟨#Hm, #Hb, #Hr⟩
  ihave #Hm' := grpcMethodNRMd_slot mh srv ics (etcdGrpcSlot s E γr) (srvRunBundle s E γr)
    iprop(True) Spec
    (by iintro H; isplitl [H]
        · iapply (etcdGrpcSlot_bundle s E γr).1; iexact H
        itrivial)
    (by iintro ⟨H, -⟩; iapply (etcdGrpcSlot_bundle s E γr).2; iexact H) $$ Hm
  iapply (srvRunNR_of_pools s E γr mh srv ics Spec HL)
  iframe #

/-- **etcd's `Range`, as grpc runs it through `[il, im, iu]`, returns no refusal, in the server's
mode** (`etcd_kvRunOksM`'s `Range` conjunct, at `grpcRunNRMd`): at an auth-off member with its TLS
fallback off, with interceptors that refuse nothing. -/
theorem etcd_rangeRunNRM [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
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
      □ grpcRunNRMd (Req := pbRangeRequestU) (Rep := pbRangeResponse) (@! etcdserverpb._KV_Range_Handler)
          (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q)
          [il, im, iu] (neverNoSpace (etcdRangeSpecM ρ.kv.au (srvTLSId s) E γr cid mid)) := by
  iintro ⟨#Pv, #Ps, %Hany, #Hsrv, #Hsrd, #Hlb, #Hat, #HNR, #Hq, #Hil, #Him, #Hiu, #Hb, #Hrp, #Hpin, #Hcca⟩
  ihave #Hr := etcd_rangeHandlerNR p s E ρ γr wl cid mid n hau $$ []
  · iframe #; ipureintro; exact Hany
  ihave #Hr1 := grpcHandlerNRMd_slot _ _ iprop(etcdKVSlot s E γr ∗ v3rpc.quotaRd s)
    (srvBemuReader s) _
    (by unfold v3rpc.quotaRd; iintro ⟨HK, Hl, Hb⟩; iframe Hb
        iapply (etcdRunSlot_split s E γr).2; iframe)
    (by unfold v3rpc.quotaRd; iintro ⟨H, Hb⟩
        ihave ⟨HK, Hl⟩ := (etcdRunSlot_split s E γr).1 $$ H; iframe) $$ Hr
  ihave #Hqr := quotaKV_promotedHandlerNRMd (neverNoSpace (etcdRangeSpecM ρ.kv.au (srvTLSId s) E γr cid mid)) q s
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty, #p⟩
    iprop(etcdKVSlot s E γr ∗ v3rpc.quotaRd s) go!"Range" inferInstance $$ [Hq Hr1]
  · iframe #
  ihave #Hqr' := etcd_quotaHandlerNR_lent _ (etcdKVSlot s E γr) s _ $$ Hqr
  ihave #Hics : srvInterceptorsNR (GF := GF) v3rpc.learnerReqOk [il, im, iu] (etcdIcRs s) $$ []
  · unfold etcdIcRs srvInterceptorsNR srvInterceptorsNR srvInterceptorsNR srvInterceptorsNR
    iframe #
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  ihave #Hmr := etcd_rangeMethodNRMd q _ _ _ (neverNoSpace (etcdRangeSpecM ρ.kv.au (srvTLSId s) E γr cid mid))
    $$ [Hqr' Ppb Hics]
  · iframe #
  ihave #Hmr' := etcd_runNR_of_slot (@! etcdserverpb._KV_Range_Handler)
    (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q)
    _ s E γr _ HL $$ [Hmr]
  · unfold etcdGrpcSlot; iframe #
  imodintro
  iexact Hmr'

/-- **`etcd_rangeRunNRM` at the view spec** (`etcd_kvRunOksV`'s `Range` conjunct, at
`grpcRunNRMd`): at KV names `γk` of the same KV as the member's read names, the receipts bounded. (#102 item 9,
2026-12-22) At any floor `fl` the member keeps (`rangeFloorOk`), which the caller's `fl n` is turned into a lower
bound of the store's log at, before the handler runs. -/
theorem etcd_rangeRunNRV [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (p q s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl)
    (cid mid n : w64) (il im iu : GoFunc) (γk : KVNames) (fl : Nat → IProp GF) (hau : ρ.kv.au = false)
    (hk : kvSame γr.kv γk) (hrb : receiptBound GF ≤ 2 ^ 62) (HL : srvLevels (GF := GF)) :
    rangeFloorOk E fl ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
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
      □ grpcRunNRMd (Req := pbRangeRequestU) (Rep := pbRangeResponse) (@! etcdserverpb._KV_Range_Handler)
          (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q)
          [il, im, iu] (neverNoSpace (etcdRangeSpecVF (GF := GF) γk fl)) := by
  iintro ⟨#Hfl, H⟩
  ihave #Hm := etcd_rangeRunNRM p q s E ρ γr wl cid mid n il im iu hau HL $$ H
  imodintro
  unfold grpcRunNRMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨HT, Hlc, Hctx, Hrc, Hd, Hch, HSpec⟩ HΨ
  iunfold grpcSpecAt at HSpec
  icases HSpec with ⟨%md, #Hmd, Hspec⟩
  ihave ⟨%k, Hk, Hspec⟩ : iprop(∃ n : Nat, (⌜n = 0⌝ ∨ fl n) ∗ etcdRangeSpecV γk md m
      (fun r => iprop(⌜(n : Int) ≤ sint.Z r.hdr.revision + 1⌝ -∗ Φ r)) (butNoSpace Ψe)) $$ [Hspec]
  · iExactEq Hspec; rfl
  iapply wp_notCrashed_acc _ _ rfl
  iintro Hnc
  ihave Hk : iprop(|={⊤}=> notCrashed ∗ ∃ F : mvcc.Log, ⌜k ≤ F.length⌝ ∗ srvApi.kvLogLb E.γs F) $$ [Hk Hnc]
  · icases Hk with (%hk0 | Hk)
    · imod (srvStart_free (GF := GF) E γr) with ⟨-, #HF⟩
      imodintro; iframe Hnc
      iexists []; iframe HF
      ipureintro; rw [hk0]; exact Nat.zero_le _
    · iunfold rangeFloorOk at Hfl
      iapply Hfl $$ Hk Hnc
  imod Hk with ⟨Hnc, %F, %hF, #HF⟩
  imod (etcdRangeSpecV_MF ρ.kv.au (srvTLSId s) E γr cid mid γk hk hrb F md m Φ (butNoSpace Ψe)) $$ [Hspec] with Hspec
  · iframe HF
    iapply (etcdRangeSpecV_mono γk md m _ _ (butNoSpace Ψe)) $$ [] Hspec
    iintro %r Hr %hr
    iapply Hr
    ipureintro; omega
  imodintro
  isplitl [Hnc]
  · iexact Hnc
  iapply Hm $$ %m %Φ %Ψe %ci %cd %dec %ui [HT Hlc Hctx Hrc Hd Hch Hspec] HΨ
  iframe HT Hlc Hctx Hrc Hd Hch
  iunfold grpcSpecAt
  iexists md
  iframe Hmd
  iExactEq Hspec; rfl

end proofs

end client
end EtcdGrove
end Perennial
