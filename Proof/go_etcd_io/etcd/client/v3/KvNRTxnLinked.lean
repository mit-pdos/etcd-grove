/-
**A `Txn` through etcd's unary chain, with no refusal** (hServe kvnr item 3, 2026-12-10; for `Serve_dist.kvNR.law`): as
`KvNRRangeLinked.lean` for `Range`: `v3rpc.txn_end_to_endML`, `client.etcd_txnHandlerM`, the quota
wrapper (`quotaKVServer.Txn`, whose check never fails at a transaction, reproved at
`grpcHandlerNRMd`) and the run chain above them, at an auth-off member with its TLS fallback off, at
`srvKVAnsNR`. A writing transaction's error is no refusal by `v3rpc.txnErrOkM_nrOff` (`KVAnsNR.lean`:
G2's reason and G3′'s `kvApplyErrAt`; until 2026-12-12 the gap `txnWriteNR.law`). A linking module. Lean-first (no Rocq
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

/-- **`txn_end_to_endML` with no refusal**: at an auth-off member with its TLS fallback off, at
`srvKVAnsNR`; a check's error and a transaction's are no refusal (`kvOut_txn_nr`). -/
theorem txn_end_to_endNRL [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl)
    (c : w64) (cid mid n : w64) (ctx : GoInterface) (tok : Option GoString) (r : Loc) (cs : List CmpModel)
    (ts es : List ReqOp) (F : mvcc.Log) (d : KVDep GF) (na : Nat) (hau : ρ.kv.au = false) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        ⌜E.authMode ≠ .any⌝ ∗ isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗
        kvServerAt p s (srvKVAnsM ρ.kv.au s E ρ γr wl c F d na tok) cid mid n ∗
        srvCall s ρ ctx ∗ srvRdCall s E γr c ∗ srvApi.kvLogLb E.γs F ∗ auth.authPubLbM E.authMode na ∗ txnReqIsU r cs ts es ∗ txnReqHidden r cs ts es ∗ txnReqWire r ts es ∗
        kvDepOwnM ρ.kv.au s E ρ γr tok d ∗
        ⌜txnAllCheck (sint.Z n) cs ts es = none → kvDepPreML ρ.kv.au ρ.kv.lm wl d (.txn cs ts es)⌝ ∗
        □ (⌜ρ.kv.au = true⌝ → auth.ctxToken ctx tok) ∗
        kvWlIsM ρ.kv.au ρ.kv wl ∗
        (srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false : IProp GF) }}
      (App (App (Val (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty @!! go!"Txn")) (Val #ctx))
        (Val #r))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
        (match txnAllCheck (sint.Z n) cs ts es with
        | some e => checkOut e resp err ∗ srvCall s ρ ctx ∗ srvRdCall s E γr c ∗ kvDepOwnM ρ.kv.au s E ρ γr tok d
        | none =>
          (⌜err = GoInterface.nil ∧ resp ≠ null⌝ ∗ ∃ (h : Loc) (rv rv' : w64),
              structFieldRef etcdserverpb.TxnResponse go!"Header" resp ↦□ h ∗
              hdrFilled h cid mid ∗ hdrRevOut (mvcc.api.revRd E.γ true) h rv rv' ∗
              srvRdCall s E γr c ∗ srvLeadTimeReader s ∗
              ∃ t, ⌜txnModelOf cs ts es = some t⌝ ∗
                if txn.txnReadonly t then iprop(idCred ρ.ids 1 ∗
                  txnReadAnsM ρ.kv.au E γr c F t (rangeDepQM ρ.kv.au γr.kv d) resp rv ∗
                  (⌜ρ.kv.au = true⌝ → txnAuthed (srvTLSId s) E γr c na tok t))
                else iprop(txnAppliedAns E ρ.rd F t (opDepQ d) resp rv ∗
                  (⌜ρ.kv.au = true⌝ → ∃ tw : txn.TxnModelW, ⌜tw.toModel = t⌝ ∗
                    writeGrantOn (srvTLSId s) E ρ tok (irrTxn tw)))) ∨
          (⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗ ∃ e : GoInterface,
            srvRdCall s E γr c ∗ srvLeadTimeReader s ∗
            ∃ t, ⌜txnModelOf cs ts es = some t⌝ ∗
              if txn.txnReadonly t then iprop(idCred ρ.ids 1 ∗ txnRoErrIs e ∗
                  ∃ m : GoString, go_etcd_io.etcd.cache.v3.descIs err m ∗
                    ⌜m ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs⌝) else
                iprop(txnErrOk E ρ F t e ∗ txnErrDesc t (opDepQ d) err))) ∗
        errNR err ∗ go_etcd_io.etcd.cache.v3.srvErrOk err }} := by
  iintro %Φ ⟨#Pv, #Ps, %Hany, #Hsrv, #Hsrd, #Hlb, #Hat, Hc, Hc0, #HF, #Hna, #Hr, #HrH, #Hw, Hdep, %Hpre, #HtokC, #Hpin, #Hcca⟩ HΦ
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
  iapply wp_fupd
  iapply (kvServer.wp_Txn p s (srvKVAnsNR ρ.kv.au s E ρ γr wl c F d na tok) cid mid n
    ctx r cs ts es) $$ [Hc Hc0 Hdep]
  · iframe #; simp only [srvKVAnsNR, srvKVAnsM]; iframe Hc Hc0 Hdep HF Hna HtokC Hpin; ipureintro
    exact Hpre
  inext
  iintro %resp %err ⟨Hpost, #HSe⟩
  cases hc : txnAllCheck (sint.Z n) cs ts es with
  | some e =>
    simp only [hc]
    icases Hpost with ⟨#Hco, Hcall⟩
    ihave #Hnr := checkOut_notRefusal e resp err $$ Prt Hco
    imodintro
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
    imod (kvOut_txn_nr s E ρ γr wl c F d na tok cid mid cs ts es hau _ resp err) $$ [] Hpost
      with ⟨Hpost, #Hnr⟩
    · iframe #; ipureintro; exact Hany
    imodintro
    iapply HΦ
    iframe HSe Hnr
    simp only [kvOut, srvKVAnsNR, srvKVAnsM]
    icases Hpost with (Hok | ⟨%Herr, %e, %Hne, ⟨⟨Hrc, Hlt, %t, %Ht, Hb⟩, -⟩, #Hgo0⟩)
    · ileft; iexact Hok
    ihave #Hgo := grpcErrOut_mono _ (fun m => m ∉ go_etcd_io.etcd.cache.v3.kvRefusalDescs)
      (fun m h => h.1) e err _ $$ Hgo0
    iright
    isplitr
    · ipureintro; exact Herr
    iexists e
    iframe Hrc Hlt
    iexists t
    isplitr
    · ipureintro; exact Ht
    -- (kvscw P4, #84) what the gRPC error says of the transaction
    ihave #Pr : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 $$ []
    · iPkgInit
    ihave #Pa : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.auth $$ []
    · iPkgInit
    ihave #Pe : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
    · iPkgInit
    ihave #Pm : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.mvcc $$ []
    · iPkgInit
    cases hro : txn.txnReadonly t with
    | true =>
      simp only [hro, ↓reduceIte]
      icases Hb with ⟨Hid, #HeR⟩
      iframe Hid HeR
      iapply txnRoErrDesc_of_grpcErrOut _ e err Hne $$ Pv Pm Pa Pe HeR Hgo
    | false =>
      simp only [hro, Bool.false_eq_true, ↓reduceIte]
      icases Hb with ⟨Hok, Hrr, #Hps⟩
      iframe Hok
      iapply txnErrDesc_of_grpcErrOut t (opDepQ d) _ e err Hne (fun hM => ⟨t, Ht, hro, hM⟩)
        $$ Pv Pr Pa Pe Hps Hrr Hgo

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

/-- **etcd's `Txn` handler returns no refusal** (`etcd_txnHandlerM`'s, at `grpcHandlerNRMd`, from
`txn_end_to_endNRL`), at an auth-off member with its TLS fallback off. -/
theorem etcd_txnHandlerNR [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (p s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl)
    (cid mid n : w64) (hρ : ρ.kv.au = false → ρ.rd = γr)
    (hn : ρ.kv.au = false → sint.Z n = (etcdMaxTxnOps : Int)) (hau : ρ.kv.au = false) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        ⌜E.authMode ≠ .any⌝ ∗ isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗
        srvAuthLb s E ∗
        v3rpc.kvServerAt p s (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) [] .none 0 none) cid mid n ∗
        □ (|==> idCred ρ.ids 1) ∗
        kvWlIsM ρ.kv.au ρ.kv wl ∗
        (srvCfgFieldAddr s go!"ClientCertAuthEnabled" ↦□ false : IProp GF) ⊢
      grpcHandlerNRMd (p @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty @!!
      go!"Txn") (etcdRunSlot s E γr) (etcdTxnSpecMWl ρ.kv.au (srvTLSId s) E ρ γr wl cid mid) := by
  iintro ⟨#Pv, #Ps, %Hany, #Hsrv, #Hsrd, #Hlb, #Hat, #HNR, #Hpin, #Hcca⟩
  ihave %hEon := isServerReqM_authOn _ s E ρ $$ Hsrv
  unfold grpcHandlerNRMd
  iintro %t %Φ %Ψe %ci %cd %r !> %Ψ ⟨Hslot, #Hctx, #Hrc, #Hr, Hspec⟩ HΨ
  ihave #Htr := ctxTraceIs_none_of_runCtx ci $$ Hrc
  -- the frozen request gives the handler's spec's `txn.txnRequestIs0U`; `Hrq` keeps it
  ihave #Hrq := Hr
  iclear Hr
  rw [show (pbTxnRequestU (GF := GF)).recv r t = txnReqRecvU r t from rfl]
  ihave #Hr := txnReqRecvU_is0U r t $$ Hrq
  iunfold grpcSpecAt at Hspec
  icases Hspec with ⟨%md, #Hmd, Hspec⟩
  ihave #HtokC0 := auth.ctxToken_of_ctxInMD ci md $$ Hmd
  ihave #HtokC : iprop(□ (⌜ρ.kv.au = true⌝ → auth.ctxToken (GoInterface.ok ci) (auth.mdTokenOf md))) $$ []
  · iintro !> -; iexact HtokC0
  iunfold etcdTxnSpecMWl at Hspec
  icases Hspec with ⟨%Hwl, Hspec⟩
  iunfold etcdTxnSpecM, etcdTxnSpecMW at Hspec
  icases Hr with ⟨#Hreq, #Hw⟩
  ihave ⟨%ts, %es, #Htq, #Htw, %Hmod⟩ := txnReq_of_requestIs r t $$ [$Hreq $Hw]
  ihave #HrH := txnReqRecvU_hidden r t ts es Hmod $$ [$Hrq $Htq]
  -- (kvscw P4, #84) the handler's check is the model's refusal but for a put's value or lease error
  cases hr : txnRefusalM ρ.kv.au t with
  | some e0 =>
    simp only
    have hoff : ρ.kv.au = false := by
      cases h : ρ.kv.au
      · rfl
      · simp [h, txnRefusalM] at hr
    have hr' : txnRefusal t = some e0 := by simpa [txnRefusalM, hoff] using hr
    have Hrel := txnAllCheck_refusal (hn hoff) Hmod
    rw [hr'] at Hrel
    have hnone : v3rpc.txnAllCheck (sint.Z n) t.cmps ts es ≠ none := by
      intro h; rw [h] at Hrel; rcases Hrel with h' | h' | h' <;> cases h'
    icases Hspec with ⟨#HΨe, HΨ0⟩
    imod (srvStart_free (GF := GF) E γr) with ⟨#Hc0, #HF⟩
    imod (authPubLbM_zero (GF := GF) E.authMode) with #Hna
    rw [v3rpc.kvServerAt_revR p s (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) [] .none 0 none)
      (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) [] .none 0 (auth.mdTokenOf md)) cid mid n rfl]
    iunfold etcdRunSlot, srvReqReader at Hslot
    icases Hslot with ⟨Hlt, ⟨Hsr, Hrvs⟩, Hlg, Hrd⟩
    ihave #Hspan := spanCtxOk_of_runCtx ci $$ Hrc
    ihave #Hlibc := libCtxOk_of_runCtx ci $$ Hrc
    ihave #Hst := startTimeOk_of_grpcRunCtx ci $$ Hrc
    ihave Hu := HNR
    imod Hu with Hid
    iapply wp_fupd
    iapply (v3rpc.txn_end_to_endNRL p s E ρ γr wl (W64 0) cid mid n (GoInterface.ok ci) (auth.mdTokenOf md) r
      t.cmps ts es [] .none 0 hau) $$ [Hlt Hsr Hlg Hrd Hid]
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
      isplitr
      · rw [show v3rpc.kvDepOwnM (GF := GF) ρ.kv.au s E ρ γr (auth.mdTokenOf md) .none = iprop(True) from rfl]
        itrivial
      ipureintro; intro h; exact absurd h hnone
    inext
    iintro %resp %err ⟨Hpost, #Hnr, #HSe⟩
    cases hc : v3rpc.txnAllCheck (sint.Z n) t.cmps ts es with
    | none => exact absurd hc hnone
    | some e =>
      simp only [hc]
      icases Hpost with ⟨#Hco, Hc, Hcr, -⟩
      unfold v3rpc.srvCall
      icases Hc with ⟨%ci', %cd', -, -, -, -, -, -, -, Hlt⟩
      iunfold v3rpc.checkOut at Hco
      icases Hco with ⟨%Hre, #Hev⟩
      ihave #Prt : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.v3rpc.rpctypes $$ []
      · iPkgInit
      ihave #Hdesc := v3rpc.checkErr_descIs e err $$ Prt Hev
      iunfold txn.errVarIs at Hev
      icases Hev with ⟨%e', -, %He'⟩
      rw [hc] at Hrel
      imodintro
      ihave Hed : iprop(handlerErrOut Ψe err) $$ [HΨ0]
      · unfold handlerErrOut
        iexists e.desc
        iframe Hdesc
        iintro -
        rcases checkRel_desc Hrel with h | h
        · simp only [Option.some.injEq] at h; subst h; iexact HΨ0
        · iapply HΨe; ipureintro; exact Or.inr h
      ihave #HSo : srvOutOk (pbTxnResponse (GF := GF)).ty resp err $$ []
      · rw [Hre]; iapply srvOutOk_null $$ HSe
      iapply HΨ
      iframe Hed HSo Hnr
      isplitl [Hlt Hcr Hrvs]
      · iapply etcdRunSlot_back s E γr (W64 0)
        iframe
      iintro %Hnil
      rw [He'] at Hnil; cases Hnil
  | none =>
  simp only
  icases Hspec with ⟨#HΨe, %Q, Hnp, %c, %F, %na, #Hc0, #HF, #Hna, Hspec⟩
  ihave ⟨%d, Hdep, %Hdp, %HdQ, %Hplain⟩ : iprop(∃ d : v3rpc.KVDep GF, v3rpc.kvDepOwnM ρ.kv.au s E ρ γr (auth.mdTokenOf md) d ∗
      ⌜v3rpc.kvDepPreL (ρ.kv.au = false) (ρ.kv.lm = .revocable) d (.txn t.cmps ts es)⌝ ∗
      ⌜(txn.txnReadonly t = true ∧ ((d = .none ∧ Q = fun _ => iprop(True)) ∨ d = .read Q)) ∨
        (txn.txnReadonly t = false ∧ d = .op1 (.txn t) Q)⌝ ∗
      ⌜txn.txnReadonly t = false → ρ.kv.au = false →
        txn.txnPlainK t ∨ (ρ.kv.lm = .revocable ∧ txnPlainL t)⌝) $$ [Hnp]
  · icases Hnp with (%Hro | ⟨%Hrs, #Hau⟩ | ⟨%Hw, Hau⟩)
    · iexists .none
      rw [show v3rpc.kvDepOwnM (GF := GF) ρ.kv.au s E ρ γr (auth.mdTokenOf md) .none = iprop(True) from rfl]
      isplitr
      · itrivial
      ipureintro
      refine ⟨?_, Or.inl ⟨Hro.1, Or.inl ⟨rfl, Hro.2⟩⟩, fun h => by rw [Hro.1] at h; cases h⟩
      intro t' ht'
      rw [Hmod] at ht'
      cases ht'
      left; exact ⟨Hro.1, fun Q' h => by cases h⟩
    · iexists (.read Q)
      rw [show v3rpc.kvDepOwnM (GF := GF) ρ.kv.au s E ρ γr (auth.mdTokenOf md) (.read Q) = kvReadAu γr.kv Q from rfl]
      iframe Hau
      ipureintro
      refine ⟨?_, Or.inl ⟨Hrs.1, Or.inr rfl⟩, fun h => by rw [Hrs.1] at h; cases h⟩
      intro t' ht'
      rw [Hmod] at ht'
      cases ht'
      left; exact ⟨Hrs.1, fun Q' _ => Hrs.2⟩
    · iexists (.op1 (.txn t) Q)
      rw [show v3rpc.kvDepOwnM (GF := GF) ρ.kv.au s E ρ γr (auth.mdTokenOf md) (.op1 (.txn t) Q) =
        v3rpc.kvOpAuM ρ.kv.au (srvTLSId s) E ρ (auth.mdTokenOf md) (.txn t) Q from rfl]
      iframe Hau
      ipureintro
      refine ⟨?_, Or.inr ⟨Hw.1, rfl⟩, fun _ _ => Hw.2.elim (fun h => Or.inl (txn.txnPlainK_of_plain t h))
        (fun h => h.elim (fun h => Or.inl h.2) Or.inr)⟩
      intro t' ht'
      rw [Hmod] at ht'
      cases ht'
      right
      exact ⟨⟨Q, rfl⟩, Hw.2⟩
  rw [v3rpc.kvServerAt_revR p s (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl (W64 0) [] .none 0 none)
    (v3rpc.srvKVAnsM ρ.kv.au s E ρ γr wl c F d na (auth.mdTokenOf md)) cid mid n rfl]
  iunfold etcdRunSlot, srvReqReader at Hslot
  icases Hslot with ⟨Hlt, ⟨Hsr, Hrvs⟩, Hlg, Hrd⟩
  ihave #Hspan := spanCtxOk_of_runCtx ci $$ Hrc
  ihave #Hlibc := libCtxOk_of_runCtx ci $$ Hrc
  ihave #Hst := startTimeOk_of_grpcRunCtx ci $$ Hrc
  ihave Hu := HNR
  imod Hu with Hid
  iapply wp_fupd
  iapply (v3rpc.txn_end_to_endNRL p s E ρ γr wl c cid mid n (GoInterface.ok ci) (auth.mdTokenOf md) r t.cmps ts es F d na hau) $$ [Hlt Hsr Hlg Hrd Hid Hdep]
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
    ipureintro
    exact fun _ => ⟨Hdp, fun t' ht' hro => by obtain rfl := Option.some.inj (Hmod.symm.trans ht'); exact Hwl hro⟩
  inext
  iintro %resp %err ⟨Hpost, #Hnr, #HSe⟩
  cases hc : v3rpc.txnAllCheck (sint.Z n) t.cmps ts es with
  | some e =>
    simp only [hc]
    icases Hpost with ⟨#Hco, Hc, Hcr, -⟩
    unfold v3rpc.srvCall
    icases Hc with ⟨%ci', %cd', -, -, -, -, -, -, -, Hlt⟩
    iunfold v3rpc.checkOut at Hco
    icases Hco with ⟨%Hre, #Hev⟩
    -- (kvscw P4, #84) a check error of a transaction the model does not refuse: a put's value or
    -- lease error, no KV refusal's description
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
      by_cases hon : ρ.kv.au = true
      · iapply HΨe; ipureintro; exact Or.inl hon
      · have hoff : ρ.kv.au = false := by simpa using hon
        have hr' : txnRefusal t = none := by simpa [txnRefusalM, hoff] using hr
        have Hrel := txnAllCheck_refusal (hn hoff) Hmod
        rw [hr', hc] at Hrel
        rcases checkRel_desc Hrel with h | h
        · cases h
        · iapply HΨe; ipureintro; exact Or.inr h
    ihave #HSo : srvOutOk (pbTxnResponse (GF := GF)).ty resp err $$ []
    · rw [Hre]; iapply srvOutOk_null $$ HSe
    iapply HΨ
    iframe Hed HSo Hnr
    isplitl [Hlt Hcr Hrvs]
    · iapply etcdRunSlot_back s E γr c
      iframe
    iintro %Hnil
    rw [He'] at Hnil; cases Hnil
  | none =>
    simp only [hc]
    -- (#81 S6R) the request's depth, the handler's check (`kvServerAt`'s `maxTxnOpsOk`)
    ihave #Hat' := Hat
    iunfold v3rpc.kvServerAt at Hat'
    icases Hat' with ⟨-, -, -, -, -, %Hmx⟩
    have Hck : v3rpc.txnCheck (sint.Z n) t.cmps ts es = none := by
      cases h' : v3rpc.txnCheck (sint.Z n) t.cmps ts es <;> simp_all [v3rpc.txnAllCheck]
    have Hdt : apply.txnDepthOk t := v3rpc.txnModelDepthOk_of_check Hck Hmx t Hmod
    icases Hpost with (⟨%Herr, %h, %rv, %rv', #Hh, Hf, -, Hcr, Hlt, %t', %Ht', Hans⟩ |
      ⟨%Herr, %e, Hcr, Hlt, %t', %Ht', Hb⟩)
    · rw [Hmod] at Ht'
      cases Ht'
      obtain ⟨rfl, Hrn⟩ := Herr
      cases hro : txn.txnReadonly t with
      | true =>
        simp only [hro, ↓reduceIte]
        icases Hans with ⟨-, Hans, Hau⟩
        iunfold v3rpc.txnReadAnsM at Hans
        ihave %Hew := envWitOk_of_readM ρ.kv.au s E γr $$ Hsrd
        have : ∀ l, Persistent (E.Nx l) := Hew.1
        icases Hans with ⟨%log, #Hcert, #Hcok, #Hrcpt, %Hlog, #Hrl, HQl, Hres, #Hrt⟩
        imod readM_keys ρ.kv.au s E γr log $$ Hsrd Hcok with %Hkeys
        imod kvPastLog_of_readM ρ.kv.au s E γr log $$ Hsrd Hcok with #Hpast
        have hdq : (d = .none ∧ Q = fun _ => iprop(True)) ∨ d = .read Q := by
          rcases HdQ with ⟨-, h⟩ | ⟨h, -⟩
          · exact h
          · rw [hro] at h; cases h
        ihave #HQl' := readQ_of_ansM ρ.kv.au γr d Q (txn.txnServedLocally t) log hdq $$ HQl
        ihave Ha : iprop(⌜ρ.kv.au = true⌝ → txnAuthOn (srvTLSId s) E ρ γr c na (auth.mdTokenOf md) t)
            $$ [Hau]
        · iintro %hon
          unfold txnAuthOn; simp only [hro, ↓reduceIte]
          iapply Hau; ipureintro; exact hon
        imod (txnRespSend_of_server false _ _ resp h _ t _ _ cid mid Hdt) $$ [$Hh $Hf $Hres $Hrt]
          with ⟨%m, #Hm, %Hmm⟩
        imodintro
        ihave Hed := handlerErrOut_nil (GF := GF) Ψe
        ihave #Hlg := txnRespSend_log resp m $$ Hm
        ihave #HSo := srvOutOk_intro (pbTxnResponse (GF := GF)).ty resp _ $$ HSe Hlg
        iapply HΨ
        iframe Hed HSo Hnr
        isplitl [Hlt Hcr Hrvs]
        · iapply etcdRunSlot_back s E γr c
          iframe
        iintro -
        iexists m
        isplitl []
        · simp only [pbTxnResponse]; iexact Hm
        ihave Hrv : iprop(⌜ρ.kv.au = false⌝ → txnRevLb ρ.rd.kv t m) $$ []
        · iintro -; unfold txnRevLb; simp only [hro, ↓reduceIte]; itrivial
        icases Hspec with ⟨Hspec, -⟩
        iapply Hspec $$ %m [] Hrv Ha
        unfold txnReplied
        simp only [hro, ↓reduceIte]
        ihave #Hsc : srvLogCert E log $$ []
        · unfold srvLogCert; iframe #; ipureintro; exact ⟨Hlog.1, Hlog.2.2.1⟩
        ihave #HQl2 := HQl'
        ihave #Hrl2 : (if txn.txnServedLocally t then kvPastLog γr.kv log else readLogOk γr c log) $$ []
        · cases hsr : txn.txnServedLocally t
          · isimp only [hsr, Bool.false_eq_true, ↓reduceIte] at Hrl
            simp only [Bool.false_eq_true, ↓reduceIte]; iexact Hrl
          · simp only [↓reduceIte]; iexact Hpast
        iexists log
        iframe #
        isplitr
        · ipureintro; exact Hkeys
        ipureintro
        obtain ⟨h1, h2, h3, h4, h5⟩ := Hmm
        refine ⟨Hlog.2.1, Hlog.2.2.1, Hlog.2.2.2.2.1, ?_, h2, h3, h4, ?_, Hlog.2.2.2.2.2⟩
        · rw [h1]
        · rw [h4]; exact h5
      | false =>
        simp only [hro, Bool.false_eq_true, ↓reduceIte]
        icases Hans with ⟨Hans, Hg⟩
        ihave Ha : iprop(⌜ρ.kv.au = true⌝ → txnAuthOn (srvTLSId s) E ρ γr c na (auth.mdTokenOf md) t)
            $$ [Hg]
        · iintro %hon
          unfold txnAuthOn; simp only [hro, Bool.false_eq_true, ↓reduceIte]
          iapply Hg; ipureintro; exact hon
        iunfold v3rpc.txnAppliedAns at Hans
        ihave %Hew := envWitOk_of_readM ρ.kv.au s E γr $$ Hsrd
        have : ∀ l, Persistent (E.Nx l) := Hew.1
        icases Hans with ⟨%tw, %hm, %rq', %t'', %x, %x', %l, %skip, %Hst, Hout, #Hrt, #Hcert, HMint, #Hwit,
          #Hcok, #Hrcpt, %Hwf, HQv⟩
        imod readM_keys ρ.kv.au s E γr x'.log $$ Hsrd Hcok with %Hkeys
        have HstC := Hst
        obtain ⟨-, hs1, hs2, -, hs4, -, -, hs7, hs8, -⟩ := HstC
        have hlogT := kvs_txn_applied_log tw t'' hm rq' x x' l skip hs1 hs2 hs4
        have hwlt : mvcc.writeRev x.log
            (txn.srvRunTxn (W64 (x.log.length : Int)) (mvcc.stateAfter x.log) t'').2.1 <
            x'.log.length := by
          rw [hlogT]
          have hne : x.log ≠ [] := by
            intro he; have := hs7; rw [he] at this; simp at this
          unfold mvcc.commitLog
          split
          · rename_i hp; unfold mvcc.writeRev; rw [if_pos hp]
            have := List.length_pos_iff.2 hne; omega
          · exact mvcc.writeRev_lt _ _ hne
        have hwfit : (mvcc.writeRev x.log
            (txn.srvRunTxn (W64 (x.log.length : Int)) (mvcc.stateAfter x.log) t'').2.1 : Int) <
            2 ^ 63 := by
          have := hs8; unfold mvcc.writeRev; split <;> omega
        ihave HrvG : iprop(|={⊤}=> (⌜ρ.kv.au = false⌝ → kvRevLb ρ.rd.kv (W64 (mvcc.writeRev x.log
            (txn.srvRunTxn (W64 (x.log.length : Int)) (mvcc.stateAfter x.log) t'').2.1 : Int)))) $$ []
        · by_cases hon : ρ.kv.au = false
          · ihave #HU := srvKVInvsU_of_readM ρ.kv.au s E γr $$ Hsrd
            ihave #HlbT : srvRevLb E (sint.Z (W64 (mvcc.writeRev x.log
                (txn.srvRunTxn (W64 (x.log.length : Int)) (mvcc.stateAfter x.log) t'').2.1 : Int))) $$ []
            · iunfold srvRevLb
              iexists x'.log
              iframe Hcert Hcok
              ipureintro
              have : sint.Z (W64 (mvcc.writeRev x.log
                  (txn.srvRunTxn (W64 (x.log.length : Int)) (mvcc.stateAfter x.log) t'').2.1 : Int)) =
                  (mvcc.writeRev x.log
                  (txn.srvRunTxn (W64 (x.log.length : Int)) (mvcc.stateAfter x.log) t'').2.1 : Int) := by
                word
              rw [this]; omega
            imod (kvRevLb_of_srvRevLbM s E γr _) $$ HU HlbT with #HrvT
            imodintro
            iintro -
            rw [hρ hon]
            iexact HrvT
          · imodintro
            iintro %h
            exact absurd h hon
        imod HrvG with #HrvT
        have hdq : d = .op1 (.txn t) Q := by
          rcases HdQ with ⟨h, -⟩ | ⟨-, h⟩
          · rw [hro] at h; cases h
          · exact h
        subst hdq
        simp only [v3rpc.opDepQ] at *
        iunfold apply.txnOutcomeIs at Hout
        icases Hout with ⟨#Hres, -⟩
        have Hdt'' : apply.txnDepthOk t'' := by rw [Hst.2.2.2.1]; exact Hdt
        imod (txnRespSend_of_server skip _ _ resp h _ t'' _ _ cid mid Hdt'') $$ [$Hh $Hf $Hres $Hrt]
          with ⟨%m, #Hm, %Hmm⟩
        imodintro
        ihave Hed := handlerErrOut_nil (GF := GF) Ψe
        ihave #Hlg := txnRespSend_log resp m $$ Hm
        ihave #HSo := srvOutOk_intro (pbTxnResponse (GF := GF)).ty resp _ $$ HSe Hlg
        iapply HΨ
        iframe Hed HSo Hnr
        isplitl [Hlt Hcr Hrvs]
        · iapply etcdRunSlot_back s E γr c
          iframe
        iintro -
        iexists m
        isplitl []
        · simp only [pbTxnResponse]; iexact Hm
        ihave Hrv : iprop(⌜ρ.kv.au = false⌝ → txnRevLb ρ.rd.kv t m) $$ []
        · iintro %hon
          unfold txnRevLb; simp only [hro, Bool.false_eq_true, ↓reduceIte]
          obtain ⟨h1, -⟩ := Hmm
          rw [h1]
          iapply HrvT; ipureintro; exact hon
        icases Hspec with ⟨Hspec, -⟩
        iapply Hspec $$ %m [HMint HQv] Hrv Ha
        unfold txnReplied
        simp only [hro, Bool.false_eq_true, ↓reduceIte]
        ihave #Hsc : srvLogCert E x'.log $$ []
        · unfold srvLogCert; iframe #; ipureintro; exact Hwf
        iexists tw, hm, rq', t'', x, x', l, skip
        iframe HMint HQv
        iframe #
        ipureintro
        obtain ⟨h1, h2, h3, h4, h5⟩ := Hmm
        obtain ⟨s0, s1, s2, s3, s4, s5, s6, s7, s8, s9⟩ := Hst
        refine ⟨⟨s0, s1, s2, s3, s4, ?_, h2, h3, s6, s7, s8, h4, ?_, s9⟩, Hkeys⟩
        · rw [h1]
        · rw [h4]; exact h5
    · obtain ⟨Hre, Hne⟩ := Herr
      rw [Hmod] at Ht'
      cases Ht'
      -- (kvscw P4, #84) key-not-found only for a refused transaction (`txnErrDesc`)
      ihave Hed : iprop(handlerErrOut Ψe err) $$ [Hb Hspec]
      · unfold handlerErrOut
        cases hro : txn.txnReadonly t with
        | true =>
          simp only [hro, ↓reduceIte]
          icases Hb with ⟨-, -, %m, #Dm, %Hm⟩
          iexists m
          iframe Dm
          iintro -
          iapply HΨe; ipureintro; exact Or.inr Hm
        | false =>
          simp only [hro, Bool.false_eq_true, ↓reduceIte]
          icases Hb with ⟨-, Hd⟩
          have hdq : d = .op1 (.txn t) Q := by
            rcases HdQ with ⟨h, -⟩ | ⟨-, h⟩
            · rw [hro] at h; cases h
            · exact h
          subst hdq
          simp only [v3rpc.opDepQ]
          iunfold v3rpc.txnErrDesc at Hd
          icases Hd with ⟨%m, #Dm, Hm⟩
          iexists m
          iframe Dm
          iintro -
          icases Hm with (%Hm | ⟨%Hm, Hr⟩)
          · iapply HΨe; ipureintro; exact Or.inr Hm
          · by_cases hon : ρ.kv.au = true
            · iapply HΨe; ipureintro; exact Or.inl hon
            · -- (#90, as `etcd_txnHandlerM`) plain or leased: both refused at key-not-found (`txnErrDesc`)
              have hkl : txn.txnPlainK t ∨ txnPlainL t := by
                rcases Hplain hro (by simpa using hon) with h | h
                · exact Or.inl h
                · exact Or.inr (by first | exact h | exact h.2)
              ihave Hr := Hr $$ %hkl
              icases Hspec with ⟨-, Hspec⟩
              rw [Hm]
              iapply Hspec $$ Hr
      imodintro
      ihave #HSo : srvOutOk (pbTxnResponse (GF := GF)).ty resp err $$ []
      · rw [Hre]; iapply srvOutOk_null $$ HSe
      iapply HΨ
      iframe Hed HSo Hnr
      isplitl [Hlt Hcr Hrvs]
      · iapply etcdRunSlot_back s E γr c
        iframe
      iintro %Hnil
      exact absurd Hnil Hne

/-- **`quotaKVServer.Txn` returns what its inner method returns** (`v3rpc.quotaKVServer.Txn.wp_proof`,
reproved at `grpcHandlerNRMd`; the check's own error is no refusal, `quotaErr_ok`). -/
theorem v3rpc.quotaKVServer.Txn.wp_proofNR {Req Rep : ProtoMsg GF} (Spec : GrpcSpecMd Req Rep) (hNS : v3rpc.noSpaceOk Spec) (q s : Loc)
    (kv : GoInterfaceOk) (S : IProp GF) (m : Req.M) (Φr : Rep.M → IProp GF)
    (Ψe : GoString → IProp GF) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (r : Loc) :
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      v3rpc.quotaKVServerAt q kv s ∗ grpcHandlerNRMd #(methods kv.ty go!"Txn" kv.v) iprop(S ∗ srvLgReader s) Spec ∗
      S ∗ v3rpc.quotaRd s ∗ v3rpc.quotaRaiseOk s S ∗
      context.isContext ci cd ∗ grpcRunCtx ci ∗ Req.recv r m ∗
      apply.quotaReqOk (go.GoType.PointerType etcdserverpb.TxnRequest.ty) r ∗ grpcSpecAt Spec ci m Φr Ψe }}
    (App (App (Val (q @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty @!! go!"Txn"))
      (Val #(GoInterface.ok ci))) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); S ∗ v3rpc.quotaRd s ∗
      (⌜err = GoInterface.nil⌝ -∗ ∃ m' : Rep.M, Rep.send resp m' ∗ Φr m') ∗
      handlerErrOut Ψe err ∗ srvOutOk Rep.ty resp err ∗ errNR err }} := by
  wp_start_folded as ⟨#Hq, #Hh, HS, Hqr, #Hraise, #Hctx, #Hrc, #Hr, #Hquota, HSpec⟩
  iunfold grpcSpecAt at HSpec
  icases HSpec with ⟨%md, #Hmd, HSpec⟩
  rw [method_unfold (t := go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) (m := go!"Txn")]
  wp_call
  iunfold v3rpc.quotaKVServerAt at Hq
  icases Hq with ⟨%Hqn, #Hkv, #Hqa⟩
  wp_auto
  wp_apply v3rpc.quotaAlarmer.wp_check _ s ci cd md r (go.GoType.PointerType etcdserverpb.TxnRequest.ty) S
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

/-- `v3rpc.quotaKV_txnHandlerOkMd_of`'s, at `grpcHandlerNRMd`. -/
theorem quotaKV_txnHandlerNRMd {Req Rep : ProtoMsg GF} (Spec : GrpcSpecMd Req Rep) (hNS : v3rpc.noSpaceOk Spec) (q s : Loc)
    (kv : GoInterfaceOk) (S : IProp GF)
    (hreq : ∀ r m, Req.recv r m ⊢ apply.quotaReqOk (go.GoType.PointerType etcdserverpb.TxnRequest.ty) r) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        v3rpc.quotaKVServerAt q kv s ∗ v3rpc.quotaRaiseOk s S ∗
          grpcHandlerNRMd #(methods kv.ty go!"Txn" kv.v) iprop(S ∗ srvLgReader s) Spec ⊢
      grpcHandlerNRMd (q @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty @!! go!"Txn")
        iprop(S ∗ v3rpc.quotaRd s) Spec := by
  iintro ⟨#Hp1, #Hp2, #Hq, #Hraise, #Hh⟩
  unfold grpcHandlerNRMd
  iintro %m %Φ %Ψe %ci %cd %r !> %Ψ ⟨⟨HS, Hqr⟩, #Hctx, #Hrc, #Hr, HSpec⟩ HΨ
  ihave #Hquota := hreq r m $$ Hr
  iapply (v3rpc.quotaKVServer.Txn.wp_proofNR Spec hNS q s kv S m Φ Ψe ci cd r) $$ [HS Hqr HSpec]
  · iframe; iframe #
    unfold grpcHandlerNRMd
    iexact Hh
  inext
  iintro %resp %err ⟨HS, Hqr, Hres⟩
  iapply HΨ
  iframe

/-- **A `Txn`, as grpc runs it, returns no refusal** (`etcd_txnMethodMd`'s, through
`wp_unaryHandlerNRMd`). -/
theorem etcd_txnMethodNRMd (q : Loc) (S : IProp GF) (ics : List GoFunc) (Rs : List (IProp GF))
    (Spec : GrpcSpecMd (GF := GF) pbTxnRequestU pbTxnResponse) :
    grpcHandlerNRMd (q @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty @!! go!"Txn")
        iprop(S ∗ [∗list] R ∈ Rs, R) Spec ∗ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
        srvInterceptorsNR v3rpc.learnerReqOk ics Rs ⊢
      grpcMethodNRMd (@! etcdserverpb._KV_Txn_Handler)
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q)
        ics iprop(S ∗ [∗list] R ∈ Rs, R) Spec := by
  iintro ⟨#Hh, #Ppb, #Hics⟩
  unfold grpcMethodNRMd
  iintro %m %Φ %Ψe %ci %cd %dec %ui !> %Ψ ⟨⟨HS, HRs⟩, #Hctx, #Hrc, Hdec, #Hch, HSpec⟩ HΨ
  ihave #Hbl : iprop(□ ∀ l : Loc, l ↦ (zero_val etcdserverpb.TxnRequest) -∗
      (pbTxnRequestU (GF := GF)).blank l) $$ []
  · iintro !> %l Hl; simp only [pbTxnRequestU, pbTxnRequest]; iexact Hl
  ihave #HQr : iprop(□ ∀ l : Loc, (pbTxnRequestU (GF := GF)).recv l m -∗
      v3rpc.learnerReqOk (interface.mkOk (go.GoType.PointerType etcdserverpb.TxnRequest.ty) #l)) $$ []
  · iintro !> %l #Hr
    iapply (txnReq_learnerOk l m)
    iexact Hr
  iapply (wp_unaryHandlerNRMd (V := etcdserverpb.TxnRequest)
    (pkg := pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb) etcdserverpb._KV_Txn_Handler
    etcdserverpb.KVServer.ty etcdserverpb.TxnRequest.ty etcdserverpb.TxnResponse.ty go!"Txn"
    go!"/etcdserverpb.KV/Txn" (by decide) pbTxnRequestU pbTxnResponse Spec
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty, #q⟩
    S ics Rs v3rpc.learnerReqOk m Φ Ψe ci cd dec ui rfl rfl v3rpc.QuotaKVServerIsKVServer.is_kv)
    $$ [HS HRs HSpec Hdec]
  · iframe; iframe #
  inext
  iintro %resp %err ⟨HS, HRs, Hres, Hed⟩
  iapply HΨ
  iframe

/-- **etcd's `Txn`, as grpc runs it through `[il, im, iu]`, returns no refusal, in the server's
mode** (`etcd_kvRunOksM`'s `Txn` conjunct, at `grpcRunNRMd`). -/
theorem etcd_txnRunNRM [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (p q s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl)
    (cid mid n : w64) (il im iu : GoFunc) (hau : ρ.kv.au = false) (hρ : ρ.rd = γr)
    (HL : srvLevels (GF := GF)) (hn : sint.Z n = (etcdMaxTxnOps : Int)) :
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
      □ grpcRunNRMd (Req := pbTxnRequestU) (Rep := pbTxnResponse) (@! etcdserverpb._KV_Txn_Handler)
          (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q)
          [il, im, iu] (etcdTxnSpecMWl ρ.kv.au (srvTLSId s) E ρ γr wl cid mid) := by
  iintro ⟨#Pv, #Ps, %Hany, #Hsrv, #Hsrd, #Hlb, #Hat, #HNR, #Hq, #Hil, #Him, #Hiu, #Hb, #Hrp, #Hpin, #Hcca⟩
  ihave #Ht := etcd_txnHandlerNR p s E ρ γr wl cid mid n (fun _ => hρ) (fun _ => hn) hau $$ []
  · iframe #; ipureintro; exact Hany
  ihave #Ht1 := grpcHandlerNRMd_slot _ (etcdRunSlot s E γr)
    iprop(etcdKVSlot s E γr ∗ srvLgReader s) iprop(True) _
    (by iintro H; isplitl [H]
        · iapply (etcdRunSlot_split s E γr).2; iexact H
        itrivial)
    (by iintro ⟨H, -⟩; iapply (etcdRunSlot_split s E γr).1; iexact H) $$ Ht
  ihave #Hqt := quotaKV_txnHandlerNRMd (etcdTxnSpecMWl ρ.kv.au (srvTLSId s) E ρ γr wl cid mid) (etcdTxnSpecMWl_noSpace _ _ _ _ _ _ _ _) q s
    ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.kvServer.ty, #p⟩ (etcdKVSlot s E γr)
    (by intro r m
        change txnReqRecvU (GF := GF) r m ⊢ _
        refine (txnReqRecvU_is0U r m).trans ?_
        iintro ⟨Hr, -⟩
        iunfold apply.quotaReqOk
        iright; ileft
        isplitr
        · ipureintro; rfl
        iunfold txn.txnRequestIs0U at Hr
        icases Hr with ⟨Hb, -⟩
        iexists m; iexact Hb) $$ []
  · iframe #
    iapply quotaRaiseOk_kvSlot s E ρ γr
    iframe #
  ihave #Hqt' := etcd_quotaHandlerNR_lent _ (etcdKVSlot s E γr) s _ $$ Hqt
  ihave #Hics : srvInterceptorsNR (GF := GF) v3rpc.learnerReqOk [il, im, iu] (etcdIcRs s) $$ []
  · unfold etcdIcRs srvInterceptorsNR srvInterceptorsNR srvInterceptorsNR srvInterceptorsNR
    iframe #
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  ihave #Hmt := etcd_txnMethodNRMd q _ _ _ (etcdTxnSpecMWl ρ.kv.au (srvTLSId s) E ρ γr wl cid mid)
    $$ [Hqt' Ppb Hics]
  · iframe #
  ihave #Hmt' := etcd_runNR_of_slot (@! etcdserverpb._KV_Txn_Handler)
    (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q)
    _ s E γr _ HL $$ [Hmt]
  · unfold etcdGrpcSlot; iframe #
  imodintro
  iexact Hmt'

/-- **`etcd_txnRunNRM` at the view spec** (`etcd_kvRunOksV`'s `Txn` conjunct, at `grpcRunNRMd`). -/
theorem etcd_txnRunNRV [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (p q s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl)
    (cid mid n : w64) (il im iu : GoFunc) (γk : KVNames) (hau : ρ.kv.au = false) (hρ : ρ.rd = γr)
    (hk : kvSame γr.kv γk) (hrb : receiptBound GF ≤ 2 ^ 62) (HL : srvLevels (GF := GF))
    (hn : sint.Z n = (etcdMaxTxnOps : Int)) :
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
      □ grpcRunNRMd (Req := pbTxnRequestU) (Rep := pbTxnResponse) (@! etcdserverpb._KV_Txn_Handler)
          (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q)
          [il, im, iu] (etcdTxnSpecVW (GF := GF) γk wl) := by
  have hT0 : ∀ md t Φ Ψe, etcdTxnSpecV (GF := GF) γk md t Φ Ψe ⊢
      |==> etcdTxnSpecM ρ.kv.au (srvTLSId s) E ρ γr cid mid md t Φ Ψe := by
    rw [hau]; exact etcdTxnSpecV_M (srvTLSId s) E ρ γr cid mid γk hρ hk hrb
  have hT : ∀ md t Φ Ψe, etcdTxnSpecVW (GF := GF) γk wl md t Φ Ψe ⊢
      |==> etcdTxnSpecMWl ρ.kv.au (srvTLSId s) E ρ γr wl cid mid md t Φ Ψe := by
    intro md t Φ Ψe; unfold etcdTxnSpecVW etcdTxnSpecMWl
    iintro ⟨%Hw, H⟩; imod (hT0 md t Φ Ψe) $$ H with H; imodintro; iframe H; ipureintro; exact Hw
  iintro H
  ihave #Hm := etcd_txnRunNRM p q s E ρ γr wl cid mid n il im iu hau hρ HL hn $$ H
  imodintro
  iapply (grpcRunNRMd_mono_upd (Req := pbTxnRequestU) (Rep := pbTxnResponse) _ _ _ _ _ hT)
  iexact Hm

/-- **`etcd_txnRunNRM` at the wide view spec** (rpc-serve, 2026-12-12; `Serve_dist.kvNR.law`'s `Txn` conjunct, I-N):
`etcd_txnRunNRV` at `etcdTxnSpecVLW` and names the KV invariant cannot tell apart (`kvCongr`), through
`etcdTxnSpecVL_M`. -/
theorem etcd_txnRunNRVL [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (p q s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (wl : Option KVWl)
    (cid mid n : w64) (il im iu : GoFunc) (γk : KVNames) (hau : ρ.kv.au = false) (hρ : ρ.rd = γr)
    (hk : kvCongr γr.kv γk) (hrb : receiptBound GF ≤ 2 ^ 62) (HL : srvLevels (GF := GF))
    (hn : sint.Z n = (etcdMaxTxnOps : Int)) :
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
      □ grpcRunNRMd (Req := pbTxnRequestU) (Rep := pbTxnResponse) (@! etcdserverpb._KV_Txn_Handler)
          (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.quotaKVServer.ty) #q)
          [il, im, iu] (etcdTxnSpecVLW (GF := GF) γk wl) := by
  have hT0 : ∀ md t Φ Ψe, etcdTxnSpecVL (GF := GF) γk md t Φ Ψe ⊢
      |==> etcdTxnSpecM ρ.kv.au (srvTLSId s) E ρ γr cid mid md t Φ Ψe := by
    rw [hau]; exact etcdTxnSpecVL_M (srvTLSId s) E ρ γr cid mid γk hρ hk hrb
  have hT : ∀ md t Φ Ψe, etcdTxnSpecVLW (GF := GF) γk wl md t Φ Ψe ⊢
      |==> etcdTxnSpecMWl ρ.kv.au (srvTLSId s) E ρ γr wl cid mid md t Φ Ψe := by
    intro md t Φ Ψe; unfold etcdTxnSpecVLW etcdTxnSpecMWl
    iintro ⟨%Hw, H⟩; imod (hT0 md t Φ Ψe) $$ H with H; imodintro; iframe H; ipureintro; exact Hw
  iintro H
  ihave #Hm := etcd_txnRunNRM p q s E ρ γr wl cid mid n il im iu hau hρ HL hn $$ H
  imodintro
  iapply (grpcRunNRMd_mono_upd (Req := pbTxnRequestU) (Rep := pbTxnResponse) _ _ _ _ _ hT)
  iexact Hm

end proofs

end client
end EtcdGrove
end Perennial
