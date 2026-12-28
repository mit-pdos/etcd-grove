/- Link the proxy's transaction to the generated KV client and its retries.
The selected branch must match the method tags returned by the member. -/
module

public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.ForwardTxnCacheLinked
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.TxnForward
public import Proof.go_etcd_io.etcd.client.v3.Forward.Linked
public import Proof.go_etcd_io.etcd.client.v3.TxnReqCodec

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProofMode EtcdPb client
open go_etcd_io.etcd.server.v3.proxy.grpcproxy (kvProxy cacheKeys)
open go_etcd_io.etcd.cache.v3 (srvErrOk srvErrOk_of_statusErrOk srvErrOk_nil)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.proxy.grpcproxy.Assumptions]

/-- The member supplies the response tags as well as the incoming continuation. -/
def txnForwardAnswer (t : TxnReqC) (Φ : TxnRespM → IProp GF) (m : TxnRespM) : IProp GF :=
  iprop(⌜txnCacheAligned (txnWire t).thenOps (txnWire t).elseOps m⌝ ∗ Φ m)

/-- Requirements on the decoded request, context, metadata and member.
Every successful retry must answer the original wire transaction. -/
def txnForwardPre (api conn : Loc) (addr : List GoString)
    (front : GrpcSpecMd (GF := GF) txnHandlerRequest pbTxnResponse)
    (back : GrpcSpecMd (GF := GF) pbTxnRequestU pbTxnResponse) : IProp GF :=
  iprop(□ ∀ (m : TxnModel) (Φ : TxnRespM → IProp GF) (Ψe : GoString → IProp GF)
      (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)),
    context.isContext ci cd -∗ grpcRunCtx ci -∗ grpcSpecAt front ci m Φ Ψe -∗
    ∀ t : TxnReqC, ⌜txnReqToM t = m ∧ txnReqUfNil t ∧ txnReqOkM t⌝ -∗
      ⌜(txnWire t).wireOk ∧ txnRanges (fun r => r.revision = W64 0) t ∧
        txnRanges canonicalSort t ∧ txnSizeOk m⌝ ∗
      ctxErrClient ci cd ∗ (□ ∀ d, Ψe d) ∗
      ∃ om : GrpcMd, metadata.outMD ci om ∗
        kvReqPre api addr (attemptPre conn om back m (txnForwardAnswer t Φ)))

theorem txnServiceCalls_of_client [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (p api conn : Loc) (addr : List GoString) (cache g : GoInterfaceOk)
    (front : GrpcSpecMd (GF := GF) txnHandlerRequest pbTxnResponse)
    (back : GrpcSpecMd (GF := GF) pbTxnRequestU pbTxnResponse)
    (S : IProp GF) (hs : S ⊢ levelTok 0 ∗ (levelTok 0 -∗ S)) :
    isPkgInit pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy ∗
    p.[kvProxy, go!"kv"] ↦□ GoInterface.ok (kvIfaceOf api) ∗
    p.[kvProxy, go!"cache"] ↦□ GoInterface.ok cache ∗
    globalAddr cacheKeys ↦□ GoInterface.ok g ∗ prometheus.metric.gaugeSetSpec g ∗
    kvObjAtC api conn addr ∗ isGrpcRpcsMd addr go!"/etcdserverpb.KV/Txn" back ∗
    txnForwardPre api conn addr front back ∗ □ txnInvalidator cache ⊢
      txnServiceCalls p S front := by
  unfold txnForwardPre txnServiceCalls
  iintro ⟨#Hpkg, #Hkv, #Hcache, #Hg, #Hset, #Hobj, #Hrpc, #Hpre, #Hinv⟩ !>
    %m %Φ %Ψe %ci %cd %q HS #Hctx #Hrun - Hspec %t %n %hr
  obtain ⟨rfl, hu, hok, hdepth, _⟩ := hr
  icases Hpre $$ %(txnReqToM t) %Φ %Ψe %ci %cd Hctx Hrun Hspec %t %(And.intro rfl (And.intro hu hok)) with
    ⟨%hadm, #Hce, #He, %om, #Hom, Hatt⟩
  obtain ⟨hw, hrev, hsort, hsz⟩ := hadm
  obtain ⟨ts, es, ht, he, _, hw'⟩ := proxyTxn_forward t hok hw hrev hsort
  let W : TxnModel := ⟨(txnWire t).cmps, ts, es⟩
  have hwire : txnWireOf W = txnReqToM t := hw'
  ihave #Hout := metadata.outgoingCtxOkC_of_outMD ci om $$ Hom
  ihave #Hok := ctxOk_of_isContext ci cd $$ [$Hctx $Hout]
  ihave #Hclient : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  unfold txnCalls
  iexists cache, g, kvIfaceOf api,
    iprop(S ∗ kvReqPre api addr (attemptPre conn om back (txnReqToM t) (txnForwardAnswer t Φ)))
  iframe Hcache Hkv Hg Hset HS Hatt
  iintro %op !> %K ⟨⟨HS, Hatt⟩, #Hop⟩ HK
  icases hs $$ HS with ⟨Ht, Hrestore⟩
  ihave #Hfull : opFullAt op OpFull.txnInit $$ []
  · simp only [opTAtC]
    icases Hop with ⟨#Hfull, -⟩
    iexact Hfull
  have h4 : OpFull.txnInit.t = W64 4 := rfl
  iapply (client.v3.kv.wp_DoForward api conn addr ci om cd op OpFull.txnInit
    (fun _ _ _ _ => iprop(False)) (fun _ => iprop(True))
    (fun _ _ _ _ => iprop(False)) (fun _ => iprop(True))
    (fun _ _ _ _ => iprop(False)) (fun _ => iprop(True))
    (fun _ => iprop(True)) (fun _ => iprop(True))
    back (txnForwardAnswer t Φ) (fun _ => iprop(True)) W (fun _ => iprop(True))) $$ [Ht Hatt]
  · simp only [h4, ↓reduceIte]
    iframe Hclient Ht Hobj Hom Hok Hce Hfull
    isplitr
    · unfold opTxnIs
      iexists proxyOps (txnWire t).thenOps, proxyOps (txnWire t).elseOps
      isplitr
      · iexact Hop
      ipureintro; exact ⟨ht, he⟩
    unfold doRunTxnGen
    rw [hwire]
    iframe Hrpc Hatt
    ipureintro
    exact ⟨hsz, Nat.le_trans (txnReqDepth_ge_model t hok) hdepth⟩
  inext
  simp only [h4, ↓reduceIte]
  iintro %resp %err ⟨Ht, -, -, Hresult⟩
  ihave HS := Hrestore $$ Ht
  iapply HK
  iunfold txnCallOutFor at Hresult
  simp only [txnViewFor, ↓reduceIte]
  icases Hresult with (⟨%hn, %a, #Hsend, Ha⟩ | ⟨%he', #Hse, -⟩)
  · subst err
    iright
    isplitr
    · ipureintro; rfl
    iunfold txnForwardAnswer at Ha
    icases Ha with ⟨%hal, HΦ⟩
    iapply txnSuccess_of_send p q cache n (txnWire t).cmps (txnWire t).thenOps
      (txnWire t).elseOps resp.txn' a
      (iprop(S ∗ (⌜GoInterface.nil = GoInterface.nil⌝ -∗
        ∃ m', pbTxnResponse.send resp.txn' m' ∗ Φ m') ∗
        handlerErrOut Ψe GoInterface.nil ∗ srvOutOk (pbTxnResponse (GF := GF)).ty resp.txn' GoInterface.nil)) hal (by
          iintro ⟨HS, Hrest⟩
          icases hs $$ HS with ⟨Ht, Hback⟩
          iframe Ht
          iintro Ht
          iframe Hrest
          iapply Hback $$ Ht)
    iframe Hcache Hsend
    isplitr
    · iexact Hinv
    iframe HS
    isplitl [HΦ]
    · iintro -
      iexists a
      simp only [pbTxnResponse]
      iframe Hsend HΦ
    isplitr
    · iapply handlerErrOut_nil
    iapply srvOutOk_intro $$ [] []
    · iapply srvErrOk_nil
    iapply txnRespSend_log $$ Hsend
  ileft
  iframe HS
  isplitr
  · ipureintro; exact he'.1
  isplitr
  · iintro %hn; exact absurd hn he'.1
  isplitr
  · iapply handlerErrOut_allS $$ He Hse
  rw [he'.2.2]
  iapply srvOutOk_null
  iapply srvErrOk_of_statusErrOk $$ Hse

end Perennial.EtcdGrove.grpcproxy
