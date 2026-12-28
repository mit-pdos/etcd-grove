/- Forward linearizable range requests through the retrying KV client.
   The cache receives a serializable copy only after a successful RPC. -/
module

public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.WriteDispatchLinked
public import Proof.go_etcd_io.etcd.client.v3.Forward.Linked
public import Proof.go_etcd_io.etcd.client.v3.InvServerKV

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProofMode EtcdPb client
open go_etcd_io.etcd.server.v3.proxy.grpcproxy (kvProxy cacheKeys)
open go_etcd_io.etcd.client.v3 (OpResponse)
open go_etcd_io.etcd.cache.v3 (srvErrOk srvErrOk_of_statusErrOk srvErrOk_nil)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.proxy.grpcproxy.Assumptions]

/-- Resources for one cache insertion and its following size observation.
The cache may read the frozen response and owns the copied request. -/
def rangeCacheCalls (c : GoInterfaceOk) (r : RangeReqC) : IProp GF :=
  iprop(∃ (P I : IProp GF), P ∗
    (∀ (q l : Loc) (m : RangeRespM),
      {{ P ∗ ⌜rangeReqSize {r with serializable := true} < 2 ^ 48⌝ ∗
         rangeReqDecC q {r with serializable := true} ∗ rangeRespSend l m }}
        (App (App (Val #(methods c.ty go!"Add" c.v)) (Val #q)) (Val #l))
      {{ RET #(); I }}) ∗
    ({{ I ∗ levelTok 0 }} (App (Val #(methods c.ty go!"Size" c.v)) (Val #()))
      {{ (n : w64), RET #n; levelTok 0 }}))

/-- Supply the proxy's Do call using the concrete KV implementation.
The outgoing Range spec is instantiated at the normalized wire request.
On success the cache and the caller can both use the same frozen reply. -/
theorem rangeCalls_of_client [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (p api conn : Loc) (addr : List GoString) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (om : GrpcMd) (r : RangeReqC)
    (c g : GoInterfaceOk) (Sr : GrpcSpecMd (GF := GF) pbRangeRequestU pbRangeResponse)
    (Φ : RangeRespM → IProp GF) (Ψe : GoString → IProp GF)
    (S : IProp GF) (hs : S ⊢ levelTok 0 ∗ (levelTok 0 -∗ S)) :
    isPkgInit pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy ∗
      p.[kvProxy, go!"cache"] ↦□ GoInterface.ok c ∗
      p.[kvProxy, go!"kv"] ↦□ GoInterface.ok (kvIfaceOf api) ∗
      globalAddr cacheKeys ↦□ GoInterface.ok g ∗ prometheus.metric.gaugeSetSpec g ∗
      rangeCacheCalls c r ∗ S ∗ kvObjAtC api conn addr ∗
      metadata.outMD ci om ∗ ctxOk ci cd ∗ ctxErrClient ci cd ∗
      sortNamesOk ∗ ⌜opSizeOk (proxyRange (rangeReqToM r))⌝ ∗
      isGrpcRpcsMd addr go!"/etcdserverpb.KV/Range" Sr ∗
      (□ ▷ attemptPre conn om Sr (rangeWireOf (proxyRange (rangeReqToM r))) Φ) ∗
      (□ ∀ d, Ψe d) ⊢
    rangeCalls p (GoInterface.ok ci) r
      (fun resp err => iprop(S ∗
        (⌜err = GoInterface.nil⌝ -∗ ∃ m, pbRangeResponse.send resp.get' m ∗ Φ m) ∗
        handlerErrOut Ψe err ∗ srvOutOk (pbRangeResponse (GF := GF)).ty resp.get' err)) := by
  iintro ⟨#Hpkg, #Hcache, #Hkv, #Hg, #Hset, Hcalls, HS, #Hobj, #Hom, #Hctx, #Hce,
    #Hsort, %hsz, #Hrpc, #Hpre, #Herrors⟩
  iunfold rangeCacheCalls at Hcalls
  icases Hcalls with ⟨%P, %I, HP, #Hadd, #Hsize⟩
  unfold rangeCalls
  let success (resp : OpResponse) : IProp GF :=
    iprop(S ∗ ∃ m, rangeRespSend resp.get' m ∗ Φ m)
  iexists c, g, (kvIfaceOf api), iprop(S ∗ P),
    (fun resp => iprop(P ∗ success resp)), (fun resp => iprop(I ∗ success resp))
  iframe Hcache Hkv Hg Hset HS HP
  isplitl []
  · iintro %op !> %K ⟨⟨HS, HP⟩, Hop⟩ HK
    icases hs $$ HS with ⟨Ht, Hback⟩
    let o := proxyRange (rangeReqToM r)
    have ht : o.t = W64 1 := rfl
    have h4 : o.t ≠ W64 4 := by rw [ht]; decide
    ihave #Hclient : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
    · iPkgInit
    iapply (client.v3.kv.wp_DoForward api conn addr ci om cd op o
      (fun _ _ _ _ => iprop(False)) (fun _ => iprop(True)) Sr Φ
      (fun _ _ _ _ => iprop(False)) (fun _ => iprop(True))
      (fun _ => iprop(True)) (fun _ => iprop(True))
      (fun _ _ _ _ => iprop(False)) (fun _ => iprop(True)) (fun _ => iprop(True))
      TxnModel.empty (fun _ => iprop(True))) $$ [Ht Hop]
    · simp only [h4, ↓reduceIte]
      iframe Hclient Ht Hobj Hom Hctx Hce Hop
      isplitl; rotate_left
      · ipureintro; exact hsz
      unfold doRunGen
      ileft
      isplitr
      · ipureintro; exact ht
      isplitr
      · simp only [sortNamesIf, show o.base.sortSet = true from rfl, ↓reduceIte]
        iexact Hsort
      iframe Hrpc Hpre
    inext
    simp only [h4, ↓reduceIte]
    simp only [↓reduceIte, doOutFor, ht, rangeCallOutFor, rangeViewFor]
    iintro %resp %err ⟨Ht, -, -, Hout⟩
    ihave Ht := Hback $$ Ht
    iapply HK
    icases Hout with (⟨%he, Hm⟩ | ⟨%he, #Hse, -⟩)
    · iright
      unfold success
      iframe HP Ht Hm
      ipureintro; exact he
    · ileft
      iframe Ht
      isplitr
      · ipureintro; exact he.1
      isplitr
      · iintro %h; exact absurd h he.1
      isplitr
      · iapply handlerErrOut_allS $$ Herrors Hse
      · rw [he.2.2]
        iapply srvOutOk_null
        iapply srvErrOk_of_statusErrOk $$ Hse
  isplitr
  · iintro %q %resp !> %K ⟨⟨HP, Hs⟩, %hsize, Hq⟩ HK
    iunfold success at Hs
    icases Hs with ⟨Ht, %m, #Hsend, Hm⟩
    iapply Hadd $$ %q %resp.get' %m [HP Hq]
    · iframe HP Hq Hsend
      ipureintro
      exact hsize
    inext
    iintro HI
    iapply HK
    unfold success
    dsimp only
    iframe HI Ht
    iexists m
    iframe Hsend Hm
  · iintro %resp !> %K ⟨HI, Hs⟩ HK
    iunfold success at Hs
    icases Hs with ⟨HS, %m, #Hsend, Hm⟩
    ihave #Hlog := rangeRespSend_log _ m $$ Hsend
    icases hs $$ HS with ⟨Ht, Hback⟩
    iapply Hsize $$ [$HI $Ht]
    inext
    iintro %n Htok
    ihave Ht := Hback $$ Htok
    iapply HK
    dsimp only
    iframe Ht
    isplitl [Hm]
    · iintro -
      simp only [pbRangeResponse]
      iexists m
      iframe Hsend Hm
    isplitr
    · iapply handlerErrOut_nil
    · iapply srvOutOk_intro $$ [] Hlog
      iapply srvErrOk_nil

/-- A level-zero token suffices for the concrete client call. -/
theorem rangeCalls_forward [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
    (p api conn : Loc) (addr : List GoString) (ci : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (om : GrpcMd) (r : RangeReqC)
    (c g : GoInterfaceOk) (Sr : GrpcSpecMd (GF := GF) pbRangeRequestU pbRangeResponse)
    (Φ : RangeRespM → IProp GF) (Ψe : GoString → IProp GF) :
    isPkgInit pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy ∗
      p.[kvProxy, go!"cache"] ↦□ GoInterface.ok c ∗
      p.[kvProxy, go!"kv"] ↦□ GoInterface.ok (kvIfaceOf api) ∗
      globalAddr cacheKeys ↦□ GoInterface.ok g ∗ prometheus.metric.gaugeSetSpec g ∗
      rangeCacheCalls c r ∗ levelTok 0 ∗ kvObjAtC api conn addr ∗
      metadata.outMD ci om ∗ ctxOk ci cd ∗ ctxErrClient ci cd ∗
      sortNamesOk ∗ ⌜opSizeOk (proxyRange (rangeReqToM r))⌝ ∗
      isGrpcRpcsMd addr go!"/etcdserverpb.KV/Range" Sr ∗
      (□ ▷ attemptPre conn om Sr (rangeWireOf (proxyRange (rangeReqToM r))) Φ) ∗
      (□ ∀ d, Ψe d) ⊢
    rangeCalls p (GoInterface.ok ci) r
      (fun resp err => iprop(levelTok 0 ∗
        (⌜err = GoInterface.nil⌝ -∗ ∃ m, pbRangeResponse.send resp.get' m ∗ Φ m) ∗
        handlerErrOut Ψe err ∗ srvOutOk (pbRangeResponse (GF := GF)).ty resp.get' err)) := by
  apply rangeCalls_of_client p api conn addr ci cd om r c g Sr Φ Ψe (levelTok 0)
  iintro H
  iframe H
  iintro H
  iexact H

/-- The incoming contract supplies a linearizable read, an accepted client
context and the normalized request precondition for every retry. -/
def rangeForwardPre (conn : Loc)
    (front back : GrpcSpecMd (GF := GF) pbRangeRequestU pbRangeResponse) : IProp GF :=
  iprop(□ ∀ (m : OpFull) (Φ : RangeRespM → IProp GF) (Ψe : GoString → IProp GF)
      (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)),
    context.isContext ci cd -∗ grpcRunCtx ci -∗ grpcSpecAt front ci m Φ Ψe -∗
      ⌜m.base.serializable = false⌝ ∗ ⌜opSizeOk (proxyRange m)⌝ ∗
      ctxErrClient ci cd ∗ (□ ∀ d, Ψe d) ∗
      ∃ om : GrpcMd, metadata.outMD ci om ∗ □ ▷ attemptPre conn om back (rangeWireOf (proxyRange m)) Φ)

/-- Recover the handler resource after forwarding through the concrete client. -/
theorem rangeServiceCalls_of_client [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (p api conn : Loc) (addr : List GoString)
    (cache g : GoInterfaceOk)
    (front back : GrpcSpecMd (GF := GF) pbRangeRequestU pbRangeResponse)
    (S : IProp GF) (hs : S ⊢ levelTok 0 ∗ (levelTok 0 -∗ S)) :
    isPkgInit pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy ∗
    p.[kvProxy, go!"kv"] ↦□ GoInterface.ok (kvIfaceOf api) ∗
    p.[kvProxy, go!"cache"] ↦□ GoInterface.ok cache ∗
    globalAddr cacheKeys ↦□ GoInterface.ok g ∗ prometheus.metric.gaugeSetSpec g ∗
    kvObjAtC api conn addr ∗ isGrpcRpcsMd addr go!"/etcdserverpb.KV/Range" back ∗
    sortNamesOk ∗ rangeForwardPre conn front back ∗
    (□ ∀ r : RangeReqC, ⌜r.serializable = false⌝ -∗ rangeCacheCalls cache r) ⊢
      rangeServiceCalls p S front := by
  unfold rangeForwardPre rangeServiceCalls
  iintro ⟨#Hpkg, #Hkv, #Hcache, #Hg, #Hset, #Hobj, #Hrpc, #Hsort, #Hpre, #Hcc⟩ !>
    %m %Φ %Ψe %ci %cd %q HS #Hctx #Hrun - Hspec
  icases Hpre $$ %m %Φ %Ψe %ci %cd Hctx Hrun Hspec with
    ⟨%hlin, %hsz, #Hce, #He, %om, #Hom, #Hatt⟩
  isplitr
  · ipureintro; exact hlin
  iintro %r %hr
  subst m
  ihave Hcc := Hcc $$ %r %hlin
  ihave #Hout := metadata.outgoingCtxOkC_of_outMD ci om $$ Hom
  ihave #Hok := ctxOk_of_isContext ci cd $$ [$Hctx $Hout]
  iapply (rangeCalls_of_client p api conn addr ci cd om r cache g back Φ Ψe S hs)
  iframe Hpkg Hcache Hkv Hg Hset Hcc HS Hobj Hom Hok Hce Hsort Hrpc Hatt He
  ipureintro; exact hsz

end Perennial.EtcdGrove.grpcproxy
