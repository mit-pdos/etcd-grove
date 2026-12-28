/- Forward nonphysical compactions to the concrete etcd client, preserving
   the reply for the incoming gRPC handler. -/
module

public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.CompactDispatchLinked
public import Proof.go_etcd_io.etcd.client.v3.Forward.Linked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProofMode EtcdPb client
open go_etcd_io.etcd.server.v3.proxy.grpcproxy (kvProxy cacheKeys)
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.proxy.grpcproxy.Assumptions]

open go_etcd_io.etcd.cache.v3 (srvErrOk srvErrOk_of_statusErrOk srvErrOk_nil)

/-- One Compact on success, followed by Size. On failure Size receives
the initial cache resource directly. -/
def compactCacheCalls (c : GoInterfaceOk) (rev : w64) : IProp GF :=
  iprop(∃ P I : IProp GF, P ∗
    ({{ P }} (App (Val #(methods c.ty go!"Compact" c.v)) (Val #rev))
      {{ RET #(); I }}) ∗
    ({{ (I ∨ P) ∗ levelTok 0 }} (App (Val #(methods c.ty go!"Size" c.v)) (Val #()))
      {{ (n : w64), RET #n; levelTok 0 }}))

def compactForwardPost (S : IProp GF) (Φ : CompactRespM → IProp GF) (Ψe : GoString → IProp GF)
    (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop(S ∗ (⌜err = GoInterface.nil⌝ -∗ ∃ m, pbCompactionResponse.send resp m ∗ Φ m) ∗
    handlerErrOut Ψe err ∗ srvOutOk (pbCompactionResponse (GF := GF)).ty resp err)

variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]

/-- The empty option slice selects a nonphysical compaction. KV.Compact
returns the reply pointer consumed by the service's send predicate. -/
theorem compactCalls_of_client (p api conn : Loc) (addr : List GoString)
    (cache g ci : GoInterfaceOk) (om : GrpcMd) (cd : context.ContextDesc (IProp GF))
    (r : CompactReqC) (hphys : r.physical = false)
    (Spec : GrpcSpecMd (GF := GF) pbCompactionRequestU pbCompactionResponse)
    (Φ : CompactRespM → IProp GF) (Ψe : GoString → IProp GF)
    (S : IProp GF) (hs : S ⊢ levelTok 0 ∗ (levelTok 0 -∗ S)) :
    isPkgInit pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy ∗
    p.[kvProxy, go!"kv"] ↦□ GoInterface.ok (kvIfaceOf api) ∗
    p.[kvProxy, go!"cache"] ↦□ GoInterface.ok cache ∗
    globalAddr cacheKeys ↦□ GoInterface.ok g ∗ prometheus.metric.gaugeSetSpec g ∗
    kvObjAtC api conn addr ∗ isGrpcRpcsMd addr go!"/etcdserverpb.KV/Compact" Spec ∗
    context.isContext ci cd ∗ metadata.outMD ci om ∗ ctxErrClient ci cd ∗
    (□ ▷ attemptPre conn om Spec (compactReqToM r) Φ) ∗ (□ ∀ d, Ψe d) ∗
    compactCacheCalls cache r.revision ∗ S ⊢
      compactCalls p (GoInterface.ok ci) r (compactForwardPost S Φ Ψe) := by
  iintro ⟨#Hpkg, #Hkv, #Hcache, #Hg, #Hset, #Hobj, #Hrpc, #Hctx, #Hom, #Hce,
    #Hpre, #He, Hcc, HS⟩
  iunfold compactCacheCalls at Hcc
  icases Hcc with ⟨%P, %I, HP, #Hcompact, #Hsize⟩
  ihave #Hclient : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Hout := metadata.outgoingCtxOkC_of_outMD ci om $$ Hom
  ihave #Hok := ctxOk_of_isContext ci cd $$ [$Hctx $Hout]
  unfold compactCalls
  iexists cache, g, kvIfaceOf api, iprop(P ∗ S),
    (fun l => iprop(P ∗ compactForwardPost S Φ Ψe l GoInterface.nil)),
    (fun l e => iprop((I ∨ P) ∗ compactForwardPost S Φ Ψe l e))
  iframe Hcache Hkv Hg Hset
  isplitl [HP HS]
  · iframe
  isplitr
  · iintro %opts !> %Ψ ⟨⟨HP, HS⟩, Hopts⟩ HΨ
    isimp only [compactOptions, hphys, Bool.false_eq_true, ↓reduceIte] at Hopts
    icases Hopts with %h
    subst opts
    icases hs $$ HS with ⟨Hlt, Hback⟩
    isimp only [compactReqToM, hphys] at Hpre
    iapply (client.v3.kv.wp_CompactForward api conn addr ci om cd r.revision Spec Φ) $$ [Hlt]
    · iframe Hclient Hlt Hobj Hom Hok Hce Hrpc Hpre
    inext
    iintro %resp %err ⟨Hlt, Hres⟩
    ihave HS := Hback $$ Hlt
    iapply HΨ
    iunfold compactCallOutFor at Hres
    icases Hres with (⟨%he, %m, Hsend, HΦ⟩ | ⟨%he, #Hse, -⟩)
    · subst err
      ileft
      isplitr
      · ipureintro; rfl
      isplitl [HP]
      · iexact HP
      unfold compactForwardPost
      iframe HS
      isplitl [Hsend HΦ]
      · iintro -
        iexists m
        iframe HΦ
        iExactEq Hsend; rfl
      isplitr
      · iapply handlerErrOut_nil
      iapply srvOutOk_other (pbCompactionResponse (GF := GF)).ty
        (by not_logged go_etcd_io.etcd.api.v3.etcdserverpb.CompactionResponse.ty)
      iapply srvErrOk_nil
    · iright
      isplitr
      · ipureintro; exact he.1
      isplitl [HP]
      · iright; iexact HP
      unfold compactForwardPost
      iframe HS
      isplitr
      · iintro %hn; exact absurd hn he.1
      isplitr
      · iapply handlerErrOut_allS $$ He Hse
      iapply srvOutOk_other (pbCompactionResponse (GF := GF)).ty
        (by not_logged go_etcd_io.etcd.api.v3.etcdserverpb.CompactionResponse.ty)
      iapply srvErrOk_of_statusErrOk $$ Hse
  isplitr
  · iintro %resp !> %Ψ ⟨HP, HQ⟩ HΨ
    iapply Hcompact $$ HP
    inext
    iintro HI
    iapply HΨ
    isplitl [HI]
    · ileft; iexact HI
    iexact HQ
  iintro %resp %err !> %Ψ ⟨HI, HQ⟩ HΨ
  iunfold compactForwardPost at HQ
  icases HQ with ⟨HS, Hrest⟩
  icases hs $$ HS with ⟨Ht, Hback⟩
  iapply Hsize $$ [$HI $Ht]
  inext
  iintro %n Ht
  iapply HΨ
  unfold compactForwardPost
  iframe Hrest
  iapply Hback $$ Ht

/-- Relate the incoming spec to the client's metadata and every possible
attempt at the member. The proxy uses the handler's context unchanged. -/
def compactForwardPre (conn : Loc)
    (front back : GrpcSpecMd (GF := GF) pbCompactionRequestU pbCompactionResponse) : IProp GF :=
  iprop(□ ∀ (m : CompactReqM) (Φ : CompactRespM → IProp GF) (Ψe : GoString → IProp GF)
      (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)),
    context.isContext ci cd -∗ grpcRunCtx ci -∗ grpcSpecAt front ci m Φ Ψe -∗
      ⌜m.physical = false⌝ ∗ ctxErrClient ci cd ∗ (□ ∀ d, Ψe d) ∗
      ∃ om : GrpcMd, metadata.outMD ci om ∗ □ ▷ attemptPre conn om back m Φ)

/-- A dispatcher can lend the level-zero token for the outbound call and
recover its original resources on both success and error. -/
theorem compactServiceCalls_of_client (p api conn : Loc) (addr : List GoString)
    (cache g : GoInterfaceOk)
    (front back : GrpcSpecMd (GF := GF) pbCompactionRequestU pbCompactionResponse)
    (S : IProp GF) (hs : S ⊢ levelTok 0 ∗ (levelTok 0 -∗ S)) :
    isPkgInit pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy ∗
    p.[kvProxy, go!"kv"] ↦□ GoInterface.ok (kvIfaceOf api) ∗
    p.[kvProxy, go!"cache"] ↦□ GoInterface.ok cache ∗
    globalAddr cacheKeys ↦□ GoInterface.ok g ∗ prometheus.metric.gaugeSetSpec g ∗
    kvObjAtC api conn addr ∗ isGrpcRpcsMd addr go!"/etcdserverpb.KV/Compact" back ∗
    compactForwardPre conn front back ∗ (□ ∀ rev, compactCacheCalls cache rev) ⊢
      compactServiceCalls p S front := by
  unfold compactForwardPre compactServiceCalls
  iintro ⟨#Hpkg, #Hkv, #Hcache, #Hg, #Hset, #Hobj, #Hrpc, #Hpre, #Hcc⟩ !>
    %m %Φ %Ψe %ci %cd %q %r HS #Hctx #Hrun - %hr Hspec
  icases Hpre $$ %m %Φ %Ψe %ci %cd Hctx Hrun Hspec with
    ⟨%hphys, #Hce, #He, %om, #Hom, #Hatt⟩
  obtain ⟨rfl, -⟩ := hr
  ihave Hcc := Hcc $$ %r.revision
  ihave H := compactCalls_of_client p api conn addr cache g ci om cd r hphys back Φ Ψe S hs
    $$ [$Hpkg $Hkv $Hcache $Hg $Hset $Hobj $Hrpc $Hctx $Hom $Hce $Hatt $He $Hcc $HS]
  iExactEq H; rfl

end Perennial.EtcdGrove.grpcproxy
