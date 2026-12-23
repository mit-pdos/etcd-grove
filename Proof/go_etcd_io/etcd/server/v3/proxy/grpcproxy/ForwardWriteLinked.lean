/- The two writing methods invalidate first and then use the concrete KV client.
The cache can release the member request precondition at Size. -/
module

public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.WriteDispatchLinked
public import Proof.go_etcd_io.etcd.client.v3.Forward.Linked
public import Proof.go_etcd_io.etcd.client.v3.InvClientNewResult

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProofMode client
open go_etcd_io.etcd.client.v3 (Op OpResponse)
open go_etcd_io.etcd.server.v3.proxy.grpcproxy (kvProxy cacheKeys)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.proxy.grpcproxy.Assumptions]

/-- The remaining cache and metric calls. D is what Size leaves for the RPC. -/
def writeCache (p : Loc) (o : OpFull) (D : IProp GF) : IProp GF :=
  iprop(∃ (c g : GoInterfaceOk) (P I : IProp GF),
    p.[kvProxy, go!"cache"] ↦□ GoInterface.ok c ∗
    globalAddr cacheKeys ↦□ GoInterface.ok g ∗ prometheus.metric.gaugeSetSpec g ∗ P ∗
    (∀ (k e : GoSlice),
      {{ P ∗ k ↦*□ o.key ∗ e ↦*□ o.base.rangeEnd }}
        (App (App (Val #(methods c.ty go!"Invalidate" c.v)) (Val #k)) (Val #e))
      {{ RET #(); I }}) ∗
    ({{ I }} (App (Val #(methods c.ty go!"Size" c.v)) (Val #()))
      {{ (n : w64), RET #n; D }}))

def writeMember (p api conn : Loc) (addr : List GoString) (ci : GoInterfaceOk)
    (om : GrpcMd) (cd : context.ContextDesc (IProp GF)) (Ψe : GoString → IProp GF) : IProp GF :=
  iprop(isPkgInit pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy ∗
    p.[kvProxy, go!"kv"] ↦□ GoInterface.ok (kvIfaceOf api) ∗ kvObjAtC api conn addr ∗
    metadata.outMD ci om ∗ ctxOk ci cd ∗ ctxErrClient ci cd ∗ □ ∀ d, Ψe d)

def writeReply (S : IProp GF) (Rep : ProtoMsg GF) (project : OpResponse → Loc)
    (Φ : Rep.M → IProp GF) (Ψe : GoString → IProp GF)
    (resp : OpResponse) (err : GoInterface) : IProp GF :=
  iprop(S ∗ (⌜err = GoInterface.nil⌝ -∗ ∃ m', Rep.send (project resp) m' ∗ Φ m') ∗
        handlerErrOut Ψe err ∗ srvOutOk (interface.mkOk (go.GoType.PointerType Rep.ty) #(project resp)) err)

variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]

theorem forwardPut (p api conn : Loc) (addr : List GoString) (ci : GoInterfaceOk)
    (om : GrpcMd) (cd : context.ContextDesc (IProp GF)) (o : OpFull)
    (back : GrpcSpecMd (GF := GF) pbPutRequestU pbPutResponse)
    (Φ : PutRespM → IProp GF) (Ψe : GoString → IProp GF)
    (ht : o.t = W64 2) (hsz : opSizeOk o)
    (S : IProp GF) (hs : S ⊢ levelTok 0 ∗ (levelTok 0 -∗ S)) :
    writeMember p api conn addr ci om cd Ψe ∗
      isGrpcRpcsMd addr go!"/etcdserverpb.KV/Put" back ∗
      writeCache p o (iprop(S ∗ kvReqPre api addr (attemptPre conn om back (putWireOf o) Φ))) ⊢
    writeCalls p (GoInterface.ok ci) o (writeReply S pbPutResponse (·.put') Φ Ψe) := by
  unfold writeMember writeCache writeCalls
  iintro ⟨⟨#Hpkg, #Hkv, #Hobj, #Hmd, #Hctx, #Hce, #Hall⟩, #Hreg,
    %c, %g, %P, %I, #Hc, #Hg, #Hset, HP, Hinv, Hsize⟩
  iexists c, g, kvIfaceOf api, P, I,
    iprop(S ∗ kvReqPre api addr (attemptPre conn om back (putWireOf o) Φ))
  iframe Hc Hkv Hg Hset HP Hinv Hsize
  iintro %op !> %Q ⟨⟨HS, Hreq⟩, #Hop⟩ HQ
  icases hs $$ HS with ⟨Hlt, Hback⟩
  ihave #Hclient : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  have h4 : o.t ≠ W64 4 := by rw [ht]; decide
  have h1 : o.t ≠ W64 1 := by rw [ht]; decide
  iapply (client.v3.kv.wp_DoForward api conn addr ci om cd op o
    back Φ
    (fun _ _ _ _ => iprop(False)) (fun _ => iprop(True))
    (fun _ _ _ _ => iprop(False)) (fun _ => iprop(True))
    (fun _ => iprop(True)) (fun _ => iprop(True))
    (fun _ _ _ _ => iprop(False)) (fun _ => iprop(True)) (fun _ => iprop(True)) TxnModel.empty) $$ [Hlt Hreq]
  · simp only [h4, ↓reduceIte]
    iframe Hclient Hlt Hobj Hmd Hctx Hce Hop
    isplitl [Hreq]
    · unfold doRunGen
      iright
      ileft
      iframe Hreg Hreq
      ipureintro; exact ht
    ipureintro; exact hsz
  inext
  simp only [h4, ↓reduceIte]
  iintro %resp %err ⟨Hlt, -, Hout⟩
  iapply HQ
  iunfold doOutFor at Hout
  simp only [h1, ite_eq_left ht, ↓reduceIte]
  icases Hout with ⟨-, Hout⟩
  iunfold putCallOutFor at Hout
  simp only [writeReply, putViewFor, pbPutResponse, ↓reduceIte]
  ihave HS := Hback $$ Hlt
  iframe HS
  icases Hout with (⟨%hn, %m, #Hsend, Hpost⟩ | ⟨%he, #Hs, -⟩)
  · subst err
    isplitl [Hpost]
    · iintro -
      iexists m
      iframe Hpost
      iexact Hsend
    isplitr
    · iapply handlerErrOut_nil
    unfold srvOutOk
    isplitr
    · iapply go_etcd_io.etcd.cache.v3.srvErrOk_nil
    have hsh := pbPutResponse_show (GF := GF) (resp.put') m
    simp only [pbPutResponse] at hsh
    iapply hsh
    iexact Hsend
  isplitr
  · iintro %hn
    exact absurd hn he.1
  isplitr
  · iapply handlerErrOut_allS $$ Hall Hs
  unfold srvOutOk
  isplitr
  · iapply go_etcd_io.etcd.cache.v3.srvErrOk_of_statusErrOk $$ Hs
  rw [he.2.2]
  iapply srvRespShow_null

theorem forwardDeleteRange (p api conn : Loc) (addr : List GoString) (ci : GoInterfaceOk)
    (om : GrpcMd) (cd : context.ContextDesc (IProp GF)) (o : OpFull)
    (back : GrpcSpecMd (GF := GF) pbDeleteRangeRequestU pbDeleteRangeResponse)
    (Φ : DelRespM → IProp GF) (Ψe : GoString → IProp GF)
    (ht : o.t = W64 3) (hsz : opSizeOk o)
    (S : IProp GF) (hs : S ⊢ levelTok 0 ∗ (levelTok 0 -∗ S)) :
    writeMember p api conn addr ci om cd Ψe ∗
      isGrpcRpcsMd addr go!"/etcdserverpb.KV/DeleteRange" back ∗
      writeCache p o (iprop(S ∗ kvReqPre api addr (attemptPre conn om back (deleteWireOf o) Φ))) ⊢
    writeCalls p (GoInterface.ok ci) o (writeReply S pbDeleteRangeResponse (·.del') Φ Ψe) := by
  unfold writeMember writeCache writeCalls
  iintro ⟨⟨#Hpkg, #Hkv, #Hobj, #Hmd, #Hctx, #Hce, #Hall⟩, #Hreg,
    %c, %g, %P, %I, #Hc, #Hg, #Hset, HP, Hinv, Hsize⟩
  iexists c, g, kvIfaceOf api, P, I,
    iprop(S ∗ kvReqPre api addr (attemptPre conn om back (deleteWireOf o) Φ))
  iframe Hc Hkv Hg Hset HP Hinv Hsize
  iintro %op !> %Q ⟨⟨HS, Hreq⟩, #Hop⟩ HQ
  icases hs $$ HS with ⟨Hlt, Hback⟩
  ihave #Hclient : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  have h4 : o.t ≠ W64 4 := by rw [ht]; decide
  have h1 : o.t ≠ W64 1 := by rw [ht]; decide
  have h2 : o.t ≠ W64 2 := by rw [ht]; decide
  iapply (client.v3.kv.wp_DoForward api conn addr ci om cd op o
    (fun _ _ _ _ => iprop(False)) (fun _ => iprop(True))
    (fun _ _ _ _ => iprop(False)) (fun _ => iprop(True))
    back Φ
    (fun _ => iprop(True)) (fun _ => iprop(True))
    (fun _ _ _ _ => iprop(False)) (fun _ => iprop(True)) (fun _ => iprop(True)) TxnModel.empty) $$ [Hlt Hreq]
  · simp only [h4, ↓reduceIte]
    iframe Hclient Hlt Hobj Hmd Hctx Hce Hop
    isplitl [Hreq]
    · unfold doRunGen
      iright
      iright
      iframe Hreg Hreq
      ipureintro; exact ht
    ipureintro; exact hsz
  inext
  simp only [h4, ↓reduceIte]
  iintro %resp %err ⟨Hlt, -, Hout⟩
  iapply HQ
  iunfold doOutFor at Hout
  simp only [h1, h2, ↓reduceIte]
  icases Hout with ⟨-, Hout⟩
  iunfold deleteCallOutFor at Hout
  simp only [writeReply, deleteViewFor, pbDeleteRangeResponse, ↓reduceIte]
  ihave HS := Hback $$ Hlt
  iframe HS
  icases Hout with (⟨%hn, %m, #Hsend, Hpost⟩ | ⟨%he, #Hs, -⟩)
  · subst err
    isplitl [Hpost]
    · iintro -
      iexists m
      iframe Hpost
      iexact Hsend
    isplitr
    · iapply handlerErrOut_nil
    unfold srvOutOk
    isplitr
    · iapply go_etcd_io.etcd.cache.v3.srvErrOk_nil
    have hsh := pbDeleteRangeResponse_show (GF := GF) (resp.del') m
    simp only [pbDeleteRangeResponse] at hsh
    iapply hsh
    iexact Hsend
  isplitr
  · iintro %hn
    exact absurd hn he.1
  isplitr
  · iapply handlerErrOut_allS $$ Hall Hs
  unfold srvOutOk
  isplitr
  · iapply go_etcd_io.etcd.cache.v3.srvErrOk_of_statusErrOk $$ Hs
  rw [he.2.2]
  iapply srvRespShow_null

/-- An invalidation followed by a size observation. The caller supplies
the member precondition separately and keeps it until Size returns. -/
def writeCacheCalls (c : GoInterfaceOk) (o : OpFull) : IProp GF :=
  iprop(∃ (P I : IProp GF), P ∗
    (∀ (k e : GoSlice),
      {{ P ∗ k ↦*□ o.key ∗ e ↦*□ o.base.rangeEnd }}
        (App (App (Val #(methods c.ty go!"Invalidate" c.v)) (Val #k)) (Val #e))
      {{ RET #(); I }}) ∗
    ({{ I ∗ levelTok 0 }} (App (Val #(methods c.ty go!"Size" c.v)) (Val #()))
      {{ (n : w64), RET #n; levelTok 0 }}))

omit [go_etcd_io.etcd.server.v3.proxy.grpcproxy.Assumptions] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] in
theorem writeCache_of_calls (p : Loc) (c g : GoInterfaceOk) (o : OpFull) (D : IProp GF)
    (hd : D ⊢ levelTok 0 ∗ (levelTok 0 -∗ D)) :
    p.[kvProxy, go!"cache"] ↦□ GoInterface.ok c ∗
      globalAddr cacheKeys ↦□ GoInterface.ok g ∗ prometheus.metric.gaugeSetSpec g ∗
      writeCacheCalls c o ∗ D ⊢ writeCache p o D := by
  unfold writeCacheCalls writeCache
  iintro ⟨#Hc, #Hg, #Hset, ⟨%P, %I, HP, #Hinv, #Hsize⟩, HD⟩
  iexists c, g, iprop(P ∗ D), iprop(I ∗ D)
  iframe Hc Hg Hset HP HD
  isplitr
  · iintro %k %e !> %K ⟨⟨HP, HD⟩, #Hk, #He⟩ HK
    iapply Hinv $$ %k %e [$HP $Hk $He]
    inext
    iintro HI
    iapply HK
    iframe HI HD
  · iintro !> %K ⟨HI, HD⟩ HK
    icases hd $$ HD with ⟨Ht, Hback⟩
    iapply Hsize $$ [$HI $Ht]
    inext
    iintro %n Ht
    iapply HK $$ %n
    iapply Hback $$ Ht

/-- For writes, a caller can either supply a persistent retry precondition
or use the connection's refusal-free guarantee through kvReqPre. -/
def writeForwardPre {Req Rep : ProtoMsg GF} (api conn : Loc) (addr : List GoString)
    (front back : GrpcSpecMd Req Rep) (op : Req.M → OpFull) : IProp GF :=
  iprop(□ ∀ (m : Req.M) (Φ : Rep.M → IProp GF) (Ψe : GoString → IProp GF)
      (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)),
    context.isContext ci cd -∗ grpcRunCtx ci -∗ grpcSpecAt front ci m Φ Ψe -∗
      ⌜opSizeOk (op m)⌝ ∗ ctxErrClient ci cd ∗ (□ ∀ d, Ψe d) ∗
      ∃ om : GrpcMd, metadata.outMD ci om ∗ kvReqPre api addr (attemptPre conn om back m Φ))

abbrev putForwardPre (api conn : Loc) (addr : List GoString)
    (front back : GrpcSpecMd (GF := GF) pbPutRequestU pbPutResponse) : IProp GF :=
  writeForwardPre api conn addr front back id

abbrev deleteRangeForwardPre (api conn : Loc) (addr : List GoString)
    (front back : GrpcSpecMd (GF := GF) pbDeleteRangeRequestU pbDeleteRangeResponse) : IProp GF :=
  writeForwardPre api conn addr front back id

/-- The decoded Put request is unchanged by the outgoing client. -/
theorem putServiceCalls_of_client (p api conn : Loc) (addr : List GoString)
    (cache g : GoInterfaceOk)
    (front back : GrpcSpecMd (GF := GF) pbPutRequestU pbPutResponse)
    (S : IProp GF) (hs : S ⊢ levelTok 0 ∗ (levelTok 0 -∗ S)) :
    isPkgInit pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy ∗
    p.[kvProxy, go!"kv"] ↦□ GoInterface.ok (kvIfaceOf api) ∗
    p.[kvProxy, go!"cache"] ↦□ GoInterface.ok cache ∗
    globalAddr cacheKeys ↦□ GoInterface.ok g ∗ prometheus.metric.gaugeSetSpec g ∗
    kvObjAtC api conn addr ∗ isGrpcRpcsMd addr go!"/etcdserverpb.KV/Put" back ∗
    putForwardPre api conn addr front back ∗
    (□ ∀ o : OpFull, ⌜o.t = W64 2⌝ -∗ writeCacheCalls cache o) ⊢
      putServiceCalls p S front := by
  unfold putForwardPre writeForwardPre putServiceCalls writeServiceCalls
  iintro ⟨#Hpkg, #Hkv, #Hcache, #Hg, #Hset, #Hobj, #Hrpc, #Hpre, #Hcc⟩ !>
    %m %Φ %Ψe %ci %cd %q HS #Hctx #Hrun Hr Hspec
  icases Hpre $$ %m %Φ %Ψe %ci %cd Hctx Hrun Hspec with
    ⟨%hsz, #Hce, #He, %om, #Hom, Hreq⟩
  isimp only [pbPutRequestU, putReqRecvU] at Hr
  icases Hr with ⟨%r, -, %hr⟩
  have ht : m.t = W64 2 := by rw [← hr.1]; rfl
  have hw : putWireOf m = m := by rw [← hr.1]; rfl
  ihave Hcc := Hcc $$ %m %ht
  ihave #Hout := metadata.outgoingCtxOkC_of_outMD ci om $$ Hom
  ihave #Hok := ctxOk_of_isContext ci cd $$ [$Hctx $Hout]
  ihave H := forwardPut p api conn addr ci om cd m back Φ Ψe ht hsz S hs $$ [HS Hcc Hreq]
  · unfold writeMember
    iframe Hpkg Hkv Hobj Hom Hok Hce He Hrpc
    rw [hw]
    iapply (writeCache_of_calls p cache g m _ (by
      iintro ⟨HS, Hreq⟩
      icases hs $$ HS with ⟨Ht, Hback⟩
      iframe Ht
      iintro Ht
      iframe Hreq
      iapply Hback $$ Ht))
    iframe Hcache Hg Hset Hcc HS Hreq
  iExactEq H; rfl

/-- The decoded DeleteRange request is unchanged by the outgoing client. -/
theorem deleteRangeServiceCalls_of_client (p api conn : Loc) (addr : List GoString)
    (cache g : GoInterfaceOk)
    (front back : GrpcSpecMd (GF := GF) pbDeleteRangeRequestU pbDeleteRangeResponse)
    (S : IProp GF) (hs : S ⊢ levelTok 0 ∗ (levelTok 0 -∗ S)) :
    isPkgInit pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy ∗
    p.[kvProxy, go!"kv"] ↦□ GoInterface.ok (kvIfaceOf api) ∗
    p.[kvProxy, go!"cache"] ↦□ GoInterface.ok cache ∗
    globalAddr cacheKeys ↦□ GoInterface.ok g ∗ prometheus.metric.gaugeSetSpec g ∗
    kvObjAtC api conn addr ∗ isGrpcRpcsMd addr go!"/etcdserverpb.KV/DeleteRange" back ∗
    deleteRangeForwardPre api conn addr front back ∗
    (□ ∀ o : OpFull, ⌜o.t = W64 3⌝ -∗ writeCacheCalls cache o) ⊢
      deleteRangeServiceCalls p S front := by
  unfold deleteRangeForwardPre writeForwardPre deleteRangeServiceCalls writeServiceCalls
  iintro ⟨#Hpkg, #Hkv, #Hcache, #Hg, #Hset, #Hobj, #Hrpc, #Hpre, #Hcc⟩ !>
    %m %Φ %Ψe %ci %cd %q HS #Hctx #Hrun Hr Hspec
  icases Hpre $$ %m %Φ %Ψe %ci %cd Hctx Hrun Hspec with
    ⟨%hsz, #Hce, #He, %om, #Hom, Hreq⟩
  isimp only [pbDeleteRangeRequestU, delRangeReqRecvU] at Hr
  icases Hr with ⟨%r, -, -, %hr⟩
  have ht : m.t = W64 3 := by rw [← hr.1]; rfl
  have hw : deleteWireOf m = m := by rw [← hr.1]; rfl
  ihave Hcc := Hcc $$ %m %ht
  ihave #Hout := metadata.outgoingCtxOkC_of_outMD ci om $$ Hom
  ihave #Hok := ctxOk_of_isContext ci cd $$ [$Hctx $Hout]
  ihave H := forwardDeleteRange p api conn addr ci om cd m back Φ Ψe ht hsz S hs $$ [HS Hcc Hreq]
  · unfold writeMember
    iframe Hpkg Hkv Hobj Hom Hok Hce He Hrpc
    rw [hw]
    iapply (writeCache_of_calls p cache g m _ (by
      iintro ⟨HS, Hreq⟩
      icases hs $$ HS with ⟨Ht, Hback⟩
      iframe Ht
      iintro Ht
      iframe Hreq
      iapply Hback $$ Ht))
    iframe Hcache Hg Hset Hcc HS Hreq
  iExactEq H; rfl

end Perennial.EtcdGrove.grpcproxy
