/- The proxy exposes the member's contract at each possible outgoing
   metadata. No equality between incoming and outgoing metadata is used. -/
module

public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.ForwardServeLinked
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.ForwardTxnResultLinked
public import Proof.go_etcd_io.etcd.client.v3.ErrorsNewOk

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProofMode EtcdPb client
open go_etcd_io.etcd.server.v3.proxy.grpcproxy (kvProxy cacheKeys)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.proxy.grpcproxy.Assumptions]

/-- Every decoded representation must translate back to the incoming
transaction. Only ranges inside nested transactions are allowed. -/
def forwardTxnOk (m : TxnModel) : Prop :=
  noRangeCopies m ∧ txnSizeOk m ∧
    ∀ t : TxnReqC, txnReqToM t = m → txnReqUfNil t → txnReqOkM t →
      (txnWire t).wireOk ∧ txnRanges (fun r => r.revision = W64 0) t ∧ txnRanges canonicalSort t

/-- The upstream call permits arbitrary error descriptions. On success
the proxy passes back the member's answer under the original continuation.
Read and compact attempts can be repeated. A write can use a linear
precondition when the member registrations rule out refusals. -/
def routes (api : Loc) (addr : List GoString) (B : MemberSpecs (GF := GF)) :
    Contracts (GF := GF) where
  range := fun _ m Φ Ψe => iprop(⌜m.base.serializable = false⌝ ∗ ⌜opSizeOk (proxyRange m)⌝ ∗
    (□ ∀ d, Ψe d) ∗ □ ▷ ∀ md, B.range md (rangeWireOf (proxyRange m)) Φ (fun _ => iprop(True)))
  put := fun _ m Φ Ψe => iprop(⌜opSizeOk m⌝ ∗ (□ ∀ d, Ψe d) ∗
    kvReqPre api addr (iprop(∀ md, B.put md m Φ (fun _ => iprop(True)))))
  deleteRange := fun _ m Φ Ψe => iprop(⌜opSizeOk m⌝ ∗ (□ ∀ d, Ψe d) ∗
    kvReqPre api addr (iprop(∀ md, B.deleteRange md m Φ (fun _ => iprop(True)))))
  txn := fun _ m Φ Ψe => iprop(⌜forwardTxnOk m⌝ ∗ (□ ∀ d, Ψe d) ∗
    kvReqPre api addr (iprop(∀ md, B.txn md m Φ (fun _ => iprop(True)))))
  compact := fun _ m Φ Ψe => iprop(⌜m.physical = false⌝ ∗ (□ ∀ d, Ψe d) ∗
    □ ▷ ∀ md, B.compact md m Φ (fun _ => iprop(True)))
  copies := by
    intro md m Φ Ψe
    iintro ⟨%hm, -⟩
    ipureintro; exact hm.1

/-- The outbound RPC can use the very context supplied by the proxy's
server. The chain form matters if the client wraps it with WithCancel. -/
def proxyContexts : IProp GF :=
  iprop(□ ∀ (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)),
    context.isContext ci cd -∗ grpcRunCtx ci -∗
      ctxErrClient ci cd ∗ ∃ om, metadata.outMD ci om)

theorem proxyContexts_of_chain
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG))
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty) :
    isPkgInit pkg_id.context ∗
      (□ ∀ ci : GoInterfaceOk, grpcRunCtx ci -∗ metadata.outgoingCtxOkC ci) ⊢
        proxyContexts (GF := GF) := by
  iintro ⟨#Hp, #Hmd⟩
  ihave #Hall := client.ctxErrClientAllW_of wp_ErrAny hAs $$ Hp
  iunfold ctxErrClientAllW at Hall
  unfold proxyContexts
  imodintro
  iintro %ci %cd #Hctx #Hrc
  isplitr
  · iapply Hall $$ %ci %cd Hctx
  simp only [metadata.outgoingCtxOkC]
  iapply Hmd $$ %ci Hrc

omit [go_etcd_io.etcd.server.v3.proxy.grpcproxy.Assumptions] in
private theorem retry_at {Req Rep : ProtoMsg GF} (api conn : Loc) (addr : List GoString)
    (om : GrpcMd) (B : GrpcSpecMd Req Rep) (m : Req.M) (Φ : Rep.M → IProp GF) :
    kvReqPre api addr (iprop(∀ md, B md m Φ (fun _ => iprop(True)))) ⊢
      kvReqPre api addr (attemptPre conn om B m Φ) := by
  unfold kvReqPre attemptPre
  iintro H
  icases H with (#H | ⟨#Hnr, H⟩)
  · ileft
    imodintro
    inext
    iintro %md -
    iapply H
  iright
  iframe Hnr
  inext
  iintro %md -
  iapply H

omit [go_etcd_io.etcd.server.v3.proxy.grpcproxy.Assumptions] in
/-- For any metadata a retry chooses, deliver the member contract. The
transaction premise is only about strengthening its successful answer. -/
theorem routes_pre (api conn : Loc) (addr : List GoString) (B : MemberSpecs (GF := GF))
    (tags : txnMemberAligned B.txn) :
    let C := routes api addr B
    proxyContexts (GF := GF) ⊢
      rangeForwardPre conn C.range B.range ∗
      putForwardPre api conn addr C.put B.put ∗
      deleteRangeForwardPre api conn addr C.deleteRange B.deleteRange ∗
      txnForwardPre api conn addr C.txn B.txn ∗
      compactForwardPre conn C.compact B.compact := by
  simp only [routes, proxyContexts, rangeForwardPre, putForwardPre, deleteRangeForwardPre,
    writeForwardPre, txnForwardPre, compactForwardPre, grpcSpecAt, id]
  iintro #Hctx
  isplitr
  · imodintro
    iintro %m %Φ %Ψe %ci %cd #Hci #Hrc ⟨%md, -, Hl, Hsz, He, #H⟩
    icases Hctx $$ %ci %cd Hci Hrc with ⟨Hce, %om, Hom⟩
    iframe Hl Hsz Hce He
    iexists om
    iframe Hom
    imodintro
    inext
    unfold attemptPre
    iintro %md' -
    iapply H
  isplitr
  · imodintro
    iintro %m %Φ %Ψe %ci %cd #Hci #Hrc ⟨%md, -, Hsz, He, H⟩
    icases Hctx $$ %ci %cd Hci Hrc with ⟨Hce, %om, Hom⟩
    iframe Hsz Hce He
    iexists om
    iframe Hom
    iapply retry_at api conn addr om B.put m Φ $$ H
  isplitr
  · imodintro
    iintro %m %Φ %Ψe %ci %cd #Hci #Hrc ⟨%md, -, Hsz, He, H⟩
    icases Hctx $$ %ci %cd Hci Hrc with ⟨Hce, %om, Hom⟩
    iframe Hsz Hce He
    iexists om
    iframe Hom
    iapply retry_at api conn addr om B.deleteRange m Φ $$ H
  isplitr
  · imodintro
    iintro %m %Φ %Ψe %ci %cd #Hci #Hrc ⟨%md, -, %hm, He, H⟩ %t %ht
    obtain ⟨rfl, hu, hok⟩ := ht
    obtain ⟨hno, hsz, ht⟩ := hm
    obtain ⟨hw, hr, hs⟩ := ht t rfl hu hok
    icases Hctx $$ %ci %cd Hci Hrc with ⟨Hce, %om, Hom⟩
    isplitr
    · ipureintro; exact ⟨hw, hr, hs, hsz⟩
    iframe Hce He
    iexists om
    iframe Hom
    iapply txnForwardAnswer_pre api conn addr om B.txn tags t Φ hno
    iapply retry_at api conn addr om B.txn (txnReqToM t) Φ $$ H
  imodintro
  iintro %m %Φ %Ψe %ci %cd #Hci #Hrc ⟨%md, -, Hphys, He, #H⟩
  icases Hctx $$ %ci %cd Hci Hrc with ⟨Hce, %om, Hom⟩
  iframe Hphys Hce He
  iexists om
  iframe Hom
  imodintro
  inext
  unfold attemptPre
  iintro %md' -
  iapply H

/-- Contracts exported by the registered member endpoints. -/
def memberView (γ : KVNames) (wl : Option KVWl) : MemberSpecs (GF := GF) :=
  ⟨etcdRangeSpecV γ, etcdPutSpecVW γ wl, etcdDeleteSpecVW γ wl, etcdTxnSpecVW γ wl,
    etcdCompactSpecV γ⟩

private theorem compactAtMembers (addr : List GoString) (γ : KVNames) (wl : Option KVWl) :
    ([∗list] a ∈ addr, kvRegsVW (GF := GF) a γ wl) ⊢
      isGrpcRpcsMd (Req := pbCompactionRequestU) (Rep := pbCompactionResponse) addr
        go!"/etcdserverpb.KV/Compact" (etcdCompactSpecV γ) :=
  isGrpcRpcsMd_of_each _ _ _ (fun a => by unfold kvRegsVW; iintro ⟨-, -, -, -, H⟩; iexact H) addr

/-- An ordinary member registration on every endpoint suffices. This
includes the branch and reply-tag relation used by the transaction cache. -/
theorem calls_at_members [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (p : Loc) (api : Loc) (members : List GoString) (cache g : GoInterfaceOk)
    (γ : KVNames) (wl : Option KVWl) (ht : 2 ≤ threadBound GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy ∗
    p.[kvProxy, go!"kv"] ↦□ GoInterface.ok (kvIfaceOf api) ∗
    p.[kvProxy, go!"cache"] ↦□ GoInterface.ok cache ∗
    globalAddr cacheKeys ↦□ GoInterface.ok g ∗ prometheus.metric.gaugeSetSpec g ∗
    cacheCalls cache ∗ sortNamesOk ∗ proxyContexts ∗ kvObjAt api members ∗
    ([∗list] a ∈ members, kvRegsVW a γ wl) ⊢
    serviceCalls p (routes api members (memberView (GF := GF) γ wl)) := by
  iintro ⟨#Hp, #Hkv, #Hcache, #Hg, #Hset, Hcc, #Hsort, Hctx, #Hobj, #Hregs⟩
  icases (kvObjAt_conn api members).1 $$ Hobj with ⟨%conn, #Hconn⟩
  ihave Hr := kvRegsVW_rpcRange members γ wl $$ Hregs
  ihave Hw := kvRegsVW_rpcPut members γ wl $$ Hregs
  ihave Hd := kvRegsVW_rpcDelete members γ wl $$ Hregs
  ihave Ht := kvRegsVW_rpcTxn members γ wl $$ Hregs
  ihave Hk := compactAtMembers members γ wl $$ Hregs
  ihave Hroute := routes_pre api conn members (memberView (GF := GF) γ wl) (txnMemberAligned_VW γ wl) $$ Hctx
  iapply serviceCalls_of_client p api conn members cache g
    (routes api members (memberView (GF := GF) γ wl)) (memberView (GF := GF) γ wl) ht
  iframe Hp
  unfold forwarder
  iframe Hkv Hcache Hg Hset Hcc Hsort Hconn
  simp only [memberView]
  iframe Hr Hw Hd Ht Hk
  iexact Hroute

/-- An ordinary member registration on every endpoint suffices. This
includes the branch and reply-tag relation used by the transaction cache. -/
theorem started_at_members [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt] (p gs : Loc) (lis : GoInterface)
    (addr : GoString) (api : Loc) (members : List GoString) (cache g : GoInterfaceOk)
    (γ : KVNames) (wl : Option KVWl) (ht : 2 ≤ threadBound GF) (hfit : grpcRepliesFit) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy ∗
    p.[kvProxy, go!"kv"] ↦□ GoInterface.ok (kvIfaceOf api) ∗
    p.[kvProxy, go!"cache"] ↦□ GoInterface.ok cache ∗
    globalAddr cacheKeys ↦□ GoInterface.ok g ∗ prometheus.metric.gaugeSetSpec g ∗
    cacheCalls cache ∗ sortNamesOk ∗ proxyContexts ∗ kvObjAt api members ∗
    ([∗list] a ∈ members, kvRegsVW a γ wl) ∗
    grpcSrvNew gs [] [] [go!"etcdserverpb.KV"] (kvRegs p) [rangeStreamReg p] ∗
    netListenerAt lis addr ∗ netAddrLeft addr ⊢ |={⊤}=>
      ([∗list] m ∈ kvMethods p (routes api members (memberView (GF := GF) γ wl)), isGrpcRpcMd addr m.name m.spec) ∗
      grpcServeTok gs lis addr (grpcStartSvc [] (kvRegs p) etcdTys [] (fun _ => false)) := by
  iintro ⟨#Hp, Hkv, Hcache, Hg, Hset, Hcc, Hsort, Hctx, Hobj, Hregs, Hsrv, Hl, Ha⟩
  ihave Hcalls := calls_at_members p api members cache g γ wl ht
    $$ [$Hp $Hkv $Hcache $Hg $Hset $Hcc $Hsort $Hctx $Hobj $Hregs]
  iapply started p gs lis addr _ hfit $$ [$Hp $Hcalls $Hsrv $Hl $Ha]

end Perennial.EtcdGrove.grpcproxy
