/- A client can issue a linearizable Get to the forwarding endpoint.
   Retries on either hop share the caller's persistent read update. -/
module

public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.ForwardContractsLinked
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.ForwardReadTableLinked
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.RangeForward
public import Proof.go_etcd_io.etcd.client.v3.LinkMembers
public import Proof.go_etcd_io.etcd.client.v3.KeyOps
public import Proof.go_etcd_io.etcd.client.v3.InvOpLemmas

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProofMode EtcdPb client

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

section
variable [go_etcd_io.etcd.server.v3.proxy.grpcproxy.Assumptions]

/-- The first unary method in the proxy's descriptor is Range. -/
theorem rangeRpc (p : Loc) (addr : GoString) (C : Contracts (GF := GF)) :
    ([∗list] m ∈ kvMethods p C, isGrpcRpcMd addr m.name m.spec) ⊢
      isGrpcRpcsMd (Req := pbRangeRequest) (Rep := pbRangeResponse) [addr]
        go!"/etcdserverpb.KV/Range" C.range := by
  unfold kvMethods
  iintro H
  icases BigSepL.bigSepL_cons.1 $$ H with ⟨Hr, -⟩
  iExactEq Hr; rfl

end

/-- The member receives the normalized request. Even when the proxy
changes the encoding of the sort order, the caller gets the original
range semantics. No assumption about refusal descriptions is needed. -/
theorem rangePre_routes (conn : Loc) (om : GrpcMd)
    (γ : KVNames) (o : OpFull) (Q : KVState → IProp GF)
    (hser : (rangeWireOf o).base.serializable = false) (hsz : opSizeOk o) :
    rangeUpdK γ (rangeWireOf o) Q ⊢
      □ ▷ attemptPre (Req := pbRangeRequest) (Rep := pbRangeResponse) conn om
        (proxyReadSpec γ) (rangeWireOf o)
        (rangeStOk γ (rangeWireOf o) Q) := by
  obtain ⟨-, hrev, hserial, -, hok, hcount⟩ := rangeForward o
  have hs : opSizeOk (proxyRange (rangeWireOf o)) := by
    simp only [opSizeOk, proxyRange, withSortM, rangeWireOf, txn.rangeOpOf, OpFull.newOp,
      List.length_nil] at hsz ⊢
    omega
  simp only [attemptPre, proxyReadSpec]
  iintro #Hu !>
  inext
  iintro %md -
  isplitr
  · ipureintro; exact hser
  isplitr
  · ipureintro; exact hs
  isplitr
  · iintro !> %_; itrivial
  imodintro
  inext
  iintro %md'
  unfold etcdRangeSpecV
  isplitr
  · iintro - !> %_; itrivial
  isplitr
  · iintro !> %_ - - -; itrivial
  iexists Q
  isplitr
  · unfold rangeUpdKV
    rw [hserial]
    iExactEq Hu; rfl
  isplitr
  · isplit <;> iintro - <;> itrivial
  iintro %m Hm
  iunfold rangeStOkV at Hm
  isimp only [hrev, hserial, hok, hcount] at Hm
  iExactEq Hm; rfl

variable [go_etcd_io.etcd.client.v3.Assumptions]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]

/-- Use the actual Get implementation with a client pointed at the
proxy's address. The reply is read-only, as needed by txnwork.callRange.
Errors are allowed without classifying the source of the failure. -/
theorem wp_Get_routes (api : Loc) (addr : GoString)
    (γ : KVNames) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (key : GoString) (sl : GoSlice) (gs : List (OpFull → OpFull)) (R : IProp GF)
    (Q : KVState → IProp GF) (hvalid : ¬ opGetPanics gs ∧ (opGetModel key gs).t = W64 1)
    (hser : (rangeWireOf (opGetModel key gs)).base.serializable = false)
    (hsz : opSizeOk (opGetModel key gs)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
       kvObjAt api [addr] ∗ metadata.outgoingCtxOkC ci ∗ ctxOk ci cd ∗ ctxErrClient ci cd ∗
       optsAtRes sl gs R ∗ R ∗ sortNamesIf (opGetModel key gs).base.sortSet ∗
       isGrpcRpcsMd (Req := pbRangeRequest) (Rep := pbRangeResponse) [addr]
         go!"/etcdserverpb.KV/Range" (proxyReadSpec γ) ∗
       rangeUpdK γ (rangeWireOf (opGetModel key gs)) Q }}
      (App (App (App (Val (api @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty @!!
        go!"Get")) (Val #(GoInterface.ok ci))) (Val #key)) (Val #sl))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗ R ∗
       rangeCallOutP (rangeStOk γ (rangeWireOf (opGetModel key gs)) Q) resp err }} := by
  wp_start_folded as ⟨Ht, #Hobj, Hom, #Hctx, #Hce, Hopts, HR, Hsn, Hregs, Hu⟩
  icases (kvObjAt_conn api [addr]).1 $$ Hobj with ⟨%conn, #Hconn⟩
  iunfold metadata.outgoingCtxOkC at Hom
  icases Hom with ⟨%om, Hom⟩
  ihave Hpre := rangePre_routes conn om γ (opGetModel key gs) Q hser hsz $$ Hu
  iapply wp_fupd
  iapply (v3.kv.wp_GetG api conn [addr] ci om cd key sl gs R (proxyReadSpec γ)
    (rangeStOk γ (rangeWireOf (opGetModel key gs)) Q) (fun _ => iprop(True))) $$
    [Ht Hom Hopts HR Hsn Hregs Hpre]
  · iframe Hpkg Ht Hconn Hom Hctx Hce Hopts HR Hsn Hregs Hpre
    ipureintro; exact ⟨hvalid, hsz⟩
  inext
  iintro %resp %err ⟨Ht, -, HR, Hout⟩
  imod rangeCallOut_persist _ _ _ $$ Hout with Hout
  imodintro
  iapply HΦ
  iframe Ht HR Hout

/-- A point read with no options has the same successful observation as
the checker uses for a read directly from a member. -/
theorem wp_Get_routes_plain (api : Loc) (addr : GoString)
    (γ : KVNames) (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (key : GoString) (sl : GoSlice) (Q : KVState → IProp GF)
    (hsz : opSizeOk (opGetModel key [])) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
       kvObjAt api [addr] ∗ metadata.outgoingCtxOkC ci ∗ ctxOk ci cd ∗ ctxErrClient ci cd ∗
       optsAt sl [] ∗
       isGrpcRpcsMd (Req := pbRangeRequest) (Rep := pbRangeResponse) [addr]
         go!"/etcdserverpb.KV/Range" (proxyReadSpec γ) ∗
       □ (⌜Q = fun _ => iprop(True)⌝ ∨ kvReadAu γ Q) }}
      (App (App (App (Val (api @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty @!!
        go!"Get")) (Val #(GoInterface.ok ci))) (Val #key)) (Val #sl))
    {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); levelTok 0 ∗
       ((⌜err = GoInterface.nil⌝ ∗ ∃ (m : RangeRespM) (σ : KVState), rangeRespMsg resp m ∗
         □ Q σ ∗ ⌜m.kvs = σ.kvs.filter (fun v => decide (v.key = key)) ∧
           m.hdr.revision = W64 (σ.rev : Int) ∧ kvRevFits σ.rev⌝) ∨
         ⌜err ≠ GoInterface.nil⌝) }} := by
  wp_start_folded as ⟨Ht, Hobj, Hom, Hctx, Hce, Hopts, Hregs, #Hu⟩
  have hnp : ¬ opGetPanics [] := by unfold opGetPanics opFold OpFull.newOp; simp
  ihave Hopts := optsAt_res sl [] iprop(True) $$ Hopts
  iapply (wp_Get_routes api addr γ ci cd key sl [] iprop(True) Q
    ⟨hnp, rfl⟩ rfl hsz) $$ [Ht Hobj Hom Hctx Hce Hopts Hregs]
  · iframe Hpkg Ht Hobj Hom Hctx Hce Hopts Hregs
    isplitr
    · rw [show (opGetModel key []).base.sortSet = false from rfl]
      iapply sortNamesIf_false
    unfold rangeUpdK
    icases Hu with (%h | #Hau)
    · ileft; ipureintro; exact h
    iright
    iframe Hau
    ipureintro; rfl
  inext
  iintro %resp %err ⟨Ht, -, Hout⟩
  iapply HΦ
  iframe Ht
  iunfold rangeCallOutP at Hout
  icases Hout with (⟨%herr, %m, Hm, Hres⟩ | ⟨%herr, -⟩)
  · iunfold rangeStOk at Hres
    icases Hres with ⟨%σ, HQ, %hσ⟩
    ileft
    isplitr
    · ipureintro; exact herr
    iexists m, σ
    iframe Hm
    isplitl [HQ]
    · iExactEq HQ; rfl
    ipureintro
    obtain ⟨-, hsel, -, hrev, hb, -⟩ := hσ
    have hz : σ.readRev (rangeWireOf (opGetModel key [])).base.rev = σ.rev := by
      change σ.readRev (W64 0) = σ.rev
      simp [KVState.readRev]
    rw [hz, KVState.at_rev] at hsel
    exact ⟨(srvRangeOk_getKey key _ _ _ hsel).1, hrev, hb⟩
  iright
  ipureintro; exact herr.1

end Perennial.EtcdGrove.grpcproxy
