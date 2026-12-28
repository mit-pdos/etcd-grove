/- The ordering and namespace wrappers use Do. In the Get case the
   caller retains ownership of the reply keys for prefix removal. -/
module

public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.ForwardReadLinked
public import Proof.go_etcd_io.etcd.client.v3.namespace.KVViewRaw
public import Proof.go_etcd_io.etcd.client.v3.KVDoPlain

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProofMode EtcdPb client
open go_etcd_io.etcd.client.v3 (Op OpResponse)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.client.v3.Assumptions]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]

/-- The linearizable Get arm of the empty-prefix view's Do contract,
using just the proxy's Range registration. -/
theorem wp_Do_routes (api : Loc) (addr : GoString) (γ : KVNames) (wl : Option KVWl) (dup : Bool)
    (ci : GoInterfaceOk) (cd : context.ContextDesc (IProp GF)) (op : Op) (o : OpFull)
    (Q : KVState → IProp GF) (ht : o.t = W64 1)
    (hser : (rangeWireOf o).base.serializable = false) (hsz : opSizeOk o) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ levelTok 0 ∗
       kvObjAt api [addr] ∗ ctxOk ci cd ∗ ctxErrClient ci cd ∗ opFullAt op o ∗
       isGrpcRpcsMd (Req := pbRangeRequestU) (Rep := pbRangeResponse) [addr]
         go!"/etcdserverpb.KV/Range" (proxyReadSpec γ) ∗
       doRunOk γ wl dup o Q }}
      (App (App (Val (api @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.kv.ty @!! go!"Do"))
        (Val #(GoInterface.ok ci))) (Val #op))
    {{ (r : OpResponse) (err : GoInterface), RET (PairV #r #err);
       levelTok 0 ∗ doOutV γ dup [] o Q r err }} := by
  wp_start_folded as ⟨Ht, #Hobj, #Hctx, Hce, Hat, Hrpc, Hrun⟩
  icases (kvObjAt_conn api [addr]).1 $$ Hobj with ⟨%conn, #Hconn⟩
  ihave Hom := ctxOk_outgoingC ci cd $$ Hctx
  iunfold metadata.outgoingCtxOkC at Hom
  icases Hom with ⟨%om, Hom⟩
  iapply wp_fupd
  iapply (kv.Do.specGP_of v3.kv.wp_DoG api conn [addr] ci om cd op o
    (fun _ _ _ _ => iprop(False)) (fun _ => iprop(True))
    (proxyReadSpec γ) (rangeStOk γ (rangeWireOf o) Q)
    (fun _ _ _ _ => iprop(False)) (fun _ => iprop(True))
    (fun _ => iprop(True)) (fun _ => iprop(True)) (fun _ => iprop(True))) $$ [Ht Hom Hce Hat Hrpc Hrun]
  · iframe Hpkg Ht Hconn Hom Hctx Hce Hat
    isplitl [Hrpc Hrun]
    · iunfold doRunOk at Hrun
      icases Hrun with (⟨-, Hsn, #Hu⟩ | ⟨%hp, -⟩ | ⟨%hd, -⟩)
      · unfold doRunGen
        ileft
        iframe Hsn Hrpc
        isplitr
        · ipureintro; exact ht
        iapply rangePre_routes conn om γ o Q hser hsz
        iapply readAu_upd γ (rangeWireOf o) Q $$ Hu
      · exact absurd (ht.symm.trans hp.1) (by decide)
      · exact absurd (ht.symm.trans hd.1) (by decide)
    ipureintro; exact hsz
  inext
  iintro %r %err ⟨Ht, -, Hout⟩
  iunfold doOut at Hout
  icases Hout with ⟨%hn, Hout⟩
  simp only [ht, ↓reduceIte]
  imod rangeCallOut_getOutV γ o Q r.get' err $$ Hout with Hout
  imodintro
  iapply HΦ
  iframe Ht
  iapply (doOutV_intro_get (γ := γ) (dup := dup) ht hn)
  iexact Hout

end Perennial.EtcdGrove.grpcproxy
