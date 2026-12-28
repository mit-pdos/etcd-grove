/- The proxy handles only linearizable range operations. The embedded KV
   client receives every transaction intact, including its range operations. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.readproxy.Base
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.ForwardDoLinked
public import Proof.go_etcd_io.etcd.client.v3.Op__IsGet
public import Proof.go_etcd_io.etcd.client.v3.Op__IsSerializable

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.readproxy
open Iris Iris.BI Iris.ProofMode client
open github_com.mit_pdos.etcd_grove.examples.etcd.dist.readproxy (readProxy)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [github_com.mit_pdos.etcd_grove.examples.etcd.dist.readproxy.Assumptions]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]

theorem readProxy.Do.wp_proof (p : Loc) (direct : GoInterfaceOk) (api : Loc) (addr : GoString)
    (γ : KVNames) (wl : Option KVWl) (dup : Bool) :
    isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.readproxy ∗
      p.[readProxy, go!"KV"] ↦□ GoInterface.ok direct ∗
      p.[readProxy, go!"reads"] ↦□ GoInterface.ok (kvIfaceOf api) ∗
      kvViewDo direct [] γ wl dup ∗ kvObjAt api [addr] ∗
      isGrpcRpcsMd (Req := pbRangeRequestU) (Rep := pbRangeResponse) [addr]
        go!"/etcdserverpb.KV/Range" (grpcproxy.proxyReadSpec γ) ⊢
      kvViewDo ⟨go.GoType.PointerType readProxy.ty, #p⟩ [] γ wl dup := by
  haveI := isGrpcRpcsMd_persistent (Req := pbRangeRequestU (GF := GF)) (Rep := pbRangeResponse)
    [addr] go!"/etcdserverpb.KV/Range" (grpcproxy.proxyReadSpec γ)
  iintro ⟨#Hpkg, #Hkv, #Hreads, #Hdo, #Hobj, #Hrpc⟩
  ihave #Hcl : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  iunfold kvViewDo
  iintro !> %ci %cd %op %o %W %Q %Φ !> ⟨Ht, #Hctx, #Hce, #Hat, Hpre⟩ HΦ
  dsimp only
  wp_method_call
  wp_call
  wp_auto
  wp_apply (Op.IsGet.wp_proof op o) $$ [$Hcl $Hat]
  iunfold kvViewDo at Hdo
  by_cases hg : o.t = W64 1
  · rw [decide_eq_true hg]
    wp_auto
    ihave #Hbase := Hat
    iunfold opFullAt at Hbase
    icases Hbase with ⟨#Hbase, -⟩
    wp_apply (Op.IsSerializable.wp_proof op o.base) $$ [$Hcl $Hbase]
    cases hs : o.base.serializable with
    | false =>
      wp_auto
      have h4 : o.t ≠ W64 4 := by rw [hg]; decide
      simp only [h4, ↓reduceIte, OpFull.pfx_nil]
      icases Hpre with ⟨Hrun, %h⟩
      wp_apply (grpcproxy.wp_Do_routes api addr γ wl dup ci cd op o Q hg hs h.2)
        $$ [$Hcl $Ht $Hobj $Hctx $Hce $Hat $Hrpc $Hrun] as %r %err ⟨Ht, Hout⟩
      iapply HΦ
      iframe Ht Hout
    | true =>
      wp_auto
      wp_apply Hdo $$ %ci %cd %op %o %W %Q [$Ht $Hctx $Hce $Hat $Hpre] as %r %err ⟨Ht, Hout⟩
      iapply HΦ
      iframe Ht Hout
  rw [decide_eq_false hg]
  wp_auto
  wp_apply Hdo $$ %ci %cd %op %o %W %Q [$Ht $Hctx $Hce $Hat $Hpre] as %r %err ⟨Ht, Hout⟩
  iapply HΦ
  iframe Ht Hout

end Perennial.EtcdGrove.readproxy
