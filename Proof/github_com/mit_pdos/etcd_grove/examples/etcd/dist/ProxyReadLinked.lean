/- Connect the distributed member view to the proxy. The address allocated
   for clients contains only the read contract, even though the generated
   descriptor on the proxy machine registers every KV method. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVClientDist
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.ForwardNewLinked
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.ForwardListenLinked
public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.ForwardReadLinked

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist
open Iris Iris.BI Iris.ProofMode EtcdPb client Net grpcproxy go_etcd_io.etcd.api.v3
open go_etcd_io.etcd.server.v3.proxy.grpcproxy (kvProxy)

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

/-- The endpoint-wise weakening of isKv_W. Keep the address fixed because
the proxy client already names the exact list of members. -/
private theorem proxyRegsAt (a : GoString) (γ : KVNames) (wl : Option KVWl) :
    kvRegsV (GF := GF) a γ ⊢ kvRegsVW a γ wl := by
  iintro #H
  iunfold kvRegsV at H
  icases H with ⟨#H1, #H2, #H3, #H4, #H5⟩
  unfold kvRegsVW
  iframe #
  isplitl []
  · have hp : ∀ md o Φ Ψe, etcdPutSpecVW (GF := GF) γ wl md o Φ Ψe ⊢ etcdPutSpecV γ md o Φ Ψe := by
      intro md o Φ Ψe; unfold etcdPutSpecVW; iintro ⟨-, H⟩; iexact H
    iapply (isGrpcRpcMd_mono (Req := pbPutRequestU) (Rep := pbPutResponse) _ _ _ _ hp) $$ H1
  isplitl []
  · have hd : ∀ md o Φ Ψe, etcdDeleteSpecVW (GF := GF) γ wl md o Φ Ψe ⊢ etcdDeleteSpecV γ md o Φ Ψe := by
      intro md o Φ Ψe; unfold etcdDeleteSpecVW; iintro ⟨-, H⟩; iexact H
    iapply (isGrpcRpcMd_mono (Req := pbDeleteRangeRequestU) (Rep := pbDeleteRangeResponse) _ _ _ _ hd) $$ H3
  have ht : ∀ md t Φ Ψe, etcdTxnSpecVW (GF := GF) γ wl md t Φ Ψe ⊢ etcdTxnSpecV γ md t Φ Ψe := by
    intro md t Φ Ψe; unfold etcdTxnSpecVW; iintro ⟨-, H⟩; iexact H
  iapply (isGrpcRpcMd_mono (Req := pbTxnRequestU) (Rep := pbTxnResponse) _ _ _ _ ht) $$ H4

variable [HasExt netExt] [π : NetProtoGS]
variable [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- A separate client machine needs only the proxy address and its own
new client. No registration at a member address is required here. -/
theorem proxyClient_of_new [go_etcd_io.etcd.client.v3.Assumptions]
    (cl : Loc) (addr : GoString) (V : WEnv GF) (γ : KVNames) :
    isNewClient cl [addr] V ∗ proxyAddrAt addr γ ⊢
      ∃ api : Loc, clientF cl go!"KV" ↦□ GoInterface.ok (kvIfaceOf api) ∗
        kvObjAt api [addr] ∗ isGrpcRpcsMd (Req := pbRangeRequestU) (Rep := pbRangeResponse)
          [addr] go!"/etcdserverpb.KV/Range" (proxyReadSpec γ) := by
  iintro ⟨Hcl, Ha⟩
  ihave ⟨%api, Hfield, Hobj⟩ := isNewClient_kv cl [addr] V $$ Hcl
  iexists api
  iframe Hfield Hobj
  iapply proxyAddr_range addr γ $$ Ha

variable [HasExt idIssueExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]
variable [go_etcd_io.etcd.server.v3.proxy.grpcproxy.Assumptions]

/-- The proxy machine gets exactly its upstream contracts from the
cluster's member list. Its post supplies the handler and descriptor
required by wp_Serve_proxy. -/
theorem wp_RegisterKVServer_proxy (p gs api : Loc) (members : List GoString)
    (cache : GoInterfaceOk) (Γ : DistView) (hauth : Γ.auth = false) (ht : 2 ≤ threadBound GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.proxy.grpcproxy ∗
       p.[kvProxy, go!"kv"] ↦□ GoInterface.ok (kvIfaceOf api) ∗
       p.[kvProxy, go!"cache"] ↦□ GoInterface.ok cache ∗
       cacheCalls cache ∗ kvObjAt api members ∗
       callerMembersAt (Gg := hG.goose_globalGS) members Γ ∗
       grpcSrvNew gs [] [] [] [] [] }}
      (App (App (Val (@! etcdserverpb.RegisterKVServer))
        (Val #(interface.mkOk (go.GoType.PointerType google_golang_org.grpc.Server.ty) #gs :
          GoInterface)))
        (Val #(interface.mkOk (go.GoType.PointerType kvProxy.ty) #p : GoInterface)))
    {{ RET #();
       grpcSrvNew gs [] [] [go!"etcdserverpb.KV"] (kvRegs p) [rangeStreamReg p] ∗
       serviceCalls p (routes api members (memberView (GF := GF) Γ.kv none)) }} := by
  iintro %Φ ⟨#Hp, Hkv, Hcache, Hcc, Hobj, Hmembers, Hnew⟩ HΦ
  have hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty := Or.inr (by go_type_set)
  iapply wp_RegisterKVServer_calls p gs api members cache Γ.kv none ht hAs
    $$ [Hkv Hcache Hcc Hobj Hmembers Hnew] HΦ
  iframe Hp Hkv Hcache Hcc Hobj Hnew
  iunfold callerMembersAt at Hmembers
  iapply BigSepL.bigSepL_mono ?_ $$ Hmembers
  intro _ a _
  iintro ⟨%mid, Ha⟩
  iapply proxyRegsAt a Γ.kv none
  iapply kvRegsV_of_callerAddr a Γ mid hauth $$ Ha

end Perennial.EtcdGrove.etcd_dist
