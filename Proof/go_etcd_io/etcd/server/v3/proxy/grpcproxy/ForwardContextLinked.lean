/- Obtain the proxy's outgoing metadata from the unary context chain. -/
module

public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.ForwardContractsLinked
public import Proof.context.Link

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.server.v3.proxy.grpcproxy.Assumptions]

/-- The error and metadata facts for retries follow from context initialization
and the server's run guarantee, even if the client wraps the context. -/
theorem proxyContexts_of_init
    (hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty) :
    isPkgInit (PROP := IProp GF) pkg_id.context ⊢ proxyContexts := by
  iintro #Hp
  iapply proxyContexts_of_chain context.wp_ErrAny hAs
  iframe Hp
  imodintro
  iintro %ci #H
  iapply outgoingCtxOkC_of_runCtx ci $$ H

end Perennial.EtcdGrove.grpcproxy
