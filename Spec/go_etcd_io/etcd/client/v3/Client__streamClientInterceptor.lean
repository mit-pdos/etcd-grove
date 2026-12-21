/-
`c.streamClientInterceptor(optFuncs...)` (`client/v3/retry_interceptor.go`; item 5, proved over its
body since phase7-s3-interceptor, 2026-11-26): the client's stream interceptor, installed at dial.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvClientNew
public import Proof.go_etcd_io.etcd.client.v3.InvClientAuth

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- `c.streamClientInterceptor(optFuncs...)` on a client `New` builds (`retryClientOk`), with
options each building the interceptor's options (`optApplyOk`): etcd's stream interceptor's contract
once the client is ready (`etcdStreamIcOkG`: grpc's `streamIcOk` at `withVersion`'s relation, from
which `etcdNewStream` states a stream on the client's connection). Until phase7-s3-interceptor
(2026-11-26) the post was the pure `etcdStreamInterceptor f`, an axiomatized property, and this a
trust-boundary axiom. (#101 item 7, 2026-12-21) The options are annotated with what they do to the
retry bound (`mxs`, one entry per option, `optApplyKeep`'s `mx` at `mxs[i]?`, as
`unaryClientInterceptor`'s), which they leave at `0` from any start (`mxAfter`; the dial's
`withMax(0)`, `withBackoff`): the contract then also takes a server-streaming descriptor
(`etcdStreamIcOk`), which at `max = 0` gets grpc's stream as it is (`notes/specs-only/ledger.md`,
2026-12-21). -/
abbrev Client.streamClientInterceptor.spec : Prop :=
  ∀ (c : Loc) (sl : GoSlice) (ros : List go_etcd_io.etcd.client.v3.retryOption)
    (mxs : List (Option w64)),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗ retryClientOk c ∗
      sl ↦*□ ros ∗ ([∗list] i ↦ ro ∈ ros, optApplyKeep ro.applyFunc' false (mxs[i]?)) ∗
      ⌜mxs.length = ros.length ∧ ∀ n : w64, mxAfter mxs n = W64 0⌝ }}
    (App (Val (c @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.Client.ty @!!
      go!"streamClientInterceptor")) (Val #sl))
  {{ (f : GoFunc), RET #f; etcdStreamIcOkG c f }}

end spec

end EtcdGrove
end Perennial
