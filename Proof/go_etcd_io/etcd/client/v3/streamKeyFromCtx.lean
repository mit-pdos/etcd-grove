/-
The trust boundary: `clientv3.streamKeyFromCtx(ctx)` (`client/v3/watch.go`; the watch slice's unit
W-C) returns the stream key of the context's outgoing metadata (`streamKeyOf`, with its laws in
`StreamKey.lean`; G2, 2026-10-30, at a context: a nil one panics). Since 2026-11-04 (W1 of Q1 (b),
`notes/k8s-compactor-plan.md`, the user's approval) at any context the watch takes (`watchCtx`), not
only a model one (`isContext`): the body reads only `ctx.Value` of grpc's outgoing-metadata key
(`nil` for a context without metadata, e.g. k8s's `channelContext`, which `outMD`'s `none`
denotes), so its result is the same. Its body calls grpc's `metadata.FromOutgoingContext` (the package
`google.golang.org/grpc/metadata` is translated names-only) and `fmt.Sprintf("%+v", ...)` of a map
(Perennial does not model `fmt`'s formatting of a map), so it is assumed: since etcd-grove#94 N6
(2026-12-15) by the axiom `streamKeyFromCtx.implOk` (`ImplOk.lean`) on the `opaque` body the
`Assumptions` pin the entry to; until then this file's axiom, over the table entry.
-/
module

public import Spec.go_etcd_io.etcd.client.v3.streamKeyFromCtx
public import Proof.go_etcd_io.etcd.client.v3.ImplOk

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

theorem streamKeyFromCtx.wp_proof : streamKeyFromCtx.spec (GF := GF) (hG := hG) := by
  unfold streamKeyFromCtx.spec
  simp only [func_unfold]
  exact streamKeyFromCtx.implOk

end proof

end EtcdGrove
end Perennial
