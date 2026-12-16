/-
**Trust boundary**: the client's `Close` returns (the axiom `Client.Close.implOk`, `ImplOk.lean`, on the
`opaque` body the `Assumptions` pin the entry to; until etcd-grove#94 N6, 2026-12-15, this file's axiom;
see `Spec/go_etcd_io/etcd/client/v3/Client__Close.lean`). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.Client__Close
public import Proof.go_etcd_io.etcd.client.v3.ImplOkWitness

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- From the trust boundary `Client.Close.implOk` (`ImplOk.lean`; etcd-grove#94 N6, 2026-12-15: until then
this was the axiom). The claim (the auth plan's E2d): `Close` (`client.go`) cancels the client's context
(its own `cancel`), closes its `Watcher` (under the watcher's lock, each stream closed and the
streams map set to `nil`, which `watcherMu` allows at every environment; each stream's `close` returns,
also for streams the cross-machine watch contracts opened, `notes/axiom-review/n3-watch-dist.md` T5,
`wenv-isnewclient.md` W2) and its `Lease`
(the lessor's `stopCancel`, then `donec` closed once through `firstKeepAliveOnce`, whose `Once`
owns that close, and waited for), and closes its gRPC connection (grpc's `ClientConn.Close`, after
which calls on it fail, as the attempt and stream axioms allow), returning `ContextError` of that or
the context's error. Every step keeps the invariants the proofs state of the client's objects; the
result is not specified. Not translated: `Close` reaches `lessor.Close` and grpc's `Close`, and
`ContextError` needs the client context's error facts (`ctxErrClient`), none of which `newClient`,
its one caller here, holds. -/
theorem Client.Close.wp_proof : Client.Close.spec (GF := GF) (hG := hG) := by
  intro c
  wp_start as Hpre
  wp_apply (Client.Close.implOk c) $$ [$Hpre]
  iexact HΦ

end proof

end EtcdGrove
end Perennial
