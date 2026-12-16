/-
Proof of `Spec/go_etcd_io/etcd/client/v3/WithRequireLeader.lean`: a trust-boundary axiom (item 1, the
client lease; k8s 7f-3a, T5-a; `WithRequireLeader` is names only: it needs grpc's `metadata`, which
`client/v3`'s translation does not import). Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.client.v3.WithRequireLeader
public import Proof.go_etcd_io.etcd.client.v3.ImplOk

@[expose] public section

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

/-- From the trust boundary `WithRequireLeader.implOk` (`ImplOk.lean`; etcd-grove#94 N6, 2026-12-15: until then this
was the axiom, over the table entry). The claim: **Trust boundary** (item 1, the client lease; k8s 7f-3a, T5-a: restated over a `watchCtx`
parent, decision D1, `notes/k8s-7f5-freeze.md` "T5-a addendum"): `WithRequireLeader(ctx)` is
`metadata.NewOutgoingContext(ctx, md)`, a `valueCtx` over `ctx` at grpc's `mdOutgoingKey{}`: every
other key, `Done`, `Err` and `Value(&cancelCtxKey)` (so `Cause`) are the parent's (Go evidence:
`examples/premisefix/watcherctx/requireleader_spec_test.go`); over an `isContext` parent it is an
`isContext` at the same descriptor (k8s 7f-5a, T5-e; `draft7f5a_test.go`). Over `Background()` it is never done, so
`WithCancel` of it propagates nothing (see the spec). Not translated: proved from a translation it
would need three or four trusted changes in place of this one (`notes/k8s-7f3a-draft.md` §6, D1). -/
theorem WithRequireLeader.wp_proof [_root_.Perennial.context.Assumptions] : WithRequireLeader.spec (GF := GF) (hG := hG) := by
  -- `func_unfold` also unfolds the context entries the post names (`WithCancel`, `parentCancelCtx`):
  -- normalize both sides the same way
  have h := WithRequireLeader.implOk (GF := GF) (hG := hG)
  unfold WithRequireLeader.spec
  unfold WithRequireLeader.implSpec at h
  simp only [func_unfold] at h ⊢
  exact h

end proof

end EtcdGrove
end Perennial
