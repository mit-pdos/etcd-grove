/-
The trust boundary: net/http's errors hold no `rpctypes.EtcdError` (#99, 2026-12-19; `transportErrEtcdTree.law`,
`HashKVPeerDefs.lean`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.HashKVPeerDefs
public import Proof.net.http.TransportErrPreds

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open scoped http

section law
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `transportErrEtcdTree.law` over the predicates `Q` (`http.HttpPreds`, etcd-grove#94 pinH H0). -/
def transportErrEtcdTree_specP (Q : http.HttpPreds GF) : Prop :=
  ∀ (ctx : GoInterfaceOk) (err : GoInterface),
    v3rpc.ctxCauseOk (GF := GF) ctx ∗ http.transportErrP Q ctx err ⊢ hkvEtcdIsOk err

/-- **Trust boundary: net/http's errors have no `rpctypes.EtcdError` in their trees** (#99 gate (B2), 2026-12-19,
#99 7874510658; approved with conditions by coordinator-E, #99 7895916823, 2026-12-20). An error `Client.Do` returns
for a request of context `ctx` (`http.transportErr`) whose cause is a context error or etcd's no-leader error
(`v3rpc.ctxCauseOk`) is walkable for `EtcdError` targets (`hkvEtcdIsOk`): `errors.Is(err, x)` runs for every `rpctypes.EtcdError` value `x`, every element
of the tree of `EtcdError`'s type holding an `EtcdError` (`ComparableTarget`), its `Is`/`Unwrap` methods returning
(`errorWalkTree`). `corrupt.go`'s `InitialCheck` (`:130-160`) asks `errors.Is(p.err, rpctypes.ErrFutureRev /
ErrCompacted / ErrClusterIDMismatch)` of the errors `HashByRev` passes on from `Client.Do` and `io.ReadAll`.
Go's justification:
1. the tree's values are the standard library's or the transport's (`transportErr`'s docstring: `*url.Error`,
   `*net.OpError`, `*net.DNSError`, `io.EOF`/`ErrUnexpectedEOF`, net/http's own errors), none of whose packages
   imports `go.etcd.io/etcd/api/v3/v3rpc/rpctypes`, so none is an `EtcdError`;
2. the foreign values are `context.Cause(ctx)`/`ctx.Err()`, which `ctxCauseOk` makes `context.Canceled`,
   `DeadlineExceeded` or `rpctypes.ErrGRPCNoLeader` (grpc's `*status.Error`, not an `EtcdError`; its `Is` returns
   `false` at a target that is not a `*status.Error`, grpc v1.84.0 `internal/status/status.go:222-228`). Without `ctxCauseOk` the statement is false: a `WithCancelCause` context cancelled with a cause whose `Is`
   panics on an `EtcdError` target makes `errors.Is(err, rpctypes.ErrCompacted)` panic, for `Do`'s `*url.Error` and
   for a body read's error (coordinator-E's review, #99 7895916823: `TestDoHostileCause`, `TestBodyHostileCause`);
3. the methods of those values return (`transportErr`'s docstring).
A body read's error is not stated here: `leasehttp.doResp` gives `readErrOf rd e -∗ transportErr ctx e`, from which
`HashByRev`'s proof derives it. Checked in Go: `examples/premisefix/transporterrtree` (connection refused, a deadline
and a cancel through `Request.Cancel`, a body cut mid-way or timed out, a bad host: `errors.As(err,
&rpctypes.EtcdError{})` is false on every error `Do` and a body read return; a request context cancelled with cause
`ErrGRPCNoLeader`: no `EtcdError` in the tree, the cause is, and `errors.Is` against the `rpctypes` errors returns
`false`). The witness (`Proof/net/http/WitErrEtcd.lean`, `transportErrEtcdTree_okP_witness`) also assumes
`errors.Assumptions` and `context.Assumptions`, beyond the two type assumptions the axiom is pinned to. A per-target law, as `leasehttp.transportErr_notLeaseNotFoundP`: replaced
by a general one once Perennial has per-allocation provenance for error values (`notes/perennial-changes.md`).
Pinned to the type assumptions of `EtcdError` and its `codes.Code` field (`ComparableTarget`'s `==` and
`CheckComparable` at `EtcdError.ty` are theirs). Stated over the literal record of the sealed predicates
(`http.httpTransportErrLit`, pin gate G-6); the old statement is the theorem `transportErrEtcdTree_law_holds`. -/
axiom transportErrEtcdTree_okP
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.TypeAssumptions]
    [_root_.Perennial.google_golang_org.grpc.codes.Code.TypeAssumptions] :
    transportErrEtcdTree_specP (httpTransportErrLit : http.HttpPreds GF)

/-- `transportErrEtcdTree_okP` at the law's statement, `transportErrEtcdTree.law` (`rfl` of the predicates). -/
theorem transportErrEtcdTree_law_holds
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.TypeAssumptions]
    [_root_.Perennial.google_golang_org.grpc.codes.Code.TypeAssumptions] :
    transportErrEtcdTree.law (GF := GF) :=
  transportErrEtcdTree_okP

end law

end EtcdGrove
end Perennial
