/-
The trust boundary: net/http's errors hold no `rpctypes.EtcdError` (#99, 2026-12-19; `transportErrEtcdTree.law`,
`HashKVPeerDefs.lean`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.HashKVPeerDefs
public import Proof.net.http.Preds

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
  (∀ (ctx : GoInterfaceOk) (err : GoInterface), http.transportErrP Q ctx err ⊢ hkvEtcdIsOk err) ∧
  ∀ (rd err : GoInterface), http.readErrOfP Q rd err ⊢ hkvEtcdIsOk err

/-- **Trust boundary: net/http's errors have no `rpctypes.EtcdError` in their trees** (#99 gate (B2), 2026-12-19,
#99 7874510658; PENDING coordinator-E's sign-off at landing). An error `Client.Do` returns for a request of context
`ctx` (`http.transportErr`), or a `Read` of a response body `rd` returns (`http.readErrOf`), is walkable for
`EtcdError` targets (`hkvEtcdIsOk`): `errors.Is(err, x)` runs for every `rpctypes.EtcdError` value `x`, every element
of the tree of `EtcdError`'s type holding an `EtcdError` (`ComparableTarget`), its `Is`/`Unwrap` methods returning
(`errorWalkTree`). `corrupt.go`'s `InitialCheck` (`:130-160`) asks `errors.Is(p.err, rpctypes.ErrFutureRev /
ErrCompacted / ErrClusterIDMismatch)` of the errors `HashByRev` passes on from `Client.Do` and `io.ReadAll`.
Go's justification:
1. the tree's values are the standard library's or the transport's (`transportErr`'s docstring: `*url.Error`,
   `*net.OpError`, `*net.DNSError`, `io.EOF`/`ErrUnexpectedEOF`, net/http's own errors), none of whose packages
   imports `go.etcd.io/etcd/api/v3/v3rpc/rpctypes`, so none is an `EtcdError`;
2. the foreign values are `context.Cause(ctx)`/`ctx.Err()`; `HashByRev`'s ctx is `WithTimeout(Background)`, whose
   causes are `context.Canceled`/`DeadlineExceeded`;
3. the methods of those values return (`transportErr`'s docstring).
Checked in Go: `examples/premisefix/transporterrtree` (connection refused, a deadline and a cancel through
`Request.Cancel`, a body cut mid-way or timed out, a bad host: `errors.As(err, &rpctypes.EtcdError{})` is false on
every error `Do` and a body read return). A per-target law, as `leasehttp.transportErr_notLeaseNotFoundP`: replaced
by a general one once Perennial has per-allocation provenance for error values (`notes/perennial-changes.md`).
Pinned to the type assumptions of `EtcdError` and its `codes.Code` field (`ComparableTarget`'s `==` and
`CheckComparable` at `EtcdError.ty` are theirs). Stated over the literal record of the sealed predicates
(`http.httpPredsLit`, pin gate G-6); the old statement is the theorem `transportErrEtcdTree_law_holds`. -/
axiom transportErrEtcdTree_okP
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.TypeAssumptions]
    [_root_.Perennial.google_golang_org.grpc.codes.Code.TypeAssumptions] :
    transportErrEtcdTree_specP (httpPredsLit : http.HttpPreds GF)

/-- `transportErrEtcdTree_okP` at the law's statement, `transportErrEtcdTree.law` (`rfl` of the predicates). -/
theorem transportErrEtcdTree_law_holds
    [go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.TypeAssumptions]
    [_root_.Perennial.google_golang_org.grpc.codes.Code.TypeAssumptions] :
    transportErrEtcdTree.law (GF := GF) :=
  transportErrEtcdTree_okP

end law

end EtcdGrove
end Perennial
