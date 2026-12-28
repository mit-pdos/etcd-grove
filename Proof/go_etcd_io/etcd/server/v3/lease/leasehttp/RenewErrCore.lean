/-
**`RenewHTTP`'s errors that are not `lease.ErrLeaseNotFound`** (mapkeys, 2026-11-26; the vocabulary of
`leasehttp.RenewHTTP.spec`'s third arm). Lean-first.

`RenewHTTP` returns some errors as they come from the libraries it calls: `http.NewRequest`'s and
`Client.Do`'s (`*url.Error`, with an `Unwrap`), `io.ReadAll`'s on the reply's body (over TLS a
`tls.RecordHeaderError`, a struct with fields; `*net.OpError`, ...), `proto.Marshal`'s, and the decode's
wrapped by `fmt.Errorf`'s `%w`. None is a leaf `status.FromError` takes, nor a key of `togRPCError`'s
map (`errKeyOk`), so `applyErrIs` is false of them (`notes/axiom-review/errkeys-proto-renewhttp.md`).
What its one caller, `EtcdServer.LeaseRenew`, needs of them is only that `errors.Is(err,
lease.ErrLeaseNotFound)` answers `false` (it then tries the next URL): the error is in an error tree
(`errors.errorIsTree`, Go's `Is` and `Unwrap` methods returning) of which no error is
`ErrLeaseNotFound`'s value and no `Is` method answers `true` for it. True of Go: `ErrLeaseNotFound` is
an `errors.New` pointer that only `lease` and its importers hold, and the libraries' `Is` methods
(`syscall.Errno`'s, `*internal/errors.wrapError`'s) compare with their own sentinels.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.leasehttp.Base
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Base
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.SrvCtxWeak
public import Proof.net.http.Boundary
public import Proof.net.http.TransportErrPreds

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI
open scoped http

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **An error for which `errors.Is(err, lease.ErrLeaseNotFound)` answers `false`** (persistent; see the
file header): for `ErrLeaseNotFound`'s value `e`, an error tree at `e` holding `err`, whose errors of
`e`'s type hold pointers (`TreeTyped`, Go's typing), none of which is `e` or has an `Is` method that may
answer `true` (`M`): `errors.noMatchTree` at `e` (nonleaf-status-errs, 2026-11-26: the tree stated
once for this and `notCtxTree`; the same statement, `ii ≠ e` read as `ok ii ≠ ok e`). -/
def leasehttp.notLeaseNotFound (err : GoInterface) : IProp GF :=
  iprop(□ ∀ e : GoInterfaceOk,
    globalAddr go_etcd_io.etcd.server.v3.lease.ErrLeaseNotFound ↦□ GoInterface.ok e -∗
    errors.noMatchTree (GF := GF) (fun S => _root_.Perennial.errors.TreeTyped S (GoInterface.ok e))
      (fun _ => iprop(True)) err (GoInterface.ok e))

instance leasehttp.notLeaseNotFound_persistent (err : GoInterface) :
    Persistent (leasehttp.notLeaseNotFound (GF := GF) err) := by
  unfold leasehttp.notLeaseNotFound; infer_instance

end defs

section law
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **net/http's errors are not `lease.ErrLeaseNotFound`** (trust boundary; ttlhttp, 2026-12-05,
coordinator-E #89 7439866161): an error net/http returned for a request whose context's causes
(`ctxCauseOk`) and whose `Err()` once done (`ctxDoneErr`'s `"#HErrDone"`) are context errors or etcd's
no-leader error is one for which `errors.Is(err, lease.ErrLeaseNotFound)` answers `false`. Go's
justification:
1. `ErrLeaseNotFound` is `lease`'s own `errors.New` pointer; the standard library and etcd's
   `client/pkg/v3/transport` do not import `lease`, so no value they allocated is it (`transportErr`);
2. the two foreign values the tree may hold are `context.Cause(ctx)` (`ctxCauseOk`) and, over HTTP/2,
   `ctx.Err()` read after `Done` (`ctxDoneErr`'s `"#HErrDone"`): each a context error or
   `ErrGRPCNoLeader`, none of which is it; `Canceled` and `DeadlineExceeded` have no `Is` method, and
   `*status.Error`'s compares a `*status.Error` target only;
3. none of the tree's other `Is` methods (`syscall.Errno`'s, comparing with its own `oserror` sentinels;
   net's and net/http's timeout and cancel errors; `*http.ProtocolError`'s; `*url.Error` and
   `*net.OpError` have only `Unwrap`) answers `true` for a foreign pointer.
(etcd-grove#94 pinH H1v, 2026-12-16, premise added; NEEDS coordinator-E APPROVAL) Of `ErrLeaseNotFound`'s value as
`lease`'s initializer stores it, an `*errorString` with its message (`errVarCell`, `leaseInit`): without it the global
may hold the error `err` itself, and `errors.Is(err, err)` is `true` (the statement then held only if no
`transportErr` existed).
Without `ctxDoneErr`, a context whose `Err()` returns `ErrLeaseNotFound` once its cause is set meets
`ctxCauseOk`, and over HTTP/2 `Do` returns a `*url.Error` of it (`TestErrNotCause`, review
`notes/axiom-review/leasehttp-transporterr.md`, F1).
Checked in Go: `examples/axiomcx/leasehttpclientdo` (`errors.Is` of every error `Do` and a body read
return, against `lease.ErrLeaseNotFound` and a fresh sentinel). A per-target law: it is replaced by a
general one (no foreign value but the cause in a `transportErr` tree) once Perennial has per-allocation
provenance for error values (`notes/perennial-changes.md`).
(etcd-grove#94 pinH H0, 2026-12-16) Stated over the literal record of the sealed predicates (`http.httpTransportErrLit`), so that
the statement names each opaque it speaks of (pin gate G-6); the old statement is the theorem `leasehttp.transportErr_notLeaseNotFound`. -/
axiom leasehttp.transportErr_notLeaseNotFoundP (ctx : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (err : GoInterface) :
    EtcdGrove.errVarCell (GF := GF) go_etcd_io.etcd.server.v3.lease.ErrLeaseNotFound go!"lease not found" ∗
    v3rpc.ctxDoneErr ctx cd ∗ v3rpc.ctxCauseOk ctx ∗ http.transportErrP (httpTransportErrLit : http.HttpPreds GF) ctx err ⊢
      leasehttp.notLeaseNotFound err

/-- `leasehttp.transportErr_notLeaseNotFoundP` at its old statement (`rfl` of the predicates). -/
theorem leasehttp.transportErr_notLeaseNotFound (ctx : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (err : GoInterface) :
    EtcdGrove.errVarCell (GF := GF) go_etcd_io.etcd.server.v3.lease.ErrLeaseNotFound go!"lease not found" ∗
    v3rpc.ctxDoneErr ctx cd ∗ v3rpc.ctxCauseOk ctx ∗ http.transportErr ctx err ⊢
      leasehttp.notLeaseNotFound err :=
  leasehttp.transportErr_notLeaseNotFoundP ctx cd err

end law

end EtcdGrove
end Perennial
