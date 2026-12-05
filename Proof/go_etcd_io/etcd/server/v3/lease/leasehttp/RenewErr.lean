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

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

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
coordinator-E #89 7439866161): an error net/http returned for a request whose context's causes are
context errors or etcd's no-leader error (`ctxCauseOk`) is one for which `errors.Is(err,
lease.ErrLeaseNotFound)` answers `false`. Go's justification:
1. `ErrLeaseNotFound` is `lease`'s own `errors.New` pointer, which none of net/http, `net/url`, `net`,
   `crypto/tls`, `syscall` and `io` holds, so no error of theirs in the tree is it (`transportErr`);
2. the one foreign value the tree may hold is `context.Cause(ctx)`, a context error or
   `ErrGRPCNoLeader` (`ctxCauseOk`), neither of which is it nor has an `Is` method;
3. none of the tree's `Is` methods (`syscall.Errno`'s, comparing with its own `oserror` sentinels;
   `*url.Error` and `*net.OpError` have only `Unwrap`; HTTP/2's stream and connection errors none)
   answers `true` for a foreign pointer.
Checked in Go: `examples/axiomcx/leasehttpclientdo` (`errors.Is` of every error `Do` and a body read
return, against `lease.ErrLeaseNotFound` and a fresh sentinel). A per-target law: it is replaced by a
general one (no foreign value but the cause in a `transportErr` tree) once Perennial has per-allocation
provenance for error values (`notes/perennial-changes.md`). -/
axiom leasehttp.transportErr_notLeaseNotFound (ctx : GoInterfaceOk) (err : GoInterface) :
    v3rpc.ctxCauseOk (GF := GF) ctx ∗ http.transportErr ctx err ⊢ leasehttp.notLeaseNotFound err

end law

end EtcdGrove
end Perennial
