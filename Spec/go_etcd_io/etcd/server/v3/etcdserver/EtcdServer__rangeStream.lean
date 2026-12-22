/-
`s.rangeStream(ctx, r, rs)` (`v3_server.go`): the pages of a streamed range, sent on `rs`. Proved
over its body (#101 item 7 stage 1, 2026-12-21, `notes/specs-only/ledger.md`; until then a
trust-boundary spec, auth-mediation M3's option (B) of 2026-11-21). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RangeStreamChunk
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRead
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqErr

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`s.rangeStream(ctx, r, rs)`**, any goroutine, at a request context (`mvcc.reqCtx κ false`, any `κ`, with
what its `Err()` borrows, `κ.tok`, given back; #101 item 7, ledger 2026-12-21 "stream context (8)"; until then
`mvcc.txnCtx`), with the trace `t` it carries, not empty: `ownTrace t false`, with the request side's and the read side's server facts (`isServerReqM`, `isServerReadM`:
the store, the logger, the configuration's `MaxRequestBytes`), the store's reader token and the
logger's reader slot (given back), for the range request `r` of the get `o` with a valid sort target,
its three rewritten fields owned (`rangeRequestOwn`; given back, `rangeRequestBack`), a floor `F` of
the store's log (`srvApi.kvLogLb E.γs F`), and the stream `rs` whose `Send` is a contract
(`rangeSendOk rs Ψ Ξ`).

**It sends the range's result in chunks, through the caller's cursor `C`** (I-R): `C osv k fin` is
the caller's state after the chunks sent so far, `k` key-values, `osv` the read of the last
(`none` before the first), `fin` whether the last chunk was sent. Before each chunk `resp` it holds
`C osv k false`, and the caller's `□ ∀ …` turns it, with what the chunk is (`rangeChunkOk E F o osv k sv
c resp`: `resp` holds `c`, served from the store's read `sv` extending `F`, its keys in `o`'s range,
and, when `o` is served exactly, the slice at `k` of the result at the stream's one read), into `Send`'s
precondition `Ψ resp` and, once `Send` returned `nil`, the next state `C (some sv) (k + |c.kvs|)
c.fin.isSome`. It returns `nil` after the last chunk was sent (`C (some sv) k true`), an error of the
store's reads (`reqErrIs κ`: mvcc's errors, or `rangeKeys`' wrap of the context's; `rangeReadErr`: `txn.Range`'s
or `txn.Count`'s) with the cursor where it
stopped, or the error a `Send` returned (`Ξ resp err` of the chunk it was sending).

Why the exact case is guarded (`rangeExact`: key order, no revision filter, a revision `≥ 0`, fewer than
`2 ^ 62` keys in the range): outside it the Go code's chunks do not make up the result
(`issues/etcd-rangestream-sort-none.md`, `nonissues/etcd-rangestream-negative-revision-unpinned.md`;
`RangeStreamModel.lean`'s header). -/
abbrev EtcdServer.rangeStream.spec : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (κ : mvcc.CtxErrK GF) (ctx : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (t : Loc) (r : Loc) (o : OpFull)
    (rs : GoInterface) (Ψ : Loc → IProp GF) (Ξ : Loc → GoInterface → IProp GF) (F : mvcc.Log)
    (C : Option RangeRead → Nat → Bool → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗
      mvcc.api.mvccReaders E.γ 1 ∗ srvLgReader s ∗ mvcc.reqCtx κ false ctx cd ∗ κ.tok ∗
      traceutil.ctxTraceIs ctx (some t) ∗ traceutil.ownTrace t false ∗
      rangeRequestOwn r o ∗ ⌜txn.validSortTarget o⌝ ∗ srvApi.kvLogLb E.γs F ∗
      rangeSendOk rs Ψ Ξ ∗ C none 0 false ∗
      □ (∀ (osv : Option RangeRead) (k : Nat) (sv : RangeRead) (c : RangeChunkM) (resp : Loc),
        C osv k false -∗ rangeChunkOk E F o osv k sv c resp -∗
        |==> (Ψ resp ∗ (Ξ resp GoInterface.nil -∗ C (some sv) (k + c.kvs.length) c.fin.isSome))) }}
    (App (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"rangeStream"))
      (Val #(GoInterface.ok ctx))) (Val #r)) (Val #rs))
  {{ (err : GoInterface), RET #err; mvcc.api.mvccReaders E.γ 1 ∗ srvLgReader s ∗ κ.tok ∗
      (∃ te' : Bool, traceutil.ownTrace t te') ∗ rangeRequestBack r ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ (sv : RangeRead) (k : Nat), C (some sv) k true) ∨
        (⌜err ≠ GoInterface.nil⌝ ∗ reqErrIs κ err ∗ rangeReadErr err κ.errIs ∗
          ∃ (osv : Option RangeRead) (k : Nat), C osv k false) ∨
        ∃ resp : Loc, Ξ resp err) }}

end spec

end EtcdGrove
end Perennial
