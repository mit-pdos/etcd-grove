/-
`EtcdServer.Compact` (`v3_server.go`): the auto-compactor's `Compactable` (the spec-first pilot,
`notes/compactor-pilot-plan.md`, phase 1). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_opentelemetry_io.otel.trace.Defs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvProposer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.CompactMode
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.CompactReq
public import Proof.context.LibKeys

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3 go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- What `Compact` returns: `nil` and a response whose header holds a revision the store has reached
(`s.kv.Rev()`, the call's last line; past the store's start, so not `0`: since the client's
`kv.Compact`, 2026-11-01, which needs the header's revision set, `v3rpc.hdrRevIn`), or an error the server's request path can report
(`applyErrIs`, which `errors.Is` can test: the compactor's `ErrCompacted` check). (#81 R-W D7,
2026-12-05, ledger of that date; F1) The response's `Header` read-only and the header's five fields owned
(the ids `apply.hdrFields`, the revision), both levels' hidden cells in protobuf's invariant (`pbMsg`,
allocated by the applier), in place of the two whole structs owned. (hServe G4, 2026-12-12, ledger of that
date) The error identified (`cmpErrIs`: the proposal's failure, mvcc's `ErrCompacted`/`ErrFutureRev`, or
`ErrCorrupt`). -/
def compactOutIs (E : apply.AEnv GF) (resp : Loc) (err : GoInterface) : IProp GF :=
  iprop((⌜err = GoInterface.nil ∧ resp ≠ null⌝ ∗ ∃ (h : Loc) (log : mvcc.Log),
      structFieldRef etcdserverpb.CompactionResponse go!"Header" resp ↦□ h ∗ ⌜h ≠ null⌝ ∗
      apply.hdrFields h ∗
      structFieldRef etcdserverpb.ResponseHeader go!"Revision" h ↦ W64 ((log.length : Int) - 1) ∗
      pbMsg etcdserverpb.CompactionResponse resp [] ∗ pbMsg etcdserverpb.ResponseHeader h [] ∗
      srvApi.kvLogLb E.γs log ∗ ⌜log ≠ [] ∧ 2 ≤ log.length⌝) ∨
    (⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗ applyErrIs err ∗ cmpErrIs E.authMode err))

/-- `s.Compact(ctx, r)` for a non-physical compaction request (the pilot's scope: the compactor never
sets `Physical`; the physical wait, `Physc` and `ForceCommit`, is the gRPC caller's and not specified
yet) at a revision the KV has reached (`kvRevLb`: the apply's `store.Compact` needs it, M2's review
round 1, S2-3; since the client's `kv.Compact`, 2026-10-31, the cluster's bound in place of the
store's own certificate `srvRevLb`, weaker: a client's comes from another member's reply, the
compactor's permit gives the store's, `kvRevLb_of_srvRevLb`), on any server, **in the environment's
auth mode** (`isServerReqM E.authOn`, `isServerReadM E.authOn`: the `cmp` removal's Stage B,
2026-12-06, so that the compactor runs with auth on; until then the mode-off views `isServerReq`,
`isServerRead`. No token premise: `processInternalRaftRequestOnce` reads the context's token, which
`libCtxOk` says is some token, whatever it is; with auth on the compaction is proposed under
`reqPropOkOn`'s compaction form, which reads no principal; the
KV invariant admits the compaction entry at any mode since the `cmp` removal's Stage B, 2026-12-06:
until then `⌜E.cmp = true⌝`, S2-1, and a client compaction at a server of mode `false` stayed
outside the model, review round 2's S-6; the readers' names the request path's, `ρ.rd`, F5-2: the
proposal's reached revision from the certificates `isServerRead` reaches): it proposes the
compaction through raft and returns `compactOutIs`, under a context carrying no trace (`traceutil.ctxTraceIs ctx
none`: `traceutil.EnsureTrace` reads `ctx.Value(TraceKey{})` and writes to a trace it finds; M2's
freeze repair, `notes/decisions.md`, "The compactor's contract after the freeze"),
giving back the caller's reader slots (the lead-time and logger mutexes', `E.RD`; the logger's and
the server's read facts, `isServerRead`, for `s.Logger()` and `s.kv.Rev()`: M2's S3 glue, which the
pilot's statement lacked) and the store's `Rev` resource at the caller's choice `rt` (`revRd E.γ rt`: a reader token, or the
`Rev` right with the caller's thread token, the compactor's; M6b-1, 2026-12-10, until then a reader
token, `mvccReaders E.γ 1`; R8's second round, 2026-11-07: until then
also `threadTok`, which mvcc's `KV.Rev` no longer takes; `mvccReaders E.γ 1`: the call's last line reads `s.kv.Rev()`, `KV.Rev.contract`'s; strict M1,
2026-11-06, and the reader tokens, R6, 2026-11-07: until then the store's compaction-aware reader
`storeReaderC`; the header's log a floor `kvLogLb`, mvcc's `idxCert` until then).
(Phase 1's statement: what the apply does with the compaction, C2/C3, is not stated yet. The
compactor's C1 permit stops here until then: a per-call permit parameter would be vacuous, since each
caller picks it (round 3 of the review); C3 needs a server-wide permit, fixed at `NewServer` and
recorded by the compaction form of the proposal permit, designed with the model step.) 

**M2's scope restriction** (2026-10-30, the user's Q7 (a), the approval's item 35): the revision is
at least `1`, no compaction at revision `0` (`nonissues/etcd-restore-scheduled-compact-zero.md`: a
member that applied `Compact(0)` and installs an image with that compaction scheduled but unfinished
goes from compaction revision `0` back to `-1`). A client's `Compact(0)` RPC is out of M2's scope;
M2's compactor never issues it (both of its permits carry `0 < r`: `compactableOk_server`). The
premise is stricter than the decision by a margin (review round 5's S4): it also excludes the
negative revisions, which Go handles harmlessly (`updateCompactRev` answers `ErrCompacted` for
`rev ≤ compactMainRev`, which is at least `-1`, and writes no record); no caller issues one.
The request's encoded size is below `EtcdPb.reqSizeMax` (`compactReqIs`, 2026-12-23, #91): a real restriction, not a vacuous
one. `proto.Marshal` allocates that size, and Go's `make` panics from `2 ^ 48` bytes on; this says nothing about a call with a
larger request, which Go accepts. It excludes no request that arrives through gRPC (`grpcMsgMax`). -/
abbrev EtcdServer.Compact.spec : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (ctx : GoInterfaceOk)
    (cd : context.ContextDesc (IProp GF)) (p : Loc) (r : Int) (rt : Bool),
  -- (M2, the storage side, 2026-10-30: M2's scope restriction, the user's Q7 (a), the approval's
  -- item 35) a revision past `0`
  1 ≤ r →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E ρ.rd ∗ srvLeadTimeReader s ∗
      srvLgReader s ∗ E.RD ∗
      mvcc.api.revRd E.γ rt ∗ idCred ρ.ids 1 ∗
      context.isContext ctx cd ∗ context.libCtxOk ctx ∗ trace.spanCtxOk ctx ∗ traceutil.ctxTraceIs ctx none ∗
      kvRevLbZ ρ.rd.kv (r + ρ.rd.kv.cret) ∗
      compactReqIs p r }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"Compact"))
      (Val #(GoInterface.ok ctx))) (Val #p))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); srvLeadTimeReader s ∗
      srvLgReader s ∗ E.RD ∗ mvcc.api.revRd E.γ rt ∗ compactOutIs E resp err }}

end spec

end EtcdGrove
end Perennial
