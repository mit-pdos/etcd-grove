/-
`s.Range(ctx, r)` (`v3_server.go`): a linearizable (unless `Serializable`) read of the KV, through `doSerialize`.
Lean-first (no Rocq counterpart); the request path's unit 3b (2026-10-12).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRangeRequest
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRead
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AuthClass
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReqOn
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadWhy
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadIndexOnly
public import Proof.context.LibKeys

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

/-- **`s.Range(ctx, r)`**, any goroutine, **in the environment's auth mode** (`E.authOn`, at a mode
other than `.any`; the auth-mode merge's step 5, 2026-10-29), at a context, for a range request `r`
holding `o` with a valid sort target, frozen, its unknown fields well-formed (`rangeReqRoC`: a slow call logs its `String()`), with a read call's resources (`srvRdCall`: the store's reader
slots, the logger's, the committed index `c` the caller knew of), the server's range check at a
lower bound `n` of the auth store's published index the reader holds (`srvAuthLb`,
`auth.authPubLbM`: nothing with auth off), and a read deposit `kvDep γr.kv Q` at the mode's model
(`kvStM E.authOn`: a client's `Get` update, or nothing). Success: the auth store's
`IsRangePermitted` passed for some auth info at states no older than some `m ≥ n`
(`apply.rangeClassFrom`: with auth off, a pass), the info the caller's (`infoBoundM`: with auth on,
the empty user or one bound to the context's token), the store published through `m`
(`auth.authPubLbM`: the auth3 A2 read barrier, 2026-11-14) and, for a linearizable read with auth on, no
older than the auth state the committed log through the read index left (`authFloorAt`); and the
txn package's answer at a certified log of at least two revisions, after the read index unless
serializable, the header's id fields owned, a linearizable one at the mode's model of a committed
raft log `L` at which the deposit gave `□ Q L` (`rangeReadOkM`). Failure: no response and an error
the gRPC layer can take (`applyErrIs`: the read loop's, the auth store's, mvcc's `ErrFutureRev`, or
the context's), and which (`rangeErrOut`, k8s etcd3 7c-2 part 2, S3: mvcc's `ErrFutureRev` and
`ErrCompacted` with the read's facts at the error, `rangeErrAt`). Its clients take it at `E.authOn` (the auth component's stage 4 deleted the two
modes' former specs). (auth-guard-completeness G4, 2026-11-14) And why, if the auth checks refused
it (`rangeWhyOut`): with auth on, the request side's reasons, the read check of `[key, e)` refusing
the auth info the request side gave (`permWhy`, at states no older than `n`), or `doSerialize`'s
revision re-check (`oldRevWhy`), or the error is the read index's or the read's own; with auth off
or in the mode `any` the conjunct is `True` (`rangeWhyOut_off`). An auth error variable is the first
case, or `rangeKeys`' wrapped context error, which Perennial's errorf model leaves opaque
(`rangeWhy_of_authErr`). (#102 item 9, 2026-12-22, ledger) And a read at the current revision that mvcc
answers from its index alone (`rangeFromIndex`: counting, or keys only) fails only by such a refusal or, if
linearizable, by the read index's error (`rangeIndexWhy`): a serializable one does not fail on a done context. It relies on the backend being open (`E.kv`'s
handle in `isServerReadM` and the reader tokens in `srvRdCall` say so): Go's `Range` panics on a closed one.
(error reasons, 2026-12-22) And if the error is `ErrUserEmpty` or
`ErrPermissionDenied`, the refusal is the check's at states as fresh as a successful read's
(`rangeRefuseWhy`): published, no older than `n`, and for a linearizable read no older than the auth state the
committed log through the read index left (`authFloorAt`), so past every prefix the caller held before the call. -/
abbrev EtcdServer.Range.spec : Prop :=
  ∀ (s : Loc) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (c : w64)
    (ctx : GoInterfaceOk) (cd : context.ContextDesc (IProp GF))
    (tok : Option GoString) (r : Loc) (o : OpFull)
    (ot : Option Loc) (te : Bool) (Q : List EntryModel → IProp GF) (F : mvcc.Log) (n : Nat),
  E.authMode ≠ .any →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      isServerReqM ρ.kv.au s E ρ ∗ isServerReadM ρ.kv.au s E γr ∗ srvAuthLb s E ∗
      auth.authPubLbM E.authMode n ∗ srvRdCall s E γr c ∗ context.isContext ctx cd ∗ context.libCtxOk ctx ∗ trace.spanCtxOk ctx ∗
      □ (⌜ρ.kv.au = true⌝ → auth.ctxToken (GoInterface.ok ctx) tok) ∗
      traceutil.ctxTraceIs ctx ot ∗ traceutil.ownTraceOpt ot te ∗ txn.rangeRequestIs r o ∗
      (∃ rc : EtcdPb.RangeReqC, EtcdPb.rangeReqRoC r rc) ∗ ⌜txn.validSortTarget o⌝ ∗
      kvDep γr.kv Q (kvStM ρ.kv.au γr.kv) ∗ srvApi.kvLogLb E.γs F }}
    (App (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"Range"))
      (Val #(GoInterface.ok ctx))) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err); srvRdCall s E γr c ∗
      ((⌜err = GoInterface.nil ∧ resp ≠ null⌝ ∗
          (∃ (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (m : Nat), ⌜n ≤ m⌝ ∗ apply.rangeClassFrom E.authMode m info o ∗
            infoBoundM ρ.kv.au s E tok info ∗ auth.authPubLbM E.authMode m ∗
            (if o.base.serializable then iprop(True) else authFloorAt E.authMode γr c m)) ∗
          rangeReadOkM E γr c F o resp Q) ∨
       (⌜resp = null ∧ err ≠ GoInterface.nil⌝ ∗ applyErrIs err ∗
          rangeErrOut E γr c F o Q err ∗ rangeWhyOut s E.authMode n tok o err ∗
          rangeIndexWhy s E.authMode n tok o err ∗
          rangeRefuseWhy s E.authMode γr c n tok o err)) }}

end spec

end EtcdGrove
end Perennial
