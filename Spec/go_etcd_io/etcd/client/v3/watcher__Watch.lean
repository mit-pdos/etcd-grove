/-
`(*clientv3.watcher).Watch(ctx, key, opts...)` (`client/v3/watch.go`; the watch slice's unit W-C;
D47, 2026-10-26: as repeated reads of etcd's KV state). Lean-first (no Rocq counterpart).

**The triple:** a watch of a range (`opts` the models of the Go options, `optsAt` tying the slice
`opts_sl` of their closures to them; G2, 2026-10-30: any range, from-key included; until then a
prefix of a non-empty key) from a revision `rev ≥ 1`, on a client watcher `w` over the environment
`V` whose members run etcd's KV `γ` (`isClientWatcher`, `V.kst = γ.st`; G2: the environment named,
so that the gate below reads it), with the caller's persistent read update of `γ`'s state (as a
linearizable `Get`'s), returns an SPSC channel, with the consumer's side and the cursor at
`rev - 1`, whose `i`-th response is one firing of the update (`watchStateElem`: `□ Q σ` at some
state `σ`) and a read of that state from the cursor's position `i` to `i + 1`
(`watchStateRespOk`): an error, a response without events that is not a progress notification, a
progress notification at `p ≥ c` (`p ≤ σ.rev` and no event of the range in `(c, p]`, at the
watch's start too), or events, exactly the range's events of `σ` from the cursor to the last one's
revision, as etcd computes them from its key bucket (`KVState.rangeEvents`: one per change, in order); and (C3's
watch side, 2026-11-02) its compaction revision the permit of the cluster's KV names `V.kv`
(`cmpOkOf`: none, or a positive revision at least the cluster's retention behind one its KV has
reached; the caller built `V`, so it knows `V.kv`).

**Auth (G2)**: with one member (the gate `V.nm = 1`, a scope restriction: with several, a lagging
member's store checks at its own older auth state), for a caller's bound `n` on the auth store's
published index (`authPubLbM`, needed only for `0 < n`), every response with events carries the
server's check of the watch's create (`watchCheckOk`: on the stream's metadata, for its token, at
states no older than `n`). Margin: the code also ends a refused watch with a canceled response
carrying the refusal's error; the spec says only that no response has events without the row.

**The range from `""` starts at `"\x00"`** (2026-10-30, the user's decision; `notes/decisions.md`,
"G2's freeze: `Watch`'s range from `""` starts at `"\x00"`"): etcd's server rewrites an empty key
to `"\x00"` (`v3rpc/watch.go:266-269`), so the events are of the watch's range with its key so
normalized (`OpFull.watchNorm`; a non-empty key's range unchanged, `OpFull.watchNorm_of_ne`), not
of the range from `""`, which also contains the empty key (the KV model does not say that no
stored key is empty). The row is of the request's own key and range end, as the server checked
them. With the normalization, `Watch(ctx, "")` with no options is the single key `"\x00"`: the
premise that excluded it (`notes/decisions.md`, "G2's freeze: `Watch` excludes the empty key's
single-key watch") was dropped once unused (2026-10-30).

**The request fits a gRPC message** (2026-10-30, `notes/decisions.md`, "The encoded-size bound at
grpc's send side"): the key and the range end at most `2 ^ 30` bytes together (`watchSizeOk`), so
that the create request the watch sends stays below the bound the stream's `Send` takes
(`grpcMsgMax`).

**The context** (`watchCtx`): its `Done()`, `Err()`, grpc's outgoing metadata, and (the context
sweep's fixes, 2026-11-13, `notes/ctx-sweep-fixes.md`) `Value(&cancelCtxKey)` as `isContext` says
(it returns, and a `*cancelCtx` it returns is a valid one): `newWatcherGRPCStream` runs
`WithCancel(&valCtx{ctx})` on the caller's goroutine, whose `parentCancelCtx` calls it.

**`WithPrevKV`** (k8s 7f-3c, `notes/k8s-7f3a-draft.md` S1, S6): the watch may ask for previous
key-values (`isRangeWatchP`; since #101 item 11 (I-W) also the event filters `WithFilterPut`,
`WithFilterDelete`, the range's events then those the filters keep, `evKept`, and `WithFragment`:
the server may cut a response into fragments, which `run` reassembles before delivering it, so the
responses are described as without it), and each delivered event's `PrevKv` field is readable (`respAtP`) and its
pointer `prevKvOk` of the state's event it is (`watchStateRespOkP`): `nil` without `WithPrevKV`;
with it, `nil` (always admitted: `issues/etcd-watch-prevkv-before-created.md`), or, for an event
that is not a create, a `*KeyValue` holding the key's record at the revision before the event's.
The old element (`watchStateElem`) follows from the new (`watchStateElemP_elem`).

**A client of the service table** (`tbl = true`; #92 watchdist S3, option C, 2026-12-10): the watcher of a client
whose members are known only through the service table (`Watch_dist`) has no firing capability (`isClientWatcherR`,
not `isClientWatcher`): no first state at which the caller's update fires for a response that reports none. Its
element is the weaker `watchStateElemPD`: the update fires only on a response that carries the state (not an error,
and with events or a progress notification). In-process callers pass `false`: the triple as before.

**The table client's row** (#98 WatchOn W3, 2026-12-19; until then none): at `tbl = true` the caller names a persistent
row `Rw` of a key and range end and gives its law (`rowLawW V om n Rw`): a create check passed at the bound `n` by a
server the table names at an address of the members, for a principal the table binds (`V.T`) at the token of an
attempt of a stream of the caller's stream key, gives `Rw` of the checked key and range end, under an update. Every
response with events then carries `Rw` of the watch's request key and range end. The watch's creates carry the
caller's bound `n`, whose content the table holds of (`□ V.T.up n`): one bound for every address, as grpc may replay
the creates at any of them. The in-process gate on `n` reads a member's auth store, which a table client has not.
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvWatch
public import Proof.go_etcd_io.etcd.client.v3.WatchCheck
public import Proof.context.WatchCtx

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 go_etcd_io.etcd.cache.v3 go_etcd_io.etcd.server.v3.etcdserver
  client

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- See the file header.
The update's commit is told the revision's room (`kvRoom σ`; 2026-11-05, H-rr1).
(errdesc stage 1, 2026-11-20) The check is at the context's outgoing metadata `om`, which the
precondition relates to `ctx` (`metadata.outMD ctx om`; `watchCtx` gives some); until then at the pure
`metadata.outgoingOf ctx`.
(#92 watchdist S3, option C, 2026-12-10) `tbl`: whether the watcher is a client of the service table
(`Watch_dist`'s callers, `true`) or of in-process members (`false`). A client of the table has no way to fire the
read update at the call (it holds `isClientWatcherR`, the watcher without the firing capability `fireCap`), so it
gets the weaker element `watchStateElemPD` (the update's firing only on a response that carries the state: not an
error, and with events or a progress notification). (#98 WatchOn W3, 2026-12-19) Its row is the caller's `Rw`, by the
caller's law `rowLawW` (until then none). -/
abbrev watcher.Watch.spec : Prop :=
  ∀ (tbl : Bool) (w : Loc) (V : WEnv GF) (γ : KVNames) (ctx : GoInterfaceOk)
    (ctx_desc : context.ContextDesc (IProp GF)) (om : GrpcMd) (key : GoString) (opts_sl : GoSlice)
    (opts : List (OpFull → OpFull)) (rev : w64) (Q : KVState → IProp GF) (n : Nat),
  if tbl then
    ∀ (Rw : GoString → GoString → IProp GF) [∀ k e, Persistent (Rw k e)],
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
        isPkgInit (PROP := IProp GF) pkg_id.context ∗
        isClientWatcherR V w ∗ ⌜V.kst = γ.st⌝ ∗
        EtcdGrove.context.watchCtx ctx ctx_desc ∗ metadata.outMD ctx om ∗ optsAt opts_sl opts ∗
        ⌜(opWatchModel key opts).isRangeWatchP rev = true ∧ ¬ opWatchPanics key opts ∧
          1 ≤ sint.Z rev ∧ watchSizeOk (opWatchModel key opts)⌝ ∗
        ⌜V.tbl = true⌝ ∗ □ V.T.up n ∗ rowLawW V om n Rw ∗
        □ (AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
          <{ etcdKV γ σ ∗ ⌜kvRoom σ⌝, COMM □ Q σ }>) }}
      (App (App (App (Val (w @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.watcher.ty @!!
          go!"Watch")) (Val #(GoInterface.ok ctx))) (Val #key)) (Val #opts_sl))
    {{ (ch : Loc) (γw : EtcdWatchNames), RET #ch;
        isSpsc γw.spsc ch
          (watchStateElemPD V.kv γw (opWatchModel key opts).watchNorm Q
            (Rw (opWatchModel key opts).key (opWatchModel key opts).base.rangeEnd))
          (fun _ => iprop(True)) ∗
        spscConsumer γw.spsc ([] : List go_etcd_io.etcd.client.v3.WatchResponse) ∗
        monoListIdxOwn γw.cur 0 (rev - W64 1) }}
  else
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 ∗
        isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
        isPkgInit (PROP := IProp GF) pkg_id.context ∗
        isClientWatcher V w ∗ ⌜V.kst = γ.st⌝ ∗
        EtcdGrove.context.watchCtx ctx ctx_desc ∗ metadata.outMD ctx om ∗ optsAt opts_sl opts ∗
        ⌜(opWatchModel key opts).isRangeWatchP rev = true ∧ ¬ opWatchPanics key opts ∧
          1 ≤ sint.Z rev ∧ watchSizeOk (opWatchModel key opts)⌝ ∗
        □ (⌜V.nm = 1 ∧ 0 < n⌝ → auth.authPubLbM (V.mem 0).2.E.authMode n) ∗
        □ (AU <{ ∃∃ (σ : KVState), etcdKV γ σ }> @ (⊤ \ ↑srvRaftN) \ ↑kvN, ∅
          <{ etcdKV γ σ ∗ ⌜kvRoom σ⌝, COMM □ Q σ }>) }}
      (App (App (App (Val (w @!! go.GoType.PointerType go_etcd_io.etcd.client.v3.watcher.ty @!!
          go!"Watch")) (Val #(GoInterface.ok ctx))) (Val #key)) (Val #opts_sl))
    {{ (ch : Loc) (γw : EtcdWatchNames), RET #ch;
        isSpsc γw.spsc ch
          (watchStateElemP V.kv γw (opWatchModel key opts).watchNorm Q
            iprop(□ (⌜V.nm = 1⌝ → watchCheckOk (V.mem 0).2.tag (V.mem 0).2.s V.conn
              om n (opWatchModel key opts).key (opWatchModel key opts).base.rangeEnd)))
          (fun _ => iprop(True)) ∗
        spscConsumer γw.spsc ([] : List go_etcd_io.etcd.client.v3.WatchResponse) ∗
        monoListIdxOwn γw.cur 0 (rev - W64 1) }}

end spec

end EtcdGrove
end Perennial
