# The `txn.Warn*` fix (a′): the uber-applier's `Apply` gets the full wrapper — the Go evidence

2026-12-06, kvscw-r1a (#84; coordinator-E 7457326070, step 2, option (a′)). Pins: etcd fork `a86c6b48653c`
(`etc/goose.py`'s etcd pin; read from the module cache's
`github.com/upamanyus/etcd/server/v3@v3.0.0-20261205215301-a86c6b48653c`), Go 1.27.3. Fixes
[warn-torn-ver](warn-torn-ver.md). Go evidence both ways: `warn-fix-gotest/` (module `warnfix`;
`warnfix_test.go.txt`, `go.mod.txt`: rename to run; `GOTOOLCHAIN=go1.27.3 GOPROXY=off go test -v -count=1 -run
'^TestWarn(Before|After)$'`, and `go test -race -v -count=1 -timeout 30m -run '^TestWarnAfterRace$'`), output
`warn-fix-gotest/test-output.txt`. The path to the uber-applier is a single call site (below): no Go test of it.

## What changes, and the claim to back

`txn.WarnOfExpensiveRequest`/`WarnOfFailedRequest` take `∃ rq, apply.internalRaftRequestFullIs p rq ∗
apply.irrUfIs p rq` (was `apply.internalRaftRequestIs p rq ∗ …`): with `irrUfIs` (every level's `unknownFields`),
every field `String()` formats is owned read-only. Their only caller, `uberApplier.dispatch`'s defer, gets it from
the wrapper, so `dispatch`, `uberApplier.Apply` (and their KV/admin variants), `apply.Apply`'s method contract and
the server state's packaged contracts `apply.uberKVC`/`uberAdmC` (in `srvUberOn`) take `apply.irrWrapperFullIs`
(the wrapper with `internalRaftRequestFullIs`). The chain's view (`irrWrapperIs`, `applierTriples`/`cmpTriple`,
`authApplierV3.Apply`) is unchanged: `irrWrapperFullIs_weak`.

`srvUberOn`'s contracts are triples about the uber-applier's `Apply`, in the precondition of four trusted axioms
(`EtcdServer.leaseTimeToLive`, `EtcdServer.rangeStream`, `etcd_dist.NewPeerHandler_dist`, `etcd_dist.Serve_dist`).
A stronger precondition inside an assumed triple makes the triple weaker, so the four axioms now assume less of the
uber-applier and **claim more**: that whatever their (untranslated) bodies do with the server, every call of the
uber-applier's `Apply` passes a wrapper whose request is owned read-only as `internalRaftRequestFullIs` says — the
decoder's frozen cells. The claim to check in Go: **every call of `uberApplier.Apply` passes a freshly decoded,
never-again-written request**.

## Before and after, in Go

- **Before** (`TestWarnBefore`, the program the old pre admits, warn-torn-ver's re-run at the pin): a goroutine
  writes `DowngradeVersionTestRequest.Ver` (`""` / 64 MiB) while the warnings format the request: **10/10 child
  runs die**, `panic: runtime error: unsafe.String: ptr is nil and len is not zero`.
- **After** (`TestWarnAfter`, a program the new pre admits, as the apply thread meets it): the request decoded by
  `proto.Unmarshal` into a fresh struct (as `MustUnmarshalMessage` in `apply.Apply`), with a 64 MiB `Ver`, a
  `Compaction` with `Physical` and a present `AuthEnable`, then only read: four goroutines run the warnings on it at
  once and a fifth reads `Ver`, `Physical` and `AuthEnable` (read-only sharing, which `↦□` allows); no writer:
  **10/10 return**. `TestWarnAfterRace` (the same with a 64 KiB `Ver`, under `-race`): **10/10 return, no race
  report**.

## Every Go path to `uberApplier.Apply`

`uberApplier.Apply` is unexported behind the `apply.UberApplier` interface (`server/etcdserver/apply/uber_applier.go:30`).
Its call sites in the fork's non-test code (`grep -rn 'uberApply\|UberApplier\|\.Apply(' --include=*.go`, server
module):

| site | what |
|---|---|
| `apply/apply.go:46` `uberApply.Apply(wrapper, shouldApplyV3)` | **the only call** |
| `apply/uber_applier.go:88` `a.applyV3.Apply(r, shouldApplyV3, a.dispatch)` | the chain's `Apply` (not the uber-applier's), passing `r` on |
| `apply/auth.go:59` `aa.applierV3.Apply(r, shouldApplyV3, applyFunc)` | the chain, `r` unchanged; `backend.go:47` calls `applyFunc(r, …)` = `dispatch` |
| `server.go:392, 1191` `NewUberApplier()` | construction (startup; after a snapshot is applied); no call |

`apply.Apply` (`apply/apply.go:27-49`): `var raftReq pb.InternalRaftRequest` (a fresh local, line 28),
`pbutil.MustUnmarshalMessage(&raftReq, e.Data)` (29, the decoder: it writes every field, then nothing writes
again), `wrapper := &InternalRaftRequestWrapper{InternalRaftRequest: &raftReq, …}` (41, fresh), and
`uberApply.Apply(wrapper, …)` (46). No other goroutine has `&raftReq`: it escapes only into the wrapper and the
lazy `zap.Stringer` of line 30 (a `Debug` field, formatted synchronously if at all).

`apply.Apply`'s only caller is `EtcdServer.applyEntryNormal` (`server.go:2008`), after the empty-entry return
(1997-2006). Its only caller is `EtcdServer.apply` (`server.go:1956`), for `raftpb.EntryNormal`, in both modes:

- `membership.ApplyBoth` (an entry past the consistent index) and
- `membership.ApplyV2storeOnly` (the "v2" replay of entries the backend already has, `server.go:1945-1951`): the
  same `applyEntryNormal`, the same `apply.Apply`, the same decode. There is no separate v2 apply in this etcd.

The other entry types do not reach it: `raftpb.EntryConfChange` (`server.go:1960-1968`) decodes a
`raftpb.ConfChange` and calls `applyConfChange`, no uber-applier; any other type panics (1970-1975).
`EtcdServer.apply`'s only caller is `applyEntries` (`server.go:1244`), from `applyAll` (995), the apply job the
run loop schedules per Ready (`server.go:845-846`). `applySnapshot` (994) builds a new uber-applier
(`server.go:1191`) and applies nothing through it.

So every request the uber-applier sees was decoded by `MustUnmarshalMessage` into a fresh struct, which is what
`pbutil.MustUnmarshalMessage.specIRR`'s (proved, `wp_proofIRR`) post now gives: `internalRaftRequestFullIs p rq`
(the decoder's frozen cells: `compact_ro_full` for `Physical`, `dvt_ro` for `Ver`, `optDecO_presentUf` for the five
presence-only requests' `unknownFields`; `apply/IrrDecoded.lean`) and `irrUfIs p rq`.

## In the proof

This chain is proved, not assumed: `EtcdServer.applyAll`/`applyEntries`/`apply`/`applyEntryNormal`.wp_proof* and
`apply.Apply.wp_proof` (+ `wp_admin`), which builds `irrWrapperFullIs` from the decoder's post and hands it to the
method contract `uberKVC`/`uberAdmC` supplies (`srvUberOn_kv_win`/`srvUberOn_adm_win`,
`EtcdServer__applyEntryNormal.lean`). The four axioms only carry `srvUberOn` in their pre (the server state); none
of their Go bodies (lease and range RPCs, the peer handler, the serve loop: `Serve_dist` serves gRPC on a member already started,
whose apply job, launched by the proved `Start`, is the chain above; fresh review F1) calls `uberApplier.Apply` other than through it.

## Verdict

The four axioms' new claim holds of the pinned Go: the uber-applier is applied only by `apply.Apply`, to a request
it has just decoded into a fresh struct no one writes again. `txn.Warn*`: **fixed** (narrowed; claims less), pending
the non-author review.
