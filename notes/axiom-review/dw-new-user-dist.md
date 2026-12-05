# D-W: `etcd_dist.authd.New_user_dist` with the restated watch events — survives (in-depth fresh non-author review, grpc lead 11's s11rn, 2026-12-05)

Decided scope: coordinator-E #81 7442947810 Q3 (in depth, reached in its post), 7445198853. Reviewed at `grpc-dw/2026-12-05` `2c31479943` (before C2b, which changes only the senders' side of the Watch reply model; `New_user_dist`'s post reaches it on the receiver's side through `watchConnFacts`). Go tests in `dw-new-user-dist/` (`go.mod.txt`/`go.sum.txt`: rename to run). AO3 (`ErrAuthNotEnabled`, #84) taken as known.


Branch reviewed: `origin/grpc-dw/2026-12-05` @ `2c31479943` (read-only detached worktree, removed at the end).
Axiom: `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/NewUserDist.lean`; triple:
`Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/NewUserDist.lean`. Go: etcd fork `d60ae05955` (`.lake/go-src/etcd`,
= `etc/goose.py`'s pin), grpc-go v1.84.0, protobuf-go v1.36.12, go1.27.3. No Lean run.

## Verdict

| part | verdict |
|---|---|
| D-W's `evIs` / `kvPtrFixed` / `evRd` as reached from the post | **SURVIVES** (the post asserts nothing about events at construction; the same `isNewClient` is the post of the *proved* `clientv3.New.spec`; the wire claims behind the guard hold of the real client: Go test below) |
| rest of the axiom (beyond the known `ErrAuthNotEnabled` finding, AO3 / #84) | **SURVIVES the attacks tried** (list below); no new false claim found |

## (1) The chain

`reach4m.py` from the worktree (and a reach-set script, `s11rn/reachset.py`, listing every token of each definition that reaches the
targets): of the spec's tokens only `isNewClient` reaches `mvcc.evIs`/`kvPtrFixed`/`evRd` (`membersAt`, `servedBy`,
`passwordChecked`, `enabledVerdict`, `clientCfgOk` do not). Every path goes through ONE conjunct:

`New_user_dist.spec` (POST) → `isNewClient cl eps V` → `isClientWatcherCore {V.atEps eps with conn, ics, wc, lg} w` →
`sync.isMutex (watcherF w "mu") (watcherMu V w callSl)` → (lock invariant) `[∗map] … wgsGuard V G callSl` →
`wgsGuard := □ (watchSrvFacts V -∗ isWGS V G callSl)`; `isWGS` again holds `watchSrvFacts V`; `watchSrvFacts` →
`watchConnFacts` → two branches:
- `isGrpcStreamsMd (Rep := v3rpc.pbWatchResponse) …` → `pbWatchResponse.recv = watchRespRecv` → `[∗list] mvcc.evIs` (the
  client's decoded copy: `EtcdPb.eventRoC e (evCOf ev)`: type, `Kv`, `PrevKv` read-only, each `kvRoC` (six fields + key/value
  bytes read-only) or nil, `pbMsg … []`: state/sizeCache in protobuf's invariant, `unknownFields ↦□ []`); and `send =
  watchRespMsg` (server side, same `evIs`).
- `watchMemberFacts` → `srvKVFacts` → `srvKVCoreM` → `kvStoreInvG` → `isMvcc` → `isMvccWatchable` → `watchSlots` →
  `watchStoreInv` → `watchStoreBody` → `ownWatcherBatch` → `ownEventBatch` → `evOwn` → `evRd` → `kvPtrFixed` (the member's
  store invariant).

What each claims at the post: **nothing about any event**. The lock invariant at construction holds an empty map
(`NewWatchFromWatchClient`: `streams: make(map…)`; `newClient` adds no stream before returning), so `[∗map]` is empty and no
`wgsGuard` instance is asserted; and even where present, `watchSrvFacts` occurs in the guard's antecedent (a stronger
`evIs` makes it harder to open, never easier) and in `isWGS` only for streams a later proved `Watch` puts there (with
`isClientWatcher V w`, i.e. the facts, supplied by its caller). The claim the post makes is "a mutex whose invariant is
`watcherMu V w callSl`", true of the initial empty map for any definition of `evIs`. Corroboration: `clientv3.New.spec`
(`Spec/go_etcd_io/etcd/client/v3/New.lean`) has the same `isNewClient cl eps V` (∀ V) in its post and is a theorem
(`Proof/go_etcd_io/etcd/client/v3/New.lean` from `newClient.wp_proof`, linked in `client/v3/Link.lean:876`, no sorry/axiom of
newClient in `etc/tcb-baseline.txt`); the dist axiom differs only in the auth half (`servedBy`/`passwordChecked`), which
reaches none of D-W's definitions.

## (2) Are the wire claims true of the real client? (Go evidence)

Even though the post does not assert them, the claims D-W put behind the guard (what a later `Recv` gives) were tested
end to end: `s11rn/watchdec/watch_test.go` (own module, replaces to the pinned fork; embedded etcd at the pin, auth
enabled with root + user `alice` (role rw on `k/`), then `clientv3.New{Username: alice, Password: …, WithNoProxy}` —
the axiom's call — two watchers (one `WithPrevKV`) on one stream, 600 puts with values up to 60 KB (grpc buffer reuse)).
Checks on every delivered event: `GetUnknown()` empty for `Event`, `Kv`, `PrevKv`; no event or `KeyValue` pointer delivered
twice (also across the two watchers); no two key/value byte arrays overlap; every event's fields and bytes re-checked
unchanged after a second round of 600 puts (no aliasing of grpc's freed buffer: grpc's `codecV2.Unmarshal` frees the buffer
after `proto.Unmarshal`, which copies bytes); 4 goroutines `proto.Marshal`/`proto.Size`/read the delivered events while the
client keeps receiving. Results: `norace.out` PASS (600 events, 883 key-values, 1766 byte arrays); `race.out`: `-race
-count=3` PASS, no DATA RACE (so the client writes no delivered event's field after delivery). Code reading agrees:
`client/v3/watch.go` only reads events (`:880-882`) and appends to `cur.Events` only when merging fragments (`:598-602`),
which the client never requests (`createOf … fragment := false`); `Kv` presence is preserved on the wire (a set message field
is encoded even when empty).

Remark (not this axiom's post): on the server side `kvPtrFixed`'s `uf = []` for events built from the backend
(`kvsToEvents` unmarshals `KeyValue`s from bbolt) holds only if the db was written by this etcd (no unknown fields
stored); a db written by a newer etcd with extra `KeyValue` fields would carry them. That is the member's store
invariant's business (proved code over the backend model), named here for whoever reviews the server-side D-W restatement.

## (3) The rest of the axiom: attacks tried

- Empty password with a user name (Go: `newClient` sets `c.Username` only if both non-empty, `getToken` then skips
  `Authenticate`, so New succeeds with no server contact while the post claims `passwordChecked`): excluded by the premise
  `principalOf cfg = some cfg.Username'` (`principalOf` is `none` when the password is empty, `AuthViewDist.lean:87`).
- `clientEndpointsAt cl eps` (↦□) vs `autoSync`'s `SetEndpoints`: excluded by `clientCfgOk`'s `AutoSyncInterval' = 0`.
- `clientF cl "cfg" ↦□ cfg`: `newClient` stores `*cfg` (a copy of New's argument) and never writes `c.cfg` afterwards
  (`client.go`: all other uses are reads).
- Token vs user/password (`ErrMutuallyExclusiveCfg`): excluded by `cfg.Token' = []`; `RejectOldCluster` excluded.
- `isNewClient` for every `V` (V free in the triple): the proved in-process `New.spec` gives the same; the watcher part is
  V-independent at construction (empty map).
- The auth half (`servedBy`, `passwordChecked`/`enabledVerdict`) was not re-attacked beyond the above: `ErrAuthNotEnabled`
  (AO3) taken as known per the brief; `f7-rerev-a.md` reviewed the rest.
Not tried: the grpc-level transport claims under `etcdWatchConn`/`clientKVAt` (changed since `6d9d9fd662` by #81 group D:
resolver state, `etcdWatchConn`), but these are also in the proved `New.spec`'s post.

## Rule slips
None.
