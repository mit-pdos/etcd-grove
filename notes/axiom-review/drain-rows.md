# The axiom rows moved by the drain (#102 item 6, 2026-12-27)

The change: a stop of the server waits for the requests that read the store or the backend (`EtcdServer.attach`, `Attach`,
`StopServing`), and the auth store answers `ErrStopped` once it is closed. Fork commit `804bb1cccf11`, on lean's
`d927d559c`; approved by Upamanyu as `3330f4dc6` (#102 8141354487; "Rebased" below). File:line below are of that commit, under `server/`. Compared: `d4-drain/2026-12-27` with lean
`9f96125a3c2` merged, against lean `9f96125a3c2`, both built in full; lean's own check matches its baseline.

**Approved by coordinator-E** (#102 8128751534, 2026-12-27), to land with the fork change. It replaces the note on the read gate (`read-gate-rows.md`, reviewed in #102 7980873398, 8030638856), whose
design is gone.

**Result.** No axiom added or removed, no `sorry`, and no axiom's own text changed. The same 16 rows move as with the read gate. 119
definitions are behind them. 102 have the text already reviewed for the read gate, have lean's own text, or are gone. The other 17 are program text
(cause B): function bodies and the `TypeAssumptions` classes that name them. Every definition of the gate is gone.

| Rows | Claims, against lean |
|---|---|
| `monitorStorageVersion`, `monitorClusterVersions` | **more** (auth predicates, at `-`) |
| `leaseTimeToLive.implOk`, `.implOk_peerProto` | **more** (auth predicates, apply contracts, the store handle at one `+`), less elsewhere |
| `AuthInfoFromTLS` | **more** (the `beMu` invariant) |
| the other eleven | less (cause A) |

"Less" and "more" leave cause B out, which is neither. Signs: `+`, a weaker definition makes the axiom claim less; `-` (a precondition), a
weaker definition makes it claim more. They come from signed walks of the 16 statements on this tree (invariants as is, and at both signs).
Against the walks reviewed for the gate they differ only in the gate's definitions, now absent, and in the package-init instances of
`cmp`, `slices` and `net`, which lean changed since.

## The causes: old and new text

**A. auth's initialization includes `etcdserver/errors`'** (all 16 rows, at `-` only: less). `isPkgInit auth` also gives `errorsInit` (the
error variables are set, to distinct messages). True: `auth/store.go` imports the package, and auth's initializer is proved with it.

**B. The program text** (all rows but `genTokenPrefix`). It occurs only in the `Assumptions` classes, which say that the function table
holds this translation. New text since the review of the gate: `EtcdServer.{attach,Attach,StopServing,storageVersion}` and
`hashKVHandler.hashByRev` (new functions), `EtcdServer.{Compact,GoAttach,StorageVersion,start}`, `NewServer`, `v3rpc.Server`,
`hashKVHandler.ServeHTTP`, `serverVersionAdapter.GetStorageVersion` (changed). No axiomatized function's own Go changed. Only
`monitorStorageVersion` calls a changed one.

**C. The auth predicates** (the five "more" rows).

| Definition | lean | here |
|---|---|---|
| a permission check's answer | `authApplyErrIs err ∗ V` | `authCheckOut M V err := applyErrIs err ∗ ((authErrVarIs err ∗ V) ∨ authStopped M err)`: weaker |
| `authStopped M err` | none | `err` is `errors.ErrStopped`, and `authShutM M ∗ enabledVerdict M true ∗ authCurInvM M` |
| `curInv γa`, last conjunct | `authCur γc (curFrac K n) ∨ (authBkCur γa ½ γc ∗ (ownToks γa.rdt K ∨ authHistOff γa) ∗ ⌜n = 0⌝)` | `(authCur γc (curFrac K n) ∗ authOpenAt γa ½) ∨ (authBkCur γa ½ γc ∗ (ownToks γa.rdt K ∨ authShut γa) ∗ ⌜n = 0⌝)` |
| `beCurM (.on γa) q γc` | `authBkCur γa (q/4) γc ∗ authCurInv γa` | the same, `∗ authOpenAt γa (q/2)` |
| `beP st R M q` | `∃ be γc, be-field ∗ beOkM be R M γc ∗ beCurM M q γc` | `∃ be c, be-field ∗ closed-field ↦ c ∗ if c then authShutM M ∗ authCurInvM M else ∃ γc, beOkM be R M γc ∗ beCurM M q γc` |

`authOpenAt γa q` is a share of the store being open, `authShut γa` that it is closed for good (a new ghost name `AuthNames.cl`).
Go: `Close` sets `closed` under `beMu` (`auth/store.go:330`), and `lockedReadTx` (`:964`) then fails with `ErrStopped`.

**E. The KV methods' contracts** (`apply.applierTriples`; the two `leaseTimeToLive` rows, both signs). Each method borrows `applyTokC E γc := applyTok E ∗
auth.authWHeldM E.authMode γc` in place of `applyTok E`: with auth on, also the store's write token, given back. So a request being
applied never finds the auth store closed.

**F. The store's handle `isMvcc`** (the same two rows, both signs). It also gives the pool of `Rev` slots, `revkPool`: stronger. `New` and `NewStore`
are proved to give it.

**No change in meaning:** `auth.revCur` and `mvcc.lockedIs` (a compiler-made auxiliary renamed).

## `EtcdServer.monitorStorageVersion.implOk`

- **Text unchanged**, `srvSVRes` included. (The gate's version of this branch had put a gate slot in it. It is lean's text again.)
- **The Go it runs is lean's, under another name.** The loop (`etcdserver/server.go:2310`) reads the version through `GetStorageVersion`
  (`adapters.go:72`), which now calls `storageVersion` (`server.go:2273`). That is the old body of `StorageVersion`, unchanged.
  The exported `StorageVersion` (`:2262`) attaches first, for the HTTP handlers. The loop does not call it.
- **What moves the row:** causes A, B and C. C comes through `isServerReqM`, at `-`: the loop is claimed safe also on a server whose auth
  checks may answer `ErrStopped`. It calls no auth check.
- **It depends on `GoAttach`, as on lean.** `Start` runs it with `s.GoAttach` (`:553`), and `run` waits (`s.wg.Wait()`, `:848`) before
  `Cleanup` (`:854`) closes the backend (`:983`). `GoAttach` (`:2489`) now takes its place in the wait group through `attach` (`drain.go:25`): the same
  lock, select and `Add`.
- **Not settled here:** whether the row is true for the reasons recorded before (`errwhy-etcdserver-axioms.md`, #102 7964333324). This
  change adds no new way for it to be false.

## `EtcdServer.monitorClusterVersions.implOk`

Cause C at `-` only: the claim must hold also when `IsAdminPermitted` may answer `ErrStopped`. The loop (`server.go:2287`) attaches
`updateClusterVersionV3` (`:2378`), which proposes a request and never calls `IsAdminPermitted`. And the auth store is not closed while they run: both are under
`GoAttach`, and `authStore.Close` (`:979`) comes after `s.wg.Wait()` (`:848`).

## `EtcdServer.leaseTimeToLive.implOk`, `.implOk_peerProto`

The body (`etcdserver/v3_server.go:642`) calls no auth check and applies nothing, so it uses neither the weaker checks (`-`) nor the
apply contracts (E), and it does not need to supply a store handle (F). The permission checks are in its caller. It reads the lessor's memory, not
the backend.

## `auth.authStore.AuthInfoFromTLS.implOk`

Only through `authInv`'s `beP`, at both signs: who takes `beMu` receives it and owes it back. The body (`auth/store.go:1051`) takes no `beMu` and reads
neither `be` nor `closed`.

## The rows that claim less

Causes A and B only. `redactToken`, `newTokenProviderJWT` and `genTokenPrefix` touch no store. The four `bootstrap` rows (`etcdserver/bootstrap.go:52`) run
before there is a server or an auth store. `NewBackendQuota`, `WarnOf*` and `logUnaryRequestStats` (`api/v3rpc/interceptor.go:91`) format and log.

## Definitions that change and are behind no axiom

- **`rangeIndexWhy`** (`etcdserver/ReadIndexOnly.lean`), why a read answered from the index failed. Old: `□ (⌜rangeFromIndex o⌝ → rangeWhy … ∨ (⌜o is
  linearizable⌝ ∗ readErrIs err))`. New: one more disjunct, `∨ auth.authStopped M err`. Weaker, and only in proved posts, so what is proved of a refused
  read says less: with auth on, the reason may also be a closed auth store. Not with auth off (`v3rpc.readOff_authStopped`). Go: `lockedReadTx`.
- No file of `TrustedCode/` or `GooseLang/` changes.
- **No claim about grpc's `Stop` is added.** `v3rpc.Server` gives `grpcServer.Stop` to `StopServing`, whose goroutine calls it only once
  `s.stopping` is closed. The proof of a member that serves gRPC gives its stop right up (`goNeverStops`), which excludes that.
  In the deployment a member either stops before it serves gRPC or never stops (`examples/etcd/dist/server/server.go`, `MainLogger`).

## Coverage: which half of the drain a proved stop exercises

A stop is proved only for a member that does not serve gRPC (`goNeverStops`). So it exercises the HTTP half of the drain (`attach` in the
peer and health routes), and never the gRPC half: `StopServing(grpcServer.Stop)` with `grpc.WaitForHandlers(true)`. That half is covered by the
fork's Go tests only. This is a limit of coverage, not a trusted claim (coordinator-E, #102 8128751534).

## Fingerprints

From `etc/tcb-report.py --check`. Baselines and collections (18 of 91 differ, each only by some of these rows) are not updated until the approvals.

| Axiom | lean `9f96125a3c2` | here |
|---|---|---|
| `EtcdServer.leaseTimeToLive.implOk` | 15401717083958409953 | 363140035614514003 |
| `EtcdServer.leaseTimeToLive.implOk_peerProto` | 12426336041352515901 | 11830745076544654439 |
| `EtcdServer.monitorClusterVersions.implOk` | 305010378853211729 | 679401516793111079 |
| `EtcdServer.monitorStorageVersion.implOk` | 3753937935595916839 | 2030170967411133169 |
| `auth.authStore.AuthInfoFromTLS.implOk` | 12184210051946296125 | 10419801582871345294 |
| `auth.newTokenProviderJWT.implOk` | 2693377466836169815 | 16435262198206455508 |
| `auth.redactToken.implOk` | 15866336239568335033 | 12886234244571901670 |
| `auth.tokenSimple.genTokenPrefix.implOk` | 6088039144004471357 | 6640285744449497501 |
| `bootstrap.wp_proofOne` | 804509623597578377 | 10367494599962270299 |
| `bootstrap.wp_proofRestart` | 5738356275405046797 | 13875059051435637823 |
| `bootstrap.wp_proofUnserved` | 11012649826046413620 | 16725404390918003254 |
| `bootstrap.wp_proof_dist` | 7503975244529813865 | 12145189555642677211 |
| `storage.NewBackendQuota.wp_proof` | 14121989952652035949 | 3242408678849595418 |
| `txn.WarnOfExpensiveRequest.implOk` | 10912646130515027750 | 4151099785181357981 |
| `txn.WarnOfFailedRequest.implOk` | 5669597626840837196 | 11241878546792216227 |
| `v3rpc.logUnaryRequestStats.implOk` | 10420815088678538878 | 10227155560222104297 |

## Rebased (2026-12-28, `d4-stop-land/2026-12-28`)

The fork's three commits landed as `4c08a95ee`, `df997fdea` and `3330f4dc6` on the pin `3794a1f1f` (upamanyus/etcd#1, approved by
Upamanyu, #102 8141354487; `git range-diff`: the patches are unchanged). Seven of the 16 axioms are gone: the four of `bootstrap` and
`storage.NewBackendQuota.wp_proof`, `monitorClusterVersions`, `monitorStorageVersion` are theorems now. The other nine move, and no other
row does. Measured on both trees, built in full; the base is lean `8ef14dcf0f2` with start-up steps 17-21 merged. The definitions behind them have the
approved texts, but for the generated `TypeAssumptions` of `EtcdServer`, `hasherAdapter` and `serverVersionAdapter`, which gain lean's
`StopNotify` beside the stop's own methods.

| Axiom | base | here |
|---|---|---|
| `EtcdServer.leaseTimeToLive.implOk` | 9525998130094706182 | 11292208074407452626 |
| `EtcdServer.leaseTimeToLive.implOk_peerProto` | 18377950922065706630 | 14534731937462298114 |
| `auth.authStore.AuthInfoFromTLS.implOk` | 4276049153743541960 | 12650781605213286767 |
| `auth.newTokenProviderJWT.implOk` | 6521586731133165702 | 5552635907630938501 |
| `auth.redactToken.implOk` | 3136389827690514070 | 11167535129991155089 |
| `auth.tokenSimple.genTokenPrefix.implOk` | 15228969671988069921 | 4056305753796482069 |
| `txn.WarnOfExpensiveRequest.implOk` | 5365738678434796255 | 7884894595695493020 |
| `txn.WarnOfFailedRequest.implOk` | 165385373380757189 | 480839945734320458 |
| `v3rpc.logUnaryRequestStats.implOk` | 4363169862677629437 | 17004258117239585448 |

## What this does not settle

The arguments about the 16 functions are from reading the Go, not proved in Lean. Recheck a row if its body or the fork's text changes.
