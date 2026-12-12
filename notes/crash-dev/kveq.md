# kveq phase 1: is B3 (`P.kvEq_apply`) true? (2026-12-11)

Branch `kveq/2026-12-11` (worktree `/shared/etcd-grove-wt/kveq`, off `d4-skel/2026-12-11` @ `19427f2520`).
Go read at the etcd fork `ffcd2bf6e` (the skeleton's line numbers; mvcc/apply are unchanged at the pin `8b012706e`).
Go tests: `issues/etcd-restore-scheduled-compact-zero/compact_zero_txn_diverge_test.go` (counterexample 2) and, for
counterexample 1 (not an etcd bug, a test of the model), `TestKvEqNeedsCompactRev` (in the kveq HANDOFF), go1.27.3.

## Verdict

**As K1's docstrings define ≈, B3 is FALSE.** `Params.KV` is documented as "**not** the meta bucket" and design §2's
I-L as "ignoring the meta keys"; (a) "compaction freedom" then cannot see the compaction revision, which lives in the
meta bucket (`scheduledCompactRev`, `finishedCompactRev`, `schema/bucket.go`) and which apply reads.

**With the compaction revision in KV, B3 is TRUE as a law of the model, but the real apply is a function of the
durable view only under the `1 ≤ r` Compact premise** (or the fork taking `issues/etcd-restore-scheduled-compact-zero/fix.patch`):
without it, a crash inside `Compact(0)` makes two members' **data** diverge (counterexample 2, a strengthening of a
known issue that said "no member's data differs").

The weakest correction that serves K1/K2 is not a different ≈ on bucket images but a different `KV`: the
log-derived abstract state the existing proof already uses (`kvModel γk A`, `crevOf γk A`, leases, auth), with
**`kvEq := Eq`**, and compaction freedom moved into the realization relation (`∃ u, mvccImage D (kvModel A) (crevOf A) u`,
`Spec/.../mvcc/EtcdBackend.lean:59`, which already has it). Then B2, B3, B5, B6 are one-liners and B4 is B1's
`applyE kv e = kv` for no-write entries; the substance of B3 is K2's "the real apply realizes `applyE`", which the
live proof (`dbImageOn`, `ImageOn.lean:60`) already proves, plus the restore law (`store__restore`), which already
takes the `1 ≤ r` premise for exactly counterexample 2's corner.

## Counterexample 1: ≈ ignoring the compaction revision is not a congruence (no crash needed)

Two images, both reachable, with **byte-identical Key buckets** and every other non-meta bucket equal:

- A: `Put a` (rev 2), `Put b` (rev 3), `Compact(3)` finished. Compaction at 3 keeps `a@2`, `b@3` (each key's latest
  revision ≤ 3): it deletes nothing. Meta: scheduled = finished = 3.
- B: `Put a`, `Put b`, no compaction. Meta: no compaction keys.

Entry: `Txn{Success: [Range{Key: a, Revision: 2}, Put{c, v}]}` (no compares: the success branch).

- `txn/txn.go:54` `checkTxn` → `txn/range.go:177-187` `checkRange`: `req.Revision (2) < rv.FirstRev()`, and
  `FirstRev` is `compactMainRev` (`mvcc/kvstore_txn.go:61,66`): A returns `ErrCompacted` before any write (`txn.go:55-57`);
  B: `2 ≥ -1`, the txn runs and writes `c@4`.
- Result: A's Key bucket has no `c`, B's has `c@4`. Any ≈ that lets Range at the current revision tell keys apart
  separates them, so `kvEq A B` but `¬ kvEq (applyE A e) (applyE B e)`.

Test `TestKvEqNeedsCompactRev` (passes, i.e. shows it): "compacted at 3: err=mvcc: required revision has been
compacted, c written=false; not compacted: err=<nil>, c written=true", with the two Key buckets asserted equal
before the entry.

Other readers of the compaction revision in apply: `Compact` itself (`kvstore.go:197-208` `updateCompactRev`:
`rev <= compactMainRev` → `ErrCompacted`, nothing written; `rev > currentRev` → `ErrFutureRev`), and every Range op
in a Txn (`kvstore_txn.go:81`). `currentRev` after a restore also reads the scheduled revision (`kvstore.go:383-386`,
#17780's fix), so it is part of what ≈ must keep too (it is a function of the Key bucket and cs: see below).

## Counterexample 2: the durable view does not determine apply at `Compact(0)` (a real etcd divergence)

`kvstore.go:197-221`: on a never-compacted store (`compactMainRev = -1`) `Compact(0)` is accepted, sets
`compactMainRev = 0` in memory, persists scheduled = 0 and `ForceCommit`s (`:213-216`); the finished record is
written by the async job (`kvstore_compaction.go:68-70`) and committed by a later commit (up to the 100 ms batch
interval). A crash in that window leaves durable {scheduled = 0, no finished}. `restore` (`kvstore.go:327-336,
389-391, 410`) then keeps `compactMainRev = -1` (no finished record) and treats scheduled `0` as "none": no resume.

So the same durable view yields `compactMainRev = 0` on a member that did not crash and `-1` on the restarted one.
Entry `Txn{Success: [Range{Key: a, Revision: -1}, Put{c, v}]}` (the API accepts a negative revision:
`api/v3rpc/key.go:153-167` `checkRangeRequest` checks none): on the live member `-1 < 0` → `ErrCompacted`, nothing
written; on the restarted one `-1 < -1` is false, then `rangeKeys` reads the current revision (`kvstore_txn.go:78-80`)
and the Put lands. The members' Key buckets differ.

Test `TestCompactZeroCrashDataDiverges` **fails at the pin** ("member A: err=…compacted, c written=false; restarted
member B: err=<nil>, c written=true"), and **passes with `issues/etcd-restore-scheduled-compact-zero/fix.patch`**.
It builds the crash state by hand (scheduled = 0 committed without finished); the issue's e2e test reaches that state
with a real crash at `compactBeforeSetFinishedCompact`.

This is `issues/etcd-restore-scheduled-compact-zero.md`, whose impact section said "no member's data differs" and
"Range and Watch are not affected": both false for a negative Range revision inside a write Txn. Updated in this
branch (impact, notes, and the unit test added).

For K1: no `applyE : KV → Ent → KV` can be faithful to both members (same view, different effect), whatever ≈ is,
because K1's restart sets `view := D.kv` (`Node.lean:167`) and E1 forces {sched 0, no finished} ≈ {sched 0,
finished 0} (the job's last batch moves between them). The way out is the existing premise:
`EtcdServer__Compact.spec`'s M2 scope restriction `1 ≤ r` (`Spec/.../etcdserver/EtcdServer__Compact.lean:78-91`),
which K2 must carry as a cluster-log fact "no committed `Compaction` entry has `Revision = 0`" (the restore law
`store__restore` already needs it: the issue's "Proof" section), or the fork takes `fix.patch` (cleanest: no premise).
`Compact(r < 0)` is harmless: `compactMainRev ≥ -1` always, so `r ≤ compactMainRev` and every store refuses it
(`ErrCompacted`, nothing written).

## Candidates checked and found harmless for the KV (not for results)

- **Txn compares** (`txn.go:241-336`): read the latest revision (`rv.Range(..., rev 0)`): compaction keeps each key's
  latest revision ≤ cs and everything above, with `Version`/`CreateRevision`/`ModRevision` stored in the value.
- **Put/Delete with `PrevKv`/`IgnoreValue`/`IgnoreLease`**, **version and create revision of the next put**: from the
  index's latest generation; restored from the stored values (`keyIndex.restore` takes `created`, `ver` from the first
  revision seen), the same for a compacted or uncompacted bucket.
- **Partial compaction + restore**: the batches delete in revision order (`kvstore_compaction.go:56-90`); a tombstone
  whose put was already deleted is skipped by `restoreIntoIndex`; `keyToLease` ends at each key's latest revision; the
  resumed job finishes the rest. etcd relies on this (#17780).
- **Lease side effects**: Grant/Revoke/Checkpoint/Attach read lease **existence** only; but the lease bucket's TTL is
  `max(ttl, minLeaseTTL)` (`lease/lessor.go:301-302`, persisted `:312`), and `minLeaseTTL` is a member's configuration
  (election ticks), re-bumped in memory at restore (`:817-818`) and re-persisted by a later checkpoint (`persistTo`).
  So the lease bucket is a function of the log only with a uniform `minLeaseTTL` across members and generations, or
  with ≈ (or the KV) blind to the granted TTL. The existing proof relates lease ids only (`notes/lease-expiry-plan.md:289`).
  **Design §2 should add this premise next to `shouldPersistCheckpoints`'s**, or the KV should drop the TTL field.
- **Auth**: apply reads the auth buckets (enabled, revision, users, roles) through the in-memory mirror rebuilt from
  them. Passwords are hashed before proposing (`v3_server.go:893-897`); `selectPassword`'s in-apply bcrypt
  (`auth/store.go:420-424`, random salt) only runs for entries proposed by etcd < 3.5: premise "every entry was proposed
  by this version" (already implicit in the deployment).
- **Quota / capped / corrupt appliers**: `quotaApplierV3` (`apply/quota.go:36-52`) applies the Put/Txn/LeaseGrant and
  then returns `ErrNoSpace` when `be.Size()` (the physical file) is over quota: the **result** depends on physical size,
  which ≈ cannot see and which differs between members anyway; the KV does not. The capped/corrupt appliers depend on the
  alarm bucket (in KV).
- **`skipRangeExecution`**, `TxnModeWriteWithSharedBuffer`: results/read mode only.

So **results** are not a function of the ≈ class (quota), but nothing in K1 consumes results: `kvEq_apply` is about
`KV` only (consumers: `Img_apply`, `Img_noop` in `Model/Base.lean`; `replayN_img` in `Model/Recover.lean:57-73`;
`Node.lean:664` via `Img_apply`).

## The corrected statement

`kvEq_apply`'s form needs no change. What must change is what `KV`/`kvEq` mean (B1's choice, and the docstrings):

**(A), recommended: `KV` is the log-derived abstract state, `kvEq := Eq`.** `KV` holds what the existing image
certificate is written over: the mvcc history `kvModel γk A`, the compaction revision `crevOf γk A`
(`InvRequest.lean:1800`), the lease ids (`kvLeases`), auth (`kvAuth`), the claim key, membership. Compaction freedom is
in the realization, `∃ u, mvccImage D (kvModel A) (crevOf A) u` (`EtcdBackend.lean:59`: the Key bucket is `L`
compacted anywhere between finished and scheduled), not in ≈. Then:

| row | law | with (A) |
| --- | --- | --- |
| B2 | ≈ an equivalence | `Eq` |
| B3 | `kvEq_apply` | `congrArg` |
| B5 | `compactStep_eq` | `compactStep := Eq` (a batch moves `D` and `u`, not `(L, c)`: K2's `mvccImage` compaction law) |
| B6 | `createMeta_eq` | `createMeta := id` (meta bucket only, outside `KV`) |
| B4 | `sessions_zero` | B1's `applyE kv e = kv` for every entry with `sessions e = 0` (empty data, read-only requests) |
| — | `preKV_eq` | `preKV := (· = kv0)` |

and the real content of B3 becomes K2's realization of `Node.applyNew`: the real apply on a backend realizing `kv`
realizes `applyE kv e`. Live, that is what `dbImageOn` is preserved by today; after a restart it needs `store__restore`
to give a store at `(L, c)` from any `mvccImage D L c u`, which holds under the `1 ≤ r` premise (counterexample 2).

**(B), if ≈ must stay on bucket images**: `KV` = the Key bucket's raw revisions, the compaction revision
`cs = max(finished?, scheduled?)` (restore's `compactMainRev` under `1 ≤ r`), and the other non-meta buckets (lease TTL
excluded or premised); `a ≈ b` iff equal `cs`, equal other buckets, and equal Key buckets after full compaction at
`cs` (the normal form). Equivalence: by the normal form. B5: a batch at `c ≤ cs` deletes only revisions not kept at
`c`, hence not kept at `cs`. B6: meta only. B3: true, but proving it means a pure model of the whole apply over raw
buckets (Txn, compares, nested txns, leases, auth), the 800-2000 lines of the map, duplicating what the mvcc proof
already proves over `mvccImage`. Not recommended.

Either way, **docstring/design changes** (not Param statement changes): `Params.KV`'s "not the meta bucket" →
"not the meta bucket's index keys; the compaction revision is part of the KV state"; design §2 I-L "ignoring the meta
keys" → "ignoring the meta keys but the compaction revisions"; risk 5 of obligations.md resolved by (A); a new K2
premise row "no committed `Compaction` at revision 0" (or `fix.patch` on the fork); a deployment premise for
`minLeaseTTL` (or a TTL-blind lease KV). None is made yet: reported to the coordinator first.

## B1 (2026-12-11): `skel/KVImg.lean`

Option (A) approved by the coordinator. `KV` = `KVImg`: auth, the mvcc log's **current** state (`stateAfter`) and
revision (its length), the **live lease ids** (a set), the compaction revision, the lease-primary claim. Not the mvcc
history `kvModel`: with it, `αd` (`dataOf`, a function of the backend's bytes) could not exist, since compaction
drops history the bytes do not keep. The server fold's step factors through this projection (`kvEntryOn_proj`:
`backendLog` reads `stateAfter`, the length and the table's id membership only); `applyKV` is the fold's step at a
representative, `img_kvImg` says K1's `img` is the projection of the fold over raft entries (`foldLE`, masked at the
claim), `kvImg_sessions_zero` is B4, `skelPR ch s0 Conf Md confAt` the `Params` (≈ = Eq by `Params.ofEq`). Axioms:
`propext`, `Classical.choice`, `Quot.sound` only. `PendingE` (E's then-pending items, removed after E's rulings, below) was
assumed nowhere. Bridge (done): `img_kvFold`, K1's `img` of the server's log (`A.map toLE`) is
`kvImgOf (kvFold γk A) (crevOf γk A) (kvClaim γk A)` at `γk.c0 = 0` and positive indices. Left: `Conf`/`confAt`, and
rewiring the skeleton from `skelP` to `skelPR` (`dataOf` reading the buckets: B8/K2).

## Scope assumptions of the theorem that B1 inherits (named; carry to E)

**S-R0, no Range at an explicit revision inside a committed write Txn** (a scope limit to lift later; E, #92). This is where counterexample 1 lives: a
`Range` at a revision below the compaction revision fails the whole write txn (`txn/range.go` `checkRange`), so the
apply's write depends on the compaction revision, not only on the current state. The server fold (and so `KVImg`'s
step) does not model that refusal: `backendLog`'s txn arm checks only `PathsIgnOk`/`PathsLeaseOk`
(`KVModelDefs.lean:469-477`). Where the existing proof discharges it: the KV invariant keeps the committed log plain,
`kvInv`'s `plainLogOn γk.lm L` (`KVAuthModel.lean:854-858`), whose txn arms (`plainReqL` → `txnPlainL` → `txnLeased`,
`KVModelDefs.lean:223`; `plainCover` → `txnPlainK`) all require every `get` at revision 0 (`opLeased`/`opPlainK`/
`opPlain`, `txn/TxnRun.lean:544, 625-640, 722`), and entries enter `L` only through the verified proposers'
`reqPropOk` (`InvRequest.lean`), which require them plain. So it is a scope restriction on the clients of the verified
deployment (what the proposers accept), not on etcd's API, which accepts any revision.

**S-CH, a fixed apply chain** (a scope limit to lift later; E, #92). The fold uses one chain `γk.ch0`, and `kvInv` pins it to
`apply.alarmChain true false false` (`KVAuthModel.lean:858`): no `NOSPACE`/`CORRUPT` alarm is ever active. The
same restriction, same place.

**S-C0, no committed `Compaction` at revision 0**: `compactPropOk`'s `1 ≤ sint.Z r` (`KVModelDefs.lean:172-174`),
in `plainLogOn`'s disjunction; the fork's `fix.patch` would remove the need (E's ruling pending, #92; B1 names it
a premise nowhere; E ruled for the fix, below).
**Decided (D72, 2026-12-12, ledger of that date):** at the pinned etcd (`8b012706e4ed`, without `fix.patch`)
`Compact(0)` really diverges (counterexample 2), so S-C0 stays, as a precondition every caller discharges
(`RunCompact`: a put's revision minus one, `≥ 1`; the auto-compactor: `0 < r`, and absent from theorem A's class),
kept by `kvInv`'s `plainLogOn` in every phase. It is no premise of theorem A and gets no phase flag. Lifting it is
the pin bump below (`compact0-lift`), a separate decision.

**S-AU, the deployment never commits admin (auth) requests** (a scope limit to lift later; E, #92, 2026-12-11).
Theorem A's class is auth off (`d.cfg.auth = false`); the m5a off permits propose only plain requests, compactions,
grants and revocations, and `kvInv` carries `γk.au = false → noAdminAbove γk.c0 L`, so no user, role or `AuthEnable`
entry commits and the auth buckets stay at the start state (`kvAuth_noAdmin`). It is why the crash image's auth row is
`authBucketsAt srvAuthSt0`. Real etcd accepts `UserAdd`/`RoleAdd` with auth disabled (how `root` is set up before
`AuthEnable`), so this restricts the clients, not etcd. Lifting it: b1 (the image's auth row tracks `kvAuth γk L`)
after M1; b2 (an auth-on theorem A) its own milestone after M2 (`notes/crash-dev/kveq-auth-row.md`).

## B8 (2026-12-11): `αd` over the real image (`skel/MapsR.lean`)

K1's datum is `KVD := KVImg × Prop`: the log-derived state and the pre-`Create` flag (`bkPreImageU`, I-F/D3-13, which
K1's `preKV` must carry to `bootstrapBackend`'s spec and no entry reads). ≈ compares the `KVImg` part only
(`Params.ofProj` in `Model/EqKV.lean`, `π = Prod.fst`; `Params.ofEq` is `π = id`); `preKV kv := kv.2 ∧ kv.1 = start`.
`skelPR` now uses it (`img_kvImg`/`img_kvFold` state the image's `.1`). No edit to `Params` or `DataAbs`.

`dataOfR confOf D = ⟨metaIdx D, (kvOfData D, bkPreImageU D), confOf D⟩`; `kvOfData D` is the start state on a
pre-`Create` backend, else the `KVImg` that `kvImgIn D` decodes (auth buckets `authBucketsAt`; `Key` bucket and
compaction records `snap.imageOk D L crev u` with `st = stateAfter L`, `rev = |L|`; lease ids = keys of the `lease`
bucket; claim = `claimNum` of meta's `leasePrimaryClaim`), by `Classical.choose`. `confOf` is a parameter (as
`confAt`). Laws proved: `dataAOfR_fresh` (rfl), `dataAOfR_removed`, `dataAOfR_openStep`, `preCreate_dataOfR_empty`,
`preCreate_dataOfR(_of)`, `bootStage_dataOfR_empty`, `durOut_dataAOfR`, `kvOfData_pre`, `kvOfData_in`.

Left (assumed nowhere): `kvImgIn` functional (needed for `Img C (dataOfR D)` from the image certificate:
`snap.imageOk` may admit several logs `L` for one bucket; their `stateAfter`/length must agree, and `authBucketsAre`
must determine the auth state), and `kvImgIn D (kvImgOf (kvFold γk A) …)` from `bkImg`'s rows (`mvccImage`,
`imageRestAt`, the claim row). MapsLaws' A1-A8 over `skelPR` (a `skelK` with `P := skelPB`) not yet ported.

B8 step 2 (2026-12-11): `bkImg_kvImgIn`: a backend image `bkImg γ ρ i A D m` gives `kvImgIn D (kvImgOf (srvAuthSt0,
kvModel A, kvLeases (pre ++ A)) (crevOf A) (kvClaim (pre ++ A)))`. The lease row through `dget_lease_of_restAtNAL`
(`restModel_lease`, `restLeasesWith_leaseKey`, `leaseKey_inj` from `u64Le_inj`), both arms of the rest row (the index-0
arm's extra `alarm` bucket touches neither auth nor lease); the mvcc row through mvcc's new law `mvccImage_ok`
(`Api/ImageReach.lean`, the predicate's pure part). Two gaps to `kvFold γk A`'s image, for step 3: the auth state is
`srvAuthSt0` (`kvAuth γk A` only under `noAdminAbove`: bkImg's auth row is the start's), and the lease table and claim are
`pre ++ A`'s while the KV model is `A`'s (equal to `kvFold`'s only when `pre`'s fold is the start's).
Both are closed at theorem A's names by `bkImg_kvImgIn_fold` (`pre = []` at every crash producer; the auth gap by
`noAdminAbove`, S-AU; `notes/crash-dev/kveq-auth-row.md`).

B8 step 3 (2026-12-11): `skel/MapsLawsR.lean`, `skelKR cl confOf` (`skelK` at `skelPB`, `αw := walOfR`, `αd := dataAOfR
confOf`) and K3 rows A1-A8 at it (`skelKR_ifFirst`, `skelKR_IF_crashU/crashR/createMOk/removed/discard/open/preImage`),
with the `_iff`/`_of` lemmas. One difference from milestone 1: `skelKR_dataCrashP_of` takes a boot stage in K1's
terms (`bootStage (skelPB …) (dataOfR confOf D0)`: index 0 and the start state up to ≈), not only index 0, since
the image is no longer `Unit`; D6's caller has to supply it.

B8's ConfState (2026-12-11): `skelPB Conf confAt` and `dataOfR confOf` take the ConfState as parameters, so raftcrash's
`skel/MemConf.lean` (`raftcrash/2026-12-11` @ d581619c4a) plugs in unchanged once both land: `skelPB MemConf
(memConfAt boot)` and `dataOfR memConfOf` (`confAt` = the membership `cl.Recover` reads back after the prefix).
Not merged here, to keep the two branches landing independently.

## E's rulings (#92, 2026-12-11) and what they settled

- **Compact(0):** the fork takes `issues/etcd-restore-scheduled-compact-zero/fix.patch` (pin bump via Frans/03). Until
  it lands, S-C0 stays the interim scope (`compactPropOk`'s `1 ≤ r`). `PendingE` removed from `KVImg.lean`.
- **`minLeaseTTL`: no Lean premise; fixed by the Go deployment.** Every dist member's `config.ServerConfig` is the
  one literal `serverConfig` (`examples/etcd/dist/server/server.go:155`: `TickMs: 100`, `ElectionTicks: 10`), from
  which etcd derives `MinLeaseTTL = ceil(1.5 s) = 2` (`server/etcdserver/server.go:340-345` at the fork pin);
  `CheckpointPersist` is `features.NewDefaultServerFeatureGate`'s default, also uniform. Lean's
  `shouldPersistCheckpoints.spec` returns an arbitrary boolean, and the lessor proofs take `minLeaseTTL` as an
  arbitrary field; `KVImg` reads lease ids only, so nothing depends on either.
- **Legacy plain-password entries: no premise needed.** `AuthState` keeps no password; `userChangePasswordF`'s outcome
  depends only on `selectPwOk` (deterministic: at most 72 bytes, or valid base64); `kvImgIn` decodes `au` through
  `authBucketsAt`, which quantifies over the stored record, password included, so members whose bcrypt salts differ
  decode to the same `KVImg`. Known looseness, harmless for theorem A: `adminKindOk`'s `.authUserChangePassword` arm
  is `True` (`apply/Chain.lean:484`), weaker than the verified proposer (`v3_server.go:916-924` hashes and clears
  `Password`); its `UserAdd` arm does carry `pwSure`.
- **S-R0, S-CH, S-AU (and raftcrash's S-DG, `notes/crash-dev/scope-S-DG.md`): scope limits to lift later** (not
  permanent), stated in theorem A's header prose (`crash/EtcdBootCOff.lean`) as what the deployment's clients do.
- **Injectivity of `kvEncode`, `userEncode`, `roleEncode`: trust-boundary axioms** beside the opaque encodings (none
  follows from the existing round-trip specs: see the axioms' docstrings and `notes/axiom-review/encode-injective.md`);
  this reverses auth-schema-srv A6's "no injectivity of `userEncode`, ever" (to Frans via 03, one item with the pin).

## Open follow-up: `Compact(0)` at the client layer (2026-12-11)

`compact0-lift/2026-12-11` (on `pin-compact-zero/2026-12-11`) lifts S-C0 at the server and the store: the committed
log, `compactPropOk`, `EtcdServer.Compact.spec` and the mvcc API admit a compaction at revision `0`. The client layer
keeps `1 ≤ rev`: `kv.Compact.spec` (`Spec/go_etcd_io/etcd/client/v3/kv__Compact.lean`), `etcdCompactSpec` (v3rpc's
handler contract), and the dist and k8s compaction clients (`CompactWorkDefs`, `CompactCallsDist`, k8s `etcd3/Compact`).
A client's `Compact(0)` RPC stays outside the client-level theorems until those specs drop it. To do after Frans rules on
the #92 bundle (the pin, the injectivity axioms, and the lift's claim-more rows).
