# Lease timing, M6: the trust-base review packet for the landing

For Upamanyu (approval), then Frans (the trusted texts). #84 / #90. Branch `lease-s4lease-swap2-wip/2026-12-09`
at `ed4a625b7b`; the fingerprint run is `etc/tcb-report.py --check` against `lean`'s baseline (merge-base
`d8d2f77025`; `lean` has since gained one `issues/`-only commit). Nothing here is recorded yet: `--update` waits
for both approvals.

## Summary (one screen)

**What lands on `lean`:**
- **The lessor's time ghost and its specs.** The lessor's lock invariant records each clock read, the per-lease
  expiry record, seals and epochs. `Lease.expired`, `Remaining`, `refresh`, `Promote`, `Grant`, `Expired`, `Recover`
  and `Demote` are re-specified over it. All of it is ghost state; no Go behaviour is assumed.
- **Epochs numbered by claim.** `Promote(n)` raises the lessor's epoch to the server's claim number, so the
  lessor's epochs are the claims.
- **6(c)'s TTL bounds, merged in.** Stored lease TTLs are bounded above by `MaxLeaseTTL` (946080000 s), and the
  lessor's minimum TTL is bounded too.
- **7(b) merged.** It is already on `lean`. Its texts sit under this branch's changes, and the rows below are
  reviewed at the merged text.
- **The clock mirror.** The leasetiming cache's clock tie becomes an invariant. It touches proved specs only, and
  kind 11 is off.
- **`lean`'s revoke contract (2b).** An expiry revocation carries no expiry evidence, as on `lean`.
  `revokeExpiredLease` is proved.
- **Kind 11 kept off.** The leasetiming workload's Lean, its translation and `Node` are not linked. Its Go stays.
- **Carried with these:**
  - the etcd fork pin moves `94728676f` → `e1c6e849a` (lease fixes 2-12, each approved on #90);
  - the Perennial pin moves `277a05ad8` → `76283fd2f` (`Time.Sub`'s wall branch);
  - S3 (the clock environment assumption, `GooseLang/Ext/Clock/EnvAssumption.lean`) lands, as approved
    (`notes/lease-timing-s3-packet.md`).

**You are asked to approve:**
1. **S3's amendment** (§1): wall-clock readings at or after 1970. This is the one environment assumption that
   changes, and it awaits your answer.
2. **The 71 CHANGED fingerprint rows** (§2). Six causes; no axiom's own file changed except the four bootstrap
   docstrings.
3. **The trust-base additions** (§3):
   - three axioms: `http.MaxBytesReader_ok`, `http.ReqBodyClose_ok`, `http.ReqContext_isContext_interim`;
   - two opaques: `http.srvHandedRaw`, `http.srvReqCtxRaw`;
   - and the axiom swap `lease.Lease.expired.wp_proof` → `lease.leasesNoExpiryUntil.wp_proof`. The tcb run does not
     flag the swap as NEW, because the branch's baseline already names it without a fingerprint. The ledger
     (2026-12-06) says it "awaits the user's review".

**Not in this landing** (§5): the 25 rows of the promise-ghost branch and `kvCongr`'s weaker
`Serve_dist`/`Watch_dist`; kind 11 and the revoke evidence (with S9); Perennial's `exact-seconds-ceil`.

The one `sorry` reachable from a linked result is `lease.lessor.Promote.wp_proof`. It closes once S3 is
amended (§6).

## 1. S3's `ReadingCond`: wall clock at or after 1970 (awaits Upamanyu)

```diff
--- a/GooseLang/Ext/Clock/EnvAssumption.lean
+++ b/GooseLang/Ext/Clock/EnvAssumption.lean
@@ def wallLimitSec
 def wallLimitSec : Int := 4891363200

+/-- 1970-01-01T00:00:00Z in seconds since the Unix epoch: every reading's wall clock is at or after it
+(`ReadingOk`), so that an expiry the lessor's `Promote` moves back by less than `2^60` ns (about 36.5 years)
+stays in Go's window (`time.wallMonoWindow`, from 1885) when it loses its monotonic reading. -/
+def wallFloorSec : Int := 0
+
 /-- **S3's condition on a reading** `(sec, nsec, mono, real)` (the wall clock, the monotonic value, its real
 time in whole nanoseconds), after the boot's previous reading `prev` (monotonic value and real time; `none` for
 the boot's first): `(mono, real)` is within the drift bound of `prev` (`driftOk`, ρ = 10%); `mono` is in
 `(0, 2^60)` nanoseconds (the machine's uptime, `CLOCK_MONOTONIC`: under 36 years); and the wall clock's seconds
-`sec` are in Go's window (`time.wallMonoWindow`) and before 2125 (`wallLimitSec`), so that `time.Now` keeps the
-monotonic reading, and so does `Time.Add` of the lease cache's deadline. In the form of S2's restrictions
-(`ClockStepSat`, `clockSemStall`). -/
+`sec` are in Go's window (`time.wallMonoWindow`), at or after 1970 (`wallFloorSec`) and before 2125
+(`wallLimitSec`), so that `time.Now` keeps the monotonic reading, and so does `Time.Add` of the lease cache's
+deadline. In the form of S2's restrictions (`ClockStepSat`, `clockSemStall`). -/
 def ReadingCond (prev : Option (w64 × Nat)) : ClockRead → Prop
   | (sec, _nsec, mono, real) =>
     (∀ p, prev = some p → driftOk p (mono, real)) ∧
-    0 < sint.Z mono ∧ sint.Z mono < 2 ^ 60 ∧ time.wallMonoWindow sec ∧ sint.Z sec < wallLimitSec
+    0 < sint.Z mono ∧ sint.Z mono < 2 ^ 60 ∧ time.wallMonoWindow sec ∧
+    wallFloorSec ≤ sint.Z sec ∧ sint.Z sec < wallLimitSec
@@ theorem readingCond_eq
 theorem readingCond_eq : ∀ (prev : Option (w64 × Nat)) (x : ClockRead), ReadingCond prev x ↔
     ((∀ p, prev = some p → driftOk p (x.2.2.1, x.2.2.2)) ∧
-      0 < sint.Z x.2.2.1 ∧ sint.Z x.2.2.1 < 2 ^ 60 ∧ time.wallMonoWindow x.1 ∧ sint.Z x.1 < wallLimitSec)
+      0 < sint.Z x.2.2.1 ∧ sint.Z x.2.2.1 < 2 ^ 60 ∧ time.wallMonoWindow x.1 ∧
+      wallFloorSec ≤ sint.Z x.1 ∧ sint.Z x.1 < wallLimitSec)
   | _, (_, _, _, _) => Iff.rfl
```

**What changes.**
- One conjunct is added, `wallFloorSec ≤ sint.Z sec`, beside the unchanged 2125 bound. `readingCond_eq` changes
  the same way.
- `time.wallMonoWindow sec` (1885-2157) stays, though `0 ≤ sec < 4891363200` now implies it. Keeping it keeps the
  diff minimal.
- **Non-vacuity:** the witness reading in `EnvFacts.lean:237` (`sec = 0`) still satisfies it.

**Polarity.** It assumes more of the environment: the set of allowed clock readings is narrower. It is still only
a restriction on executions.

**Why it is true.**
- No real member's clock reads a wall time before the Unix epoch: NTP, RTCs and kernels all count from it.
- A clock reading 1885-1969 already breaks etcd: TLS validity, lease and revision timestamps.

**Why the proof needs it.**
- `Promote`'s second loop moves a piled lease's expiry back by `|d| < 2^60` ns (about 36.5 years).
- From a wall clock at or after 1970, the stripped expiry stays at or after 1933, inside Go's window.
- From a wall clock near 1885 it does not, and `Renew`'s replacement then breaks the floor (#84 7561427127).

This is the last open gap of `Promote.wp_proof` (`lessor__Promote.lean:887`). The diff was prepared on #84
(7578035294).

**Fingerprints.** The lessor invariant (`InvLessor.lean`) reads `ReadingCond`. So the amendment re-moves rows that
are already in §2's group A, and changes no others that we know of. The post-amendment run is compared again
(§6), and any row it moves outside this list is reported before `--update`.

## 2. The 71 CHANGED rows, by cause

Every row's old value is `lean`'s baseline, which already holds 7(b)'s and l2's approved values (§2.5). Every
axiom's declaring file is unchanged against `lean`, except the four bootstrap docstrings. Each row moves through
definitions its statement reaches. The tool could not name those definitions: there is no `.lake/tcb.prev.json`
at the baseline's fingerprints.

Attribution method:
- for 34 rows (groups A and B, and the six of group D marked so): the step-by-step fingerprint diffs logged during
  the lease swap (`s4l-fp-moved-all.txt`, logs from the branch's start through the fork-pin merge);
- for the rest: `git diff origin/lean` of the definitions each axiom's statement and binders reach.

| group | rows | cause |
|---|---|---|
| A | 24 | the lessor swap, reached through the server invariant (plus the Grant ripple's grant half and 6(c), below) |
| B | 4 | the bootstrap axioms: the claim key's row, `bootCfgOk`'s extension bound, the boot records' `Q`, 6(c) |
| C | 3 | `http.reqAt` carries `srvHanded` |
| D | 40 | the etcd fork pin: the retranslated packages' generated classes and initializers |

These groups partition the 71. §2.5-§2.7 say how 7(b), (2b) and the clock mirror relate to them.

### 2.1 Group A: the lessor swap through the server invariant (24 rows)

**Rows:**
- `EtcdServer.leaseTimeToLive`, `EtcdServer.rangeStream`, `EtcdServer.monitorClusterVersions`,
  `EtcdServer.monitorStorageVersion`;
- `etcd_dist.Serve_dist`, `NewPeerHandler_dist`, `RequestProgress_dist`, `Watch_dist`;
- the 15 `etcd_dist.authd.*_dist`: `Auth_AuthEnable`, `Auth_RoleAdd`, `Auth_RoleGrantPermission`, `Auth_UserAdd`,
  `Auth_UserGrantRole`, `KV_DeleteOn`, `KV_GetOn`, `KV_PutOn`, `Lease_GrantOn`, `Lease_LeasesOn`,
  `Lease_RevokeOn`, `Lease_TimeToLiveOn`, `New_user`, `Txn_CommitOn`, `WatchOn`;
- `etcd_noRefusal`.

(All end in `.wp_proof` except `etcd_noRefusal`.)

**Causes, from the step logs:**

- **Twenty rows have the full list of causes:** `leaseTimeToLive`, `rangeStream`, the four `etcd_dist` handlers
  and the 15 `authd` copies.
  - **The time ghost.** The lessor's read invariant `lessorRdInv` gains `lessorTimeInv`, and `lessorExtra` gains
    `lessorTimeMu` (ledger 2026-12-08, "`lease.NewLessor.spec`/`specAt`: the lessor's time ghost").
  - **The seals.**
  - **The claim park.** The apply thread's `γck` share is split ½ → ⅜ + ⅛ (ledger 2026-12-08,
    "`EtcdServer.ApplyLeasePrimary.spec` ... the parked ⅛").
  - **The per-lease expiry record** (ledger 2026-12-08, "the lease package's `leaseMeta` and `lessorTimeMu`").
  - **The history halves, and the floor and seals per segment.**
  - **The apply thread's epoch half:**
    - `lessor.Promote.spec` takes it (ledger 2026-12-08);
    - `ApplyLeasePrimary`, `leasePromote` and `lessorOk` carry it;
    - `lessor.Grant.spec` and `grantPre`/`grantPost` take it.
  - **The fork pin (lease fixes 10-12) and the `Sort` ties change** (ledger 2026-12-08, "`sort.«Sort».gapLessSpec`").
  - **The seal freeze.**
  - **The time invariant's refinements** (ledger 2026-12-09, five entries "the lessor's time invariant ...", and
    "the lessor's time ghost anchors a promoted epoch's start ..."), and the stripped seconds of `refresh`/`Add`.
  - **The receipt-backed cost fact** (ledger 2026-12-09, "the lessor's per-key length fact becomes a
    receipt-backed cost fact").
- **The other three** (`monitorClusterVersions`, `monitorStorageVersion`, `etcd_noRefusal`) reach only the claim
  park and the expiry record, the epoch half, the fork pin and the seal freeze.

**Causes after the logged steps** (no per-step logs; the last logged merge re-moved only rows already listed):
- **The Grant ripple's grant half:**
  - the KV invariant holds the leases' deposited revocations, `kvDepInv` (ledger 2026-12-08, "the KV invariant
    holds the leases' deposited revocations");
  - `kvLeaseRight`;
  - `EtcdModel` gains `etcdRevokeOk`.
- **Epochs by claim** (ledger 2026-12-09, "`Promote(n)` raises the lessor's epoch to a ghost `n > ε`" and "the
  apply thread keeps its lessor epoch at most its claim").
- **`Recover`/`Demote` and the epoch end** (ledger 2026-12-09, "`lessor.Recover.spec` takes the ended epoch").
- **6(c), on four rows:** `leaseTimeToLive`, `rangeStream`, `Serve_dist`, `NewPeerHandler_dist`. These are the
  rows 6(c)'s sizing predicted and its build confirmed.
- **The stage-B lease witness in the posts of the same four rows** (`∃ Φ : lease.WArg → IProp GF`, produced as
  `Φ (2, mvccLeases E.γ, [id], ε)`).

**Polarity.**
- **Mostly less.** Most of these axioms hold the server invariant (`kvInv`, the lessor invariant) in their
  precondition, or to the left of `wgsGuard`'s wand. A stronger invariant there makes the axiom claim less.
- **More: the witness posts.** The four rows with the stage-B witness give the caller's witness at the lessor's
  state. Approved as rule-7 transfers (#84 7582768736). It is the caller's own predicate handed back, and no
  resource is minted.
- **More: `Watch_dist`.** Its claim in auth-off, lease-granting clusters was vacuous before `kvDepInv` and is live
  now (coordinator-E's axiom review, #90 7511145239, group B). The reviewer judged it true: `claimMask` skips
  exactly the revocations the fork's apply skips.

**Why it is true of Go.**
- **The ghost parts.** The time ghost, the seals, the epochs and the claim park are ghost state kept under the
  lessor's `le.mu` and the apply thread. Each spec's docstring says "ghost state only: no Go behavior is assumed".
- **Epoch = claim.** The fork numbers a claim by the `LeasePrimary` entries applied: the backend's claim plus one
  (`server/etcdserver/lease_primary.go` at `e1c6e849a`; `etc/goose.py`'s note on lease-fix3). `Promote`'s epoch
  argument is ghost only: the server supplies its claim number, and `Promote`'s Go signature is unchanged.
- **The TTL bounds** are in §2.4.

### 2.2 Group B: the bootstrap axioms (4 rows)

**Rows:** `bootstrap.wp_proofOne`, `wp_proofRestart`, `wp_proofUnserved`, `wp_proof_dist`.

**Causes.**
- **The claim key's row `Hck`** (stage B step 4; ledger 2026-12-08, "Step 4, A2b/A2c as coded"):
  - `bootOk` gains `dghostVar γA.ph.ck ½ (W64 0)` in its post;
  - the batch lock's `metaTMR` holds the other half, at the claim recorded in `Meta`'s `leasePrimaryClaim` key;
  - the axioms' docstrings say so (the only text change in these files).
- **The boot records' `Q`.** `metaTMR` and the boot records gain a caller's `Q` row (ledger 2026-12-08, "d6 4a′:
  `Q` threaded through the boot records").
- **`bootCfgOk`'s extension bound.** It gains `config.leaseExtOk cfg.LeasePromoteExtension'` (ledger 2026-12-06,
  "`bootCfgOk`: the lessor's handover slack"; the upper bound since 2026-12-09, "`Promote`'s configuration
  premises traced to the configuration").
- **The fork pin.**
- **6(c), on `wp_proofRestart` only** (`bootstrapRestartContract → imageRestAt → leaseTTLsGeReq`, found by ttl2's
  build).

**Polarity.**
- `Hck` is a post: more.
- `bootCfgOk` is a premise: less.
- `Q` is the caller's own predicate, threaded: the same.
- 6(c) strengthens what the restart's image premise asserts: less.

**Why it is true of Go.**
- **`Hck` (ghost).** The row is ghost state at the claim the backend's `Meta` bucket records under
  `schema.MetaLeasePrimaryClaimName`. At a first start `Meta` is empty, so the claim is `W64 0`; on a restart it is
  the key's stored value (the axioms' docstrings).
- **`Hck`, checked against the fork's code** (`e1c6e849a`, `.lake/goose/etcd` at that commit; 2026-12-10). **The
  reading is correct.**
  - *The key.* `MetaLeasePrimaryClaimName = []byte("leasePrimaryClaim")` in bucket `Meta`
    (`server/storage/schema/bucket.go:97-100`): 16 bytes, the claim number then the member, both big-endian.
  - *The one writer.* `schema.UnsafeUpdateLeasePrimaryClaim` (`server/storage/schema/lease.go:106-113`), called only
    by `EtcdServer.ApplyLeasePrimary` (`server/etcdserver/lease_primary.go:81-104`: `prev, _, _ :=
    UnsafeReadLeasePrimaryClaim(tx); number := prev + 1`), which only the apply loop calls
    (`server/etcdserver/apply/uber_applier.go:164`). No other Go code writes the key.
  - *The reader.* `UnsafeReadLeasePrimaryClaim` (`lease.go:88-97`) returns number `0` when the key is absent or
    not 16 bytes, and the first 8 bytes big-endian otherwise; `ReadLeasePrimaryClaim` (`:99-104`) is the same
    under the read lock, used at boot (`loadLeaseClaim`, `lease_primary.go:116-127`, from `server.go:405`) and when
    a snapshot replaces the backend (`server.go:1125`). The Lean decoding `claimNum` (`CindexBackend.lean:85-87`:
    `none ↦ 0`, a 16-byte value ↦ `beToU64 (take 8)`, else `0`) is the same function.
  - *A first start.* `bootstrapBackend` (`server/etcdserver/bootstrap.go:308-358`) opens the backend file
    (`OpenBackend`, `:312`; fresh: the first-start axioms' premise of a fresh data directory) and creates `Meta`
    (`schema.CreateMetaBucket`, `:319`, `schema/cindex.go:30-34`: the bucket only). The apply loop, the only path
    to the writer, starts after `bootstrap` returns, so the key is absent at the open's `D` and the claim is `0`
    (Lean: `bootBackendData`'s empty `Meta`, `BootParts.lean:491-494`, and `bootBackendData_claim0`, `:664`). The
    first claim then applied is `0 + 1 = 1`, so epochs (= claims, §2.1) start at 1.
  - *Robustness beyond the premise.* Even a backend file left at a first start holds no claim: one left before
    the WAL was created saw no apply (the apply loop runs after `wal.Create`), and the fork's unsaved-WAL path,
    the one case where a backend may hold entries applied before the first `Save` (a `LeasePrimary` among them),
    removes the backend durably before treating the start as a first one (`bootstrap.go:77-100`,
    `removeBackendDurably`, then `wal.Discard`).
  - *A restart.* `recoverSnapshot` (`bootstrap.go:331`, only with a WAL) may replace the opened backend by the
    snapshot's, whose key is the sender's value: the docstrings' "a fresh `γA.ph.ck` allocated at the open of the
    backend the post returns" covers it (the row is at that backend's stored value).
- **`leaseExtOk`.** `leasePrimaryLoop` ticks every `δ/2`, and `time.NewTicker` panics on a non-positive period
  (`nonissues/etcd-lease-primary-ticker-tiny-extension.md`).

### 2.3 Group C: `http.reqAt` carries `srvHanded` (3 rows)

**Rows:** `http.Serve_ok`, `http.mux_handlerOk_ok`, `probing.NewHandler.wp_proof`.

**Cause.** `reqAt` gains `∗ srvHanded r`. `srvHanded` is the new opaque `srvHandedRaw` (§3), and only the serve
boundary gives it (ledger 2026-12-08, "`http.reqAt` carries `srvHanded r`"; coordinator-E D.1, #90 7511145239).
`probing.NewHandler` reaches it through `handlerFor`.

**Polarity.**
- `Serve_ok` and `mux_handlerOk_ok` claim more: they hand every handler `srvHanded r`.
- `probing.NewHandler` claims less: it gives `handlerFor h`, whose precondition is now stronger.

**Why it is true of Go.** `srvHanded` has no law. It only marks a request the server read and handed to a handler.
That is every request `Serve` hands over (go1.27.3 `net/http/server.go:1089-1090`, `conn.readRequest`) and no
request the program allocates.

### 2.4 6(c)'s TTL bounds (no rows of its own)

**Spec changes** (ledger 2026-12-09, "The lessor bucket's stored TTLs bounded above"; 2026-12-10, "ttl2 (6(c))
merged into the lease swap WIP"):
- `leaseTTLsGeReq` becomes two-sided (`≤ maxLeaseTTL`);
- `apply.grantTTLOk` and `isApplyLessor`'s Grant clause gain the upper bound;
- `lessorCfg` gains `0 ≤ mt ≤ 946080000`, and `NewLessor` gains the premise;
- the sealed `lease.minTTLCfg` sits beside `raftNode.bootCfg`;
- `Seconds_ptr.spec`'s post becomes Perennial's exact value.

**Rows:** four in group A, and `bootstrap.wp_proofRestart` in group B. No axiom text changes.

**Polarity.** Invariant facts and premises are stronger, so the axioms holding them in their preconditions claim
less.

**Why it is true of Go** (fork `e1c6e849a`):
- **The stored TTL is bounded.** A stored TTL is `grantTTL mt req` of the member whose `Grant` wrote it, with
  `req ≤ MaxLeaseTTL` (`lessor.go:54`, 946080000).
- **Recovery does not write back.** `initAndRecover` (`lessor.go:808-834`) raises a TTL in memory only.
- **The minimum TTL.** `mt = ceil(minTTL.Seconds())` (`server.go:341,346`).
- **The configuration bound.** `embed.Config.Validate` (`server/embed/config.go:981-991`) bounds the minimum by
  75 s. Every deployment's literal clock meets the premise.

### 2.5 7(b) (already on `lean`): no rows of its own

7(b)'s texts landed on `lean` with their fingerprints. They are this baseline's old values.
- **The 12 moves.** They were reviewed separately (coordinator-E #84 7555351332) and came off M6's list once they
  landed (`ClientGet_ok`, `CloseIdleConnections_ok`, `Serve_ok`, `ClientDo`, `NewTimeoutTransport`,
  `RenewHTTP`, ...).
- **The 16 composed rows** (7(b) with l2) were OKed under the second-lander rule (#84 7579280648) and recorded on
  `lean`.

Twelve of today's 71 are rows 7(b) also moved:
- `leaseTimeToLive`, `rangeStream`, `monitorClusterVersions`, `monitorStorageVersion`;
- the four `bootstrap` rows;
- `NewPeerHandler_dist`, `Serve_dist`, `etcd_noRefusal`, `leasehttp.RenewHTTP`.

They move again here for the causes in A, B and D. As coordinator-E asked (7555351332), this packet reviews them at
the merged text. `http.Serve_ok` is at 7(b)'s approved value on `lean` and moves here for group C only.

The merge's own effect on texts is in the handler proof only (`leaseHandler.ServeHTTP`: the EOF clause, a
projection, the decode pattern). That handler is now linked (§3).

### 2.6 `lean`'s revoke contract, (2b): moves nothing against `lean`

Ledger 2026-12-10, "the landing's revoke contract: an expiry revocation carries no expiry evidence, as on
`lean`" (coordinator-E #84 7585141191). The three definitions, before (the branch's Grant ripple) and after (the
landing):

| definition | before | after |
|---|---|---|
| `revokeEvOwn`, `some` arm (`InvRequest.lean`) | `£ 1 ∗ expiryEvK γk id` | `£ 1` |
| `depositAU γk id` (`InvRequest.lean`) | `∃ Q, kvAu1G γk (revoke id) (fun _ => expiryEvK γk id) Q` | `∃ Q, kvAu1 γk (revoke id) Q` |
| `kvRevokeDep γk id` (`LeaseReqOn.lean`, in `kvLeaseRight`) | the same with `expiryEvK` | `□` of the plain update |

**Polarity.**
- Against the branch, the server invariant's deposits are weaker. Axioms holding it as a premise claim more, back
  to `lean`'s revocation meaning.
- Against `lean` there is no new claim: a revocation carries no evidence, as before.

**What is lost.** The fact "a revoked lease's promises are past". Only the leasetiming laws read it, and they are
off with kind 11.

### 2.7 The clock mirror (no rows)

Ledger 2026-12-10, "the clock tie is a mirror invariant" and "the client machine's share carries the clock
instances".
- It changes proved specs only: `cache.get`/`put`, `CacheOp`, `Node.specSvc`, and `NodeMain`/`NodeDeployment`
  (three instance binders).
- No axiom and no `TopLevelRobustness` statement changes.
- None of the 71 rows reaches it.

### 2.8 Group D: the etcd fork pin, retranslated (40 rows)

**Rows:**
- **The 32 registrations** (`client/v3/PerType*.lean`, `PerTypeLeaseKeepAlive.lean`, v3rpc's `PerTypeWatch.lean`):
  - `pbAuth*T_reg`: `AuthEnable`, `RoleAdd`, `RoleGrantPermission`, `UserAdd`, `UserGrantRole` and `Authenticate`,
    each Request and Response (12);
  - `pbCompaction*`, `pbDeleteRange*`, `pbLeaseGrant*`, `pbLeaseKeepAlive*`, `pbLeaseLeases*`, `pbLeaseRevoke*`,
    `pbLeaseTimeToLive*`, `pbPut*`, `pbTxn*`, each Request and Response (18);
  - `pbRangeResponseT_reg`;
  - `v3rpc.pbWatchResponseT_reg`.
- `proto.MarshalIRR.wp_proof`.
- **Six rows sourced earlier** (see Cause):
  - `NewRaftLoggerZap`, `storage.NewBackendQuota`;
  - `txn.WarnOfExpensiveRequest`, `txn.WarnOfFailedRequest`;
  - `v3rpc.logUnaryRequestStats`, `leasehttp.RenewHTTP`.
- `auth.NewAuthStore.wp_proof`.

**Cause.** The fork pin `e1c6e849a` adds Go declarations, and `etc/goose.py` retranslates them:
- `LeasePrimaryRequest` and `InternalRaftRequest.LeasePrimary`;
- `schema.MetaLeasePrimaryClaimName` and its read/update functions;
- `lease.ErrNotPrimary`, `addDurationSat`, `ttlDuration`, `promoteDelay`;
- the server's `leaseClaim`/`leaseConfirmation` types.

The generated package classes these axioms bind change with them:
- `etcdserverpb.Assumptions` gains `LeasePrimaryRequest_instance`;
- `etcdserver.Assumptions` gains `leaseClaim_instance`, `leaseConfirmation_instance` and
  `leaseTTLKeyFits_unfold`;
- `lease`'s, `leasehttp`'s, `apply`'s and `schema`'s classes and initializers change.

Each row binds one of these classes:
- `MarshalIRR` binds `etcdserverpb.Assumptions`;
- the registrations bind `client.v3.Assumptions` (or v3rpc's), which imports `etcdserverpb`'s;
- the others bind `etcdserver`'s, `apply`'s, `txn`'s, v3rpc's or `leasehttp`'s.

The six were traced earlier to two of these declarations, which they reach through the package initializers
(#84, the six's sourcing): `schemaInit`'s `MetaLeasePrimaryClaimName` (all six), and `ErrNotPrimary` in `lease`'s
initializer (all but `NewBackendQuota`). The two `txn.WarnOf*` rows also reach the request model's new fields
`leasePrimary`/`leaseRevokeClaim`. `NewAuthStore` and the 33 others are attributed by their binder.

**Polarity.** The same claim, about the pinned code. No precondition or postcondition text changed. The classes
are the generated facts of the translation (type assumptions, function unfoldings), now of the new code.

**Why it is true of Go.**
- These are the same functions and messages at the new pin.
- The fork's lease fixes are each approved, with a failing-then-passing Go test (`etc/goose.py`'s notes,
  fix2-fix12).
- `etc/goose.py --check` passes on the branch.

### 2.9 Unattributed

None of the 71 is without a cause. Two limits on the attribution:
1. **No per-step logs after the fork-pin merge.** The session-by-session list after it (the time invariant's last
   refinements, epochs by claim, `Recover`/`Demote`, the Grant ripple, (2b)) is not split per step. Those causes
   are attributed to group A's rows by what the rows' statements reach, not by a logged fingerprint diff.
2. **Group D's 34 binder-attributed rows** (all of D except the six) are attributed by the changed class each row
   binds. Rows that reach net/http's translation may also move with the Perennial pin, whose translator renamed
   net/http's generic type parameters (`K` → `«K#tp»`, `Code/net/http.lean`). Group C's three rows are such rows.
   Their cause (`srvHanded`) is certain; this contribution is not measured.

## 3. New in the trust base

**Why now.** The server's `Link` links `leasehttp.leaseHandler.ServeHTTP` (and `EtcdServer.LeaseHandler` over
it). Its proof takes `http.MaxBytesReader_ok`, `http.ReqBodyClose_ok` and `http.ReqContext_isContext_interim`
(`etc/link-lean-first-server.txt:526-528`; the server's `Link.lean:2895`), so they reach a root for the first time.
- **Review notes** for all five: §3.1-§3.4. The three new ones (2026-12-10): `notes/axiom-review/http-reqcontext-interim.md`,
  `http-srvhanded.md`, `http-srvreqctx.md`.
- The first two exist on `lean`, unreached; 7(b) strengthened `MaxBytesReader_ok`'s text there.
- The interim axiom and both opaques are new with the lease line.

### 3.1 `http.MaxBytesReader_ok` (`Proof/net/http/Axioms.lean:108`, statement `Boundary.lean:1366`)

```lean
def MaxBytesReader_spec : Prop :=
  ∀ (wr : GoInterface) (ri : GoInterfaceOk) (S F : List w8 → IProp GF)
    (E : List w8 → GoInterface → IProp GF) (n : w64) (hs : List (GoString × GoString)),
    ⊢ {{ readerOkUntil (GF := GF) io.scratchOut ri S F E ∗ □ (∀ r e, E r e -∗ mbErrTree e) ∗ S [] ∗
          respHdrs wr hs }}
        (App (App (App (Val (@! _root_.Perennial.net.http.MaxBytesReader)) (Val #wr))
          (Val #(GoInterface.ok ri))) (Val #n))
      {{ (lr : GoInterfaceOk), RET #(GoInterface.ok lr);
          ∃ S' : List w8 → IProp GF,
            ⌜∀ r, S' r ⊢ ⌜r.length ≤ sint.nat n⌝⌝ ∗
            io.readerOkOut io.scratchOut lr S'
              (fun r e => iprop(mbErrTree e ∗ (∀ x, ioEOF x -∗ ⌜e = x⌝ -∗ E r e))) ∗ S' [] ∗
            □ (∀ r, S' r -∗ ∃ (r' : List w8) (hs' : List (GoString × GoString)),
              ⌜r <+: r'⌝ ∗ (S r' ∨ F r') ∗ respHdrs wr hs' ∗
              ⌜hs' = hs ∨ hs' = hdrSet hs go!"Connection" go!"close"⌝) }}
axiom MaxBytesReader_ok : MaxBytesReader_spec (GF := GF)
```

- **Review notes:**
  - `notes/axiom-review/http-maxbytes.md`: the scratch byte, `readerOkUntil`; its first form refuted, revision 2
    not;
  - `http-maxbytes-eof.md`: 7(b)'s EOF clause, claims more, checked against go1.27.3;
  - `http-bodyread-failed.md`.
- **Go evidence:**
  - go1.27.3 `net/http/request.go:1233-1271` (`(*maxBytesReader).Read`: under the limit the wrapped reader's `n`
    and `err` are returned unchanged; past it `requestTooLarge()`, `server.go:566`, sets `Connection: close`);
  - `examples/axiomcx/maxbytes` (`eof_test.go` passes at go1.27.3);
  - `examples/premisefix/httpconnclose`.
- **Approval history:** the text was approved by Upamanyu (#85 7400889674), and the EOF clause in 7(b) (#84
  7554579585).
- **axiom-tok** (`etc/axiom-tok-allow.txt`; coordinator-E #84 7582768736, 7584375534). Keys:
  - `3:E`/`3:F` (×4 occurrences): the caller's predicates on the wrapped reader's states, handed back;
  - `3:S`: the same class;
  - `7:S'`: the limited reader's own state predicate, which appears only in the `readerOkUntil … S' …` contract it
    comes with, so nothing is minted.

  This entry also clears the 26 rule-5 cascades through `http.respHdrs`.

### 3.2 `http.ReqBodyClose_ok` (`Axioms.lean:111`, statement `Boundary.lean:1392`)

```lean
def ReqBodyClose_spec : Prop :=
  ∀ (rd : GoInterface) (ri : GoInterfaceOk) (R : HReq) (r : List w8),
    rd = GoInterface.ok ri →
    ⊢ {{ bodyReader (GF := GF) rd R r ∨ bodyFailed rd R r }}
        (App (Val #(methods ri.ty go!"Close" ri.v)) (Val #()))
      {{ (err : GoInterface), RET #err; errStrOk err }}
axiom ReqBodyClose_ok : ReqBodyClose_spec (GF := GF)
```

- **Review notes:** `notes/axiom-review/http-maxbytes.md` ("Revision 3") and `http-bodyread-failed.md` (after a
  failed `Read`).
- **Go evidence:**
  - HTTP/1's `(*body).Close` (`transfer.go`) reads and discards at most 256 KiB, or marks the connection to close;
  - HTTP/2's `(*requestBody).Close` returns `nil`;
  - neither changes the response;
  - `examples/axiomcx/maxbytes/close_test.go`.
- **Approval history:** approved by Upamanyu (#85 7400889674).
- **axiom-tok:** no entry needed.

### 3.3 `http.ReqContext_isContext_interim` (`Proof/net/http/ReqContextInterim.lean:57`)

```lean
def srvReqCtxOk (ctx : GoInterfaceOk) : IProp GF :=
  iprop(srvReqCtx ctx ∗ ∃ cd : context.ContextDesc (IProp GF), context.isContext ctx cd)
def ReqContextCtx_spec : Prop :=
  ∀ (r : Loc) (R : HReq) (rd : GoInterface),
    ⊢ {{ reqAt (GF := GF) r R rd }}
        (App (Val (r @!! go.GoType.PointerType _root_.Perennial.net.http.Request.ty @!! go!"Context"))
          (Val #()))
      {{ (ctx : GoInterfaceOk), RET #(GoInterface.ok ctx); srvReqCtxOk ctx }}
axiom ReqContext_isContext_interim : ReqContextCtx_spec (GF := GF)
```

- **Review note:** `notes/axiom-review/http-reqcontext-interim.md` (2026-12-10). **Verdict: survives**, no
  counterexample with the boundary as it stands, with two qualifications: its truth rests on `srvHanded`'s meaning
  (at `srvHandedRaw := True` it is false, §3.4), and on `http.Serve` being the only serve entry point with a spec (a
  future `(*Server).Serve` spec letting the program set `BaseContext`/`ConnContext` must restrict them). The ledger
  (2026-12-07, the `LeaseHandler` entry's "Context step axiom"; 2026-12-08, "`http.reqAt` carries `srvHanded r`")
  records the coordinator's ruling and D.1 (#90 7511145239).
- **Go evidence** (go1.27.3):
  - `Context` returns `r.ctx`, else `Background()` (`net/http/request.go:357-362`);
  - `http.Serve` builds `&Server{Handler: handler}` (`server.go:3036-3039`), so the base context is `Background()`
    (`server.go:3562-3572`) and no `ConnContext` applies (`:3594-3601`);
  - for a server-handed request, `r.ctx` is a `*cancelCtx` child set by `conn.readRequest` (`server.go:1089`), over
    the connection's cancel and value contexts (`:1953`, `:2050`); over HTTP/2 the stream's `*cancelCtx`
    (`internal/http2/server.go:2087,2212`);
  - every one is a standard-library context that Perennial's `context` model covers;
  - `examples/axiomcx/reqctx` (3 tests, PASS at go1.27.3 with `-race`): HTTP/1 and HTTP/2 handlers see a
    `*context.cancelCtx`, no deadline, `Err` nil then `Canceled` once the handler returns; a program-built
    request's context is `Background()`, whose `Done()` is `nil`.
  - The docstring's `server.go:3427-3440, 3472` is stale at go1.27.3 (those lines are `serverHandler.ServeHTTP` and
    `ListenAndServe`): a docstring fix for the next Lean edit, no change of meaning.
- **Why `srvHanded` matters.** The premise `reqAt` carries `srvHanded`, so the axiom says nothing of a request the
  program built.
- **Interim:** it goes once net/http's server context is modeled.
- **axiom-tok:** `7:cd:context.ContextDesc(IPropGF)`, the existential `cd` (#84 7582768736).

### 3.4 The opaques `http.srvHandedRaw` and `http.srvReqCtxRaw`

```lean
opaque srvHandedRaw (r : Loc) : IProp GF                         -- Boundary.lean:1121
def srvHanded (r : Loc) : IProp GF := iprop(□ srvHandedRaw r)
opaque srvReqCtxRaw (ctx : GoInterfaceOk) : IProp GF             -- ReqContext.lean:39
def srvReqCtx (ctx : GoInterfaceOk) : IProp GF := iprop(□ srvReqCtxRaw ctx)
```

- **What they mean.**
  - `srvHanded r`: "the server handed this request to a handler".
  - `srvReqCtx ctx`: "the context of such a request", the server's `*cancelCtx` (never `Background()`).
- **Who gives them.** Only the serve boundary gives `srvHanded`, through `reqAt` in `handlerOk`/`handlerFor`. Only
  `ReqContext_ok`/`_interim` give `srvReqCtx`.
- **Laws.** Neither has any. **But only `srvReqCtxRaw` is sound at `True`; `srvHandedRaw` is not** (corrected
  2026-12-10; this line said both were). At `srvHandedRaw := True`, `reqAt` is field facts a program gets of a
  struct-literal `*http.Request`, whose `Context()` is `Background()`, and `ReqContext_isContext_interim` would give
  `isContext` of it, hence a non-`nil` `Done()` (`isChan_ne_nil`), which Go's `Background().Done()` is not: a program
  panicking on a `nil` Done channel would be proved panic-free (`examples/axiomcx/reqctx`, `TestProgramBuiltRequest`).
  So `srvHanded` must be read as "the server handed this request"; nothing but the serve boundary introduces it, and
  every statement over it is true at that reading (a model: `r`'s `ctx` field read-only at a context `isContext`
  describes). Not a soundness problem of the theory, but the review question for this opaque.
- **Review notes:** `notes/axiom-review/http-srvhanded.md` (its meaning is load-bearing; every statement over it
  means "server-handed", which `Serve_ok`/`mux_handlerOk_ok` give truly) and `http-srvreqctx.md` (a marker, sound at
  `True`; its only consumers are proved specs, and `EtcdServer.LeaseHandler` discards it, using `isContext` only).
- **Why now:** `srvHandedRaw` is reached through `reqAt` (group C) and through the interim axiom; `srvReqCtxRaw`
  only through the interim axiom.

### 3.5 The axiom swap `lease.Lease.expired.wp_proof` → `lease.leasesNoExpiryUntil.wp_proof`

The tcb run does not list this swap as NEW. The branch's baseline already names it, without a fingerprint (since
S5 stage A, `2a068e2de4`). The run prints "no fingerprint recorded" for it: `619432349139588784`.

- **Before** (`lean`): an axiom over the whole of `Lease.expired`, `⌜b = true → ¬ leasesNoExpiry⌝`.
- **After:** `Lease.expired` is proved, and what is left trusted is this (`Spec/.../lease/LeasesNoExpiryUntil.lean`):

```lean
abbrev lease.leasesNoExpiryUntil.spec : Prop :=
  leasesNoExpiry → ∀ (l : Loc) (dq : DFrac) (e : _root_.Perennial.time.Time),
  {{ isPkgInit (PROP := IProp GF) pkg_id.time ∗ lsF go!"expiry" l ↦{dq} e ∗
      ⌜¬ (e.wall' = W64 0 ∧ e.ext' = W64 0)⌝ }}
    (App (Val (@! time.Until)) (Val #e))
  {{ (d : w64), RET #d; lsF go!"expiry" l ↦{dq} e ∗ ⌜0 < sint.Z d⌝ }}
```

- **Reading:** under the deployment premise `leasesNoExpiry`, `time.Until` of a lease's set expiry is positive.
  That is the premise at the one place the code observes it (`Lease.Remaining`, `server/lease/lease.go:117-124`).
- **Polarity:** narrower. It says only what `leasesNoExpiry` says.
- **Review status:** ledger 2026-12-06 ("`lease.Lease.expired.spec` ... narrowed to
  `lease.leasesNoExpiryUntil.spec`"): "awaits the user's review". It is included here for that review.

## 4. The two `dist-axiom-diff` allow entries (no fingerprint move)

Approved by coordinator-E, option (A) (#84 7581831110). Two `dev` lines in `etc/dist-axiom-diff-allow.txt`:
- `Lease_GrantOn_dist.wp_proof`: `∗ □ (⌜E.authOn = false⌝ → kvLeaseRight ρ.kv …)`;
- `Lease_RevokeOn_dist.wp_proof`: `∗ □ (⌜E.authOn = false⌝ → kvAu1 ρ.kv (kvOpStep (.leaseRevoke id)) Q)`.

These are the sources' auth-off conjuncts, which the dist copies do not repeat. Each line's reason: "the sources'
auth-off conjunct is `⌜false⌝ → _` on the dist copies' domain (`Γ.auth = true`, from `Serve_dist`'s auth-on
premise), so each copy is no stronger than its source where it applies". The same sentence is in each axiom's
docstring. No axiom text moves.

## 5. Follow-up, not in this landing

- **On `lease-promise-ghost/2026-12-10`:**
  - **R1's 25 rows.** `KVNames.lt` gains `D` and `mt`, a field nothing constrains until S4, so the claim is
    unchanged (#84 7585703161). They will be re-measured at that branch's final text.
  - **`kvCongr` gains `γk.lt = γk'.lt`.** It is a premise of `Serve_dist.spec` and of the axioms
    `Serve_dist.wp_proof`/`Watch_dist.wp_proof`, which therefore claim less.
- **Kind 11 and the revoke evidence** (`expiryEvK`, the leasetiming workload's proofs, `Node`) come back with S9 on
  the same branch.
- **Perennial `exact-seconds-ceil` (`4905c17aa`)** is queued on #91. No trusted text changes, so no Frans trip
  (E 7586009430).

## 6. After approval

1. **Amend S3** with §1's diff.
2. **Close `lease.lessor.Promote.wp_proof`'s last gap** (`lessor__Promote.lean:887`, the piled expiry's wall
   floor).
3. **Rebuild**, then rerun `etc/tcb-report.py --check`. Expected: these 71 rows, S3's re-moves within group A, no
   `sorry`, and the 3 axioms and 2 opaques NEW. Report any difference first.
4. **Record the moves.** `--check --update` on `etc/tcb-baseline.txt` and the 27 collections. This records the new
   axioms, the opaques and `leasesNoExpiryUntil`'s fingerprint.
5. **Land.** Run the gates, then land via the #91 queue.
