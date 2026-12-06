# The cmp removal's Stage B: draft (T5–T8)

Draft of 2026-12-06, on `nocmp-b/2026-12-06` off `lean` `48fde23594` (coordinator-E, #84 7452484826): text
first, nothing edited yet, not to land; rebased onto m4 when it lands. The design is #84 7448245266 §3;
Stage A (T1–T4) landed at `5f1f2125f5` and `48fde23594`. Paths: `E/` is
`Proof/go_etcd_io/etcd/server/v3/etcdserver/`, `D/` is `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/`.

## 0. What the survey changed in the plan

1. **T7 needs on-mode compaction, which is 3a-ii.** With auth on and the auto-compactor on, etcd's
   compactor calls `srv.Compact` (`v3compactor.New(…, srv)`, `server.go:381` at the pin), which proposes a compaction through
   `processInternalRaftRequestOnce`; Compaction is not in `needAdminPermission` and `authApplierV3` has no
   `Compaction` override (fork `a86c6b486`, `uber_applier.go:143`), so the entry commits and applies under
   auth. A deployment T7 admits therefore commits compactions in the auth-on log. Today nothing on-mode
   allows that:
   - `kvInvOn` (`E/KVAuthModel.lean:927`) is generic in `γk.cmp`, but every producer of the on-mode
     image certificate takes `crevOf γk A = -1` from `srvKVInvsOn`'s `γr.kv.cmp = false`
     (`E/KVApplyOn.lean:430`) and `x.crev = -1` from `kvCpOk`'s `cmp = false → c = -1`;
   - the on-mode apply has no compaction arm (`kv_applied_step_on`, `E/KVApplyOn.lean:533,553`,
     returns `plainEntryOn false`); the pure part exists, `E/ApplyCmpArmOn.lean` (159 lines);
   - nothing proposes a compaction under auth: `EtcdServer.Compact` has only `specOff`, `KVServiceOn` no
     Compact, and `compactorRun` (`E/InvRunRes.lean:305`) is the nil compactor or `E.authOn = false`.
   So T7 lands with the on-mode compaction route (the nomode plan's 3a-ii), joint with B (below). The
   size (§5) is larger than the design's 5–8 days for all of B.
2. **The field cannot be dropped before Stage D.** `srvOnce_noCmp` (`client/v3/InvWatch.lean:432`)
   takes `γr.kv.cmp = false`, and its callers (`examples/etcd/watch/Main.lean:278`,
   `partition/MainWatch.lean:250-276`, `examples/etcd/auth/MainServe.lean:164`) get it from their
   cluster's names. Without the field, `kvCpOk`'s `⌜c = -1⌝ ∨ kvCmpPermit γk c` does not force `-1`.
   Stage D (the watch examples onto `srvOnce_of_plan`, `examples/lib/etcdstart/OnceUpTo.lean:70`, as
   `cache/NoDup.lean:70`) must come before the script that drops `KVNames.cmp`/`AEnv.cmp`.

Order, agreed with the nomode-n3 lead (#84 7452749787): **B and 3a-ii joint, 3a-ii's proofs on top of
B's text.** B writes all the text (T5–T8); 3a-ii adds proof commits on a branch stacked on B's
(`nomode-n3-3aii/…`): the compaction arm in `apply.wp_proofOn`/`applyEntryNormal.wp_proofOn` (over
`E/ApplyCmpArmOn.lean`), the compaction's claim over `kvInvOn`'s `cmpLogOk` (the auto-compactor's
entries under auth included), and `commitOkOn`/`kv_applied_step_on`/`crevOf_plainOn`/the image lemmas
off their `plainLogOn false`. 3a-ii touches no gate text, no `γk.cmp` case split, no `NewServer` premise,
no mask, no axiom, no Spec file; its trust packet is the ax32 review at `cmp = true` (all 32 still true),
which after T6 is the reach check for T6's admission change.

| Step | What | Who | Needs |
|---|---|---|---|
| B | T5, T6 (gates open in both modes), T8, the `NewServer` variants' `cmp = true → on = false` deleted, `srvKVInvsOn`'s `cmp = false` deleted; the proposer side under auth (`EtcdServer.Compact`'s on-mode contract, `compactorRun` without `E.authOn = false`); T7 | this session | m4 |
| 3a-ii | the apply side under auth (above) | nomode-n3 lead | B's text |
| D | the watch examples off `srvOnce_noCmp` | this session | B |
| B′ | drop `KVNames.cmp`/`AEnv.cmp` by script; `etc/mode-check.py` ratchet | this session | B + 3a-ii, D |

B and 3a-ii land together (one queue entry, or 3a-ii's commits merged into B). B′ waits for D because
`srvOnce_noCmp` is the last reader of the field's value.

## 1. Ledger entry (to write before the first spec edit)

> ## 2026-12-0x: the cmp removal's Stage B: the admission gates, the compactor's slot, the Compact specs and `NewServer` lose the run-wide compaction mode, and auth composes with compaction
> - **Specs**: `v3compactor.bootCfg`; `plainEntryM`, `cmpEntryOk`, `kvCpOk` (inside `kvInv`); `EtcdServer.Compact.spec`, `kv.Compact.spec`, the k8s compactor specs; every `NewServer` variant's `cmp = true → on = false`.
> - **Defect**: a run-wide `KVNames.cmp`, fixed at boot, gates whether a compaction may be proposed; real etcd decides per request (a compaction below the floor errs), and the mode is not a fact of the system but of the proof (#84 7448245266).
> - **Evidence**: Stage A's restart and crash arms hold at any mode once the compactor is off (`crevOf_permit`); the gates' bound against the floor is already `cmpEntryOk`'s `sint.Z r + γk.cret < |kvModel|`.
> - **Change**: drop the gates' `cmp = true ∧`, `kvCpOk`'s second conjunct, `bootCfg`'s argument, the Compact specs' premise; `NewServer`'s `cmp = true → on = false` and `srvKVInvsOn`'s `γr.kv.cmp = false` go; the dist deployment check accepts the token provider beside a compactor (T7).
> - **Decision**: (coordinator-E, link).

## 2. Spec and statement diffs

**T5. `v3compactor.bootCfg`** (`E/api/v3compactor/BootCfg.lean:37`, sealed, read by proved specs; no
axiom reaches it unless the scan says so, §4). Same claim, one argument fewer.

```
- def v3compactor.bootCfg (mode : GoString) (ret : w64) (cmp : Bool) (cret : Nat) : Prop :=
-   ret = W64 0 ∨ (cmp = true ∧ ((mode = go!"revision" ∧ 0 < sint.Z ret ∧ (cret : Int) ≤ sint.Z ret) ∨
-     (mode = go!"periodic" ∧ 10 ≤ sint.Z ret ∧ cret = 0)))
+ def v3compactor.bootCfg (mode : GoString) (ret : w64) (cret : Nat) : Prop :=
+   ret = W64 0 ∨ (mode = go!"revision" ∧ 0 < sint.Z ret ∧ (cret : Int) ≤ sint.Z ret) ∨
+     (mode = go!"periodic" ∧ 10 ≤ sint.Z ret ∧ cret = 0)
```

The docstring loses "or the KV is in compaction mode and". `bootCfg_off` (Stage A) becomes the
left disjunct; `bootCfg_periodic`/`bootCfg_revision` lose their `cmp = true` premise.

**T6. Admission** (definitions inside `kvInv`; axioms reach `kvInv`). The invariant admits more
entries (off mode).

- `plainEntryM` (`E/KVModelDefs.lean:202`): `… ∨ (cmp = true ∧ compactPropOk rq)` → `… ∨ compactPropOk rq`;
  its `cmp` parameter goes.
- `cmpEntryOk` (`E/InvRequest.lean:572`): `cmp = true ∧ compactPropOk rq ∧ ∀ r, …` → `compactPropOk rq ∧ ∀ r, …`.
- `kvCpOk` (`E/InvRequest.lean:1604`): `iprop((⌜c = -1⌝ ∨ kvCmpPermit γk c) ∗ ⌜γk.cmp = false → c = -1⌝)` →
  `iprop(⌜c = -1⌝ ∨ kvCmpPermit γk c)`.
- `plainEntryOn` (`E/KVAuthModel.lean:193`): the same, `… ∨ compactPropOk rq`, its `cmp` parameter gone
  (`plainLogOn`'s with it). Compact needs no permission under auth, only an authenticated header, which
  `processInternalRaftRequestOnce` attaches before proposing (an invalid token errs at `AuthInfoFromCtx`,
  before the proposal; the auto-compactor's context has none: an empty principal, no check).
- `acModesOk` (`E/AuthComp.lean:84`): its `.on` case `cmp = false` goes (`True`, so the definition goes).
- `srvKVInvsOn` (`E/KVApplyOn.lean:425`): `⌜γr.kv.cmp = false ∧ γr.kv.lm = E.lm ∧ γr.raft.pre = []⌝` →
  `⌜γr.kv.lm = E.lm ∧ γr.raft.pre = []⌝` (the docstring's R6 sentence goes); on mode's floor stays
  `E.Cp = kvCpOk γr.kv`, now without its `-1` conjunct, so the on-mode apply thread's `x.crev` is tied to
  `crevOf γk A` in `kvAppliedOn` as `kvAppliedL`'s is (`E/InvRequest.lean:1447`, `crevOf_batchStep`):
  proof-internal, 3a-ii's or B's as the two agree.

**T8. The Compact specs** lose the premise (they claim more):
- `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__Compact.lean:87`: `⌜E.cmp = true⌝ ∗` goes;
- `Spec/go_etcd_io/etcd/client/v3/kv__Compact.lean:47`: `γ.cmp = true →` goes;
- the k8s specs, `γk.cmp = true → γk.cret = 0 →` → `γk.cret = 0 →`:
  `Spec/github_com/…/k8s/compactor/{NewOwn,apiserver,NewShared}.lean`,
  `Spec/k8s_io/apiserver/pkg/storage/etcd3/{Compact,compactor__runCompactLoop,NewCompactor,StartCompactorPerEndpoint}.lean`.

**The `NewServer` variants** (`Spec/…/etcdserver/NewServer.lean` `specG` :198, `specGAt` :430, `specGAtA`
:538; `NewServerCanonical.lean` `specArmFK` :74; `NewServerDist.lean` :112, `NewServerDistK.lean` :133,
`NewServerDistCanonical.lean` :114):

```
-    v3compactor.bootCfg cfg.AutoCompactionMode' cfg.AutoCompactionRetention' cmp ρ.rd.kv.cret →
-    (cmp = true → on = false) →
+    v3compactor.bootCfg cfg.AutoCompactionMode' cfg.AutoCompactionRetention' ρ.rd.kv.cret →
```

`ρ.rd.kv.cmp = cmp`, `E₀.cmp = cmp` and the `(cmp : Bool)` parameter stay until B′: B leaves the field in
the names, read by nothing but `srvOnce_noCmp`'s callers. The
etcdstart and cluster3 `(cmp : Bool)` parameters (`newServer`, `newServerMode`, `NewMember`,
`StartMembers`, `StartCluster`, `StartMember`) go in B′. `ServeK.lean:77`'s stop scope keeps
`E.cmp = E₀.cmp` until B′.

`ClusterOk`'s `on = true → cmp = false` (`D/ClusterStart.lean:113`) goes with T7.

## 3. T7: the Go and Lean diff, and its non-vacuity tests

The top-level statement (`Spec/…/examples/etcd/dist/TopLevelRobustness.lean`) takes no premise on the
deployment; it names Go's `deployment.WellFormed`, which its docstring describes without this
restriction. The trusted change is the Go program's check; its Lean side (`Deployment.WellFormed`,
`goWellFormed`) is untrusted plumbing proved against it. Polarity: the check accepts more deployments, so
the theorem covers more.

**Go, trusted** (`examples/etcd/dist/deployment/deployment.go`):

```diff
-	// 5. compatible; the token provider exactly where a workload needs it, and only with the
-	// compactor off; no compact under the periodic compactor; no leaseExpiry beside the token provider
+	// 5. compatible; the token provider exactly where a workload needs it; no compact under the
+	// periodic compactor; no leaseExpiry beside the token provider
@@
-	// the token provider with the compactor off (decided 2026-11-26, notes/etcd-dist-f7.md, Handoff
-	// S2-2's option (a): etcd's NewServer is proved with auth on only without a compactor, cmp = true
-	// → on = false; the auth workloads compact nothing)
-	if c.Auth && c.Retention != 0 {
-		return fmt.Errorf("the token provider beside an auto-compactor")
-	}
 	return nil
```

**Go, the generator** (`examples/etcd/dist/deploy.go`, untrusted test code):

```diff
-// exactly if a workload needs it; the compactor off, in revision mode or in periodic mode (not beside
-// compact, nor beside the token provider); snapshots often or rarely.
+// exactly if a workload needs it; the compactor off, in revision mode or in periodic mode (not beside
+// compact); snapshots often or rarely.
@@
 	case 1:
-		if !auth {
-			c.CompactorMode, c.Retention = deployment.CompactorRevision, pick[int64](1, 10, 1000)
-		}
+		c.CompactorMode, c.Retention = deployment.CompactorRevision, pick[int64](1, 10, 1000)
 	case 2:
-		if !auth && !compact {
+		if !compact {
```

So `TestDist` (`DIST_RUN=1`) runs `[auth]` and `[authLease]` under both compactors, about half the time.

**Go, `TestWellFormed`** (`examples/etcd/dist/dist_test.go`, after :222's case):

```go
	bad.Cfg.CompactorMode, bad.Cfg.Retention = deployment.CompactorRevision, 1
	if err := WellFormed(bad); err != nil {
		t.Errorf("auth beside the revision compactor failed: %v", err)
	}
	bad.Cfg.CompactorMode, bad.Cfg.Retention = deployment.CompactorPeriodic, int64(10*time.Second)
	if err := WellFormed(bad); err != nil {
		t.Errorf("auth beside the periodic compactor failed: %v", err)
	}
	bad.Cfg.CompactorMode, bad.Cfg.Retention = "", 0
```

and an `[authLease]` run of each in the robust harness (`TestDist` with a fixed seed, or two named
deployments), as the non-vacuity evidence that the auth workloads get past startup and run their
checks while the compactor compacts.

**Lean, untrusted** (all in `D/`):
- `DeploymentDefs.lean:260`: delete `(d.cfg.auth = true → d.cfg.compactor = .off) ∧` and the docstring's
  "the token provider only with the compactor off (… `NewServer`'s `cmp = true → on = false` excludes it
  under auth)"; delete `Deployment.WellFormed.authCompactorOff` (:381-389).
- `deployment/WellFormedLemmas.lean:49`: delete `(d.cfg.auth = true → d.cfg.retention = W64 0) ∧`, its
  destructuring (:229) and `rw [if_pos (hacmp ha)]` (:322).
- `deployment/WellFormed.lean:605-618`: the `hacmp` proof and its argument.
- `DeploymentClass.lean:581` `cmpOf_auth` stops holding; its five uses (`TopLevelRobustness.lean:216`,
  `StartAuth.lean:128,231`, `crash/ClusterStartCC.lean:162`, `Start.lean:844`) feed `ClusterOk`'s
  `on = true → …`, deleted with it.

## 4. Axiom reach, with polarity

The nomention scan at `48fde23594`: `nomention` lines for `KVNames.cmp AEnv.cmp acModesOk plainEntryM
plainEntryOn cmpEntryOk kvCpOk v3compactor.bootCfg srvKVInvsOn compactPropOk kvCmpPermit` added to a copy of
every collection, `etc/tcb-report.py --check` (definitions unfolded as for the opaques): 189 (axiom, name)
pairs over **24 axioms**, exactly the nomode plan's 32 (`notes/nomode-n3.md:76`) less the six `view.*` and
`NewServer_dist`/`PeerServe_dist` (theorems now):
`EtcdServer.{leaseTimeToLive,monitorClusterVersions,monitorStorageVersion,rangeStream}.wp_proof`,
`etcd_noRefusal`, `etcd_dist.{Serve_dist,NewPeerHandler_dist,RequestProgress_dist,Watch_dist}.wp_proof`, and the
15 `etcd_dist.authd.*_dist.wp_proof`.

| Name | Axioms reaching it | Edit | Polarity |
|---|---|---|---|
| `v3compactor.bootCfg` (T5) | none | argument dropped | — (no trusted text) |
| `acModesOk` | none | deleted | — |
| `plainEntryM`, `plainEntryOn`, `cmpEntryOk`, `compactPropOk` (T6) | 24, 23, 24, 24 | gates open (inside `kvInv`/`kvInvOn`, under `inv`) | the invariant admits more logs: what it was at `cmp = true`. ax32 (the nomode-n3 lead's review of all 32 at `cmp = true`, 7421347316's condition): all still true, no premise needed. After T6 "at `cmp = true`" is "always": **that review is T6's reach check** |
| `kvCpOk`, `kvCmpPermit` | 21 | `cmp = false → c = -1` dropped | the floor is known less (off mode: what it was at `cmp = true`, covered by ax32; on mode: below) |
| `KVNames.cmp`, `AEnv.cmp` | 24 | read by the above; the field itself goes in B′ | B′ is a rename with no reads left (claim-the-same) |
| `srvKVInvsOn` | 4: `leaseTimeToLive`, `rangeStream`, `Serve_dist`, `NewPeerHandler_dist` | `γr.kv.cmp = false` dropped | **in the precondition** (`isServerReadM E.authOn`, through `srvKVInvsM true`, `ServerOnDefs.lean:278`): weaker, so the axiom **claims more**. **Not covered by ax32**: before B, `srvKVInvsOn` at `cmp = true` was unsatisfiable, so a review "at `cmp = true`" of its auth-on branch was vacuous |

**What needs a fresh review**: the four axioms above, with auth on over a store that compacts (the
auto-compactor's entries applied under auth, `x.crev` any revision the floor allows). On reading:
`rangeStream`'s post already allows mvcc's `ErrCompacted` in both modes (`Spec/…/EtcdServer__rangeStream.lean:43`),
as off mode needs; `leaseTimeToLive` reads no KV revision; `Serve_dist` and `NewPeerHandler_dist` claim per
request what the off-mode clauses claim with compaction (the gRPC server's Range/Txn/Watch with
`ErrCompacted`, the peer handler's snapshot send at the image's revision, `crevOf γk A` already in
`dbImageOn`). I expect all four to hold unchanged; the review is the `axiom` skill's attempt to
exhibit a panicking program, on each, at auth on with a compactor. No axiom's own text changes in B
(T6's definitions only; T8 edits proved specs; T7 is Go).

## 5. Size

| Step | Work | Estimate |
|---|---|---|
| B | T5/T6/T8 and the `NewServer` premises, their proofs (off-mode gates open: the ax32 review carries over); the proposer under auth: `EtcdServer.Compact`'s on-mode contract (only `specOff` today, `E/EtcdServer__Compact.lean`, 496 lines) and `compactorRun` under auth (`E/InvRunRes.lean:305`, 9 files); T7 | 5–7 days |
| 3a-ii | the apply arm under auth (~350 lines, notes/nomode-n3.md:311), the claim over `cmpLogOk`, `x.crev = crevOf γk A` in `kvAppliedOn` (~100 lines, 16 files), `merged_imageOn`/`merged_imageC` at `crevOf` (~50), a `crevOf_permit` twin over `kvInvOn` (~40, plus 5–10 per snapshot site) | nomode-n3 lead |
| D | watch, partition and auth examples onto `srvOnce_of_plan` (~20 lines each if the workload writes no key twice per revision) | 1–2 days |
| B′ | the field-drop script (~570 grep hits, false ones: `go_cmp`, `Spec/cmp/`, PkgTable, mvcc's `γ.cmp`) | 1 day |
