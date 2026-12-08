# Q1 (`pre`'s shapes) and sizing the three cluster writers

Read-only, from `/shared/etcd-grove-ba0` (branch `d6-r2/2026-12-08`, head `e2ca39c461`). Go at the etcd pin
`94728676f8` (`.lake/goose/etcd` in that worktree). Axiom reach from that worktree's `.lake/tcb.json` (Dec 8 17:13),
following the `dh` graph from each repository axiom. Nothing was built or translated.

## Task 1: can `pre` hold normal entries? Answer: (A), it is already excluded, because `pre = []`

**What `pre` is.** `ServerRaftNames.pre` (`Proof/.../etcdserver/SrvRaftLog.lean:121-126`) is "raft's committed log before
the server's start index". `ReqNames.raft := ρ.rd.raft` (`InvRequest.lean:2333`), so `ρ.rd.raft.pre` is that field.
`srvLogOf γ L = (γ.pre ++ L).map toM` (`SrvRaftLog.lean:133-134`). `srvRLogLb γ L` (`:398-399`) is a lower bound of
`srvLE γ L`, which is raft's log `pre ++ L` with `L` placed after `ai0`.

**The invariant that fixes it.** `srvRaftLogInv γ` (`SrvRaftLog.lean:1013-1018`) contains, unconditionally,
`⌜uint.Z γ.ai0 = γ.pre.length⌝ ∗ ⌜γ.pre = []⌝` (`:1014-1015`). `srvRaftLogInv_fresh` (`:1091-1092`) packages this as
`srvRaftLogInv γ ⊢ ⌜γ = ⟨γ.raft, [], W64 0⟩⌝`. So `pre` is always empty, and so is `ai0`, at a first start and also at
a restart. A restart's backend log is `RNNames.a0` (`InvRaftNode.lean:122-126`, `:587`: "a restart (`pre = []`)"), and
that log sits inside the `srvRLogLb` logs `A`, not in `pre`. Auth-on carries the same fact: `ServerOnDefs.lean:282`
gives `on = true → … ∧ γr.raft.pre = []`. Proofs already use it this way: `hpre0 : γr.raft.pre = [] := by rw [hraft]`
appears in `ApplyAllSnapLemmas.lean:130`, `SnapRecvOn.lean:543` and `StopImage.lean:234` (all from
`srvRaftLogInv_fresh`), and in `NewServerR.lean:2528` and `AppliedTable.lean:28` (`kvLeases_pre`).

**Chain.** `clusterWorkloadOk_of` (`BuildGap.lean:120-121`) already takes `srvRaftLogInv ρ.raft` as a premise, so any
context that has the v2 §1 chain also has `pre = []`. Then `ρ.rd.raft.pre ++ A = A`, and `A`'s `srvRLogLb` gives
`logShape` (or `logShapeOn`) of all of `A`. Nothing about `pre` is left to show. The lemma is a five-line wrapper
(unverified sketch):

```lean
theorem restLog_not_ckpt (ρ : ReqNames) (E) (A : List EntryModel) :
    kvInvOff ρ.raft ρ.kv ∗ srvRaftLogInv ρ.raft ∗ idNoZero ρ.ids ∗ srvRLogLb ρ.raft A ={⊤}=∗
      ⌜∀ m ∈ ρ.rd.raft.pre ++ A, m.typ = W32 0 → ∀ rq, apply.irrDecode m.data = some rq →
         apply.dispatchKind rq ≠ .leaseCheckpoint⌝
  -- srvRaftLogInv_fresh ⇒ pre = [] (List.nil_append); clusterWorkloadOk_of ⇒ logShape lm A;
  -- logShapeOn_not_ckpt ∘ entryShapeOn_of_entryShape (v2 §1). Auth-on: kvWork's logShapeOn, ServerOnDefs:282.
```

For v2: replace the "Open check (unverified)" paragraph with this. `kvLeasesOn_conf` is not needed.

## Task 2: proving `SetVersion`, `UpdateAttributes` and `SetDowngradeInfo` with bodies

### Where they are trusted today
- Goose config: `Code/go_etcd_io/etcd/server/v3/etcdserver/api/membership.toml`. It is `translate = ["!*", …]` with a
  per-function allow-list, and the three are not on it. Their siblings `AddMember`, `RemoveMember`, `PromoteMember`,
  `Version`, `Recover` and `SetVersionChangedNotifier` are on it and proved. They are names-only because of staging, not
  because goose cannot translate them. In `storage/schema.toml`, `MustSaveMemberToBackend` is translated and proved
  (msm-noax). `MustSaveClusterVersionToBackend` and `MustSaveDowngradeToBackend` are names-only.
- Rows: `apply.isCluster` (`apply/Contracts.lean:635-674`) and `apply.isClusterRest` (`:679-705`).
  `clusterApplyRest c` (`SnapRO.lean:290-297`) wraps `isClusterRest` behind the RO/RW lenses (`srvRestOwn`,
  `clusterBeOn`, `srvClusterRW`). It reaches the proofs two ways:
  1. the Link hypotheses `bootClusterRows.spec` and `bootClusterRowsR.spec` (`Spec/.../etcdserver/bootClusterRows*.lean`,
     `Link.lean:4459-4460`). These are unproved laws; their second conjunct is `clusterApplyRest c`.
  2. the posts of the interim axioms `bootstrap.wp_proof{One,Restart,Unserved,_dist}`, whose `bootOk` has
     `"#Hisc" ∷ clusterApplyRest` (`InvBoot.lean:479`, `InvRestart.lean:865`, `BootParts.lean:438`).

### The Go code (pin `94728676f8`)
- `UpdateAttributes` (`api/membership/cluster.go:467-494`, 28 lines). Under `c.Lock`/`defer Unlock`: if
  `c.members[id]` exists, set `m.Attributes = attr`, and if `shouldApplyV3` call `c.be.MustSaveMemberToBackend(m)`.
  Otherwise, an id not in `c.removed` hits `c.lg.Panic`, and a removed id gets `lg.Warn`.
- `SetVersion` (`:589-622`, 34 lines). Under the lock: `lg.Info` with `version.Cluster(v.String())` and `cid`/`localID`
  `.String()`, then `c.version = ver`, then `serverversion.MustDetectDowngrade(lg, semver.MustParse(version.Version),
  c.version)`. If v3, `c.be.MustSaveClusterVersionToBackend(ver)`. Then
  `ClusterVersionMetrics.With(prometheus.Labels{…}).Set(0/1)` for the old and new versions,
  `c.versionChanged.Notify()` if not nil, and `onSet(c.lg, ver)` (which is `api.UpdateCapability`).
- `SetDowngradeInfo` (`:809-817`, 9 lines). Under the lock: if v3, `c.be.MustSaveDowngradeToBackend(d)`; then
  `c.downgradeInfo = d`.
- `schema/membership.go:145-152` `MustSaveClusterVersionToBackend` (8 lines): `BatchTx`, `LockInsideApply`,
  `UnsafePut(Cluster, "clusterVersion", []byte(ver.String()))`, `Unlock`.
- `schema/membership.go:156-166` `MustSaveDowngradeToBackend` (11 lines): `json.Marshal(downgrade)` (error →
  `lg.Panic`), then the same put under the key `"downgrade"`.
- There is no v2store at this pin: no `mustUpdateMemberAttrInStore` and no `mustSaveClusterVersionToStore`.
- **Go LOC to verify: about 90** (71 in `cluster.go` and 19 in `schema`). Add about 20 generated lines if
  `DowngradeInfo` gets a jsongen codec.

### Callees: almost all specified and proved already
| callee | status |
|---|---|
| `RaftCluster.Lock/Unlock`, lock invariant `rcLockInvG` (`membership/Defs.lean:380-386`) | proved. Its `rcVerSlot` (`:199-202`) and `rcDgSlot` (`:204-212`, whose doc already names `SetDowngradeInfo` as a writer) already have the shape these writers need, and so do `memUrlsOk`/`allVoters` (`:214-220`: "attribute updates keep them") |
| `membershipBackend.MustSaveMemberToBackend` | proved (`Proof/.../schema/membershipBackend__MustSaveMemberToBackend.lean`, 254 lines) |
| `MustSaveClusterVersionToBackend` | names-only. New spec and proof, a near-copy of MSM without JSON |
| `MustSaveDowngradeToBackend` | names-only. New spec and proof; also needs `json.Marshal(*version.DowngradeInfo)`: no `jsonmodel_roots` entry and no `Marshal…` spec yet. Precedent: `MarshalVersionsPtr` with `jenc_Versions` (#85, `24554855b0`) |
| `semver.MustParse`, `Version.String` (`Spec/github_com/Masterminds/semver/v3/`) | proved |
| `version.Cluster` (api/v3), `version.Version` const | proved, translated |
| `serverversion.MustDetectDowngrade` | proved. Premise `svAccepts xs xc`; a pure bridge from the row's `semverAtMostServer s` is needed |
| `api.UpdateCapability` | proved |
| `prometheus.GaugeVec.With`, gauge `Set`; `ClusterVersionMetrics` | specs proved; the var is translated (metric-vecs) |
| `notify.Notifier.Notify` | proved. Needs `isNotifier n` and `isPkgInit notify` |
| zap `Info/Warn/Panic`, `zap.String`, `types.ID.String` | specs exist (used by `PromoteMember`/`RemoveMember`) |

No new trust-boundary spec is needed, apart from the optional DowngradeInfo JSON route (below).

### Goose
I expect the translation to work as is: the siblings use the same constructs (defer-unlock, `lg.Panic`, map lookup,
interface call on `c.be`, `prometheus.Labels` map literal; `prometheus.Labels` already appears in
`Code/.../api/membership.lean`). Steps:
- Add the three names to `membership.toml` and the two `MustSave*` to `schema.toml`.
- For the downgrade write, add `version.DowngradeInfo` to the etcd project's `jsonmodel_roots` (`etc/goose.py:652-661`)
  and its `JSONModel*` methods to that package's toml.
- No imports are missing: `semver`, `prometheus`, `notify`, both `version` packages and `encoding/json` are already in
  `imports`.
I did not try a translation; a scratch regen of the etcd project is the heavy part (half a day of build), not the risk.

### Restating the rows
Keep the `isClusterRest`/`isCluster` texts and prove them. Add `clusterApplyRest_of` in a linking module next to
`ClusterLaws.lean` (`isCluster_of`), the same pattern as stage 1. Its premises: `isRaftClusterG c RM`, the cluster's
read-only fields (`rcLgAddr ↦□ lg ∗ zapLoggerOk lg ∗ rcCidAddr ↦□ ∗ rcLocalIDAddr ↦□`, as `PromoteMember.spec` takes
them) and `clusterBeField`. Its conclusion is `clusterApplyRest c`. Each row is the method's new spec plus lens plumbing:
`cPre b` → `csContractA` for `MustSave*`, `srvRestOwn`'s `rbPart (restSet M)` → MSM's `rbPart S bk`, and `clusterMem` at
`restUpdateAttrs`. Then:
- `bootClusterRows{,R}.spec` drop their `clusterApplyRest` conjunct; `srvMembersDir` stays open.
- `bootOk`'s `#Hisc` can be derived instead of trusted.

Two text changes look unavoidable:
1. `SetVersion` calls `Notify` on `c.versionChanged`. `clusterApplyRest` gives only `∃ n, rcVersionChangedAddr c ↦□ n`,
   so it needs `n = null ∨ isNotifier n` and `isPkgInit notify`. That is a stronger wand premise, which weakens the
   statement.
2. The row's `semverAtMostServer s` must imply `svAccepts`. That is a pure lemma, and a premise change only if false.

### Which axioms move (tcb.json)
- `apply.cPre` is reached by **8** axioms; v2 says 7. They are `bootstrap.wp_proof{One,Restart,Unserved,_dist}`,
  `EtcdServer.{leaseTimeToLive,rangeStream}.wp_proof` and `etcd_dist.{NewPeerHandler_dist,Serve_dist}.wp_proof`.
  `bootstrap.wp_proofRestart` is probably the one v2 missed.
- `isClusterRest` and `clusterApplyRest` are reached by the 4 bootstrap axioms only. `apply.isCluster` is reached by the
  other 4.
- `srvApi.csContractA` is reached by 9: the 8 plus `auth.NewAuthStore`.
- `bootClusterRows{,R}.spec` are reached by no axiom: they are Link-hypothesis laws.

What follows:
- **Proving the three with the rows' text unchanged** moves no fingerprint. It closes the cluster-rows conjunct of the
  two Link laws, and the bootstrap axioms' `Hisc` becomes redundant.
- **Dropping `Hisc` from `bootOk`** moves the 4 bootstrap fingerprints, and it removes trust.
- **The notifier premise** (change 1) also moves those 4.
- **v2's `cPreW` generalization** now becomes a proof change in the rows. It still moves whatever states the rows: the
  4 bootstrap axioms (unless `Hisc` is dropped first) and the 4 `isCluster` consumers.

### Estimate (agent-days, including slow etcdserver rebuilds)
| item | days |
|---|---|
| goose config + regen + rebuild | 0.5 |
| specs (3 methods, 2 `MustSave*`) | 0.5 |
| `MustSaveClusterVersionToBackend` (copy of MSM) | 0.5 |
| `UpdateAttributes` (members map write; `memUrlsOk`/`allVoters`/`memSzOk` kept; the removed/unknown panic excluded by `id ∈ mem`) | 1 |
| `SetVersion` (version slot and ghostVar, `MustDetectDowngrade` bridge, metrics, Notify, `UpdateCapability`) | 1.5 |
| `clusterApplyRest_of` + Link and law edits + gates | 1–1.5 |
| **subtotal (SetVersion + UpdateAttributes)** | **≈5** |
| `SetDowngradeInfo` + `MustSaveDowngradeToBackend` + DowngradeInfo JSON codec (Versions precedent) | +1–1.5 |
| **total** | **≈6–6.5** |

**Recommendation:** this is at coordinator-E's one-week threshold.
- Prove `SetVersion` and `UpdateAttributes` with bodies (about 5 days). They are the two rows the workload reaches.
- Give `SetDowngradeInfo` an interim per-function axiom, `membership.RaftCluster.SetDowngradeInfo.wp_proof` in its own
  `Proof/` file with the row's statement. The workload never reaches it (`rqOk`/`adminKindOk` are False on
  `.downgradeInfoSet`), and proving it needs a new JSON codec. Retire the axiom when the codec lands.
