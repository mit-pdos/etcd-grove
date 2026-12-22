# Axiom review: `membership.RaftCluster.Recover.wp_proof` against its translated body, with `clusterImageOk_restModel`

Date: 2026-12-02. Reviewed read-only in the worktree `bootrestart-s3` (branch `s4a-backend/2026-12-02`),
by the `axiom` skill, for coordinator-E's rule (#50, 7357831405): an axiom over a translated body is
proved or reviewed against the body. Go code: the etcd fork as `etc/goose.py` pins it for project
`etcd` (`d60ae0595`, the clone in `.lake/goose/etcd`): `server/etcdserver/api/membership/cluster.go:255-301`
(`UnsafeLoad`, `Recover`), `:580-587` (`Version`), `server/storage/schema/membership.go:83-120, 180-230`,
`server/storage/schema/snapshotmeta/read.go:54-79`, `server/etcdserver/version/downgrade.go:42-76`,
`server/etcdserver/api/capability.go:63-83`. Since lean `56931fab21` `Recover` and `UnsafeLoad` are
translated with their bodies (`Code/go_etcd_io/etcd/server/v3/etcdserver/api/membership.lean`).

- Axiom: `Proof/go_etcd_io/etcd/server/v3/etcdserver/api/membership/RaftCluster__Recover.lean`
  (`membership.RaftCluster.Recover.spec`, `Spec/.../membership/RaftCluster__Recover.lean`).
- Its premise's only source, the axiom `membership.clusterImageOk_restModel`
  (`Spec/.../membership/clusterImageOk_restModel.lean`), over the opaque `membership.memBucketsOk`
  (`Proof/.../etcdserver/InvRest.lean:659`).
- Candidate future axiom: `membership.RaftCluster.Recover.specFolded` (PROPOSED,
  `Spec/.../membership/RaftCluster__RecoverFolded.lean`; a hypothesis of
  `bootstrappedCluster.Finalize.wp_proof`'s restart arm).

## Verdict: REFUTED (the pair, at the level of the statements); Go panic shown, Lean triple outlined, not built

`Recover.spec` claims that `Recover` re-establishes the cluster's lock invariant, including the version
slot `rcVerSlot` (`Defs.lean:185`: `c.version` nil only while the monotone counter `γcv` is at `0`;
once at `1`, a version). Its docstring's reason: "nil only if the slot was at `0`, because the image's
`cluster` bucket holds a version whenever the cluster's is set (`memBucketsOk`)". That clause of
`memBucketsOk` was added on 2026-11-23 (prove-ps2-bootstage1, #34 stage 1, "Widened"), after both
earlier reviews of these axioms (`clusterimage-ids.md`, `membership-alarm.md`).

But `memBucketsOk c …` is a **pure** proposition about a location `c`, and the only axiom that yields it,
`clusterImageOk_restModel`, yields it for **any** committed log `L'` with no premise relating `L'` to
`c`'s version slot: its `L` is tied to `c` only through the **ids** of `clusterMem c mem` (the ids form,
2026-11-06), and the ids are the boot log's at every `L` (its own docstring says so). So the axiom gives
`clusterImageOk c (restModel 0 boot boot).bk (restModel 0 boot boot).mem` (the boot log's image, whose
`cluster` bucket has no `clusterVersion` key) at any time, including after `c`'s slot has moved to `1`.
`Recover.spec` then accepts that image and claims the slot is kept; Go's `UnsafeLoad` sets `c.version =
ClusterVersionFromBackend()` = nil (`schema/membership.go:184-191`: no key, `return nil`), and the next
`c.Version()` returns nil (`cluster.go:583-585`) where `Version.spec` with `monoNatLbOwn γcv 1` promises
a non-null pointer.

The etcd server itself does not reach this: its callers use `L` = the applied log and `L'` = a snapshot
extending it (`ApplyAllSnapLemmas.lean:182`, `SnapRecvOn.lean:656`, `SnapRecvFacts.lean:528`), and in Go
a snapshot raft hands the server is past its applied index, so its `cluster` bucket holds every version
the server had applied. The statements, however, are about every program and every heap.

## The counterexample

### Go (runs and panics)

A test in a copy of the pinned fork (`server/axrev/recover_test.go`, kept outside the repository, under
the session's `tmp/axrev/`), `GOTOOLCHAIN=local` go1.27.3 (`etc/goose.py`'s `GO_TOOLCHAIN`):

```go
lg := zap.NewNop()
be, _ := betesting.NewDefaultTmpBackend(t)
mb := schema.NewMembershipBackend(lg, be)
urls, _ := types.NewURLs([]string{"http://127.0.0.1:2380"})
m := membership.NewMember("a", urls, "tok", nil)
c := membership.NewClusterFromMembers(lg, cid, []*membership.Member{m})
c.SetID(m.ID, cid)
c.SetBackend(mb)
mb.MustSaveMemberToBackend(m)
mb.MustSaveClusterVersionToBackend(semver.MustParse("3.6.0"))   // image 1: boot log + ClusterVersionSet
be.ForceCommit()
c.Recover(api.UpdateCapability)
v1 := c.Version()
if v1 == nil { return }                                          // the triple's null branch
tx := be.BatchTx(); tx.LockOutsideApply()                        // image 2: the boot log's (no version)
tx.UnsafeDelete(schema.Cluster, schema.ClusterClusterVersionKeyName); tx.Unlock()
be.ForceCommit()
c.Recover(api.UpdateCapability)
v2 := c.Version()
x := *v2                                                         // Version.spec (known): v2 ↦□ x
```

Output, 3/3 runs:

```
recover_test.go:35: first Recover: Version() = 3.6.0
recover_test.go:49: second Recover: Version() = <nil>
panic: runtime error: invalid memory address or nil pointer dereference
	.../axrev/recover_test.go:51
```

(Instead of deleting the key, a second backend from `backend.New` holding image 2 and a second
`SetBackend` give the same run; for the Lean side either works. For the proof, the cluster would be built
with `NewClusterFromURLsMap`, which has a spec, rather than `NewClusterFromMembers`, which has none, and
the version written by a raw `UnsafePut`.)

### Lean (outlined, not built: the task allowed no Lean edits)

The triple `{{ … }} prog {{ RET #(); True }}` from `Recover.spec`, `clusterImageOk_restModel.spec` and
proved specs only:

1. **The cluster, shared, with the apply thread's resources.** `NewClusterFromURLsMap`'s post is
   `clusterOwned` (`Build.lean:93`): `memAt c 1 ms mem`, `version ↦ null`, the mutex free. `SetID` makes
   `rcLocalIDAddr c ↦□ lid`; `memAt` splits into two halves (`clusterMem c mem` is one); `rcLockInv_boot`
   (`Defs.lean`) and the mutex's initialization give `isRaftCluster c` and a γcv. This is what
   `bootstrap`'s proof does for the server's cluster (`BootFinalizeR.lean`).
2. **The backend.** `backend.New`'s post (`newPostKM`, `InvNew.lean:168`) gives `isBackend`, `rbOwn`,
   the reader tokens (`bkRPool_intro`), `bOpen`, `wbTok`; the writes go through the proved batch-tx specs;
   `SetBackend.spec` (`RaftCluster__SetBackend.lean`) returns `clusterBeOn c d.be ∗ rbOwnIn d.γB S r`,
   exactly `Recover.spec`'s resources.
3. **The images' `clusterImageOk`.** `clusterImageOk_restModel.spec` at `L = boot`, `L' = boot ++ [cvs]`
   (image 1) and `L' = boot` (image 2), the members premise holding by the ids (a one-member boot log of
   `m`'s `AddNode`, `ccBootOk`/`ccWideOk` at a `cfg` containing `m`'s id; `clusterVerLogOk` of a
   `ClusterVersionSet "3.6.0"`: `semverValid`, `semverAtMostServer` of `3.8.0-alpha.0`). Its
   `srvRLogLb γ L'` is for a `γ` the axiom does not relate to `c`: here fresh names allocated by the
   proof (`isCommittedLogLb γ.raft.cl l` is mono-list lower bounds plus `cmtFacts`, whose `ev2At` is
   vacuous on a non-empty-V2 entry; the sealed definition is opened with `import all`, which the logic
   allows and only the API checker forbids), or a real single-node raft committing the entry.
4. **The run.** `Recover.spec` twice; `Version.spec` at `known = false` (null: return; else
   `monoNatLbOwn γcv 1`); `Version.spec` at `known = true` gives `v2 ≠ null ∗ v2 ↦□ x`, so `*v2` is safe.

Step 3's freshly allocated raft names are the one unnatural step. The gap does not depend on them: with
the server's own `γ` (`srvRLogLb γ boot` is a prefix of any committed log), the axiom gives the boot
image's `clusterImageOk` to the apply thread at any time.

## The other points, against the body

Each holds, given `memBucketsOk`'s other clauses (decodes, the local member, no removed member, no
downgrade record, an accepted version), which the restModel axiom ties to `L'`'s model:

1. **The members loop** (`cluster.go:282-293`). `snapshotmeta.ReadMembers` (`read.go:54-70`) puts
   `json.Unmarshal(v, &m)`'s result in the map; a value `null` would make `m` nil and the loop's `m.ID`
   a nil dereference, and a bad key panics in `MustParseMemberID`. Both are excluded by `memBucketsOk`
   ("every `members` entry a member's key and encoding under its own id"), true of the model's
   `memberEnc`. Survives.
2. **`ClusterVersionFromBackend`** (`membership.go:180-196`): panics on more than one key (impossible,
   one key name) and in `semver.MustParse` on an unparsable value: the model stores `semverNorm v` of a
   `semverValid` `v`. Survives (but for the slot, above).
3. **`DowngradeInfoFromBackend`** (`:200-230`): panics on a bad JSON or target version; the model's
   `cluster` bucket has no downgrade key (`clusterVerLogOk`: no `DowngradeInfoSet`), so it returns nil
   and the `downgradeInfo.Enabled` branch is not taken. Survives.
4. **`MustDetectDowngrade`** (`downgrade.go:42-55`): `lg.Panic` when `major.minor.0` of `3.8.0-alpha.0`
   is below the stored version; excluded by `semverAtMostServer` over every `ClusterVersionSet` of `L'`.
   (No lower bound, no `Fatal` path.) Survives, under the restModel axiom's premise `clusterVerLogOk L'`.
5. **`api.UpdateCapability`** (`capability.go:63-83`): returns on nil; else under its own global
   `enableMapMu` compares with `curVersion` (`IsValidClusterVersionChange`, no panic: `semver.New` and
   comparisons of non-nil versions) and stores the pointer `c.version` itself in `curVersion` (shared,
   read-only on both sides). The global state is never read by `Recover` and has no spec here. Survives.
6. **The removed map.** A fresh map from the empty `members_removed` bucket: `rcLockInv`'s `∅`. Survives.
7. **The lock.** `c.Lock()`/`defer c.Unlock()` on the mutex of `isRaftCluster`; `onSet` does not take
   it; the logger is `zapLoggerOk` (non-nil). Survives.
8. **Frame: `c.downgradeInfo`** (a caveat, not exploitable today). `UnsafeLoad` writes `c.downgradeInfo`
   under the lock, but neither `Recover.spec`'s precondition nor `rcLockInv` holds that field; the cluster's
   builder holds `downgradeInfo ↦ dp ∗ dp ↦ {Enabled: false}` (`clusterOwned`) and nothing takes it from
   it when the cluster is shared. A holder keeps `↦ dp` after `Recover` stored nil. No spec of an exported
   reader (`DowngradeInfo`, `IsReadyToDowngrade`) exists, so no program reads it through a proved triple
   yet; the first such spec over the builder's points-to would be refuted the same way. Fix: put the field
   in `rcLockInv` (or take it in `Recover.spec`).
9. **Cross-world angle (not tried).** `memBucketsOk`'s "the members include `c`'s local member" is, like
   the version clause, a pure fact about heap state (`c.localID`), derived by an entailment from persistent
   resources. Since `c.localID ↦□` is read-only, the clause is stable in one execution; a fresh-world
   derivation (`ctx-descs.md`'s `crossWorld`) would need the mutex invariant and raft lower bounds in the
   fresh world. Not attempted; the restatement below removes the need to.

## `Recover.specFolded` (PROPOSED) as a candidate axiom

Its shared case is `Recover.spec` verbatim (`specFolded_shared`), so it inherits the refutation. Its owned
case has no slot (the restart makes one afterwards, `rcVerSlot_recovered`, from the loaded value), takes
`downgradeInfo ↦ dp` and gives back `↦ null` (point 8 handled), and its version post (`nil` or a parsed
version) is what Go does. The owned case is sound as far as reviewed. Its "the local member among `ms'`"
leans on `memBucketsOk`'s local-member clause with `lid` from its own `rcLocalIDAddr c ↦□ lid` (point 9).

## Proposed restatement (not applied)

Remove the version clause from `memBucketsOk`: a pure proposition cannot say anything about the slot.
Then either

- **(preferred)** give the apply thread a half of the slot's counter (the lock holding the other half
  with `c.version`), and have `Recover.spec` take that half at `n` with the pure premise
  `⌜n = 1 → clusterVerIn r⌝` (`r`'s `cluster` bucket has the `clusterVersion` key: a decidable fact about
  the image, proved by the callers from `restModel` keeping the version along `L <+: L'`, and from the
  apply thread's invariant tying `n` to its applied log), returning the half; or
- tie `clusterImageOk_restModel`'s `L` to the apply thread's applied log through a resource (not only
  the members' ids), so that the clause's argument ("`c.version` came from `L`") becomes a premise.

Results resting on the two axioms (by `etc/tcb-collections`, not re-run: no build): `server`,
`snapshot`, `etcd-dist`, `putget-dist`, `k8s-dist`, `etcd-all-single-process`, `k8s-all-single-process`.
Their runs are not affected in Go (the server's calls are true instances), but the trust base holds a
false statement.

## Not tried

The Lean proof itself (step 5 of the skill: no Lean edits in this task). The closed (adequacy) form.
Interleavings (`Recover` is under the lock; its other readers take it).

## AR-8: the fix applied (2026-12-02, design (C′), approved by coordinator-E, #50 7358744674)

Branch `ar8-fix/2026-12-02`. This is not the restatement proposed above: (C′) needs no premise on
`Recover` at all. The slot was a monotone counter, which `Recover` cannot keep, since Go may load nil
after a version. It becomes a **ghost variable of "is `c.version` set"**, half in the lock invariant
and half with the apply thread. The apply thread is the only one that writes `c.version` (`SetVersion`,
`Recover`) and the only one that needs to know whether `Version()` is nil (`start`'s three
`ClusterVersion()` calls, `databaseFileMissing`'s two `Version()` calls). Every other caller reads
`Version()` with nothing lent and learns only "nil or a read-only version".

### The packet: before and after

**`rcVerSlot`** (`Proof/.../api/membership/Defs.lean`, defs):

```lean
-- before
iprop(∃ (vp : Loc) (n : Nat), membership.rcVersionAddr c ↦ vp ∗ monoNatAuthOwn γcv 1 n ∗
  (⌜vp = null ∧ n = 0⌝ ∨ ⌜n = 1⌝ ∗ ∃ x, vp ↦□ x ∗ ⌜apply.semverValid (semver.render x)⌝))
-- after
iprop(∃ (vp : Loc) (b : Bool), membership.rcVersionAddr c ↦ vp ∗ ghostVar γcv (1 : Qp).half b ∗
  (⌜vp = null ∧ b = false⌝ ∨ ⌜b = true⌝ ∗ ∃ x, vp ↦□ x ∗ ⌜apply.semverValid (semver.render x)⌝))
```

New vocabulary in the same file:

- `membership.rcVerAppAt c γcv b := isRaftClusterV c γcv ∗ ghostVar γcv ½ b`: the apply thread's half,
  with the lock it pairs with.
- `membership.rcVerApp c := ∃ γcv b, rcVerAppAt c γcv b`.
- `membership.rcVerTok c : Option (GName × Bool) → IProp`: `none ↦ True`, `some (γcv, b) ↦ rcVerAppAt c γcv b`.
- `membership.verRet v h := ∀ γcv b, h = some (γcv, b) → (v = null ↔ b = false)`.

`rcVerSlot_boot`, `rcLockInv_boot` and `rcVerSlot_recovered` (`BootFinalizeR.lean`) also return the
apply thread's half at the slot's value.

**`clusterBeOn`** (`Proof/.../etcdserver/InvRest.lean`, defs). It is the resource the apply thread owns,
in `srvObjsOn`, hence in `E.RO`:

```lean
-- before
def clusterBeOn (c be : Loc) : IProp GF := iprop(∃ (mbl lg : Loc), ⌜lg ≠ null⌝ ∗ … c.be ↦ … ∗ …)
-- after (the old body renamed clusterBeField, unchanged)
def clusterBeOn (c be : Loc) : IProp GF := iprop(clusterBeField c be ∗ membership.rcVerApp c)
```

**`Version.spec`** (`Spec/.../api/membership/RaftCluster__Version.lean`; proved in `RaftCluster__Version.lean`):

```lean
-- before
∀ (c : Loc) (γcv : GName) (known : Bool),
{{ isPkgInit … ∗ membership.isRaftClusterV c γcv ∗ (if known then monoNatLbOwn γcv 1 else True) }}
  c.Version()
{{ (v : Loc), RET #v; ⌜v = null ∧ known = false⌝ ∨
    ⌜v ≠ null⌝ ∗ (∃ x, v ↦□ x) ∗ monoNatLbOwn γcv 1 }}
-- after
∀ (c : Loc) (h : Option (GName × Bool)),
{{ isPkgInit … ∗ membership.isRaftCluster c ∗ membership.rcVerTok c h }}
  c.Version()
{{ (v : Loc), RET #v; (⌜v = null⌝ ∨ ⌜v ≠ null⌝ ∗ ∃ x, v ↦□ x) ∗
    membership.rcVerTok c h ∗ ⌜membership.verRet v h⌝ }}
```

The same change appears where the contract is lifted or used:

- `clusterVersionMono cl` (`Proof/.../etcdserver/InvStart.lean`): the `γcv` parameter is dropped.
- `clusterVersionOk s` (same file) is now `∃ cl, srvClusterAddr s ↦□ cl ∗ □ ∀ h, {{ rcVerTok cl h }}
  s.ClusterVersion() {{ … ∗ rcVerTok cl h ∗ ⌜verRet v h⌝ }}`.
- `EtcdServer.ClusterVersion.spec` (proved).
- `bootstrappedCluster.databaseFileMissing.spec` (proved): it takes `membership.rcVerApp bc.cl'` and
  gives it back, in place of the `γcv` parameter.

**`Recover.spec`** (axiom, `Spec/.../api/membership/RaftCluster__Recover.lean`): **the statement's text
is unchanged**. Its pre and post `clusterBeOn c d.be` now hold the apply thread's half (`∃ γcv b`), so
`Recover` holds both halves under the lock and sets `b` to whether it loaded a version. The post says
nothing about the new `b` (it is existential), and no premise is added. Only the docstring's slot
paragraph changes: "nil only if the slot was at `0` … `memBucketsOk`" is replaced by the
ghost-variable argument.

**`Recover.specFolded`, its shared case** (`Spec/.../membership/RaftCluster__RecoverFolded.lean`,
PROPOSED, a hypothesis of `Finalize`'s restart arm):

```lean
-- before (pre / post)
membership.isRaftCluster c ∗ clusterBeOn c d.be ∗ … / clusterBeOn c d.be ∗ backend.bkRPool … ∗ …
-- after: the field and the half side by side (Finalize builds clusterBeOn only after the call)
membership.isRaftCluster c ∗ membership.rcVerApp c ∗ … ∗ clusterBeField c d.be ∗ … /
membership.rcVerApp c ∗ backend.bkRPool … ∗ threadTok ∗ membership.clusterMem c mem' ∗ clusterBeField c d.be
```

`specFolded_shared`, which derives the shared case from `Recover.spec`, still proves it by unfolding
`clusterBeOn`. The owned case and the top level are over `clusterBeField`: the half does not exist yet.

**`memBucketsOk`** (`InvRest.lean`): the definition is unchanged (it is opaque). Its docstring's
**"Widened" clause** ("the `cluster` bucket holds a version whenever `c.version` is set") **is removed**.
The opaque is again what the earlier reviews (`clusterimage-ids.md`, `membership-alarm.md`) checked.

**`clusterImageOk_restModel`** (axiom): the text is unchanged. Its docstring's fifth bullet ("the
cluster version is present once `c`'s is set") is removed with the clause and replaced by a dated note.

**`bootOk` / `bootOkR`** (`InvBoot.lean`, `InvRestart.lean`) and **the posts of `bootstrap.wp_proofOne`,
`wp_proofRestart`, `wp_proofUnserved`, `wp_proof_dist`**: **no row's text changes**.

- The existing row `"HclBe" ∷ clusterBeOn bc.cl' d.be` now also hands out the apply thread's half
  (`rcVerApp`). That is the one more ghost resource the ruling asked for. It is carried by the row's
  definition, not by a new row, so the rows that etcd-grove-03's `etcd-crash-t7` and the S4-A change
  rewrite are untouched.
- `Finalize` (proved) builds the half in both arms. The first arm gets it from `rcLockInv_boot`, at
  `false`. The restart arm gets it from `rcVerSlot_recovered`, at the loaded value, after
  `databaseFileMissing` has borrowed it.

`EtcdServer.SetBackend.specFresh`'s post is over `clusterBeField`: a new cluster's field, before the
lock exists. The non-fresh `SetBackend.spec` keeps `clusterBeOn`, and the half passes through.

### Fresh review (the `axiom` skill), 2026-12-02

What was reviewed:

- `membership.RaftCluster.Recover.wp_proof`: the axiom. Its text is unchanged; its meaning changed
  through `clusterBeOn`.
- `membership.RaftCluster.Version.spec`: now the statement of a proved theorem. It is reviewed as the
  contract the counterexample abused.
- `clusterImageOk_restModel`, with `memBucketsOk` without the clause.
- The bootstrap axioms' strengthened posts.

1. **The counterexample, re-run.** `recover_test.go` (`recover-translated/recover_test.go`), go1.27.3,
   3/3 runs, as before (the Go code is unchanged): the first `Recover` gives `Version() = 3.6.0`, the
   second `<nil>`, and `*v2` panics at `recover_test.go:51`. **Its Lean triple is no longer provable.**
   - Step 4 of the outline needed `Version.spec` at `known = true` after the second `Recover`, with the
     witness `monoNatLbOwn γcv 1` from the first `Version()`. That witness no longer exists.
   - A caller of `Version()` now has two choices. It lends nothing (`h = none`): the post is "nil or a
     version", so `*v2` cannot be proved. Or it lends the apply thread's half at some `b`: then
     `verRet` says `v2 = null ↔ b = false`.
   - The program does hold the half: `SetBackend.spec`'s post `clusterBeOn` includes it. But the second
     `Recover` gives it back at an **unknown** `b` (the post's `∃ γcv b`), so the program cannot exclude
     `v2 = null`.
   - What the first `Version()` told the program (`b = true` then) does not survive `Recover`, which
     may change `b`, as Go may load nil. The only way to learn `b` again is to call `Version()`, which
     is what Go does.
   - No pure fact of `memBucketsOk` enters any more: the gap between the pure image premise and the
     slot is gone.
2. **`Recover.spec` against the body, the slot only.** The other points of the body (1-7 above) are
   unchanged.
   - `Recover` runs under the lock: `rcLockInv` gives the lock's half at `b₀`.
   - The precondition's `clusterBeOn` gives the apply thread's half at the same lock's `γcv`.
     `rcVerAppAt` carries its own `isRaftClusterV c γcv`, so the two halves are of one variable,
     whatever γ the precondition's `isRaftCluster c` names.
   - Both halves together update to `b' := (loaded ≠ nil)` (`ghostVar_update_halves`).
   - `UnsafeLoad`'s `c.version` is nil, or `MustParse` of the stored string: a fresh version whose
     rendering parses (point 2 above). Either way it re-establishes `rcVerSlot` at `b'`, and the half
     goes back in `clusterBeOn` at `b'`.
   - **Survives.** It is provable once the rest of the body is: the slot needs no premise.
3. **Can two threads hold the apply half?** No.
   - It is created once per cluster, by `Finalize`. Its only constructors are `rcLockInv_boot` and
     `rcVerSlot_recovered`, each from a fresh `ghostVar_alloc` paired with a fresh lock invariant.
   - It travels in `clusterBeOn`, which is not persistent and moves with `E.RO` (`srvObjsOn`).
   - `start` borrows it before the apply loop exists and gives it back before starting the loop
     (`srvBuiltRestartR_verApp`, in the new defs module `ClusterVerApp.lean`).
   - A program outside the server that builds its own cluster gets the half through `SetBackend` and a
     `Finalize`-like construction. That is sound for the same reason.
4. **`Version.spec`** is proved (`RaftCluster__Version.lean`), so nothing in it is trusted. The proof
   locks the mutex of the lent half's own `isRaftClusterV`, or of `isRaftCluster`'s γ when nothing is
   lent. `ghostVar_agree` of the two halves gives `verRet`.
5. **The bootstrap posts** (axioms `bootstrap.wp_proofOne`, `wp_proofRestart`, `wp_proofUnserved`,
   `wp_proof_dist`).
   - The added content is a half of a fresh ghost variable, paired with the cluster lock the same post
     creates.
   - It is true of Go in the sense these axioms are: `Finalize`, the code that makes the cluster,
     constructs exactly this, and `Finalize` is proved.
   - It adds no claim visible in Go: it is ghost only.
   - Attack tried: a client that uses the half to infer `Version() ≠ nil` without calling `Version()`.
     It fails: the half's value is existential in `bootOk` (`rcVerApp`). `SetVersion`'s trusted row
     (`isClusterRest`, through `roLens RO (srvRestOwn ∗ clusterBeOn)`) also gives `RO` back at an
     existential value.
   - **Survives.**
6. **`SetVersion`'s trusted row.** Its text is unchanged. Through the lens it now receives the half
   with `clusterBeOn`. This is true of Go: `SetVersion` takes the lock and sets `c.version` to a parsed,
   non-nil version (whether or not `shouldApplyV3`), so with both halves it sets `b := true`.
   **Survives.**
7. **`clusterImageOk_restModel` without the clause.** It is back to the statement that
   `clusterimage-ids.md` and `membership-alarm.md` reviewed (the clause was added after them). It was
   not re-attacked here beyond the slot.

**Open point: `c.downgradeInfo`** (point 8 above, unchanged by AR-8).

- `UnsafeLoad` writes `c.downgradeInfo`, but neither `rcLockInv` nor `Recover.spec` owns that field.
- The cluster's builder keeps `downgradeInfo ↦ dp` (`clusterOwned`), and nothing takes it from the
  builder when the cluster is shared. So the builder still holds `↦ dp` after `Recover` stored nil.
- It cannot be exploited today, because there is no spec yet of an exported reader (`DowngradeInfo`,
  `IsReadyToDowngrade`).
- Fix, when the first such spec comes: put the field in `rcLockInv`, or take it in `Recover.spec`, as
  `specFolded`'s owned case already does.

**Verdict after AR-8:** the refutation no longer applies. With the ghost-variable slot, `Recover.spec`
survives the attacks above.

## Proof attempt (2026-12-03, branch `recover-proof/2026-12-03`): stopped at the plan

Not retired. `notes/recover-proof.md` has the body step by step against its callees and what blocks a
proof: `memBucketsOk` is opaque with no laws (B1), `c.downgradeInfo` is written but owned by neither
`Recover.spec` nor `rcLockInv` (B2, point 8 above: `Recover.spec` is unprovable as stated until it is),
`MustReadMembersFromBackend`'s axiom gives no `Name`/`ClientURLs` (B3), and four names-only callees
have no spec (B4). Each needs a decision (a new axiom, trusted text, or the lock invariant).

## Proof attempt, second session (2026-12-03): stopped at R-B3

Still not retired. Done: `api.UpdateCapability` proved (point 5 above, now a theorem: no trust), with the
package fact `capInit` holding `curVersion` and the capability table. Point 8 (`c.downgradeInfo`) stays open:
its fix (R-B2's second form, `Recover.spec` taking the field) waits with the other statement changes for a
provable Recover. Stopped because R-B3's option (b) needs a codec registered at run time (the encoding/json
model reaches a `**Member` target only through `SetCodec`'s codec), which a jsongen core change alone cannot
give; `notes/recover-proof.md`, "R-B3, second session".

## Proof attempt, third session (2026-12-03): stopped at B7, nothing changed

Still not retired. Point 8 stays open (R-B2 not applied). R-B3 option (a), R-B1, B6, R-B2 and B5 were ruled, but
before applying them the whole body was checked against them. Two needs fail:
- `MustDetectDowngrade`'s premise `svAccepts` (point 4);
- the version slot's `semverValid (semver.render x)` (AR-8's `rcVerSlot`).

Both need facts about the values `semver.MustParse` returns that no spec gives: `NewVersion`'s axiom relates its
value to the string only through the opaque `semverIs`. So retiring the axiom needs a new trust-boundary fact;
`notes/recover-proof.md`, "Third session", has the routes. No review entry was written, because no statement
changed.

## Superseded: the version slot after a snapshot (2026-12-22, #102 item 11)

AR-8 found that `Recover.spec` could not claim the version stays set: nothing in it related the image to the version slot,
and `Recover` of a boot-log image after `SetVersion` loads nil. Since then the spec allowed that nil. It no longer does, and
the claim is now provable because `Recover` takes the missing relation: `membership.clusterVerTie c r`, half of the field
`c.version` with "if it is not nil, the image `r` holds the `clusterVersion` key". AR-8's counterexample has no such
resource. A running server has it: the image is of a committed log extending the applied one, and the key is never deleted
(`clusterVerIn_restModelAt`). `Recover.spec` is a theorem, not an axiom. See `notes/specs-only/ledger.md`, 2026-12-22.
