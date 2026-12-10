# I5's `memExact` in the cluster's lock invariant: the four `bootstrap` axioms' posts

Review of 2026-12-10 (fresh, non-author). Branch under review: `i85-bootdist-bdH/2026-12-10` @ `3ee03ad4d9` (#85 A9,
I5). Go at the etcd fork pin `ffcd2bf6e` (`etc/goose.py`, project `etcd`; read with `git show` in
`/shared/etcd-grove/.lake/go-src/etcd`). Reading only: no Lean was run, no Go test was written (no counterexample came
close enough to need one).

## The change

`membership.rcLockInv` (`api/membership/Defs.lean:376`) gains `⌜membership.memExact U mem ∅⌝`, and `rcLockInvG`
(`:471`) gains `⌜membership.memExactStatic U mem rm⌝` (`rm = ∅ → memExact U mem rm`), where (`:245`)

```
memExact U mem rm := (∀ k mm, mem !! k = some mm → mm.id = k) ∧ ∀ k, (U k).isSome → (mem !! k).isSome ∨ (rm !! k).isSome
```

The four trusted axioms reach it through their posts' `#Hrc ∷ membership.isRaftCluster bc.cl'` (and `#Hrcd ∷
srvClusterDir bc.cl' dir`, `HclBe`'s `rcVerAppAt`):

| axiom | file | post |
|---|---|---|
| `bootstrap.wp_proofOne` | `Proof/.../etcdserver/bootstrapOne.lean:80` | `bootOk` (`InvBoot.lean:464`) |
| `bootstrap.wp_proofUnserved` | `bootstrapUnserved.lean:91` | `bootOk` |
| `bootstrap.wp_proof_dist` | `bootstrapDist.lean:152` | `bootOk` |
| `bootstrap.wp_proofRestart` | `bootstrapRestart.lean:104` (`bootstrapRestartContract`, `InvRestart.lean:1108`) | `bootOkR` (`InvRestart.lean:829`) |

In every place the lock invariant occurs in these four statements it is in the post (produced), never in a premise.
`memberDirIs` (`InvApRes.lean:374`) loses `peerURLsOk pus`; it occurs only in `Hmembers`'s continuation argument
(`(∀ sl ms, … ∗ [∗list] memberDirIs … -∗ Φ) -∗ WP Members() {{Φ}}`, `InvBoot.lean:494`, `InvRestart.lean:854`), a
positive position: the axioms claim less there.

## Verdict

| axiom | verdict |
|---|---|
| `bootstrap.wp_proofOne` | **survives** |
| `bootstrap.wp_proofUnserved` | **survives** |
| `bootstrap.wp_proof_dist` | **survives** |
| `bootstrap.wp_proofRestart` | **survives** (the new conjunct follows from its premises and its old post) |

No counterexample. The new conjunct's only content about Go is "every member is stored under its own ID", which Go
does on every covered path; its second clause is about a URL map `U` that the posts quantify existentially.

## What `U` is at each axiom

Not the specs' `U : BootURLs` (the configuration's URLs; same letter, a different object). In all four posts the
lock's `U` is existential:

- `membership.isRaftCluster c := ∃ U, isRaftClusterU c U` (`Defs.lean`, after `:430`);
- `srvClusterDir c dir := ∃ U, isRaftClusterU c U ∗ ⌜∀ k us, U k = some us → us = dir k⌝` (`PeerUrls.lean:38`);
- `rcVerAppAt c γcv b := (∃ U, isRaftClusterV c γcv U) ∗ …` (inside `clusterBeOn`).

No post names a particular `U` (`bootClusterRows.spec`, which needs `isRaftClusterU c (memUrls (bootGo.memMap U
token))`, is applied inside `Finalize`'s proof, not to an axiom's post). So whoever satisfies the post picks `U`.
With `U := memUrls mem` (the members' own URLs), the second clause of `memExact` is `memExact_self`'s (`Defs.lean:250`)
and needs only the first; `memUrlsOk U mem` holds by `memUrlsOk_self`; and `srvClusterDir`'s `U ⊆ dir` holds for
`memUrls mem` whenever it held for any `U` with `memUrlsOk U mem` before the change (`memUrls mem` is pointwise below
such a `U`). The proved routes pick exactly this:

- first start: `memUrls (bootGo.memMap U cfg.InitialClusterToken')` (`bootstrappedCluster__Finalize.lean:155-158`,
  `:175-176`, `:185-197`), i.e. the URL map of the members `NewClusterFromURLsMap` built;
- restart: `memUrls mem'`, the members `Recover` loaded (`bootstrappedCluster__Finalize.lean:459`, `:484-485`).

So the restart's `U` is tied to the recovered members by construction: it is never the boot URLs, and there is no
`U` "the recovered cluster need not contain".

## Attacks tried

### A1. A member stored under a key other than its ID, first start (`One`, `Unserved`, `_dist`)

Scope: `bootCfgFresh` (`InvBoot.lean:708`): `NewCluster' = true`, no discovery; WAL absent, or unsaved and discarded
(`bootstrap.go:76-100` sets `haveWAL = false`). So `bootstrapCluster` takes `bootstrapNewClusterNoWAL`
(`bootstrap.go:405-406`, `:451-486`).

- `NewClusterFromURLsMap` (`api/membership/cluster.go:81-95`) inserts each entry's `NewMember` as
  `c.members[m.ID] = m` (`:91`), after refusing a duplicate ID (`:85-87`) and ID 0 (`:88-90`). Keyed by ID.
- Nothing between it and `bootstrap`'s return writes `c.members`: `MemberByName` (clone), `isMemberBootstrapped`
  (reads the remote cluster into another object), discovery skipped; `Finalize` without a WAL does `SetID`, `SetBackend`
  (`cluster.go:247-250`: sets `be`, creates buckets) and `ValidateMaxLearnerConfig` (reads), and no `Recover`
  (`bootstrap.go:584-598`); a leftover backend file's `members` bucket is not loaded on this path. `bootstrapRaft`
  reads `MemberIDs`/`Member`.
- The post also pins the lock's map to `memBoot γ.boot` (`Hmem`, `InvBoot.lean:518`; the halves agree), and
  `memBoot` (`InvRest.lean:360`) inserts each entry under `cc.nodeId` with `ccMemberAt cc = {… with id := cc.nodeId}`:
  keyed by ID by definition.

Outcome: blocked. Mechanized too: `Finalize.wp_proofFirstGen` builds the lock with
`memExact_self _ (bootGo.memMap_some …).2` (`BootParts.lean:251`), over the proved
`NewClusterFromURLsMap` (`memIdsOk_memOfList`). `bootstrap.wp_proof` (`bootstrap.lean:343`) proves `bootstrap.spec`
over these, `specOne_of_spec` (`BootOneDefs.lean:30`) gives `specOne`, and `bootstrap.wp_proof_distG3`
(`bootstrapDistG.lean:675`) proves `specDist` over the same `Finalize.specFirst`. `specUnserved` has no proved twin,
but its path to the cluster is the same Go code (it differs only in what the GETs of `isMemberBootstrapped` meet).

### A2. An ID that `U` names that is neither a member nor removed, first start

With the boot URLs as `U` (the proved route's `memUrls (bootGo.memMap …)`), `U`'s IDs are the IDs `NewMember`
computes from the initial-cluster entries, and `NewClusterFromURLsMap` puts every entry's member in the map or
returns an error (`cluster.go:83-92`). On an error `bootstrap` returns it and the post is `err ≠ nil` only. With `U`
existential the clause is satisfiable regardless (see "What `U` is"). Outcome: blocked.

Not covered, for the record: a join (`initial-cluster-state=existing`, `bootstrapExistingClusterNoWAL`,
`bootstrap.go:419-449`) rebuilds `local.members` keyed by the remote IDs (`ValidateClusterAndAssignIDs`,
`cluster.go:755-783`): still keyed by ID, but no longer the local `NewMember` IDs, so a `U` built from the local
configuration would be wrong there. Excluded by `NewCluster' = true`; with the existential `U` it would still not be a
counterexample.

### A3. Restart: a recovered member under a key other than its ID

Go's loader lets the stored JSON override the key: `snapshotmeta.ReadMembers` (`server/storage/schema/snapshotmeta/
read.go:54-70`) does `memberID := MustParseMemberID(k)`, `m := &Member{ID: memberID}`, `json.Unmarshal(v, &m)` (which
overwrites `ID` when the value has an `"id"`), `members[memberID] = m`. So a `members` bucket holding key `A` with a
member whose JSON `id` is `B` loads `mem[A].ID = B`, breaking `memExact`'s first clause. This is the only Go-level way
to break the new conjunct at a restart.

It is excluded by the restart contract's premises: `membership.clusterImageOk (restModel (W64 0) γ.boot L).bk
(restModel …).mem` (`InvRestart.lean:1132`; at the snapshot arm `Ls`, `:1194`) is `memBucketsOk`
(`InvRest.lean:843-858`): each member `mm` of the model under key `memberKey id` with value `memberEnc mm` and
`mm.id = id`, nothing else in `members`, `members_removed` empty; and `imageRestAt` (`:1138`, `:1202`) pins the
backend's buckets to the model's. So the loaded JSON's ID is the key. The post's `Hmem ∷ clusterMem bc.cl'
(restModel (W64 0) γ.boot L).mem` (`InvRestart.lean:876`) pins the lock's map to that model, whose keys are IDs by the
same premise (and by construction: `memBoot`, `ccRest` inserts `ccMemberAt m` under `m.nodeId`, `restUpdateAttrs`
keeps the ID, `apply/RestModel.lean:121-127`). In real etcd the bucket is written only by
`MustSaveMemberToBackend` (`schema/membership.go:50-61`: key `BackendMemberKey(m.ID)`, value `json.Marshal(m)`), so
only a corrupted or hand-edited `db` reaches the mismatch; not an etcd bug, nothing filed.

Outcome: blocked by the premise. The new conjunct is implied by the premise and the old post
(`bootstrappedCluster__Finalize.lean:484`: `memExact_self mem' (fun k mm h => (Himg.1 k mm h).1) ∅`), and the restart
statement has a proved twin, `bootstrap.wp_proofRestartContract` (`bootstrapRestartBranch.lean:1370`, `specRestartContract
= specRestart`).

### A4. Restart: `U` the boot URLs, a boot member missing from the recovered cluster

The question's main suspicion. Not reachable: the post never fixes `U` (see "What `U` is"), the proved route takes
`U := memUrls mem'` of the loaded members, and the recovered removed map is empty by `memBucketsOk` (that part was
already claimed before: `rcLockInv`'s `rp ↦$ ∅`). (Under `ccApplyOk`, `SrvRaftLog.lean:491`, the model log has only
`AddNode`s of boot nodes, so the recovered members are in fact the boot members; not needed for the verdict.)

### A5. The guard: is the static `rcLockInv` held by code that ran `RemoveMember` or a new-ID `AddMember`?

- `RaftCluster.RemoveMember.spec` (`Spec/.../RaftCluster__RemoveMember.lean:48-61`) takes `isRaftClusterG c (rcDyn γ)`
  only. No proof instantiates it: `EtcdServer.applyConfChange.wp_proof` lists `hRemove` (`:499`) and never applies
  it; `ccApplyOk` admits only `AddNode` (`m.type = 0`) of a node of the boot configuration (plain or promote); `rcDyn`
  appears nowhere else but `Defs.lean` and that file's `rcDyn_insert`. No proof creates an `rcDyn` cluster, and no
  example (`Proof/github_com/...`, `etcd_dist` included) names `RemoveMember` or `rcDyn`. Go's `RemoveMember`
  (`cluster.go:429-465`) sets `c.removed[id] = true`, which the static form (`rp ↦$ ∅`) could not keep anyway; if a
  future dynamic instance is used, `memExactStatic_delete` makes the clause vacuous after a removal, as designed.
- `AddMember` runs on the static cluster (`applyConfChange.lean:312` with `v3 = true`, `:643` with `false`, both
  `rcStatic`). Its spec (`RaftCluster__AddMember.lean:52-69`) inserts at `mm.id` (`cluster.go:405`:
  `c.members[m.ID] = m`), so the first clause holds, and the second only grows. With `v3`, its premise
  `(mem !! mm.id).map peerURLs = some mm.peerURLs` says the ID is already a member (a re-add); without `v3` Go writes
  nothing (`:416-423`). Proved (`RaftCluster__AddMember.lean:67`), not trusted.
- The other writers under the static lock: `UpdateAttributes`/`PromoteMember` rewrite in place keeping the ID
  (`memExactStatic_set`), `Recover` loads the same keys (`memExact_of_map`, B6′), all proved. The one trusted lock
  holder, `membership.RaftCluster.String.wp_proof` (`Spec/.../RaftCluster__String.lean:27`), only reads
  (`cluster.go:213-229`): the stronger invariant gives it more and asks nothing back.

Outcome: the unguarded static form is never held across a `RemoveMember`; `AddMember` keeps it.

### A6. `memberDirIs` without `peerURLsOk`

A weakening of a produced fact. A consumer that used `peerURLsOk` from `Members()` would now fail to prove, not
become unsound; the change's comment says no reader used it (`InvApRes.lean:371-373`). Outcome: no soundness
question.

## Not tried

- No Lean run: the claims about the proved twins (`bootstrap.wp_proof`, `wp_proof_distG3`,
  `wp_proofRestartContract`, `Finalize`) rest on reading the sources at `3ee03ad4d9` and its commit messages
  ("lean-check clean"), not on a build.
- The join and discovery paths, excluded by `bootCfgFresh`.
- `specUnserved`'s network premises (unchanged by this change; reviewed in `bootstrap-dist.md` and its successors).
