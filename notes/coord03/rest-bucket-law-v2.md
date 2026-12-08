# The rest-bucket certificate, per writer (v2, 2026-12-08)

Read-only draft from `/shared/etcd-grove-ba0` (branch `d6-r2/2026-12-08` at `e2ca39c461`). No Lean was changed or built.
v2 revises `/shared/tmp/coord-03/rest-bucket-law-draft.md` (v1) to coordinator-E's rulings and to the Go tests in
`/shared/tmp/coord-03/rest-tests/REPORT.md`. Abbreviations: `E/` = `Proof/go_etcd_io/etcd/server/v3/etcdserver/`,
`C/` = `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/crash/`, `L/` = `Spec/go_etcd_io/etcd/server/v3/lease/`,
`S/` = `Spec/go_etcd_io/etcd/server/v3/storage/schema/`. Reach figures come from that worktree's `.lake/tcb.json`
(meta head `30190ba8eb`, written Dec 8 17:13; it is **not** of `e2ca39c461`, so re-run after a3). "(unverified)" marks
what I did not check against Lean.

## 0. What changed from v1
- **No law and no axiom.** `kbIcLaw_srvRest.law`, `RestCertAx.lean` and the `d6-rest-law` collection are gone.
  v1 §2.1 stays: `imageMetaAt`, `restRowAt`, `restRowAtA`, `bkImgK`, `srvICK`, `srvICR`, `srvICF_of_KR`, `kbIcLaw_mono`,
  now in `C/RestCert.lean` (defs tier). `srvICR`'s certificate is a **lemma** there (§4), proved from the writers' specs.
- **Per-writer facts** (§3). Each rest writer's one canonical spec is generalized in place, with no `_rest` variant. A
  writer that is still unproved when a top-level result needs it gets its fact as an axiom in its own
  `Proof/<pkg>/<fn>.lean`. Today **every listed writer is proved** (§3 table), so no axiom is needed for them.
- `restRowAtA` gains the **auth index-0 arm** (§2). Tests (3): after a first-boot crash at n=0/1, `auth*` and `alarm`
  are both absent at index 0.
- `LeaseCheckpoint` is excluded by a **proved** fact (§1). Test (2) reproduced the half-applied entry under the alpha gate.

## 1. `LeaseCheckpoint`: excluded, provable from what exists
**Verdict: provable from existing invariants, with no gap for the log after `ai0`.** One open check remains for
`pre` (end of this section). The exclusion follows from the **KV invariant's entry shapes**, not from `cp = nil`.

The chain, auth-off:
1. `kvInvOff γ γk` (`E/InvRequest.lean:1173-1180`) keeps `kvWorkOff γ.raft γk L` of raft's committed log `L`
   (`srvRLog γ L`).
2. `kvWorkOff` (`E/InvRequest.lean:677-681`) has `logShape γk.lm L`.
3. Its persistent consumer form is `clusterWorkloadOk ρ E` (`E/InvBuild.lean:271-274`):
   `□ ∀ L, srvRLogLb ρ.raft L ={⊤}=∗ ⌜logShape ρ.kv.lm L ∧ …⌝`. It is proved by `clusterWorkloadOk_of`
   (`E/BuildGap.lean:120`) from `kvInvOff ρ.raft ρ.kv ∗ srvRaftLogInv ρ.raft ∗ idNoZero ρ.ids`.
4. `logShape` (`E/WorkloadDefs.lean:363`) is `∀ m ∈ L, entryShape lm m`. `entryShape` (`:357-360`) gives, for a normal
   entry with data, `∃ rq, irrDecode m.data = some rq ∧ (∃ id, …) ∧ rqShape lm rq`.
5. `rqShape lm rq` (`:351-352`) is `… ∧ ∀ log, rqSmall log rq → apply.rqOk lm log rq`.
6. `rqSmall` is `True` on `.leaseCheckpoint` (the `_` arm, `:326`), and `rqOk` is `False` there
   (`E/apply/Chain.lean:401`). So `rqShape lm rq` with `dispatchKind rq = .leaseCheckpoint` is `False`: take `log := []`.

Auth-on: `kvWork` (`E/KVAuthModel.lean:739-742`) has `logShapeOn`. `entryShapeOn` (`:676-679`) allows
`rqShape lm rq ∨ apply.adminKindOk rq`, and `adminKindOk` is `False` on `.leaseCheckpoint` (`_` arm,
`E/apply/Chain.lean:458-473`). The same `rqOk` arms also exclude `.alarm`, `.downgradeInfoSet` and every `auth*` kind
in auth-off (`Chain.lean:401-420`). Auth-on excludes `.alarm` and `.downgradeInfoSet`.

Corroboration (not needed by the proof):
- The server builds only `irrPut`, `irrDeleteRange`, `irrTxn`, `irrLeaseGrant`, `irrLeaseRevoke`, `irrCompaction` and
  the admin requests (`E/InvProposer.lean:63-117`), none with `leaseCheckpoint`.
- No member installs a checkpointer. `lessorInv` records `cp = nil` (`Proof/go_etcd_io/etcd/server/v3/lease/
  InvLessor.lean:1312-1313`), and `NewServer`'s premise is `featureIs … "LeaseCheckpoint" false` (`E/NewServer.lean:398`,
  `#Hlcp`; also `NewServerRAt.lean:422`, `MemberDir.lean:243`).
- `InvBoot.lean:286-289` is only the **comment** recording the deletion of `ckptEffectsOk`. H4 itself is the
  `featureIs` premise plus `lessorInv`'s `cp = nil`.
- These facts constrain only *this* member's proposer. `logShape` covers every committed entry, whoever proposed it.

New pure lemma (in `E/WorkloadDefs.lean` beside `rqShape_of_plain`, or in `C/RestCert.lean`):
```lean
theorem entryShapeOn_not_ckpt [GooseExts] {lm : lease.Mode} {m : EntryModel} {rq : apply.IRRModel}
    (h : entryShapeOn lm m) (ht : m.typ = W32 0) (hd : apply.irrDecode m.data = some rq) :
    apply.dispatchKind rq ≠ .leaseCheckpoint := by
  intro hk
  rcases h.1 ht with h0 | ⟨rq', hd', -, hs | ha⟩
  · simp [h0, apply.irrDecode] at hd                      -- empty data decodes to none (unverified)
  all_goals (rw [hd] at hd'; cases hd')
  · have := hs.2 [] (by unfold rqSmall; rw [hk]; trivial); unfold apply.rqOk at this; rw [hk] at this; exact this
  · unfold apply.adminKindOk at ha; rw [hk] at ha; exact ha
theorem logShapeOn_not_ckpt … : ∀ m ∈ L, m.typ = W32 0 → ∀ rq, irrDecode m.data = some rq → dispatchKind rq ≠ .leaseCheckpoint
```
(`entryShapeOn_of_entryShape`, `KVAuthModel.lean:684`, covers the auth-off `logShape` form.)

**Open check (unverified).** `restRowAtA` folds over `ρ.rd.raft.pre ++ A`, but `clusterWorkloadOk` speaks of
`srvRLogLb` logs, the entries after `ai0`. If `pre` (the entries up to `ai0`) can hold normal entries, the lemma also needs
`pre`'s shape. Look for a `kvLogPre`/`γk.log0`-style fact, or show that `pre`'s rest effect is the boot image's
(`kvLeasesOn_conf`, `KVAuthModel.lean:712`, covers a conf-only prefix).

**Docstring text** (on `restCert_srvICR`, §4):
> `LeaseCheckpoint` entries are excluded, not certified: `lessor.Checkpoint` writes one lease per `LockInsideApply` section
> (`apply/backend.go:99-107` loops over `Checkpoint` → `persistTo`), so a timer commit inside one entry stores its index
> with only some leases checkpointed (`issues/etcd-lease-checkpoint-entry-half-applied.md`, reproduced at the pin and at
> upstream main, gate `LeaseCheckpoint` alpha, default off). No committed entry is a `LeaseCheckpoint`:
> `logShapeOn_not_ckpt`, from the KV invariant's shapes (`rqOk`'s and `adminKindOk`'s `.leaseCheckpoint` arms are
> `False`). This holds because no member installs a checkpointer (`NewServer`'s `featureIs … "LeaseCheckpoint" false`,
> `lessorInv`'s `cp = nil`) and no client API builds the request.

## 2. `restRowAtA` with both index-0 arms (replaces v1 §2.1's)
```lean
/-- The buckets a first start creates after `initAndRecover`'s `ForceCommit` (`lessor.go:833`), filled as `restoreAlarms`
(empty `alarm`) and `NewAuthStore` (`authBucketsAfter`, `E/InvImage.lean:147`) leave them, each only if absent. -/
def bootFill (D : Data) : Data :=
  let D1 := if D.lookup go!"alarm" = none then D.insert go!"alarm" ∅ else D
  if D.lookup go!"auth" = none ∧ D.lookup go!"authUsers" = none ∧ D.lookup go!"authRoles" = none
  then authBucketsAfter D1 else D1

/-- (D3's `alarm` arm, 2026-12-07; the auth arm, 2026-12-08, `nonissues/etcd-first-start-auth-buckets-absent.md`)
At index 0 the db may lack `alarm`, or all three auth buckets, or both. -/
def restRowAtA [GooseExts] (γk : KVNames) (bl : List EntryM) (i : w64) (L : List EntryModel) (D : Data) : Prop :=
  restRowAt γk bl L D ∨ (i = W64 0 ∧ restRowAt γk bl L (bootFill D))
```
`imageRestAtA_iff` (v1 §2.1) becomes an implication `(bkImg's rest disjunction) → imageMetaAt i D ∧ restRowAtA …`,
proved by taking the alarm-only case through `bootFill` with auth present.
- The converse needs `bkImg`'s row to gain the auth arm too. That is a text change to `bkImg` (`C/BackendImage.lean:69-71`).
  `bkImg` is reached by no axiom (v1 §2.4), so no fingerprint moves.
- The restart readers must take it: `NewAuthStore` recreates the buckets, as the test shows. `imageRestAt_authAt`
  (`E/NewServerR.lean:1305`) then needs the arm's case (unverified effort).

## 3. The per-writer facts
**The vocabulary.** Every writer takes the batch lock's contract `srvApi.csContractA P f Pre Q Post`
(`Proof/go_etcd_io/etcd/server/v3/lease/MvccShapes.lean:89-90`), which is `Pre ∗ hookRun P f Pre Q ∗ (Q ={⊤}=∗ P ∗ Post)`,
or the cluster rows' `apply.cPre b` of it (`E/apply/Contracts.lean:98-99`).
- `hookRun` (`Spec/.../storage/mvcc/Api.lean:444`) already puts the hook before the close: the close consumes `Q`, the
  hook's output. With the server's hook (`hookSpec`, `E/InvServer.lean:215`), `Q` holds the moved index
  (`ciApplying ci i t`, `i = st.p + 1`).
- What is missing is that the close does not see the section's writes. The writes reach the caller's tracked buckets
  (`Rb rb'`, `rbPart`/`rbOwnIn`) only in the post, *after* `P` went back. So no `P` can tie the stored index to the rest
  buckets.

**The generalization.** The close gets the written buckets, and gives them back:
```lean
/-- (d6 rest certificate, 2026-12-08) **The critical-section contract whose close sees the section's writes** `B` (the
caller's tracked buckets after them): the hook, the writes, then the close at `Unlock`, before any commit there, as Go
orders them (`LockInsideApply`, `Unsafe*`, `Unlock`, `batch_tx.go:111-121`). `csContractA` is its `B`-blind case. -/
def csContractW (P : IProp GF) (f : GoFunc) (Pre Q Post B : IProp GF) : IProp GF :=
  iprop(Pre ∗ mvcc.api.hookRun P f Pre Q ∗ (Q ∗ B ={⊤}=∗ P ∗ Post ∗ B))
theorem csContractA_W : csContractA P f Pre Q Post ⊢ csContractW P f Pre Q Post B   -- frame B through the close
def cPreW (b : Bool) P f Pre Q Post B := if b then csContractW P f Pre Q Post B else Pre
```
- Put it in `MvccShapes.lean`, beside `csContractA`, and do not change `csContractA`'s body: 8 axioms reach it (below).
- Style versus B1's `csContractK` (`E/apply/Chain.lean:879-883`): `csContractK`'s close takes the channel's
  `Ch.O pend x` with a pure fact that the chain commits `pend`. The rest analogue takes the written bucket resource `B`
  instead. `KChan.O` takes `List mvcc.Change`, which is KV-only, so bucket data does not fit in `Ch` without widening it.
  Keep the two separate; a component writer that is also a KV writer takes both closes.
- Each writer's fact is then "the spec's `csContractA` becomes `csContractW … B`, with `B` the post's bucket term
  for the written arm". Callers adapt by `csContractA_W`, except the server's apply thread, which uses the close (§4).

| Writer (Go) | Spec file : abbrev line | `csContractA` at | written `B` (current post) | proof |
|---|---|---|---|---|
| `Lease.persistTo` | `L/Lease__persistTo.lean:30` | `:35` | `Rb (rbSet rb leaseName (u64Le id).reverse (leaseEnc id t r))` `:39` | theorem |
| `lessor.Grant` | `L/lessor__Grant.lean:52` | `:57` | `Rb (rbSet … (leaseEnc id (grantTTL mt ttl) 0))` `:73-74` (success arm) | theorem |
| `lessor.Checkpoint` | `L/lessor__Checkpoint.lean:32` | `:36` | `∃ t, Rb (rbSet … (leaseEnc id t rem))` `:44-46` (persist arm) | theorem |
| `lessor.Revoke` | `L/lessor__Revoke.lean:59` | (`hookRun` `:68`, end update `:72-74`) | `rbPart B.γB (· = leaseName) (rbDel r …)` `:94-95` | theorem |
| `MustSaveMemberToBackend` | `S/membershipBackend__MustSaveMemberToBackend.lean:63` | `:73` | `rbPart d.γB S (bkPut bk "members" …)` (post `:81-82` is its idle form) | theorem (`:113`) |
| `MustDeleteMemberFromBackend` | `S/…MustDeleteMemberFromBackend.lean:43` | `:55` | `rbPart d.γB S (bkPut (bkDel bk "members" k) "members_removed" k removedVal)` `:62-64` | theorem |
| `MustPutAlarm` / `MustDeleteAlarm` | `S/alarmBackend__MustPutAlarm.lean:40` / `…MustDeleteAlarm.lean:37` | `:48` / `:45` | `rbPart d.γB (· = "alarm") (bkPut/bkDel …)` `:55` / `:51-52` | theorems |
| auth ops (`authStore.UserAdd`, …, via `authBatchTx`) | `Spec/go_etcd_io/etcd/server/v3/auth/authStore__UserAdd.lean:34` (and the 11 siblings) | `:37` | the auth buckets at the op's result state, inside `authWR st M P f T Wb` (`Proof/.../auth/LatestTie.lean:182-185`); exact term **unverified** | theorems |
| `RaftCluster.SetVersion` → `MustSaveClusterVersionToBackend` | row of `apply.isClusterRest` (`E/apply/Contracts.lean:682-691`) and `apply.isCluster` (`:646-655`) | `cPre b (Pk B) f …` `:686`/`:650` | `RO (restSetVersion b s r)` | **trusted** Link hypothesis `h_etcdserver_bootClusterRows` (names-only) |
| `RaftCluster.UpdateAttributes` → `MustSaveMemberToBackend` | rows `:692-699` / `:656-…` | `cPre` | `RO (restUpdateAttrs b ⟨id, …⟩ r)` | trusted, same |
| `RaftCluster.SetDowngradeInfo` → `MustSaveDowngradeToBackend` | row `:700-704` | `cPre` | `RW` | trusted, same |

Notes on the rows:
- **Revoke** has no `csContractA`. Its `P` comes from the end update (`(S)`, 2026-12-08). Generalize that update in place
  to `Q -∗ rbPart B.γB (· = leaseName) (rbDel r leaseName (u64Le id).reverse) -∗ auEnd γ σ₀ dels iprop(|={⊤}=> P ∗ Y ∗
  rbPart …)`, and take the live arm's `rbPart` (`:94-95`) out of `Y`'s update. The KV deletes and the record's delete
  are one section: `UnsafeDeleteLease` at `lessor.go:359`, `txn.End()` at `:361`.
- **Membership/alarm**: the close sees the non-idle `rbPart` at `Unlock`. The idle `rbOwnIn` post is unchanged.
  `RaftCluster.AddMember`/`RemoveMember`/`PromoteMember` stay as they are: they are generic in `beSaveOk bi m mm Ps Qs`
  (`Spec/.../membership/RaftCluster__AddMember.lean:61`), whose server instance is the generalized
  `MustSaveMemberToBackend`.
- **`Renew`** writes no bucket with `cp = nil` (`lessor.go:412`, `:437` call `le.cp` only), so it has no fact.
- **Cluster rows**: `SetVersion`, `UpdateAttributes` and `SetDowngradeInfo` are names-only, so their rows are trusted.
  Generalizing `cPre` to `cPreW` there changes `isClusterRest`/`isCluster`'s text, which is a trust-boundary change.
- **Excluded writers**: `Checkpoint`, the alarm writers, `SetDowngradeInfo`, and every `auth*` op in auth-off are never
  reached by a committed entry (§1: `rqOk`'s arms). Under E's ruling they still get the fact in their spec, which is
  cheap; §4 uses only the reachable ones.

**Fingerprints and axiom reach** (closure of each repository axiom's `dh` graph in `tcb.json`):
- **Reached by no axiom:** all eight lease/schema writer specs above (`persistTo`, `Grant`, `Checkpoint`, `Revoke`,
  `Renew`, both membership savers, both alarm writers), plus `lease.leaseBackend`, `lease.lessorBackend`,
  `authApplyOkM`, `lessorApplyOk`, `alarmApplyOk` and `bootClusterRows.spec`. Generalizing these moves no fingerprint.
  It costs re-proving each `wp_proof`, all theorems, and every caller (`etc/importers.py --uses`).
- **`srvApi.csContractA`** is reached by 8 axioms: `bootstrap.wp_proof{One,Unserved,_dist}`,
  `EtcdServer.{leaseTimeToLive,rangeStream}.wp_proof`, `auth.NewAuthStore.wp_proof` and
  `etcd_dist.{Serve,NewPeerHandler}_dist.wp_proof`. Hence a new `csContractW`, with `csContractA` left alone.
- **`apply.cPre`**: 7 axioms, those 8 minus `NewAuthStore`.
- **`apply.isClusterRest` / `clusterApplyRest`**: 3 (the `bootstrap` ones).
- **`apply.isCluster`**: 4 (`leaseTimeToLive`, `rangeStream`, `Serve_dist`, `NewPeerHandler_dist`).
  So the cluster rows' generalization **moves 7 fingerprints** and is a trusted-text change: send it through axiom review.
- **`apply.isAuthStore`**: 5 (`NewAuthStore`, `leaseTimeToLive`, `rangeStream`, both `_dist`); **`authApplyOk`**: 1
  (`NewAuthStore`). The auth ops' rows inside `isAuthStore` (`E/apply/Contracts.lean:271`) **move 5 fingerprints**.
  Defer them: auth-off logs hold no auth entry, and the auth-on image row is not at `srvAuthSt0` anyway (§5, Q2).

## 4. The composition lemma (`C/RestCert.lean`, defs tier)
```lean
/-- **The rest buckets' certificate** (d6 "KV first, rest later", 2026-12-08, per-writer form; no law). Every commit of the
server's backend under its batch lock has its rest buckets at the model of the committed prefix ending at its own stored
index (`srvICR`), or the generation is retired. From the writers' specs: each committed entry's rest writes sit in one
`LockInsideApply` section, after the index hook (`csContractW`'s close). [LeaseCheckpoint text of §1.] -/
theorem restCert_srvICR (γ ρo cl γA π γB P γw γl γq γr γp d KB E)
    (hWork : clusterWorkloadOk ρo E)                                    -- §1's shapes (or `kvWork`, auth-on)
    (hTie  : srvRestMirror γA γB ρo)                                     -- the mirror's invariant, below (new def)
    : inv applyN (consInv γA TRow.triv (srvLink γ γw)) ∗ hWork ∗ hTie ⊢
        kbIcLaw γB P (mvccW d.gx)
          (batchLockInv γA (metaTMR cl π γB P (srvRow γ γw γl γp d ∗ srvRestRow γA ρo) (fun a => monoNatAuthOwn γq 1 (uint.nat a))))
          KB (fun _ S => srvICR γ ρo γr S)
theorem kbIcLaw_srvICF … : … ⊢ kbIcLaw … (fun Dn S => srvICF γ ρo γr γq D0 Dn S) :=
  kbIcLaw_mono srvICF_of_KR (kbIcLaw_conj (kbIcLaw_srvICK …) (restCert_srvICR …))
```
**Proof sketch.**
1. *The new row.* `srvRestRow γA ρo` is a new `Ir` conjunct in `metaTMR` (`E/CindexBackend.lean:346`):
   `∃ r, ghostVar γA.rm ½ r ∗ ⌜restRowAtA ρo.rd.kv γ.boot m.1 (pre ++ A_{m.1}) r'⌝`, the mirror of the writer's tracked
   view. The other half sits inside the server's `Rb`, as `Rb r := rbOwn γB r ∗ ghostVar γA.rm ½ r`. (Design
   unverified: the backend's `rbSide`, `InvBackend.lean:906`, ties the lock state's `rbData` to the client's `r`. Check
   that `obsInX` exposes it, i.e. `rbData P S = r` at the commit.)
2. *At a commit* (`kbIcLaw`'s step, `certK_get`): `P` gives `metaTMR`'s `hkOwn` at `S` (index `m.1 = metaIdxOf S`) and
   the mirror `r` with `restRowAtA … m.1 … r`. `rbSide` gives `rbData P S = r`, and the rest buckets are all tracked
   (`P.RB` on `mvcc.restBuckets`, unverified). That is `srvICR`.
3. *At each close* of a reachable writer (`Grant` → `persistTo`, `Revoke`, the membership savers via `AddMember`/
   `RemoveMember`/`UpdateAttributes`, `SetVersion`): `Q` (from `hookSpec`) moves the index to `i = st.p + 1`. `B` is the
   written view `r'`. The apply thread's entry fact (its `srvRest` tie, `restModel` step of entry `i`, which the
   apply chain already proves; one section per entry, Go test (2)) gives `r' ∈ restRowAt … (pre ++ A_i)`. Update both
   mirror halves to `r'` and restore `P`.
4. *Excluded entries* (`LeaseCheckpoint`, alarm, downgrade, auth in auth-off) never reach a close (§1 via `hWork`), so no
   close sees a multi-section entry.
5. *Boot-time writes* (`LockOutsideApply`: `initAndRecover`, `NewAuthStore`, `CreateAlarmBucket`,
   `MustCreateBackendBuckets`) run while `srvRow` is in its pending arm, at index `m0`. The first publication must show
   `restRowAtA` at `m0`, which is where §2's index-0 arms are used. A snapshot backend's mirror comes from
   `applySnapshot`'s image.

**Hypotheses** (exactly): `consInv`'s invariant at `srvLink` (as v1); `clusterWorkloadOk ρo E` (or `kvWork` for auth-on);
the new mirror row in `metaTMR`'s `Ir`. It takes no axiom: its inputs are the generalized writer specs, which the
apply-thread proofs consume, so the composed lemma needs no `=…_law_holds` either. If a top-level result needs it before
a writer is re-proved, that writer's fact goes as `axiom <fn>.wp_proof` in its own `Proof/<pkg>/<fn>.lean`, with one
`etc/tcb-baseline.txt` line each.

## 5. Open questions
1. **`pre`'s shapes** (§1 open check). This is the one place the exclusion might not yet follow from existing invariants.
2. **Auth-on images.** `imageRestAt`'s auth conjunct is `authBucketsAt srvAuthSt0 D` (`E/InvImage.lean:216-220`),
   which is false after an applied auth entry. An auth-on crash theorem needs `kvAuth γk L` there. Until then, defer the
   auth writers' generalization (5 axiom fingerprints).
3. **Cluster rows.** These are 3 trusted rows (`SetVersion`, `UpdateAttributes`, `SetDowngradeInfo`) inside
   `isClusterRest`/`isCluster`. `cPreW` there is an axiom-text change that moves 7 fingerprints. Alternative: a per-function
   spec `membership.RaftCluster.SetVersion.spec` (`Spec/.../membership/RaftCluster__SetVersion.lean`) with
   `axiom … .wp_proof`, and the rows restated over it. That matches the per-function-axiom ruling, but it is more text.
4. **Mirror vs. `rbSide`.** Step 2 of §4 rests on `rbSide`'s agreement reaching the commit observation (unverified). If
   it does not, `metaTMR` must hold a share of the tracked part itself, which `rbPartF`'s quarter split may allow.
5. **The `SetConfState` aside** (REPORT): it stores entry `i`'s `confState` with index `i-1` before `AddMember` moves the
   index. That is meta, not rest, and touches `confRowW`/`bkTermRow`, not this certificate.
