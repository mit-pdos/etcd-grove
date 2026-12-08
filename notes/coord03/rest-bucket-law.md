# The rest-bucket law: KV first, rest later (draft, 2026-12-08)

Read-only draft from worktree `/shared/etcd-grove-ba0` (branch `d6-r2/2026-12-08` @ `bad34be011`), etcd at the pin
`94728676f` (`.lake/goose/etcd` of that worktree). Paths: `E/` = `Proof/go_etcd_io/etcd/server/v3/etcdserver/`,
`C/` = `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/crash/`, `B/` = `Proof/go_etcd_io/etcd/server/v3/storage/backend/`.
No Lean was changed or built. The reach figures come from `.lake/tcb.json`, written by that worktree's B1 build
(2026-12-08 16:12), read through its `dh` graph.

## 1. The image row today

**Definitions.**
- `bkImg γ ρ i A D m` (`C/BackendImage.lean:64`) is one data's image. It holds `srvRLogLb ρ.rd.raft A`, then
  `i = ai0 + |A|`, then `imageRestAt … i (pre ++ A) D` or D3's index-0 arm with no `alarm` bucket, then `imageStOk`,
  `bkTermRow A D`, `mvccImage D (kvModel A) (crevOf A) u` (KV), `confAt γ.cl i m` and `confRowW γ.cl i D m`.
  `bkImgAny` (`:91`) is `∃ i A m, bkImg`, and `bkPayload` (`:96`) is `□ bkImgAny Dl ∗ □ bkImgAny Dn`.
- `imageRestAt γk bl i L D` (`E/InvImage.lean:216`) has four conjuncts:
  - meta: `dget meta ci = encMeta i`;
  - term: `∃ t, dget meta term = encMeta t`;
  - **rest:** `bkRestAtNAL (kvLeases γk L) γk.c0 bl L D` (`:195`). This is buckets `lease`, `alarm`, `members`,
    `members_removed` and `cluster` (`mvcc.restBuckets`, `storage/mvcc/InvStore.lean:95`) equal to `restModel`'s
    (`E/InvRest.lean:396`), with the lease records under some TTLs `f`;
  - **auth:** `authBucketsAt srvAuthSt0 D` (`:161`, over `authDataOf`, `:152`).
- `confRowW` (`E/InvCrashImage.lean:161`) reads the `members` bucket through `v3ConfStateIs` (`E/InvRestart.lean:312`).
  So the conf row depends on one rest bucket (Q1).
- `bkTermRow` (`E/InvCrashImage.lean:239`) and `metaIdxOf` (`C/BackendKeep.lean:54`).
- The commit certificate: `srvICF γ ρo γr γq D0 Dn S` (`C/KBStep.lean:44`) is `srvRetired γr ∨ □ bkImgAny S ∗ floors ∗
  monoNatLbOwn γq (idx S)`. The payload `srvKBWF` (`C/CrashImageK.lean:164`) holds `bkPayload`, and `srvKBWF_step`
  is proved at `srvICF` (`kbStepI`).
- The crash image passed to `NewServer` repeats the same rows inline: `srvCrashImageAt` (`E/InvCrashImage.lean:175`)
  and the keep form `srvCrashImageAtK`/`srvCrashImageK` (`:447`, `:482`).

**Where the row is certified (the crash path).**
- The backend law `kbIcLaw γ P W Pk KB IC` (`B/InvBackend.lean:2190`): for every commit, `obsInX S X` gives
  `□ IC Dn S`, and the inputs come back. It is used at the commit point through `certK_get` (`B/InvBackend.lean:2347`,
  `B/CommitK.lean:115`, `:334`) and installed by `cmt_alloc_crash` (`B/NewAlloc.lean:554`, from the opener's `kbIcM`).
  `kbIcLaw_conj` (`:2216`) conjoins two such laws.
- The server's instance, `kbIcLaw_srvICF` (step a3), is **not written yet**. Its sketch is d6 §13.10.4 ("sketched",
  `notes/etcd-dist-d6.md` ~5621), with step 8 "`imageRestAt` from `rbOwn`/`hkOwn`". That step is the piece the user
  defers.
- Consumers of the law: theorem A's `hR` = `memberFirstCrashR.law` (`C/MemberKeepSlot.lean:444`), `hNSC`
  (`NewServer.arm.law … (.crashed w)`) and `hF0e`'s backend half. All three are still hypotheses of
  `etcdBootCOff_holds` (`C/EtcdBootCOff.lean:73`), so nothing proved consumes the rest row at a crash today.

**The restart that reads it (the per-bucket restores).** `NewServer.wp_proofRG` (`E/NewServerR.lean:132`) reads the
image `Himg` (`srvDiskImageAt`, `E/InvRestart.lean:392`; the crash image converts through `srvCrashImageAt_disk`,
`E/NewServerRAt.lean:247`):
- **lessor** (`lease.NewLessor` → `initAndRecover`, `lessor.go:808`): `HbkR := Himg.2.2.1` (`bkRestAtNAL`), then
  `imageLeasesAtT_recs` (`E/NewServerR.lean:952-956`);
- **auth** (`auth.NewAuthStore`, `server.go:370`): `imageRestAt_authAt Himg` (`E/NewServerR.lean:1305`);
- **alarm** (`restoreAlarms`, `server.go:2437`): `imageRestAt_alarm` (`E/NewServerR.lean:1381`;
  `E/NewServerRFacts.lean:437`);
- **membership** (members, `members_removed`, `cluster`): `srvRestM_restart … HbkR` (`E/NewServerR.lean:2939`;
  `E/NewServerRFacts.lean:597`). The conf comes from `restart_imageConf` (`:527`; `E/NewServerRFacts.lean:185`, from
  the members clause).
- `bkImgAny_not_fresh` (`C/BackendImage.lean:104`, used in `C/KBStep.lean:239,255,746`, `CrashImageKLaw.lean:147`,
  `CrashImageKRFHolds.lean:320`) refutes fresh data through the rest model's `members` bucket (Q2).

On the graceful path (`StopShutdown.lean:311`, `:395`) the rest row is proved from the server's tracked view at the
stop, with no law. So `etcd_robust_nocrash` does not need the new law.

## 2. Proposed Lean text

**Design.** Keep the certificate the commit invariant stores, `srvICF`, and every restart consumer
(`srvCrashImageK`, `hR`, `hNSC`, `NewServer`) unchanged. Split only *where the certificate comes from*:
`kbIcLaw_srvICF` = `kbIcLaw_conj` of the proved KV law (`srvICK`) and the open rest law (`srvICR`), followed by
`kbIcLaw_mono` and `srvICF_of_KR`. Changing no existing definition's text means no fingerprint moves (§2.4).

### 2.1 The split row (new defs module `C/RestCert.lean`, beside `KBStep.lean`)
```lean
/-- `imageRestAt`'s meta and term rows (certified: `metaTMR`'s `hkOwn` at `S`). -/
def imageMetaAt (i : w64) (D : Data) : Prop :=
  dget D schema.metaName schema.ciKeyBytes = encMeta i ∧
    ∃ t : w64, dget D schema.metaName schema.termKeyBytes = encMeta t

/-- `imageRestAt`'s rest rows (the open law's): the rest buckets but auth as the model, auth at the start state. -/
def restRowAt [GooseExts] (γk : KVNames) (bl : List EntryM) (L : List EntryModel) (D : Data) : Prop :=
  bkRestAtNAL (kvLeases γk L) γk.c0 bl L D ∧ authBucketsAt srvAuthSt0 D

/-- With D3's index-0 arm (no `alarm` bucket yet). -/
def restRowAtA [GooseExts] (γk : KVNames) (bl : List EntryM) (i : w64) (L : List EntryModel) (D : Data) : Prop :=
  restRowAt γk bl L D ∨ (i = W64 0 ∧ D.lookup go!"alarm" = none ∧ restRowAt γk bl L (D.insert go!"alarm" ∅))

theorem imageRestAtA_iff {γk bl i L D} :
    (imageRestAt γk bl i L D ∨ (i = W64 0 ∧ D.lookup go!"alarm" = none ∧
        imageRestAt γk bl i L (D.insert go!"alarm" ∅))) ↔
      imageMetaAt i D ∧ restRowAtA γk bl i L D        -- `alarm` ≠ `meta` (as `bkImgRest_ci`)

/-- `bkImg` without its rest rows: KV, meta, term, conf (certified now). -/
def bkImgK (γ : SrvRaft) (ρ : ReqNames) (i : w64) (A : List EntryModel) (D : Data) (m : Membership) : IProp GF :=
  iprop(srvRLogLb ρ.rd.raft A ∗
    ⌜uint.Z i = uint.Z ρ.rd.raft.ai0 + A.length ∧ imageMetaAt i D ∧
      imageStOk (kvModel ρ.rd.kv A) (crevOf ρ.rd.kv A) ∧ bkTermRow A D⌝ ∗
    (∃ u : Bool, mvcc.api.mvccImage D (kvModel ρ.rd.kv A) (crevOf ρ.rd.kv A) u) ∗
    confAt γ.cl (uint.nat i) m ∗ confRowW γ.cl i D m)

theorem bkImg_iff (γ ρ i A D m) :
    bkImg (GF := GF) γ ρ i A D m ⊣⊢ bkImgK γ ρ i A D m ∗ ⌜restRowAtA ρ.rd.kv γ.boot i (ρ.rd.raft.pre ++ A) D⌝

/-- The certified half of `srvICF`. -/
def srvICK (γ : SrvRaft) (ρo : ReqNames) (γr γq : GName) (D0 Dn S : Data) : IProp GF :=
  iprop(srvRetired γr ∨ □ (∃ (i : w64) (A : List EntryModel) (m : Membership), bkImgK γ ρo i A S m) ∗
    ⌜uint.nat (metaIdxOf D0) ≤ uint.nat (metaIdxOf S) ∧ uint.nat (metaIdxOf Dn) ≤ uint.nat (metaIdxOf S)⌝ ∗
    monoNatLbOwn γq (uint.nat (metaIdxOf S)))

/-- **The open half**: the committed data's rest buckets are the model's at its own stored index. -/
def srvICR (γ : SrvRaft) (ρo : ReqNames) (γr : GName) (S : Data) : IProp GF :=
  iprop(srvRetired γr ∨ ∃ A : List EntryModel, srvRLogLb ρo.rd.raft A ∗
    ⌜uint.Z (metaIdxOf S) = uint.Z ρo.rd.raft.ai0 + A.length ∧
      restRowAtA ρo.rd.kv γ.boot (metaIdxOf S) (ρo.rd.raft.pre ++ A) S⌝)

/-- The halves give `srvICF`. The two prefixes agree (`srvRLogLb_prefix`, equal lengths), and `i = metaIdxOf S`
(`metaIdxOf_encMeta`). -/
theorem srvICF_of_KR (γ ρo γr γq D0 Dn S) :
    □ srvICK (GF := GF) γ ρo γr γq D0 Dn S ∗ □ srvICR γ ρo γr S ⊢ □ srvICF γ ρo γr γq D0 Dn S
```
In `B/InvBackend.lean` (backend-internal, a new theorem with no definition change):
`kbIcLaw_mono : (∀ Dn S, □ IC1 Dn S ⊢ □ IC2 Dn S) → kbIcLaw γ P W Pk KB IC1 ⊢ kbIcLaw γ P W Pk KB IC2`.

### 2.2 The open law (same module, `C/RestCert.lean`, defs tier)
```lean
/-- **The rest buckets' certificate (open law; d6 "KV first, rest later", 2026-12-08).** At the server's batch lock,
every data the backend commits has `lease`, `alarm`, `members`, `members_removed`, `cluster` equal to the rest model
at its stored index, and `auth`/`authUsers`/`authRoles` at the start state (`restRowAtA`), or the generation is
retired. Discharged by nothing yet: never a premise of a top-level statement; a top-level result that reaches it
gets it from the named axiom `kbIcLaw_srvRest.ax`. Binders as `kbIcLaw_srvICF`'s (step a3), fixed when a3 lands. -/
abbrev kbIcLaw_srvRest.law : Prop :=
  ∀ (γ : SrvRaft) (ρo : ReqNames) (cl : Cluster) (γA : ApplyNames) (π : ApplyPhys) (γB : BNames) (P : BParams)
    (γw γl γq γr : GName) (γp : mvcc.KBReal → GName) (d : mvcc.KBReal) (KB : Data → Data → IProp GF),
    inv applyN (consInv γA TRow.triv (srvLink γ γw)) ⊢
      kbIcLaw γB P (mvccW d.gx)
        (batchLockInv γA (metaTMR cl π γB P (srvRow γ γw γl γp d) (fun a => monoNatAuthOwn γq 1 (uint.nat a))))
        KB (fun _ S => srvICR γ ρo γr S)
```
The premise list must be exactly what `kbIcLaw_srvICF` assumes (the batch lock at `srvRow`, `consInv`'s invariant,
`mvccW`). A weaker premise list (any `Ir`, any `W`) is **false**: a program using the backend directly commits
arbitrary rest bytes (§3, attack 1).

### 2.3 How it is passed, and who reaches it
- `kbIcLaw_srvICF` (step a3, `C/`, defs tier: a lemma, not a `wp_proof`) takes `(hRest : kbIcLaw_srvRest.law)`. Its
  body is `kbIcLaw_mono srvICF_of_KR (kbIcLaw_conj (KV part, proved) (hRest …))`.
- The law is then threaded as a hypothesis through the discharges of `hR` (`memberFirstCrashR_law_holds`), of `hNSC`
  (the crashed arm of `NewServer.arm.law`) and of `hF0e`'s backend half, including the snapshot backend's `kbIcM` in
  `applySnapshot`.
- It cannot be an `=…_law_holds` callee, because nothing proves it. The first top-level statement whose proof needs
  it applies `axiom kbIcLaw_srvRest.ax : kbIcLaw_srvRest.law`, in a new module `C/RestCertAx.lean` listed in
  `etc/tier-linking.txt` (or wherever coordinator-E puts law axioms). The same commit adds an `axiom` line to
  `etc/tcb-baseline.txt` and a collection `etc/tcb-collections/d6-rest-law.txt` (`roots .`, `axioms kbIcLaw_srvRest`).
- **Top-level results that would reach it:**
  - **today: none.** `hR`, `hNSC` and `hF0e` are hypotheses of `etcdBootCOff_holds`.
  - `etcdBootCOff_holds` (theorem A) reaches it once B4-R / crash-aware `NewServer` are proved and A drops `hR`/`hNSC`.
  - `etcd_robust` (crash) reaches it through A.
  - Expected not to reach it, to be confirmed by a reach scan after a3: `etcd_robust_nocrash` (graceful path, §1),
    `etcd_wal_safe` (WalTester, no backend) and `bbolt_etcd_robust` (no server).

### 2.4 Fingerprints (deep `dfp`, `.lake/tcb.json` of the B1 build)
- Reached by no axiom (absent from every axiom's `dh` closure): `bkImg`, `bkImgAny`, `srvICF`, `srvKBWF`, `confRowW`,
  `bkTermRow`, `srvCrashImageAt`, `srvCrashImageK`, `srvImgRowM`.
- `imageRestAt` is reached by `etcd_dist.Serve_dist.wp_proof` only. `v3ConfStateIs` likewise.
- `bkRestAtNAL`, `authBucketsAt`, `restModel`, `imageRestAtOn` and `mvcc.api.mvccImage` are reached by
  `etcd_dist.{NewPeerHandler,Serve}_dist.wp_proof`.
- `backend.kbIcLaw` is reached by 26 axioms: the §13.7 set less `bootstrap.wp_proofRestart`, which is absent from
  this build's closure.
- **The split as written moves no fingerprint.**
  - It adds definitions and theorems only. `kbIcLaw` is generic in `IC`, and `srvICF` keeps its text.
  - Do **not** restate `imageRestAt` as `imageMetaAt ∧ restRowAt`: that would move `Serve_dist`'s fingerprint.
    Re-restating `bkRestAtNAL`/`authBucketsAt` would also move `NewPeerHandler_dist`'s.
- **When the law becomes `kbIcLaw_srvRest.ax`:**
  - It is one new baseline line.
  - Its statement pulls server-internal definitions into the trust base. Three collections then fail with new
    `mention` lines: `srvRow`, `srvShareQ` and `srvImgIr` (`d6-a2-srvShare`, `nomention`), `srvLink`
    (`d6-a5-link`) and `metaTMR` (`d6-4a-metaTMR`, already mentioned by the four `bootstrap` axioms).
  - Also new in the TCB: `consInv`, `batchLockInv`, `kvStoreInv`, `srvShare`, `restRowAtA`, `srvICR`.
  - This TCB growth is the main cost (Q3).

## 3. Axiom-review brief (for the `axiom` skill; slug `rest-bucket-law`)

**Claim, in Go terms.** Take a member running etcd at the pin. At every bbolt commit of its backend
(`batchTx.commit`, `batch_tx.go:384` runs `OnPreCommitUnsafe` first), read the bytes committed in buckets `lease`,
`alarm`, `auth`, `authUsers`, `authRoles`, `members`, `members_removed` and `cluster`. They are exactly
`restModel(c0, boot, pre ++ A)` with the lease records at some TTLs no smaller than requested (`RemainingTTL` = 0,
`restGrantT`, `apply/RestLease.lean:65`), and auth at `bump bootState`. Here `A` is the committed log prefix up to the
`consistent_index` stored in the **same** commit. At index 0 the `alarm` bucket may be missing. The exception is a
backend whose file `db` no longer names. After a crash, bbolt holds the last such commit, so the restart's
`initAndRecover`, `NewAuthStore`, `restoreAlarms` and `RaftCluster.Recover` rebuild the model's state at the stored
index.

**Why believed.**
- (a) Every rest-bucket write of the apply thread runs under `LockInsideApply`:
  - lease: `persistTo` (`lease/lease.go:55-60`); `Revoke` deletes inside the KV txn (`lessor.go:343-361`);
  - auth: `authBatchTx.Lock` (`schema/auth.go:108-110`);
  - membership: `schema/membership.go:59,78,149,163`;
  - alarm: `schema/alarm.go:54,70`.
- (b) `LockInsideApply` (`batch_tx.go:111-121`) calls `txPostLockInsideApplyHook` (`server.go:2491-2497`), which moves
  the in-memory index to the applying entry *before* the write.
- (c) The pre-commit hook writes that index in the same bbolt transaction as the pending writes
  (`storage/hooks.go:45-46`). `authBatchTx.Unlock` even commits at once (`schema/auth.go:112-117`).
- (d) So the commit stores index `i` with exactly the rest writes of entries `≤ i`, *provided each entry's rest writes
  sit in one lock section*. Examples: one `MustDeleteMemberFromBackend` (`membership.go:74-81`) does both the delete
  and the `members_removed` put; one auth op runs inside one `Lock`…`Unlock`.
- (e) Boot-time writes run under `LockOutsideApply` (bucket creation, `initAndRecover` `lessor.go:808-833`,
  `NewAuthStore`'s `tx.Lock`) and commit with the unchanged index. They are model-idempotent at a restart.
- (f) A snapshot's db is the leader's committed data, an image by the same argument.

**Candidate counterexamples (try in this order).**
1. *Wrong instantiation.* If the final text loosens §2.2's premises (any `Ir`/`W`/`Pk`), write a program that opens
   the backend directly and puts garbage in `lease`. The law then gives a false pure fact (`restRowAtA`), checked by a
   `panic`. Also run the cross-world check (skill step 3) on `srvRow`'s persistent part `srvImgIr` (invariants anyone
   can allocate).
2. *Mid-entry timer commit.* Find an entry whose rest writes take two lock sections (a conf change's `AddMember` plus
   `SetVersion`; `ClusterVersionSet` plus a downgrade write; `RoleDelete`'s user rewrites, if split). Force the
   backend's `batchInterval` commit between them (gofail or a tiny interval), crash, restart, and compare the
   recovered membership/auth with the model at the stored index.
3. *First-boot window.* At a first start, crash between `initAndRecover`'s `ForceCommit` (`lessor.go:833`;
   `server.go:345`) and `NewAuthStore`'s commit (`server.go:370`). Auth buckets are absent while the index is 0, so
   `authBucketsAt srvAuthSt0` fails. D3 found the same class for `alarm`; check whether `auth` needs its own arm too.
4. *Lease checkpoint.* With checkpointing persisted (`shouldPersistCheckpoints`, `lessor.go:385`; cluster version ≥
   3.6), `Checkpoint` → `persistTo` writes `RemainingTTL > 0`, which the model's `leaseEnc id t 0` excludes. Check
   whether the deployments can enable `cp` or apply a `LeaseCheckpoint` entry.
5. *Alarm activation.* Exceed the quota (NOSPACE), or hit corruption: `Activate` → `MustPutAlarm`. The model's
   `alarm` bucket is always empty (`imageRestAt_alarm`). Check what excludes it (the quota/EFBIG env assumption,
   memory "maxBytes stall").
6. *`cluster` bucket.* `monitorClusterVersions` proposes `ClusterVersionSet`; `TrimClusterFromBackend`
   (`membership.go:66`, `LockOutsideApply`) deletes the bucket at boot. Check `restModel`'s `cluster` against both.

**Results resting on it** (once axiomatized): theorem A, then `etcd_robust`. Check with `etc/tcb-report.py --roots`
after a3.

## 4. Open questions
1. **Conf needs `members`.** `confRowW` reads the `members` bucket (`v3ConfStateIs`), so certifying conf now means
   certifying that bucket's decode now. The proposal keeps `confRowW` in `bkImgK` (proved) and leaves the members
   bucket's *exact bytes* in the law. Alternatives: move `confRowW` into the law (then conf is not certified), or
   certify the whole `members` bucket now.
2. **`bkImgAny_not_fresh`** refutes fresh data through `members` (rest). Under §2's design it keeps working (`srvICF`
   is unchanged). Any later design that stores only `srvICK` must re-prove it from the KV/meta rows. At `i = 0`,
   `encMeta 0 = none` does not refute a meta-only data, so it would rely on `mvccImage` needing the `key` bucket
   (unchecked).
3. **TCB growth vs. "per-function axioms"** (Upamanyu 2026-12-04). As an axiom, the law is a bridge over the server's
   composition, and it brings `srvRow`/`srvLink`/`consInv` into the trust base (§2.4). The alternative is per-writer
   laws (one per rest writer, `kbIcLaw_conj`'d), which is more text but each one per function. E to rule.
4. **Where the law axiom lives.** Per §2.3 it is `C/RestCertAx.lean`. Its tier (linking, via `etc/tier-linking.txt`,
   or defs) and its name (`kbIcLaw_srvRest.ax` vs `…_law_ax`) are E's call.
5. **Binders.** §2.2's binders follow d6 §13.10.4's sketch. The exact list waits on step a3's `kbIcLaw_srvICF`
   statement. Should the law be written after a3, or a3 written to this text?
