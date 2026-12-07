# Plan: prove `wal.ValidSnapshotEntries.tornLaw` (TORN-1, read-only, 2026-12-07)

Read off lean `e791c20920`, `b4r-wire/2026-12-06` `305e08f651`, `s6-wal/2026-12-03` `9a573cbf25`.
Paths: `S/` = `Spec/go_etcd_io/etcd/server/v3/`, `P/` = `Proof/go_etcd_io/etcd/server/v3/`, `W/` = `P/storage/wal/`.

## Verdict

The route works. Two things change it from the brief:
- **The WAL already proves the "pairs ⊆ H0" fact at the crash, then throws it away.** `tail_decodeB`
  (`W/TailCrashPure.lean:827-840`) concludes that every record the reader accepts past the head is
  `z.typ = 0 ∨ z ∈ R.drop j`, where `R` is the pre-crash history's intended last-segment records.
  `crashTo_tailL` weakens this to `RecEnc` at `W/TailCrash.lean:630` (`exact .inr (hRnc j hhdr z h).2`).
  `RestEnc` (`W/Abs.lean:386`) is that weakened form. So step 1 needs no new crash reasoning, only a
  stronger invariant to carry what is already proved. The W1 byte-9 caveat (`notes/axiom-review/tornlaw-vse.md`,
  "A caveat of the model") looks moot: both crash paths give each byte as old-or-zero (`TailVals`,
  `TailCrashPure.lean:169`; `hvals` in `restEnc_transferB`, `TailCrashRep.lean:469`). `decStep_congrB` then
  gives the same record or a type-0 record, never another writer type. Check this in W1.
- **The server-side fact is K-4's `srvSnapSd`, not a new invariant.** On b4r-wire `P/etcdserver/SrvKeepPayload.lean:51`
  has `srvSnapSd γd γf j := snapSaved γd j ∨ monoNatLbOwn γf j`. Here `γf` is the backend's durable-index floor,
  whose authority `srvKB`/`srvKBC` bounds by every crash data's stored index (`f ≤ metaIdxOf D`). It is meant to
  be the WAL's snapshot hook `WalNamesK.sd` (`P/etcdserver/InvWalCrash.lean:244`). Then
  `walHistCertsK`'s `walHistCerts cl sd (Hs.drop k)` (`InvWalCrash.lean:345-350`, `walOpCert` at :251) is exactly
  "every snapshot record after the base is preceded by `snapSaved` or a backend commit at or above its index".
  But `sd` is still `fun _ => True` on lean and on b4r-wire (`InvRaftNode.lean:1816,2523`, `NodeStart.lean:142,802,924`,
  `S/etcdserver/bootstrappedRaft__newRaftNode.lean:116`, `P/etcdserver/bootstrappedRaft__newRaftNode.lean:77`).
  The producers' obligations are listed in `notes/etcd-crash-t7.md` §K-4, items (1)-(3) (lines 1614-1624), and are
  not done. They are B4-R's "gap 2" too (`SrvKeep.lean:317,329` on b4r-wire).

## (a) The WAL spec, its proof, and what the crash model gives

- **Spec**: `S/storage/wal/ValidSnapshotEntries.lean:51-65`. Its torn disjunct (l.65) is
  `WalFs.walTornI dir ic ∗ ∃ L, walSnapsAt ps L`, so the list can be anything.
  - Proof: `W/ValidSnapshotEntries.lean:185` (`wp_proof`, over `validSnapshotEntries.specPinned`).
  - Linked at `W/Link.lean:2717`.
  - The attempt's spec: `S/storage/wal/validSnapshotEntries.lean:53-67`. Its torn branch is
    `⌜TailTorn …⌝ ∗ ∃ L, walSnapsAt ps L`. Its proof is `W/validSnapshotEntriesPinned.lean:56` (866 lines).
  - That proof's torn branch is l.473-478. It already holds `Hkp : walSnapsAt (vseKeep hs.Commit' (ps.zip S))`
    over the records read, `acc`. It throws `acc`'s structure away: `hrecs` splits `acc` into the decoded files
    plus `rest`, used only in the non-torn branch (l.480-488, with `vseOut_running`).
- **Crash model.**
  - `CrashTo` (`W/Abs.lean:1252-1265`) is stated against the pre-crash state `d`, so `d.H` is H0.
    It existentially picks an image `I` (`walImgS d.H d.m I`) and puts `PendStopW` on the last segment past `I`'s
    stream.
  - `PendStopW` (`Abs.lean:526-538`): a pending entry run, then `StopAt` (nothing, or a torn head), then
    `RestEnc` (each accepted record has type 0 or is `RecEnc`, any encoding), `HeadAt`, `Typ89`.
  - After the crash, `crashLay` (`W/CrashPure.lean:52`) sets `old` to the crash image. The new generation's
    `WalAbsD.tailStop` (`Abs.lean:857-859`) is `PendStopW` over `lay.old` with history `I`. H0 is gone.
  - `walTornI` (`W/Ghost.lean:919`) is a persistent bit, minted lazily by `ValidSnapshotEntries`
    (`walTornAuth_mintG`, `Ghost.lean:1892`; `TornOk`, `W/Inv.lean:1038`). It carries no history.
  - W1 (`W/W1.lean:205-210`, `W1Bytes`/`AsOfW`): each byte of an accepted frame's core is as of one write, with
    bytes 8-9 exempt.
- **Derivable?** Not from what the generation's invariant keeps today. It is derivable at the crash
  (`tail_decodeB`, raw). **Missing**:
  - `RestEnc` with a membership target;
  - the target kept across the crash in the layout;
  - a ghost fact naming H0 that the new generation exports (`walPreH`);
  - the VSE fold lemma over "records of `I`, the pending run, then members of the target".

  The `s6-wal` note's proof plan (`notes/vse-torn-post.md` on `9a573cbf25`, "Proof plan") lists the same files.

## (b) Proposed text of the torn disjunct, and who consumes it

New WAL vocabulary (in `W/Ghost.lean`, `W/Abs.lean`):
- `WalLay.pre : List (WalOpG WalEnt) := []`: the history whose frames the generation-start tail may hold past the
  found frames.
- `WalLay.junk : Bool := false`: the generation has not written its last segment. While `junk` holds, `lay.old`'s
  bytes past `z0` are unchanged. Any write to the tail, including `ReadAll`'s `ZeroToEnd`, clears it.
- `walTargetOf lay d := lastSegRecs {d with H := if lay.junk then lay.pre else d.H} lay.cuts`. This needs no
  existential.
- `WalFs.walPreH dir i H0`: persistent, `(dir, i) ↪[W.γpre]□ H0`. The new generation's `walStart` allocates `γpre`
  with `H0 := if junk then lay.pre else d.H` for each directory at its new incarnation. `Create` gives `[]`.

The torn disjunct then becomes:
```lean
WalFs.walTornI dir ic ∗ ∃ (H0 os : List (WalOpG WalEnt)), WalFs.walPreH dir ic H0 ∗
  ⌜d.H <+: H0 ∧ ∀ o ∈ os, ∃ o' ∈ H0.drop d.H.length, walOpVse o = walOpVse o'⌝ ∗
  walSnapsAt ps (walValidSnaps ((d.H ++ os).map WalOpG.toM) d.cut)
```
- `walOpVse` forgets a `save`'s entries: the reader looks only at its state record.
- `os` are the state, snapshot and drop records read past the torn head, each a record of one of H0's operations
  past `I = d.H`. Torn type-0 records do nothing in `validSnapshotEntries`, which has no `default` arm.
- Only membership is claimed, not order: that is all `tail_decodeB` gives, and it is enough for (c).
- `specPinned`'s torn branch gets the same form, with `⌜TailTorn …⌝` and `H0 := lay.pre`. The outer spec turns that
  into `walPreH` by agreement with `γpre`.
- The non-torn disjunct is unchanged.
- This generalizes the spec in place. It is no twin: the old disjunct follows by forgetting.

**Consumers** (each destructs `∃ L, walSnapsAt ps L` and must take the new shape; all are small weakenings):
- `P/etcdserver/RestartSnaps.lean:290` (`specFiles_of_spec`) and `:384` (`specFilesR_of_spec`, l.386).
- `P/etcdserver/OpenWalLinked.lean:115` (passes it through).
- `WalTester/Proof/.../examples/etcd/wal/restartRead.lean:50,123,308` (incarnation 0; it forgets).
- `P/storage/wal/Link.lean:2717`: the statement does not change.
- There is no `KvRaft`/`RaftNoAx` copy (`git grep` finds none). `etc/copy-part.py --check` will show any copy.

**Axioms**: a text pass finds no `axiom` that mentions `ValidSnapshotEntries`. `etc/tcb-baseline.txt` and
`etc/tcb-collections/` have no entry either. `tornLaw` is a `?` law (`P/etcdserver/Link.lean:4468`; b4r-wire
`:4490`), not an axiom.

## (c) Deriving `tornLaw` from (1) + (2)

**What `tornLaw`'s precondition gives** (`S/etcdserver/ValidSnapshotEntriesTorn.lean:75-89`):
- `walFilesRT a id cid σ Hs` (`P/etcdserver/OpenWalDefs.lean:201`): `∃ i d`, `walDiskAtI a.dir i d`, `walNamed`,
  `walFilesFactsC id cid σ Hs d`, `d.cut = 0 = d.pur`. The facts give `walSrvHist d.H = Hs`,
  `walRead Hs = some σ`, `walCommitLe`, `walCommitMono`, `walIdxLe`.
- `walAreaHeld`, `bootMetaAt γA …` (`InvServer.lean:132`, persistent: `γA.m0` is the stored pair), and
  `snapDirInvB … γd …`.
- Nothing about H0 or the provenance of snapshot records. The S6 review dropped `walDanglingValid` as an input
  (`notes/bootstrap-restart-s6.md:349-352`). The derivation needs it back.

**The proof, given the new torn disjunct.** The pairs are `P = walValidSnaps((I ++ os)) 0` with `I = d.H`. Let
`c = walLastHS(I ++ os).Commit'` and let `s` be the newest pair.
1. **`basePair σ ∈ P`.** `basePair σ` is `I`'s newest valid pair (`walFilesFacts_base_cut0`; `cut = 0`).
   - It passes the filter: `c ≥ walLastHS(I).Commit'` needs `walCommitMono H0`, since a state record in `os` is an
     H0 record past `I`.
   - No drop in `os` removes it (`walLive`, `WalHist.lean:125-129`, `walDropsAfter`): needs every drop of H0 past `I`
     to have commit ≥ `σ.base`. Call this `walDropOk H0`. It is pure and server-side: `RecordSnapshotDrop` writes the
     restart read's own hard state, whose commit ≥ the prefix's.
2. **If `s` is a pair of `I`'s records with `s.1 > σ.base`**, then `s` is dangling in `I` (above
   `walLastHS I`'s commit). `walDanglingValid cl (some γd) Hs` (`InvWalCrash.lean:273`) gives `snapSaved γd s.1`.
3. **If `s` comes from `os`**, it is a snapshot record of `H0.drop |I|`. The provenance fact gives
   `snapSaved γd s.1 ∨ monoNatLbOwn γf s.1`. The floor bound (below) turns the second into `s.1 ≤ γA.m0.1`.
4. **If `s ≠ basePair σ` and `s.1 = σ.base`, it has another term.** Exclude this with `snapshotValid` of both: the
   certificates (`walOpCert`) and `walSnapCert σ` agree through the committed log. Or put
   "same index, same term" into the provenance as a pure fact. So the rest has `σ.base.index' < s.1`, the law's
   second case. Case `s = basePair σ` gives the first case: `walFilesTorn → walFilesRT` by forgetting.

**Server-side fact needed, and where it goes** (Forms for etcd-grove-03; recommendation first):
- **F-T1, the provenance row.**
  ```lean
  srvPreProv cl γd γf (I H0 : WalHist) :=
    ⌜I <+: H0 ∧ walCommitMono H0 ∧ walDropOk H0⌝ ∗ walDanglingValid cl (some γd) I ∗
    □ ∀ p m al, ⌜I.length ≤ p ∧ H0[p]? = some (.snap m al)⌝ -∗
      snapshotValid cl (SnapshotM.mk [] m) ∗ srvSnapSd γd γf m.Index'
  ```
  It must be keyed to the files' incarnation, because `walPreH` is keyed by `(dir, i)` and `i` is inside
  `walFilesRT`. **Recommended:** a files form `walFilesRTV a id cid σ Hs Pv`: `walFilesRT` plus
  `∃ H0, WalFs.walPreH a.dir i H0 ∗ Pv (walSrvHist H0)` at its own `i`, with a lemma forgetting it to `walFilesRT`.
  `tornLaw` takes it with `Pv := srvPreProv cl γd γf Hs`.
  - `recoverSnapshot.wp_proofAtM` is generic in the files form (`specFilesAt … Fw FwT Ph Tk`,
    `S/etcdserver/recoverSnapshot.lean:147-166`), so only `specFilesAt_T` (`recoverSnapshot.lean:109`) and the
    crash contract's files row change.
  - Alternative: a parameter on `walFilesRT` itself (83 uses in 19 files; avoid).
- **F-T2, the floor against the opened backend.** `tornLaw` gains `bkFloorAt γf γA :=
  ∃ q f, monoNatAuthOwn γf q f ∗ ⌜f ≤ uint.nat γA.m0.1⌝`, a share given back in the postcondition. The restart arm
  has the slot's floor authority (`srvKBC`, `SrvKeepPayload.lean:122`: `f ≤ metaIdxOf D`). Its kept open's stored
  pair is `m0 = (metaIdxOf D, _)` (srvRevLaw's docstring, `CrashContractK.lean:116-118` on b4r-wire).
  - Alternative: a pure `fl` with `fl ≤ γA.m0.1` as a premise, if `specFilesAt` gains a slot for it.
- **Where H0's provenance comes from:**
  - **Live generation**: `rnDurBodyK`'s `walHistCertsK … νk.sd Hs n` with `νk.sd = srvSnapSd γd γf` (K-4's (1)).
    It covers `Hs.drop k`, and `k ≤ n ≤ j = |I|`. The other parts are already in the body: `walDanglingValid` of
    the crash prefix (`walHistCertsK_dangling`, used by `rnDurK_crash` at `InvWalCrash.lean:789`), `walCommitMono`
    (`HistOkK`), and `snapshotValid` (`walOpCert`).
  - **Records received or written in the generation**: `rnDurK_saveSnap.law` already takes `snapSaved`
    (`InvWalCrash.lean:650`). `rnDurK_ownSnap.law` (`:679`) must take `monoNatLbOwn γf md.Index'`. Its caller
    `EtcdServer__snapshot.lean:437-445` gets that from `KV().Commit()`'s post (K-4's (3): `kbSync.law` raises the
    floor). `catchUpWithBackend`'s record (`bootstrap`) is at the backend's index: lb from the floor at the boot.
  - **The crash**: `rnDurK_crash.law` (`InvWalCrash.lean:774-791`) adds to its postcondition
    `∃ H0, WalFs.walPreH (W:=W') dir inc' H0 ∗ srvPreProv … Hc H0`. Two cases for `H0`:
    - `H0 = d.H`, the generation wrote its tail: from the body.
    - `H0 = lay.pre`, the generation crashed before writing, as in a crash inside the torn boot's window: from the
      provenance the generation booted with, kept as a persistent row of the boot's slot.
    The WAL's crash lemma (`walHistH_crash`, `P/storage/WalRecsH.lean:164`, over `walFilesC_crash`) must return
    which case applies: `walPreH … H0 ∗ ⌜H0 = d.H ∨ (junk ∧ H0 = previous pre)⌝`.
  - **The image chain (B4-R)**: `srvCrashImageAtK` (`InvCrashImage.lean:475-505`, b4r-wire) and `srvKeepRest`
    (`SrvKeep.lean:323-333`) get the row beside `walSnapDur (srvSnapSd γd' B.γf) B.σ` and `walDanglingValid … B.Hs`.
    It is persistent, so it is carried like `walDanglingValid`.
- **Do the existing certificates already certify every snapshot record of the history, and survive into the crash
  view?**
  - `walHistCertsK` certifies every record of `Hs.drop k` through `walOpCert cl sd`. With `sd = True` that says
    only `snapshotValid`. `walRecvSaved` (`:310-317`) gives `snapSaved` only to records above a later prefix's
    commit (received snapshots). `walDanglingValid` (`:273`) covers the base history's dangling records.
  - `rnBaseRowK_saveSnap` (`:486`) takes `snapSavedAt sl m.Index'`. `rnBaseRowK_ownSnap` takes an index within the
    handed log. Neither certifies an own snapshot with a backend bound.
  - Into the crash view: only `walSnapDur sd σ` (the read's base) and `walDanglingValid Hc` survive
    (`InvWalCrash.lean:789`). `walHistCerts` of the unsynced tail (`Hs.drop j`) does not. So the crash law's
    postcondition must add the row above.
- **`Release`** removes a `.snap.db` only below a synced later record. `tornLaw` does not need this: `snapSaved` is a
  persistent ghost token. It is the take's counter bound (S6's F1, `c ≤ s.1`; `snapRowB2`), which B4-R carries
  (`c ≤ i + 1` in `srvCrashImageAtK`).

## (d) Steps, sizes, risk, dependencies

**Step 1, the WAL (`W/`; can start now on lean; b4r-wire touches no file under `storage/`, by
`git diff --stat 07de9882c2 305e08f651`).**
1. `RestEnc` gains a target, `RestEnc C Mr img off c (T : List WalRec)`: `y.typ = 0 ∨ (RecEnc Mr y ∧ y ∈ T)`.
   `PendStopW` passes `T`. `WalLay.pre`/`junk` are added, and `WalAbsD.tailStop` targets `walTargetOf lay d`.
   - Re-prove `restEnc_of_ne`, `pendStopW_nil` (trivial), `restEnc_transferB` (`TailCrashRep.lean:469`: the same
     proof, since every record is `old`'s or type 0), `pend_restEnc_typ89` (`:711`), `pendStopW_transferB` (`:764`)
     and `RepairDecode.lean:517`.
   - About 70 occurrences in 15 files (`Abs` 20, `TailCrashRep` 14, `TailTorn` 10, `TailSyncLayP` 5,
     `HandlePend` 4, `ZteWalTail` 4, `RepairDecode`/`RepairTailDefs`/`TailCrashPend` 3, ...).
   - **~300-500 lines of edits.**
2. `CrashTo` (`Abs.lean:1252`) targets `walTargetOf lay d`. `crashTo_tailL` keeps `tail_decodeB`'s membership
   (`TailCrash.lean:630`) instead of weakening it. Add a lemma: `R.drop j ⊆ walTargetOf lay d`.
   - Every `crashOk_*` site that changes `d.H` or `lay` re-proves the target: `SaveAbs.crashOk_snoc` (the target
     moves from `pre` to `d.H` when `junk` clears), `CreateCommit` (`pre = []`), `Cut`/`CutCrash`,
     `TailSync{Pure,Idle,LayP,Win}`, `TailCrashRep.crashTo_tailR`.
   - `crashLay` and `walInv_crash` (`Crash.lean:279`) set `pre`/`junk := true`.
   - **~300-600 lines. Riskiest step**: the `junk`/`pre` bookkeeping must hold across every tail write. The
     `ZeroToEnd` of `ReadAll` and `Repair`'s truncate are the delicate ones, and so is the case where an appending
     generation's `d.H` happens to be a prefix of `pre`.
3. The `γpre` ghost map with `walPreH`. `walStart` allocates it at the new incarnation. `ValidSnapshotEntries`'
   update reads `lay.pre` against it. **~100-150.**
4. The pure fold: `vseOut` over (`I`'s records ++ pending entries ++ rest), with
   `rest ⊆ type 0 ∪ walTargetOf`, equals `walValidSnaps((I ++ os))` with `os` as in (b). This generalizes
   `vseOut_running`, using `walDecodeFrom_pend` (`TailTorn.lean`) and a "target record ↦ op" lemma over
   `lastSegRecs` of a prefix. **~250-400.**
5. `specPinned`'s torn branch (`validSnapshotEntriesPinned.lean:473`), then the outer spec. Update the four
   consumers in (b). **~100-150.**
6. Export through `walHistH_crash`/`walFilesC_crash` (`WalRecsH.lean:164`) at the new generation:
   `∃ H0, walPreH (W:=W') … ∗ ⌜H0 = d.H ∨ …⌝`. **~80.**

Step 1 total: **~1100-1900 lines over ~25 files, 3-5 agent sessions.** It is self-contained and green on lean
without step 2: `tornLaw` stays `?` and the server consumes nothing new yet. Start with sub-step 1, the
riskiest. Probe first: re-prove `restEnc_transferB` and `crashTo_tailL` with the target before the sweep.

**Step 2, the server (after b4r-wire lands; it edits `InvCrashImage`/`SrvKeep`/`CrashContractK`).**
- (2a) K-4's producers (1)-(3): `νk.sd := srvSnapSd γd γf` at the six `Hsd` sites (~60). The received-snapshot
  site `raftNode__start.lean:660` (~10). The own-snapshot floor lb after `KV().Commit()` (~150-300; the backend's
  `kbSync.law`/`cmtInvKc`, `notes/etcd-crash-t7.md` K-6..K-21 for the opener constraints). Shared with B4-R's
  gap 2: **coordinate, do not duplicate.**
- (2b) `walDropOk` as a pure history fact in `HistOkK`, kept by the steps (~80-150).
- (2c) `srvPreProv`, the crash law's added postcondition (~100). The boot slot and image row on b4r-wire's
  `srvKeepRest`/`srvCrashImageAtK` (~150-250).
- (2d) Restate `tornLaw` in place (F-T1, F-T2), `specFilesAt_T`, and the crash contract's files form
  `walFilesRTV` (~100-200).
- (2e) The proof `wal.ValidSnapshotEntries.tornLaw_holds` (defs tier, over the WAL spec): cases 1-4 above
  (~200-300).
- Then the server `Link` passes `tornLaw_holds` and the `?` goes.

Step 2 total: **~850-1400 lines, 3-4 sessions.** (2a) is the long pole and the second risk (backend opener
constraints).

**Ledger first** (CLAUDE.md, "The spec plan and convergence"): add an entry to `notes/specs-only/ledger.md` for the
WAL spec's torn disjunct before editing it. The defect is "any list", the evidence is `TailCrash.lean:630` and
`notes/vse-torn-post.md`, and the change is (b). Add one for `tornLaw`'s two new premises before (2d).
