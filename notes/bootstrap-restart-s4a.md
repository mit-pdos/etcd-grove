# Bootstrap restart S4-A: `recoverSnapshot`, and the canonical `bootstrapBackend` (2026-12-02, #34)

What S4-A found about the specs while proving `recoverSnapshot`
(`Spec/go_etcd_io/etcd/server/v3/etcdserver/recoverSnapshot.lean`, proved in
`Proof/go_etcd_io/etcd/server/v3/etcdserver/recoverSnapshot.lean`). These are defects and gaps in this
repository's specs, not bugs in etcd.

## Named hypotheses (not axioms)

- `storage.snapOpensOk` (the snapshot database's open and rename succeed, and the old database's close
  succeeds) is a premise of `recoverSnapshot.spec`. It excludes `RecoverSnapshotBackend`'s error path, whose
  `Panic` would otherwise have to be proved unreachable.
- **No purge, no torn incarnation**: `walFilesR` (`RestartSnaps.lean`) is `walFilesFactsC` plus `d.cut = 0` and
  `□(walTornI dir i -∗ False)`. On a torn incarnation `ValidSnapshotEntries`'s spec returns an arbitrary list,
  so the newest snapshot record need not be the base pair. Carrying `walFilesSnapT` in the post (gap 5 as
  planned) is therefore not enough: the not-torn premise is needed at the start, too.
- `wal.ValidSnapshotEntries.specFilesR` is the form of VSE's spec that the proof takes. It is derived from the
  canonical spec (`specFilesR_of_spec`), so it adds no trust.
- `proto.CloneWalCs.spec` (`Spec/google_golang_org/protobuf/proto/CloneWalCs.lean`), PROPOSED, is stated at
  the wire content since 2026-12-02 (the coordinator's decision, #50; "The conf state at its wire content"
  below): the clone is `csPtsCC p' 1 c.csc false`, the record's conf state with its unknown fields and
  `AutoLeave` presence. Until then it owned a conf state with no unknown fields (`ownCSM`). That was false of
  a record carrying unknown fields, which a snapshot record written by a newer-version leader can.
- `raftpb.ConfState.String.spec` (over `csOptCC`) and `proto.SizeSnapshot.spec` (over `ownSnapCC`) are PROPOSED,
  also at the wire content. Each only reads the message and returns some string or number, logged only.
- (2026-12-02, the canonical `bootstrapBackend`) `bootstrapBackend.existHolds.law` (`BootBackendLaws.lean`, spec
  `bootstrapBackendExistHolds`), TEMPORARY like `existFree`: on a name holding `D` (`fileHolds`), `fileutil.Exist`
  answers some `b`, `false` only with no file (`D = ∅`). A hypothesis of `bootstrapBackend.wp_proof`, `?` in the server's
  Link (`etcdserver_bootstrapBackendExistHolds`).
- `schema.Validate.spec`, PROPOSED (a callee of the restart arm, `?` once linked): over a reader slot, given back.

## Blocker for `bootstrapBackend`'s restart arm (the canonical spec): resolved by "The CI-pair change" below

`bootOkR` and `NewConsistentIndex`'s `P` fix `isCI cil γA.ci (srvCITriple0 cl)`, where `ciPairInv` is
`k = 0 ∨ □P k t rt`, and `srvCITriple0` needs `rt ≠ 0`. Every backend load of the consistent index during
`bootstrapBackend` runs before `SetRaftTerm`, at `rt = 0`. A load that finds the cache at `0` and reads a
nonzero index `i` needs `□ srvCITriple0 i t 0`, which is false. Those loads are:
- inside `recoverSnapshot`, when `beExist`: `SetBackend` resets the cache to `0`, and `ConsistentIndex()`
  reloads the old index, at the skip, or the snapshot's, at the recovery;
- in `bootstrapBackend`'s "restore consistentIndex" log line, after `recoverSnapshot`: in the `!beExist`
  recovery, where the cache is still `0` and the new backend holds the snapshot's index.

A load that finds the cache already nonzero needs no supply (`wp_ci_getAt`'s `st.k = 0 → …` holds), so the
log line is fine after a `beExist` restart. So no restart with a nonzero backend index can be proved under the
current contract, and assuming the supply as a named hypothesis would make the arm vacuous. This is a contract defect: either `srvCITriple0` admits `rt = 0` for indices loaded from a
backend, or the boot window has a load rule of its own. Neither is in S4-A's remit (no contract edits), so
`recoverSnapshot.spec` is generic in `CP` and takes the supply as a premise.

## Contract mismatches S5 has to settle

- `bootOkR`'s `Hthr` states the apply thread at `k = j`. In the `!beExist` recovery (case 2), Go never reloads
  `ci`, so the state is `⟨0, π0.m0.1, 0, false⟩`, `k = 0`. `recoverSnapshot`'s post gives
  `k = if beExist then π0.m0.1 else 0`. `bootOkR` should accept a `bootWinSt` state here.
- The deferred `be.Close()` on `bootstrapBackend`'s error paths does not arise in `recoverSnapshot` itself.
  It is `bootstrapBackend`'s concern (done, gap 4: "The canonical `bootstrapBackend`" below).
- The restart arm also needs an existence law for `Exist` on `fileHolds p D`: with `b = false`, `D = ∅`
  (done: `bootstrapBackend.existHolds.law`, named).
- `recoverSnapshot.spec`'s old-backend mirror half came out of `W0` (in the server the store's `mvccW`, which holds
  none: unsatisfiable); since 2026-12-02 it comes out of `Pk0` (the batch lock's `batchLockInv`), and the stopped
  view is returned without `Pk0`.

## Linking

`ValidSnapshotEntries` and walpb's `GetTerm`/`GetIndex` are linked only in the WAL `Link`, not the server's,
so `recoverSnapshot` is not linked in the server `Link` yet. This is the same situation as
`openWALFromSnapshot`, which S5 links. (2026-12-02) Its callees now include
`raftpb.SnapshotMetadata.GetIndex.specCC`, linked in the server's `Link` (`SnapshotMetadata__GetIndex+CC`).

## The CI-pair change (2026-12-02, the coordinator's decision (A), #50): before and after

The loads at raft term `0` in the boot window, which the blocker above describes, are now provable. At `rt = 0`
the consistent index's pair predicate admits an index that is the **boot index**: the opened index `π.m0.1` of
a registered backend `π` whose earlier registered backends are all dead. The hook can save such an index only at
the current names' stored index, so `metaTMR`'s raft-term row still holds. Booted states still require
`rt ≠ 0`: `isServerCI` carries `bootEnded`. `hookSpec` and keepfix step 2 (`srvCITriple`, `srvRtCert`) are
unchanged.

**The pair predicate** (`CIPair.lean`). This is `NewConsistentIndex`'s and `isCI`'s `P`, so it is the `P` in
`ciPairInv`'s `⌜k = 0⌝ ∨ □ P k t rt`:
- before: `srvCITriple0 cl k t rt` (`□ srvCIPair cl k t ∗ ⌜rt ≠ 0⌝`)
- after: `srvCIP cl greg gdn k t rt := srvCIPair cl k t ∗ (⌜rt ≠ 0⌝ ∨ bootIdx greg gdn k)`, with
  `bootIdx greg gdn k := ∃ L π, monoListLbOwn greg (L ++ [π]) ∗ monoNatLbOwn gdn L.length ∗ ⌜π.m0.1 = k⌝`
  (`InvApply.lean`, persistent). `srvCIP_of_triple0` turns the old predicate into the new one (its
  converse at `rt ≠ 0`, `triple0_of_srvCIP`, was unused and is removed, after review).

**`isServerCI`** (`InvServer.lean`):
- before: `srvCIAddr s ↦□ ciIface ci ∗ isCI ci γ.ci (srvCITriple0 cl) ∗ inv applyN (consInv γ Rw)`
- after: `srvCIAddr s ↦□ ciIface ci ∗ isCI ci γ.ci (srvCIP cl γ.reg γ.dn) ∗ inv applyN (consInv γ Rw) ∗
  bootEnded γ`

**The `HisCI` row of `bootOk`, `bootOkR` and `bootBackendRows`** (`InvBoot.lean`, `InvRestart.lean`, `BootParts.lean`):
- before: `"#HisCI" ∷ isCI cil γA.ci (srvCITriple0 cl)`
- after: `"#HisCI" ∷ isCI cil γA.ci (srvCIP cl γA.reg γA.dn) ∗ "#HbtEnd" ∷ bootEnded γA`

**`ApplyNames`** has two new ghost names, both kept by `withPh`:
- `bt`, the boot flag, a `dghostVar Bool`. The invariant holds one half; the booting thread holds the other as
  `bootTok γ` (at `false`). `bootEnded γ` is the flag discarded at `true`.
- `dn`, a `monoNat`: how many registered backends are known dead.

**`retiredInv`** (each retired entry's mirror half):
- before: `∃ mr, ghostVar π.mt ½ mr ∗ ⌜mr ≤ c⌝ ∗ dghostVar π.wr discard true`
- after: `∃ mr, ghostVar π.mt ½ mr ∗ ⌜mr ≤ c ∧ π.m0.1 ≤ mr⌝ ∗ dghostVar π.wr discard true`. The new bound says
  the mirror never goes below the opened index (`regd_mt_ge`).

**`consRest`** gains a fourth conjunct, `bootRest γ l` over the retired list `l`:
`⌜regSorted (l ++ [γ.ph])⌝ ∗ ∃ nd, monoNatAuthOwn γ.dn 1 nd ∗ ⌜nd ≤ l.length⌝ ∗ deadInv (l.take nd) ∗
((dghostVar γ.bt ½ false ∗ ⌜nd = l.length⌝) ∨ dghostVar γ.bt discard true)`. Here
`deadInv l := [∗list] π ∈ l, ∃ v, ghostVar π.mt ½ v` is the batch-lock half of each dead entry's mirror. The
invariant holds it, so no one else does. `regSorted` says the registered opened indices do not decrease.

**Swaps** (`SnapApplyOpen.lean`, `InvApply.lean`):
- The running server's swaps (`applySnapshot`'s: `ci_swap_auR`, `ci_swap_au`, `wp_ci_swapR`, `wp_ci_swap`)
  now also take `bootEnded γ`.
- New boot swap (`ci_swap_bootR`, `wp_ci_swapBootR`, `wp_ci_swapBoot`). It takes `bootTok γ` and the retiring
  names' batch-lock mirror half `ghostVar γ.mt ½ x`, which joins `deadInv`. The dead count moves to the whole
  list, and `bootTok` comes back.
- `boot_mint γ : inv ⊢ bootTok γ -∗ curOwn γ ={⊤}=∗ bootTok γ ∗ curOwn γ ∗ bootIdx γ.reg γ.dn γ.m0.1`.
- `boot_end γ : inv ⊢ bootTok γ ={⊤}=∗ bootEnded γ`.

**`consInv_allocR` and `consInv_alloc`**:
- before: arguments `(γci) (m0) (bwb bopn bcls) (Ms) (rk0)`, from `□ IR -∗ ciIdx γci 0`. The result was
  `⌜γ.ci = γci ∧ γ.m0 = m0 ∧ γ.rk0 = rk0⌝ ∗ inv ∗ applyThread γ ⟨0, m0.1, 0, false⟩ ∗ token γ.pend ∗ applyRegd γ`,
  with the placeholder's mirror half dropped.
- after: arguments `(γci) (greg gdn : GName) (m0) …`, also from `monoListAuthOwn greg 1 [] -∗ monoNatAuthOwn gdn 1 0`.
  These are allocated before `NewConsistentIndex`, whose `P` names them. The result is
  `⌜… ∧ γ.reg = greg ∧ γ.dn = gdn⌝ ∗ inv ∗ applyThread γ … ∗ ghostVar γ.mt ½ m0.1 ∗ token γ.pend ∗ applyRegd γ ∗
  bootTok γ`.

**The hook** (`CindexBackend.lean`). `metaTMR_after_save` now takes
`(hb : k ≠ 0 → rtm = 0 → k = π.m0.1 ∧ mm.1 = k)`. `hook_pairP` derives this from `srvCIP` at `rt = 0`:
- A boot index `k` is at most `γ.m0.1` (`regd_bootIdx`). The registry is sorted, and an earlier entry with a
  larger index is dead: its half, the invariant's half and the hook's would make three.
- The mirror is at least `γ.m0.1` (`regd_mt_ge`) and at most `k` (the save).
- So all three are equal.

**`recoverSnapshot.spec`**:
- The pre adds `bootTok γA ∗ □ (W0 -∗ ∃ x, ghostVar γA.mt ½ x)`: the old backend's lock resource holds its
  mirror half.
- `recSnapPre`'s supply changes. Before: `(⌜π0.m0.1 = 0⌝ ∨ □ CP π0.m0.1 π0.m0.2 rt)`. After:
  `□ (bootIdx γA.reg γA.dn π0.m0.1 -∗ ⌜π0.m0.1 = 0⌝ ∨ □ CP π0.m0.1 π0.m0.2 rt)`. The recovery mints the boot index
  after its boot swap.
- The post gives `bootTok γA` back. The recovery's stopped view is `bStopView γo P0 True Pk0 D0` (before:
  `… W0 …`), because the boot swap took the half out of `W0`. The snapshot is at its wire content (next section).

**`bootstrapBackend`** (first start) allocates `greg` and `gdn` and boot-swaps with the placeholder's half. It
loads at `k = 0` and ends the boot (`boot_end`). Its post gives `bootEnded γA` through `bootBackendRows`.

**How this deviates from (A) as decided.** (A) built dead at the boot swap from bStopView's closed-lock mirror
half plus the retired entry's half, with a dead alternative in `retiredInv`. Two facts rule that out:
- A discarded or persistent "dead" mark cannot refute an owned half.
- `backend.Close` does not export a stopped fact.

So deadness is the batch-lock half itself, moved into the invariant (`deadInv`), and it is not persistent. A
persistent `bootIdx` cites it through two pieces:
- The invariant counts the dead prefix in `dn`, a `monoNat` whose lower bound `bootIdx` holds.
- The boot flag `bt` keeps every regular swap out of the boot (they take `bootEnded`), so the count covers
  every retired entry while the boot lasts.

`retiredInv` has no dead alternative. It gains the lower bound `π.m0.1 ≤ mr`.

## The conf state at its wire content (2026-12-02, the coordinator's decision): before and after

- `proto.CloneWalCs.spec`: post `ownCSM p' 1 c.model` → `csPtsCC p' 1 c.csc false` (`WalEnc.WalCsC.csc` is
  new).
- `proto.SizeSnapshot.spec`: `ownSnapAt p dq s ds pm uf` (`s : SnapshotM`; `ownSnapAt` is removed) →
  `ownSnapCC p dq s` (`s : SnapC`).
- `raftpb.ConfState.String.spec`: `csOptA p dq c` → `csOptCC p dq o`.
- `recoverSnapshot.spec`'s snapshot: `∃ cs, ownSnapM sn 1 ⟨[], ⟨cs, idx, term⟩⟩` →
  `∃ co, ownSnapCC sn 1 ⟨none, some ⟨co, some idx, some term, []⟩, []⟩`.

The change reached two linked specs: `storage.OpenSnapshotBackend.spec` and
`storage.RecoverSnapshotBackend.spec`. They now hold the metadata at a content `o` whose model is `md`, under
the new premise `(o.map SnapMetaC.model).getD metaZero = md`: `smOpt mp dq' md` → `smOptCC mp dq' o`, in pre
and post.
- Their proofs read the index through a new second spec of the getter, `raftpb.SnapshotMetadata.GetIndex.specCC`
  (`Spec/go_etcd_io/raft/v3/raftpb/SnapshotMetadata__GetIndexCC.lean`). It is proved from the code and linked in
  the server's `Link` as `SnapshotMetadata__GetIndex+CC`.
- `applySnapshot`'s caller (`SnapApplyWalk.lean`) converts its `smOpt` (`smOpt_smOptCC`).

## AR-9: the apply thread's state in a restart (2026-12-02, the coordinator's decision, #50 7360985100): before and after

A restart without a backend file swaps in the snapshot's backend and loads nothing (`recoverSnapshot`:
`ci.SetBackend(be)`, then `ci.ConsistentIndex()` only `if beExist`), and Go's first load is the apply loop's.
So the cache is unloaded (`k = 0`) with a nonzero stored index, which the old `Hthr` excluded.

- `bootOkR`'s `Hthr` (`InvRestart.lean`): `applyThread γA ⟨γA.m0.1, γA.m0.1, 0, false⟩` →
  `∃ k, applyThread γA ⟨k, γA.m0.1, 0, false⟩ ∗ ⌜k = γA.m0.1 ∨ k = 0⌝ ∗ ciLoadSup γ.cl γA ⟨k, …⟩`. A
  weakening of the four bootstrap axioms' posts: the old state is the left disjunct, and `ciLoadSup` holds of
  a loaded state outright. A fresh start's `bootOk` is unchanged.
- `loopOk` (`InvApplier.lean`): `pending = false ∧ p = max (ciEff k) a ∧ stLoaded γ st = st` →
  `pending = false ∧ p = max (ciEff k) a`. The old form is `loopOkL`, kept where the state is loaded: the fresh
  start's bundles (`applyBuilt`, `applyBuiltNA`, `applyBuiltNAOn`, `applyBuiltOn`, `applyBuiltC`) and the
  apply-time snapshot (`applyAll.specSnapM`'s post, `snapSt_loopOk`).
- `ciLoadSup cl γ st := ⌜stLoaded γ st = st⌝ ∨ □ (srvCIPair cl γ.m0.1 γ.m0.2 ∗ bootIdx γ.reg γ.dn γ.m0.1)`
  (new, persistent) travels beside `loopOk` on the restart chain: `applyBuiltR`, `srvRestartAtR`,
  `applyResR` and the specs `apply`, `applyEntries.specBatchAt`, `applyAll.specBatch`, `snapshot`,
  `snapshotIfNeededAndCompactRaftLog.specBatch` (pre and post). Their loads take `ciLoadSup_get`: `wp_ci_get`'s
  right disjunct (`srvCIP` from the pair and the boot index) instead of `stLoaded_self_k0`. After a load the
  state is loaded and the supply is `ciLoadSup_of_loaded`.

## The canonical `bootstrapBackend.spec` before it was proved (history; done: the last section)

The canonical spec with both `haveWAL` arms (with `spec_fresh` and gap 4's deferred `Close`) is not stated yet.
It needs the restart arm proved first; otherwise `bootstrap`'s first start would again rest on an unproved
callee. Now that the restart arm's loads are provable, it needs:
- the pre of a restart: the backend file holding the image `D`, which needs an `Exist` law on `fileHolds`
  (`b = true`; on a free name `b = false`).
- `OpenBackend` over `D` and `CreateMetaBucket` on an existing `Meta` bucket.
- the image's stored pair as a `srvCIPair` fact, from the crash image (`bootOkR`'s `bkRestAt`).
- the WAL's `walFilesR` and area for `recoverSnapshot`.
- `W0`'s wand: the boot backend's `batchLockInv` gives its mirror half.
- the load at "restore consistentIndex" (`:273`): after the boot swap, `boot_mint` gives the supply's `bootIdx`,
  and the image's pair fact gives the `srvCIPair`.
- `schema.Validate` (PROPOSED, `?`) and `be.Size`, `SizeInUse` and `humanize.Bytes`, which only log.
- gap 4: on an error from `recoverSnapshot` or `Validate`, the deferred `be.Close()` needs the backend's open
  token whole (`bOpen γB 1`). That means gathering back the boot's `bootLeft` share, `Finalize`'s share and the
  meta reader's slot.
- the post at `bootOkR`'s rows, with `bootEnded` after `boot_end`.

**Found 2026-12-02, after the AR-8 merge: a resource leak in the recovery's wand, which blocks the restart arm
and gap 4.** The recovery needs the boot backend's whole open token and stop resources (`rsbRecPre`:
`isStopChansM`, `bOpen γo 1`, `X`, `commitReq`), which `Close` consumes. `bootstrapBackend` can only give them
inside the wand `⌜γA.m0.1 < σ.base.index'⌝ -∗ … -∗ recSnapPre …`, and the wand can be applied only on the
recovery path. Two of the other paths lose them:
- `recoverSnapshot`'s **skip** post does not return the wand. `RecoverSnapshotBackend.spec`'s skip post does not
  return its own wand either, so the resources are gone. `bootstrapBackend`'s post then cannot give `bootLeft`'s
  open share for the kept boot backend.
- `recoverSnapshot`'s **error** post returns the wand unspent, but its premise (`m0.1 < index`) is not known
  there, because `ValidSnapshotEntries` fails before the comparison. The deferred `be.Close()` (gap 4) cannot
  get `bOpen γo 1` out of it.

The fix is a held resource `Rh`, given separately and returned wherever the recovery does not happen:
- `RecoverSnapshotBackend.spec`: pre `… ∗ Rh ∗ (⌜c < idx⌝ -∗ RT? -∗ Rh -∗ rsbRecPre … ∗ Kr)`; skip post `… ∗ Rh`.
  Its proof's skip branch returns it; the recovery branch passes it to the wand.
- `recoverSnapshot.spec`: the same `Rh`, returned on the error and skip paths, and passed to the wand on the
  recovery path.

Done (2026-12-02, branch `s4a-canon`): both specs take `Rh` as above (`recoverSnapshot.spec`'s wand takes it
after the meta slot; its error post returns `Rh` beside the unspent wand, its skip post `Rh`), and both proofs
are proved. No new premise. With `Rh := bOpen γo 1 ∗ isStopChansM … ∗ X`
(`commitReq_true`), the restart arm's error paths can close the backend, and its skip path keeps the token for
`bootLeft`. `Validate`'s error path needs the open token gathered from `bootLeft`, `Finalize`'s share and the
borrowed slot (`Validate.spec` gives back `rdTok` and `bOpen γ qo`), then `Close`. Each piece exists, but the
gathering is not written yet.

**`bootOkR`'s `Hthr` (`k = j`)**: settled by AR-9 (the section above): `Hthr` now admits `k = 0` with the load's
supply, and `loopOk` no longer requires `stLoaded`.

## The canonical `bootstrapBackend` (2026-12-02, branch `s4a-canon/2026-12-02`): done, linked with `?` callees

- **One spec** (`Spec/.../etcdserver/bootstrapBackend.lean`, `bootstrapBackend.spec`), split on Go's `haveWAL` as
  `bootstrapCluster.spec` on `w` (a first version stated the restart as a second spec `specR` with
  `specCanon := spec ∧ specR`: the twin-spec pattern, rejected; folded the same day). It quantifies the restart's
  arguments `rp : Option BootRestartArgs` (the WAL area, files and share, the image `D`/`m0`, the snapshot
  database's `Ds`/`ms`/`R'`), and its pre and post `match haveWAL, rp`: `false, none` the first start (as
  before), `true, some` the restart (its premises in the pre, `⌜…⌝`), a mismatch the pre `False`.
  `bootstrapBackend.spec_fresh` (in the spec file) is the first start's case in the shape `bootstrap` uses.
- The restart's pre: `recoverSnapshot`'s premises (WAL area, `storage.snapOpensOk`), the backend's name holding
  the image `D` (meta keys `m0`) with its pair fact (`⌜m0.1 = 0⌝ ∨ □ srvCIPair`), `walFilesR` and the area's
  share, and, above the base index, the snapshot's database held over `Ds` (meta keys `ms`, at the base) with
  its pair fact. Its post: an error, or the record with the snapshot at the base pair, `bootBackendRowsR`
  (`BootBackendR.lean`: `bootBackendRows` with AR-9's `Hthr`), `bootBackendNew` over the held data `Dn`, a
  write-back token, the WAL files back, `beExist' = false → D = ∅`, and the skip (`Dn = D`, `γA.m0 = m0`, the
  snapshot database still held) or the recovery (`Dn = Ds`, `γA.m0 = ms`, `R'`, the rename's durability).
- **One proof** (`Proof/.../etcdserver/bootstrapBackend.lean`, `bootstrapBackend.wp_proof : spec`), by cases on
  `haveWAL` and `rp`, no `sorry`. The restart: the load at `:273` uses the supply `boot_mint` gives after the boot
  swap; `recoverSnapshot` is called with `Rh` = the open token's pool (the slot lent when `beExist`, else held),
  the snapshot database's wand, `bPath` and the recovery's fresh ghost names; inside the wand the new backend's
  `snap_create`/`openPre` are built. Gap 4: on `recoverSnapshot`'s error and on `Validate`'s (both arms),
  `bOpen γB 1` is gathered (the pool plus the slot) and the deferred `Close` runs with `commitReq_true`. In the
  recovery the boot index is minted at the new names before `boot_end` (the `!beExist` case's `k = 0` supply).
- `BootKB.lean` (defs): `bootKB`, `bootP`, `bootKB_P`, `fileHolds_of_fileFree`, moved out of the proof module
  (names and statements unchanged).
- Linking: `etcdserver_bootstrapBackend`'s callees now include the restart arm's; pending (`?`, hypotheses of
  the Link's bootstrap results, as `bootstrapClusterWithWAL`): `etcdserver_bootstrapBackendExistHolds`,
  `etcdserver_recoverSnapshot` (proved, its WAL callees linked in the WAL Link only; S5 links it) and
  `schema_Validate` (PROPOSED). The others (`backend__Size`, `SizeInUse`, `ReadTx`, `Close`, `go_humanize_Bytes`,
  zap's) are linked.
