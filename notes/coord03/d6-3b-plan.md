# d6 (3b): the moving floor, `SaveSnap`'s deposit, `νk.sd := srvSnapSd` — plan (B4R-P3b, 2026-12-07, read-only)

Read at lean `0a49343882` (fetched 2026-12-07). Paths: `P/` = `Proof/go_etcd_io/etcd/server/v3/`, `S/` = `Spec/go_etcd_io/etcd/server/v3/`,
`D/` = `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/crash/`. No Lean was built for this plan; every claim is from the text.

## 1. What of d6 (2)/(3a) is on lean, and is (3b) still needed as §4 says

On lean:
- **B1** (the certificate law as an update; `obsInX`): `P/storage/backend/InvBackend.lean:2052` `obsInX`, `:2076` `kbIcLaw` (update at
  `(⊤ \ ↑γ.db.ns) \ ↑cmtN`), `:2087` `kbIcLawOld` + `kbIcLaw_old_new`, `:2178` `certK`, `certK_get`. (W-real): `obsInW` deleted.
- mvcc variant (V) `mvccImage_commitE.law` (STATUS:180); (O5) `Txn.End.contract`'s `(|={⊤}=> P ∗ Z)` (`S/storage/mvcc/Api.lean:802-806`).
- option (A) `AEnv.NxT`, `srvLink`/`lkStep` as an update, `SrvLink.lean` with `ixLinkAt`'s `monoNatAuthOwn nm.γp 1 (uint.nat s.p)` (d6 13.12.7).
- `srvImgRowM` defined only (`P/etcdserver/KVModelM.lean:215`); `srvICF` (`D/KBStep.lean:41`), `srvKBWF` (`D/CrashImageK.lean:165`),
  `metaAfterSave` (`P/etcdserver/InvCindex.lean:96`).

Not on lean: `kbIcLaw_srvICF` (0 hits), `batchLockInv`'s `Ir` (`P/etcdserver/InvApply.lean:716` still
`ghostVar γ.mt ½ mm.1 ∗ TM mm ∗ token γ.pend ∗ applyRegdF γ ∗ (⌜mm.2 = γ.m0.2⌝ ∨ wrDone γ)`), the `srvLink` wiring into
`consInv`/`isServerCI` (13.12.7 "Steps left"), `kbSyncI`, any `ForceCommit` post, any monotone authority over `mm.1`/`ciEff`.
So stage (2)+(3a) is about half done (B1, (V), (O5), (W-real), (A) and the link's definitions); `hR` is not discharged.

**(3b) is still needed, and in §4's three parts.** Nothing on lean raises a floor: `srvKB`'s floor (`D/BackendKeep.lean:88-89`)
`∃ γf f, ⌜k.νk.sd = srvSnapSd k.γd γf⌝ ∗ monoNatAuthOwn γf 1 f ∗ ⌜f ≤ idx Dl ∧ f ≤ idx Dn⌝` has no producer outside the
crash lemmas, and the server still pins `sd` to `True` (§2). B′ changes one thing: the monotone step (ii) can read the
stored index from `Pk`, which is in `obsInX`, so the law needs no `consInv` opening for (ii). **Two problems §4 does not
list** (§3 below): (a) the law must see the previous committed data (`IC` relational) and `KB`'s lower bound, so
`kbIcLaw`'s shape changes again; (b) the snapshot needs `j ≤ idx D` for the data `D` that `ForceCommit` synced, which no
current post gives. (b) needs a relational commit request (`Y` over the committed data), an API change §4 did not count.
So **mvcc's `KV.Commit.contract`** also changes. It is in `isKV` (`S/storage/mvcc/Api.lean:910`), so it reaches `isMvcc`.

## 2. Every `sd` site

Definition: `WalNamesK.sd : w64 → IProp GF` (`P/etcdserver/InvWalCrash.lean:244`). `srvSnapSd` (`D/BackendKeep.lean:76`):
`iprop(snapSaved γd j ∨ monoNatLbOwn γf (uint.nat j))`. **Open branch `b4r-wire/2026-12-06` moves it, unchanged, to
`P/etcdserver/SrvKeepPayload.lean:51`** (with `metaIdxOf`, `srvKBWF`, `srvKBC`). (3b) needs it in the server tree, so it must go after b4r-wire.

**Where `True` is pinned** (the five texts to change):
1. `P/etcdserver/InvRaftNode.lean:2523` (`isRaftNode`): `"%Hsd" ∷ ⌜γ.walK.sd = fun _ => iprop(True)⌝ ∗`
2. `P/etcdserver/InvRaftNode.lean:1816` (`rnWalTokA`, the apply thread's WAL share): `⌜γ.walK.sd = fun _ => iprop(True)⌝)`
3. `S/etcdserver/bootstrappedRaft__newRaftNode.lean:116` (post): `γw.walK.sd = (fun _ => iprop(True))`
4. `P/etcdserver/bootstrappedRaft__newRaftNode.lean:77` (proof's local claim), `:138` `rnDurK_alloc_fresh … (fun _ => iprop(True))`,
   `:232` `hRestartAlloc … (fun _ => iprop(True))` after `rnRestartWal_snapDurTriv` (`:231`)
5. `P/etcdserver/NodeStart.lean:142` (`isRaftNode_of_rnParts` premise), `:802`, `:924` (`NodeStartSpec` posts)

**Discharges of `□ sd j` (the producers)**: `P/etcdserver/EtcdServer__snapshot.lean:437-440` (own snapshot,
`rw [Hsd]; … itrivial`); `P/etcdserver/raftNode__start.lean:659-661` (received snapshot, same trick; `Hss` at `:664-678`
already proves `snapSaved γd j` for `snapLoc id = some γd`, which is `srvSnapSd`'s left disjunct). Rebuilders of `rnWalTokA` with
`exact Hsd`: `P/etcdserver/SnapApplyWalk.lean:885`, `EtcdServer__snapshot.lean:473`, `NewServer.lean:1339-1342`, `NewServerR.lean:1473-1476`.

**Already generic in `sd`** (no change): `walOpCert`/`walHistCerts`/`walSnapDur`/`walHistCertsK` (`InvWalCrash.lean:250-350`),
`rnDurInvK` (`:512`), `rnRestartAllocK.law` (`:740-748`, takes `walSnapDur sd σ`), the alloc law at `:603-609`,
`rnDurK_alloc_fresh` (`InvWalCrashSteps.lean:722`), `rnDurK_ownSnap`/`saveSnap` laws (`InvWalCrash.lean:648`, `:685`
take `□ νk.sd …`), `rnDurK_crash.law` (`:789` gives `walSnapDur νk.sd σ`), the history lemmas (`InvWalCrashLaws`, `InvWalCrashSteps`).

**Consumers that want `srvSnapSd`** (ready): `srvKB` (`BackendKeep.lean:86-89`), `memberBackend_phase2` (`BackendKeep.lean:~188-240`,
`rw [hsd]; iunfold srvSnapSd`), `srvKB_of_W` (`CrashImageK.lean:137`, hypothesis `k.νk.sd = srvSnapSd k.γd γf`),
`snapRowB2_ofK` (`D/CrashImageKRF.lean:63-85`), `srvKeepRest`'s `walSnapDur (srvSnapSd γd' B.γf) B.σ` (`CrashImageK.lean:253`;
`SrvKeep.lean:329` on b4r-wire), `memberDurOut`'s `walSnapDur νk.sd σ` (`D/MemberCrash.lean:327`), `srvKBF`'s image branch (G4).

## 3. The text changes

### (i) the resync and `ForceCommit`'s post (backend API; ledger + etcd-grove-03)
`BMode.crash` (`InvBackend.lean:2125-2126`), before:
```lean
  | crash (i0 : Fs.Ino) (KB : Data → Data → IProp GF) (IC : Data → IProp GF) (gic : GName) (γt : GName)
      (hlc_eq : hlc = HasLC.hasLC) (hKBt : ∀ Dl Dn, Timeless (KB Dl Dn)) : BMode hlc GF
```
after: add `(Out : Data → IProp GF) (gout : GName)` after `gic` (and `IC : Data → Data → IProp GF`, see (ii)). New, beside `kbStepI` (`:2043`):
```lean
def kbSyncI (KB : Data → Data → IProp GF) (Out : Data → IProp GF) : IProp GF :=
  iprop(□ ∀ (Dl Dn : Data), KB Dl Dn ==∗ KB Dn Dn ∗ □ Out Dn)
```
`cmtInvKc` (`:2144-2148`), before:
```lean
  iprop(kbStepI KB IC ∗ kbIcLaw γ P W Pk IC ∗ bModeGic γ gic ∗ savedPredOwn gic DFrac.discard IC ∗
    inv cmtN iprop(cmtBodyK γ P W Pk i0 KB γt ∨ (crashed ∗ token γt)))
```
after: add `∗ kbSyncI KB Out ∗ bModeGout γ gout ∗ savedPredOwn gout DFrac.discard Out` (`bModeGout` like `bModeGic`, `:1810`,
a fourth tag component; or store the pair `(IC, Out)` under `gic` to avoid a new tag field: cheaper, recommended).
`ForceCommit.spec` (`S/storage/backend/backend__ForceCommit.lean`), before:
```lean
  {{ isPkgInit … ∗ isBackend γ P W Pk b ∗ bOpen γ qo ∗ wbTok γ ∗ X ∗ commitReq γ P Pk b X Y }}
    (App (Val (b @!! go.GoType.PointerType backend.ty @!! go!"ForceCommit")) (Val #()))
  {{ RET #(); bOpen γ qo ∗ Y }}
```
after (`Y : Data → IProp GF`, and the sync's output):
```lean
  {{ … ∗ X ∗ commitReqD γ P Pk b X Y }} …
  {{ RET #(); bOpen γ qo ∗ ∃ D : Data, Y D ∗ bSynced γ D }}
-- bSynced γ D := (plain: True) | (crash: ∃ gout Out, bModeGout γ gout ∗ savedPredOwn gout DFrac.discard Out ∗ □ Out D)
-- commitReqD: commitReq with hooksReq's post `Y (viewData st')` (the data the commit then commits), plain arm □ (X -∗ ∀ D, Y D)
```
Why `Y` must be relational: §1 (b). The sync's `Out D` can only say something about `D` (e.g. `monoNatLbOwn γf (idx D)`).
The snapshot needs `j ≤ idx D`. Only the hook, which writes `ci` into `D`, can say that, so its post must name `D`.
Keeping `commitReq` and adding `commitReqD` only for `ForceCommit` keeps the 62 files that use `commitReq`/`storageReq` unchanged.
Proof side (backend-internal): `backend__ForceCommit.lean` → `batchTxBuffered.commit`/`unsafeCommit`/`CommitK.cmtK_commitAU`. After
`dbCrashKeep_putStep` (`P/storage/backend/CrashLaws.lean:123`), at the commit's fresh `begin`: `dbCrashKeep_dbHalf` (`:157`) +
`dbCrashKeep_new` (`:138`), then `kbSyncI`. Openers: `NewAlloc`/`newBackend`/`InvNew`/`InvOpen` construct `.crash …` (15 sites
in the 15 files listed by `git grep -l "BMode.crash\|cmtInvKc\|kbStepI"`).
mvcc (`S/storage/mvcc/Api.lean:643-648`), before:
```lean
abbrev KV.Commit.contract (ty : go.GoType) (v : val) : Prop :=
  ∀ (γ : MvccName) (q : Qp) (B : MvccStorage) (Pk X Y : IProp GF),
  {{ pkgInit ∗ isMvcc (interface.mkOk ty v) γ ∗ mvccReaders γ 1 ∗ mvccBackend γ q B Pk ∗
      X ∗ storageReq B Pk X Y }} … {{ RET #(); mvccReaders γ 1 ∗ mvccBackend γ q B Pk ∗ Y }}
```
after: `(Y : backend.Data → IProp GF)`, `storageReqD B Pk X Y` (sealed like `storageReq`, `:332-334`), post `… ∗ ∃ D, Y D ∗ storageSynced B D`.
Kind: **Spec/API** (backend API and mvcc API), ledger first. Callers that ignore it pass `fun _ => Y` (12 files use the contract).

### (ii) the monotone step (backend API + server-internal)
The step keeps `f ≤ idx S` only if `idx Dn ≤ idx S`. A persistent certificate of `S` alone cannot say that (a lower bound
of the authority at `idx S` does not compare with `KB`'s bound at `idx Dn`), so `IC` takes the previous committed data and the law sees `KB`:
```lean
-- before (InvBackend.lean:2043, :2076)
def kbStepI (KB : Data → Data → IProp GF) (IC : Data → IProp GF) : IProp GF :=
  iprop(□ ∀ (Dl Dn S : Data), KB Dl Dn -∗ □ IC S ==∗ KB (if S = Dn then Dl else Dn) S)
def kbIcLaw (γ : BNames) (P : BParams) (W Pk : IProp GF) (IC : Data → IProp GF) : IProp GF :=
  iprop(□ ∀ (S : Data) (X : VData), obsInX γ P W Pk S X -∗
    |={(⊤ \ ↑γ.db.ns) \ ↑cmtN}=> obsInX γ P W Pk S X ∗ □ IC S)
-- after
def kbStepI (KB : Data → Data → IProp GF) (IC : Data → Data → IProp GF) : IProp GF :=
  iprop(□ ∀ (Dl Dn S : Data), KB Dl Dn -∗ □ IC Dn S ==∗ KB (if S = Dn then Dl else Dn) S)
def kbIcLaw (γ : BNames) (P : BParams) (W Pk : IProp GF) (KB : Data → Data → IProp GF)
    (IC : Data → Data → IProp GF) : IProp GF :=
  iprop(□ ∀ (Dl Dn S : Data) (X : VData), KB Dl Dn -∗ obsInX γ P W Pk S X -∗
    |={(⊤ \ ↑γ.db.ns) \ ↑cmtN}=> KB Dl Dn ∗ obsInX γ P W Pk S X ∗ □ IC Dn S)
```
`certK`/`certK_get`/`cmtCert`/`kbIcM` (`:2178-2216`) follow: they take `Dn` and `KB`. The commit point has `KB Dl Dc` in hand, since
`cmtK_commitAU` (`CommitK.lean:40-114`) opens `cmtN` and runs `certK_get` inside it. The stopping commit (`:198-269`) is the same.
`certK`'s right disjunct `□ IC S` becomes `□ ∀ Dn, IC Dn S`, or stays per `Dn`.
Server instance: `batchLockInv` gains a monotone authority `monoNatAuthOwn γ.mq 1 (uint.nat mm.1)` beside `ghostVar γ.mt ½ mm.1`.
It moves at the hooks' `metaAfterSave mm k`: `k ≥ mm.1` by `consInv_close`'s `hle` (`InvApply.lean:549`, 12 uses) and the
mirror's agreement; d6 §8 check 3 sized this at 40-80 lines. `srvKB` gains `monoNatLbOwn γ.mq (idx Dn)`, and the server's
`IC Dn S := ⌜idx Dn ≤ idx S⌝ ∗ monoNatLbOwn γ.mq (idx S) ∗ (srvICF … S)` (the second conjunct keeps `KB`'s lower bound current).
**Under B′ this costs little**: no `consInv` opening is needed for (ii), because `Pk` is in `obsInX` and gives `idx S = mm.1` through `TM mm`/`metaIs`.
Kind: backend API (`kbIcLaw`, `kbStepI`, `certK`); the server's part is internal. Do it together with (i): both change `BMode.crash`/`cmtInvKc`.

### (iii) the own snapshot's deposit (server-internal)
`EtcdServer__snapshot.lean:437-440`, before:
```lean
      -- (P5) the snapshot directory's durability at the index (`WalNamesK.sd`; trivial until T6)
      ihave #Hsdi : □ γn.walK.sd (memSnapMade ai at' c []).Metadata'.Index' $$ []
      · rw [Hsd]; dsimp only; iintro !>; itrivial
```
after: from (i)'s post at the `Commit()` call (`:286-288`, today `iprop(True) iprop(True)` with `commitReq_true`, `:278-279`): the
request `X := ciIdx-share at ai`, `Y D := X ∗ ⌜uint.nat ai ≤ uint.nat (metaIdxOf D)⌝`, served by the server's hook
(`hooksReq`'s `OnPreCommitUnsafe`, which saves `ci`). Then `storageSynced B D` with the server's `Out D := monoNatLbOwn γf (idx D)`
gives `monoNatLbOwn γf (uint.nat ai)` by `monoNatLbOwn_le`, then `□ γn.walK.sd ai` through `rnWalTokA`'s own-snapshot law (iv).
The received snapshot (`raftNode__start.lean:659-661`) becomes `ileft` of `Hss` (`:664`), using isRaftNode's law (iv).

### (iv) `νk.sd := srvSnapSd` at the allocations (Spec + internal)
A plain-mode server, which has no floor, must keep working, so the server must not pin `srvSnapSd`. Replace the pin by two laws:
```lean
-- isRaftNode (InvRaftNode.lean:2521-2523), before
    "%Hsd" ∷ ⌜γ.walK.sd = fun _ => iprop(True)⌝ ∗
-- after: the received snapshot's hook
    "#Hsd" ∷ □ (∀ (j : w64) (γd : GName), ⌜γ.node.snapLoc γ.id = some γd⌝ -∗ snapSaved γd j -∗ γ.walK.sd j) ∗
-- rnWalTokA (:1815-1816), before
    ⌜γ.walK.sd = fun _ => iprop(True)⌝)
-- after: the own snapshot's hook, at the server's own-snapshot evidence `γ.sdo` (new field of RNNames, or parameter)
    □ (∀ j : w64, γ.sdo j -∗ γ.walK.sd j))
```
`newRaftNode.spec` (`S/…/bootstrappedRaft__newRaftNode.lean:69-116`): new binders `(sdK sdO : w64 → IProp GF)`. New premises: the two laws
above at `sdK`/`sdO`, and at a restart `walSnapDur sdK σ` inside `rnBootWal`'s restart arm. That replaces
`rnRestartWal_snapDurTriv` (`proof :231`); B4-R's `srvKeepRest` carries `walSnapDur (srvSnapSd γd' B.γf) B.σ`. Post: `γw.walK.sd = (fun _ => iprop(True))` → `γw.walK.sd = sdK ∧ γw.sdo = sdO`.
`NodeStart.lean:142/802/924`, `NodeStartLinked.lean:212/506` and the proof `:77/138/232` pass `sdK`. The callers (`NewServer`, `NewServerR`, `NewServerRAt`,
the dist/first-start crash arm) pass `(fun _ => True, fun _ => True)` (plain), or `(srvSnapSd γd γf, fun j => monoNatLbOwn γf j)` (crash).
`γf` is the floor name of the opener's payload. The first start allocates it at 0 (`srvKBF`'s image branch then holds via
`srvKB_of_W`). B4-R's restart allocates it fresh: at 0 per `notes/etcd-crash-b4r.md` (branch) :117/:920, which works only through
`snapSaved`. Better at `idx Dn`, so that an own-snapshot base record `j ≤ idx Dn` gets `monoNatLbOwn γf j`; flag this to B4-R.
Kind: **Spec** (`newRaftNode.spec`, `NodeStartSpec`) plus internal. `isRaftNode` and `rnWalTokA` are internal definitions, but axioms reach them (§4).

## 4. Reach (text pass only; a `nomention` scan is still needed)
88 axioms in the server/etcd trees. None mentions `ForceCommit`, `BMode`, `cmtInvKc`, `kbIcLaw`, `isRaftNode`,
`rnDurInvK`, `rnWalTokA`, `srvSnapSd`, `newRaftNode`, `WalNamesK`, `srvKB` or `batchLockInv` in its own file. They reach them through definitions:
- `isBackend` (∃ md, `cmtInvM md`, so `BMode.crash`/`cmtInvKc`/`kbIcLaw`/`kbStepI` are inside): **posts** of the four
  `bootstrap.wp_proof{,_dist,One,Restart,Unserved}` (via `bootOk` `P/etcdserver/InvBoot.lean:307`, `bootOkR` `InvRestart.lean:1011`). That is the
  risky polarity: a stronger crash arm makes the axiom claim more, and a `.crash` mode with `kbSyncI` must be satisfiable from what bbolt's open gives.
  **Pres** of `EtcdServer.{leaseTimeToLive,rangeStream,monitorStorageVersion,monitorClusterVersions}.wp_proof`, `NewPeerHandler_dist`, `Serve_dist`
  (InvApplier/InvStorageVersion/InvStart hold `isBackend`). Also textual: `RaftCluster__RecoverFolded`, `MustReadMembersFromBackend` (Spec files).
- `rnWalTokA` sits in `InvStart.lean:309`, `InvBuild.lean:368`, `ServerOn.lean:178`, `StartOn.lean:100`, `AuthCompRows.lean:243/401`. That is the pre of
  `NewPeerHandler_dist`/`Serve_dist` (d6 §10's list) and maybe the 15 `authd.*_dist`. (iv)'s `rnWalTokA` change reaches them, inside `inv`, so in neither polarity safely.
- `isMvcc` ⊇ `isKV` ⊇ `KV.Commit.contract` ((i)'s mvcc change): the `isMvcc`-mentioning axiom files `v3rpc/InvGrpcStart.lean`
  (`v3rpc.codec_proto`?), `NewMaintenanceServer.lean`, `txn/Results.lean` (hits may be docstrings), and every axiom whose server invariant holds `isMvcc`.
- `newRaftNode.spec`/`NodeStartSpec` are proved, not axioms. The Link hypotheses only.
Scan collection: `roots .`, `axioms ^$`, `nomention kbIcLaw kbStepI kbSyncI certK BMode cmtInvKc isBackend commitReqD storageReqD
KV.Commit.contract isMvcc isRaftNode rnWalTokA srvKB batchLockInv`.

## 5. Order, sizes, risk
0. **Wait for b4r-wire** (moves `srvSnapSd`/`srvKBWF`/`metaIdxOf` into `P/etcdserver/SrvKeepPayload.lean`). Land it, or rebase on it.
1. **(iv-a) `sd` generic, all callers `True`** (spec of `newRaftNode`/`NodeStartSpec` gains `sdK`, `rnBootWal`'s restart arm `walSnapDur sdK σ`;
   `isRaftNode`/`rnWalTokA` keep the pin for now). Landable alone; no axiom text changes. ~120-200 lines.
2. **(iv-b) the pin replaced by the two laws** (`isRaftNode` received-law, `rnWalTokA` own-law with `sdo`); the received discharge
   (`raftNode__start`) by `Hss`; the own discharge still by `sdO := True` at every caller. Landable; reaches the `rnWalTokA` axioms (scan + sign-off). ~150-250.
3. **(i)+(ii) the backend API** together: `BMode.crash` with `Out`, relational `IC`, `kbSyncI`, `kbIcLaw` with `KB`, `certK`,
   `ForceCommit.spec` with `commitReqD`, mvcc's `KV.Commit.contract`/`storageReqD`, `store.Commit`/`watchableStore.Commit`, the
   backend proofs (`CommitK`, `unsafeCommit`, the openers), the 12 `KV.Commit` and 35 `ForceCommit` users (mechanical, `fun _ => Y`), and the
   existing crash-mode producers instantiated trivially (`IC Dn S := IC S`, `Out := True`). Landable; ledger + etcd-grove-03 + fd2397cc; reaches `isBackend`'s axioms. ~350-600.
4. **The server's instance**: `γ.mq` in `batchLockInv` (hooks' monotone step), `srvKB` with the `γ.mq` bound, `srvICF`
   relational, the sync law (floor raise), `kbIcLaw_srvICF` relational. This depends on (2)'s `kbIcLaw_srvICF` existing, so either
   after (2)+(3a) or as its extension. ~200-350.
5. **(iii) the deposit** (`EtcdServer__snapshot`'s commit request served by the hook, `Out`, `sdO := monoNatLbOwn γf`), and the crash
   callers pass `(srvSnapSd γd γf, …)` at the first-start arm (G4) and B4-R's restart (with `γf` at `idx Dn`). ~150-250.
Total ~1000-1650, above §7's 500-900, because of the relational commit request and mvcc's contract.
**Riskiest: step 3's polarity in `bootstrap.wp_proof*`'s posts.** Second: step 5's hook request. The server's
`hooksReq` must give `⌜ai ≤ idx (viewData st')⌝`, which needs the hook spec's post to expose the saved view's meta. Check
`hooks__OnPreCommitUnsafe`'s spec and `commit_save_au` first. That is a step-0 read.

## 6. Blockers / overlaps (remote heads read 2026-12-07 via ls-remote; `origin` fetch over SSH fails here)
- `b4r-wire/2026-12-06` (43 ahead, lean 414 ahead since its merge of `07de9882c2`): moves `srvSnapSd`; touches `BackendKeep.lean`, `CrashImageK.lean`,
  `CrashImageKRFHolds.lean`. **Hard prerequisite** for steps 1-5.
- `hf0e-d1/2026-12-07` (2 ahead, WIP): `BackendKeep.lean` (`KeepB`/`KeepBc` over `srvKBF`), so `srvKB` overlaps step 4.
- `nomode-n3-h3/2026-12-07` (13 ahead, lean 0 ahead): `BackendKeep.lean` (16 lines; `memberRestartK`/`srvKBWF` moved).
- (2)+(3a)'s remaining steps (13.12.7 "Steps left": `consInv` onto `srvLink`, `batchLockInv`'s `Ir`, `kbIcLaw_srvICF`) touch
  `InvApply.lean`'s `batchLockInv` and the law. Step 4 rides on them, so run (3b)'s steps 3-5 after them, or one owner for both.
- `b4r-r21` (merged content; 7 ahead, docstrings), `mvccopen/2026-12-05` (record, withdrawn). No overlap.
- No open branch touches `InvRaftNode.lean`, `InvBackend.lean`, `EtcdServer__snapshot.lean`, `backend__ForceCommit.lean`. Steps 1-2 are free once b4r-wire lands.
