# B4-R: a crash in a restarted member's `NewServer` before `newRaftNode` (design, 2026-12-04)

Agent B4R-1 of etcd-grove-03. Branch `etcd-crash-b4r/2026-12-04` (off `etcd-crash-b4/2026-12-04` `46575a463e`).
**Design only, no Lean.** Go: the etcd pin `d60ae0595` (clone `/shared/tmp/b4go/etcd`; paths under `server/`).
`P/` = `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/crash/`. Read with `etcd-crash-b4.md` (§3.4, F2)
and t7's `etcd-crash-t7.md` (T7-S1, T7-M6, CS-26, GC-1).

## Update (worker-b57933be, `hNT`, 2026-12-05)

- **The hypothesis `hNT` is gone.** It was `walNotTornBoot.law`, theorem A's and F0's.
- **Branch:** `hnt-clean/2026-12-05`. WT-1's route (1): a Bool-valued torn map, with `walCleanI`.
- **Per 03's (c)(i)** (#50 7436806235), `memberFirst_walCrash`'s WAL arm gives `walCleanI (W := W') h.dir 0`.
- **What carries the token:**
  - `walNoSaveF`'s two parts;
  - `wal.Create.spec`'s committed arms;
  - the leftover forms (`walFilesRC`, `walAreaUnnamedA`/`K`).
- **`walCrashWal`** gains a last conjunct, `walCrashCl`. A file that unfolds it gets one more slot.
- **Before/after:** `notes/etcd-restart-axioms-packet.md` §3; the ledger, 2026-12-05.

## START HERE (agent B4R-W13, lean `07de9882c2` merged, 2026-12-07; B4R-W11's below)

- **Merged** lean `07de9882c2` (B4P-1's prefix of this branch, B′/`cmp` removal, WAL handle room `satM`, ...). Full build
  (pin e52e): **only** `MemberCrashBoot.lean:751` red, the restart branch's old `srvKeepRestart_alloc` call, same as
  before the merge (waits for 94365971's contract). tier-check ok, import-all ok, gen-init `--check` up to date.
- Conflicts: `BackendImage` (kept this branch's deletion: `bkImg`/`bkImgAny`/`bkPayload` live in `SrvKeepPayload`,
  `bkTermRow` in `InvCrashImage` on both sides); `hNS` in ClusterStartCC/EtcdBootCOff/MemberCrashBoot (this branch's
  `γp B`, lean's dropped `cmp`); MemberBoot (this branch's `treeSplitKW` text, with lean's `satM` field added to the
  `WalA` patterns); this file (both sides' entries). No statement, Spec, axiom or trusted file changed.

## START HERE (agent B4R-W11, handle one-shot + STOP at the switch, 2026-12-06; B4R-W10's below)

- **Task 0 green** (merge of `b4r-r10rev`): CrashContractK, SrvRowsFromImage, MemberSlotAlloc, MemberBoot,
  CrashImageKRFHolds, no fallout.
- **Tasks 1-2 done, `590d2f93c6`, built.** Targets CrashContractK, KeepSlotRows, RestartWalProbeLent, SrvFilesLent,
  SrvRowsFromImage, MemberSlotAlloc, MemberBoot, CrashImageKRFHolds, MemberBootHolds. All their `.olean`s were rewritten
  after the edits, so they compiled. Caveat: Lake's final status line was cut off by an output pipe, so "green" rests on
  the `.olean`s. tier-check ok. No axiom, `sorry`, opaque, premise or statement added.
  - `InvCrashImage.lean`:
    - `WalH` holds the area's instances, so it is not `Pos.Countable`. The ghost variable holds its **pure key**
      instead: `walHKey h := (h.w, (h.γ.γ, h.γ.γl, h.γ.inc), h.md, h.γh)`.
    - `walH_eq_of_key`: equal `toWalA` and equal key give `h = h'` (`inj` is a Prop).
    - New: `srvHdlPending γ` (`dghostVar γ 1 none`), `srvHdlShot γ h` (persistent, key of `h`), `srvHdl_alloc`,
      `srvHdl_shoot`, `srvHdlShot_agree` (gives `walHKey h = walHKey h'`), `srvHdlPending_shot`.
    - `SrvRowsB` gains `γhw`.
    - `srvWalRowT`: `.files dr` carries `srvHdlPending B.γhw` **in the row**, so the `.files true → .handle` update
      consumes it and shoots it. `.handle` is `∃ h, srvHdlShot B.γhw h ∗ walHistH h … ∗ ⌜three facts⌝`.
  - Users fixed: `srvWalRow_files`, `srvWalRowT_crash` (KRFHolds), `srvRowsInit_ofImage` (allocates `γhw`), and
    MemberSlotAlloc's arbitrary `B`.
  - `walFilesFactsC_restartHist`: moved to `InvCrashImage.lean`, same statement. Its name is now `EtcdGrove.…`, no
    longer `crashK.…`; nothing used it. Added `public import …storage.WalHistLemmas`.
- **Task 3 STOP (not started).** Today's contract reaches theorem A as a hypothesis:
  - `MemberDir.bootContract`'s `.crashed` case names `bootstrapCrashContract` (MemberDir.lean:258).
  - `member_crash_boot` gets it from `hCrashC : bootstrap.specCrashContract`.
  - EtcdBootCOff.lean:92-93 takes that hypothesis, and Link passes `wp_bootstrapCrashContract` (Link.lean:4561).
  - Putting `bootstrapCrashContractK` where today's contract is means:
    - `.crashed` reads `bootstrapCrashContractK cfg U γ id N dir`;
    - EtcdBootCOff's hypothesis changes from `bootstrap.specCrashContract` to a new
      `bootstrap.specCrashContractK` (the same premises, `⊢ bootstrapCrashContractK …`);
    - Link has no proof of it to pass until 94365971's cores land.
  - The restart branch cannot be done without the switch: the image's files row and counter can sit either in
    `srvCrashImageRest` or in the slot's rows, not both (B4R-W7).
  - The revival's take may be needed as a 4th law (CrashContractK header).

## START HERE (agent B4R-W10, lean merged, 2026-12-06; B4R-W9's below)

- **Merged `lean` `7f0502a174`** (imgrow9, nocmp Stage B + N3 3a-ii, i88w-w3, p2-iv) as `24fdc81a7c`: no conflicts
  (MemberCrashBoot, MemberDir, NewServerOneProof auto-merged; `status-history.md` identical to lean's; baselines lean's).
  Perennial pin unchanged (e52e). **Build (fk-lean2):** green SrvRowsFromImage, MemberBoot, CrashImageKRFHolds,
  MemberSlotAlloc, MemberBootHolds; red only `MemberCrashBoot.lean:751` (the restart branch's old `srvKeepRestart_alloc`
  call, on purpose until 94365971's contract); ClusterStartCC and EtcdBootCOff import MemberCrashBoot, unchecked.
  tier-check, bounds-check, mode-check: ok.
- **`srvModeOk`'s `.stopped` `cmp = false` stays:** `NewServer.wp_proof_stopped` applies `NewServer.specRAt`, which
  takes `cfg.AutoCompactionRetention' = 0`; the stopped `bootContract` (`bootstrapRestartContract`) has no retention
  tie (the crashed one has), so the proof gets retention 0 only from `cfgOk`'s `retention ≠ 0 → cmp = true` at
  `cmp = false`. Dropping it needs a compactor-on restart proof or a retention tie in the stopped contract (a premise).
  `srvModeOk` is named in `NewServer.specCase`'s text (Spec), so it is a spec premise, not internal.

## START HERE (agent B4R-W9, nameDirF route (3), 2026-12-06; B4R-W8's below)

- **RED, stopped at budget (03's order: no fix, no rebuild).** Head `243b0e42e8`, fk-lean2 pin e52e. **Green:**
  SrvRowsFromImage, MemberSlotAlloc, BackendImage, BackendKeep, CrashImageK, CrashImageKRF, KBStep, MemberGen.
  **First errors (one-line fixes, same cause):** `MemberBoot.lean:289:27` and `CrashImageKRFHolds.lean:560:27/60`:
  `backend.onFs (hG := …) (nameDirF …)`: `onFs` has no `hG`; put it on `nameDirF` instead:
  `backend.onFs (nameDirF (hG := ⟨G, …L'…⟩) (config.backendPathOf …) J go!"db")`. MemberCrashBoot unchecked this
  build (imports MemberBoot); the previous build (`c068c7a3a3`) had it red only at `:751` (the restart branch's old
  `srvKeepRestart_alloc` call, left for 94365971's contract), the first-start part and the gen slot (`∃ … γp B …`) green.
  No axiom, `sorry`, opaque, premise or statement added; tier-check not run on the red tree.
- **Done:** `SrvRowsFromImage:70` (`confRowW`/`bkImg`/`bkImgAny` `Persistent` instances there; `metaIdxOf_encMeta` under
  `a`'s instances). Route (3): `srvCrashImageAtK`'s files group ends `bkImgRow a.R J i0 D ∗ onFs (nameDirF
  (config.backendPathOf dd) J go!"db")`; `crashImage_ofR` takes it (last conjunct); MemberBoot and KRFHolds halve
  `Hp'` (`osPathS_frac`) and `Hcs'` (`osCallPerm_split` + `Qp.half_add_half`), half to `snapDirOwnRaw` (it takes any
  `q`), half to `Hnd`; `srvCrashImage_splitK` drops it; `srvRowsInit_ofImage` has no wand (`∀ E, ⌜osShN ⊆ E⌝ ={E}=∗ …`).
- **Left:** the `hG` placement above, build the five targets, tier-check; `srvKeepRest`; MemberCrashBoot's restart
  branch (`:751`, after 94365971's contract).

## START HERE (agent B4R-W8, rows from the image, 2026-12-06; B4R-W7's below)

- **RED, stopped at budget (03's order: no fix, no rebuild).** WIP `c66b686d4d`, fk-lean2 pin e52e, targets
  `crash.{SrvRowsFromImage, MemberSlotAlloc, MemberBoot, CrashImageKRFHolds, MemberBootHolds}`. **First error:**
  `BackendKeep.lean:227:25`: `hc` is `c ≤ uint.nat i + 1 ∧ c ≤ uint.nat i + 1` there; write `exact hc.1`. Everything
  importing BackendKeep is unchecked (the new module, BackendImage's producers downstream, MemberBoot, KRFHolds,
  MemberSlotAlloc). No axiom, `sorry`, opaque, premise or statement added; tier-check not run on the red tree.
- **New:** `crash/SrvRowsFromImage.lean` (defs), `srvRowsInit_ofImage`: `£ 2 ∗ srvCrashImageAtK … ⊢ |==> ∃ B γd,
  ⌜B.ρo = ρ ∧ B.Dn = D ∧ B.σ = σ ∧ B.a.dir = … ∧ snapLoc = γd ∧ ρ's raft/c0⌝ ∗ (∀ E, ⌜osShN ⊆ E⌝ -∗ onFs (nameDirF
  (backendPathOf dd) B.J db) ={E}=∗ srvRowsT … RowPh.init ∗ □ srvRowsP … RowPh.init ∗ onFs (nameAtFQJ … B.i0 B.J)) ∗
  walFilesH B.a ∗ (∃ qp, walAreaHeld B.a qp) ∗` the rest (vacancy, raftState, `□ bkImg`, `□` CIPair row, crashImageR,
  registry, dangling, `∃ c, snapRowB2`, snapDirKeep, snapDirPre at `B.γm`). Plus instance `onFs_osSharedInv_persistent`.
  Unbuilt.
- **Gaps:**
  - `bkTermRow A D`: (3), added to `srvCrashImageAtK`'s pure facts (`bkTermRow` moved, same name, from
    `SrvKeepPayload` to `InvCrashImage`); producers: `crashImage_ofR` (`hi4`), `imageRowsK` (now concludes it) for
    `srvKeepRF_crash_law_holds`.
  - `c ≤ metaIdxOf D + 1`: (3), `⌜snapLoc = γd ∧ c ≤ i + 1⌝` in the image's snapshot group (with `metaIdxOf_encMeta`);
    `memberImageRowsR` carries `⌜c ≤ i + 1⌝` (producer `memberBackend_phase2`, BackendKeep: the red line);
    KRFHolds gives `hc.1`. `srvCrashImage_splitK` adjusted.
  - fresh `token γt`, `srvLive γr/γr1`, `srvSnapPending γs`, `γf` at 0: allocated in the lemma (`γt1 := γt`, arbitrary).
    Note: `srvKeepRest`'s `walSnapDur (srvSnapSd γd' B.γf) σ` at a fresh `γf` holds only via `snapSaved`; check
    when forming `srvKeepRest`.
  - `nameDirF (backendPathOf dd) J db`: **not settled**; the lemma takes it under the wand. Not in the image: the
    snapshot directory's path and call shares (`treeSplitKW`'s `q'`, `qc'`) go whole into `snapDirOwnRaw`, sealed in
    `snapDirInvK`. Proposed (3): at both producers (`MemberBoot` before `Hown`, `CrashImageKRFHolds:552`) halve
    `Hp'` (`osPathS_dfracHalf`/`osPathS_frac`) and `Hcs'` (`osCallPerm_halve`), add `onFs (nameDirF (backendPathOf dd)
    J db)` to the image's files group (path facts: `bootSnap.backendPathOf_child`, `pathFits_backendPathOf_of_snapDB`
    from `hfit`/`hsd`), thread it through `crashImage_ofR`; then drop the wand.
- **Left:** the one-line fix above and a build; then nameDirF as proposed; `srvKeepRest`; MemberCrashBoot's restart
  branch (after 94365971's contract).

## START HERE (agent B4R-W7, restart slot wiring, 2026-12-06; B4R-W6's below)

- **RED, stopped at budget (03's order: no fix, no rebuild).** WIP `13bcdf828a`, fk-lean2 pin e52e: SrvKeep, SrvFilesLent,
  MemberDir, NewServerOneProof, CrashImageK, MemberKeepSlot, MemberFirstF0, MemberBootHolds, CrashImageKRFHolds build.
  **First error:** `MemberSlotAlloc.lean:421:38: unexpected identifier; expected ','`: `srvKeepFirst_alloc`'s conclusion
  `∃ (γp : GName) (B : SrvRowsB GF) γph γt, …` mixes bracketed and bare binders; write `∃ (γp : GName) (B : SrvRowsB GF)
  (γph γt : GName), …`. Everything after it (rest of MemberSlotAlloc, MemberCrashBoot, ClusterStartCC, EtcdBootCOff)
  is unchecked. No axiom, `sorry`, opaque, premise or statement added; tier-check not run on the red tree.
- **Written (step 1, done but for the parse fix):** `srvKeepAt` takes `(γp : GName) (B : SrvRowsB GF)` after `kr`; its
  `.restart false o` arm is `crashK.srvKeepRF γ id dd Sr kr γp B o` (so `srvKeepRF_lends` applies by `rfl`). `srvKeepInv`,
  `srvKeepBody`, `_eq`, `_persistent`, `_alloc`, `_crash`, `_acc`, `srvFilesLent_keep` (slot binders `γpk Bk`) take them.
  `SrvCustody.gen X L γph γt kr γp B KbL KbcL`; `srvMemberDir`'s `gen` cases, `srvDirRun`/`srvDirErr`,
  `NewServerOneProof` follow. The keeps (`memberKeepFOf`, `memberGenSlot`, `memberKeepFT/FF/F0/RF`, `memberKeepF0e`)
  bind `γp B` after `kr`; the lemmas over them take them. `hNS` in `MemberCrashBoot`/`ClusterStartCC`/`EtcdBootCOff`
  quantifies `γp B` (internal: what NewServer's one triple is applied at).
  `srvKeepFirst_alloc` takes `ρo` and returns `∃ γp B`: a first start never reaches `.restart false`, so `B` is
  arbitrary (`h.toWalA`, `walFresh`, `γd`, ...). `MemberCrashBoot`'s fresh branch passes `ρ` and threads `γrp Brw` into
  the gen slot and `hNSa`.
- **Written, unverified (step 2, partial):** `srvKeepRestart_alloc (… kr B E)`: `£ 2 ∗ srvRowsT id B (srvKBC …) (srvKBWF …)
  RowPh.init ∗ □ srvRowsP dd B (bkPayload …) (srvKBWF …) RowPh.init ∗ srvKeepRest γ id dd S kr B ⊢ |={E}=> ∃ γp γph γt,
  srvKeepInv … kr γp B γph γt ∗ srvKeepPh γph ½ (.restart false false) ∗ token γt ∗ ghostVar γp ½ RowPh.init`. It
  allocates `γp` and leaves forming the rows to the caller.
- **Not done:** forming the rows from `srvCrashImageAtK`, and `MemberCrashBoot`'s restart branch. It still calls the old
  signature (`MemberCrashBoot.lean` ~746, "`srvKeepRestart_alloc { … } … (srvKeyR ρo γm D) ρo γm γd' D x …`"), and its
  `hNSa` (~872) lacks the `γp B` arguments.
- **The meeting point with today's contract (the blocker for step 3):**
  - The image's one files row (`walImgRow … a J`, `bkImgRow a.R J i0 D`, `walFilesH a`, `∃ qp, walAreaHeld a qp`) and the
    snap counter `monoNatAuthOwn γm 1 c` go to `srvCrashImageRest` today. That is `srvMemberDir (gen, crashed w)`, which
    feeds today's `bootstrap.specCrashContract`.
  - The new arm needs the same row (`walFilesK` + crash token, and `srvBkRow_init`'s settled row) and the counter
    (`srvKBC`'s `monoNatAuthOwn B.γm 1 c`) in the slot.
  - Both cannot hold them. So step 3 needs, at once:
    - `srvCrashImageRest` minus the files row and the counter, plus code's `nameAtFQJ (backendPathOf dd) srvRowShare B.i0
      B.J`, `walFilesH B.a`, `∃ qp, walAreaHeld B.a qp` and `ghostVar γp ½ RowPh.init`;
    - the restated `bootstrapCrashContract` (94365971's) reading those plus `srvFilesLent` (`srvFilesLent_keep` +
      `srvKeepRF_lends`).
- **Left for `hR`:**
  - fix the parse error and build;
  - form the `RowPh.init` rows from `srvCrashImageAtK`:
    - `srvWalRow_files`;
    - `srvBkRow_init`, which needs code's `nameDirF (backendPathOf dd) J db`: source not found in the image, find it;
    - fresh `token γt`, `srvLive γr/γr1`, `srvSnapPending γs`, `γf` (at 0);
    - `srvKBC` from the snap counter (needs `c ≤ metaIdxOf D + 1`);
    - `bkPayload` (`bkImgAny D` needs `bkTermRow A D`, which the image states only as `i = 0 ∨ srvCIPair`);
    - `srvKeepRest`: `memberRestartFacts` from `Hrb`, which today is destructured after the alloc (reorder), and
      `walSnapDur (srvSnapSd γd' γf) σ`;
  - supply `srvKNOk`'s `InArea`/`cleanAbsPath` from `srvKeepRest`'s `walAreaFacts` at the `.restart true` move;
  - then the contract switch above, and `hNS`'s crash arm.

## START HERE (agent B4R-W6, (a′) wiring, 2026-12-06; B4R-W5's (a′) entry below)

- **Green.** fk-lean2, pin e52e, targets `…crash.{MemberBoot, MemberBootHolds, MemberCrashBoot}` on `6d53d7278a`:
  28413 jobs, exit 0. `etc/tier-check.py --check`: ok. No axiom, `sorry`, opaque, premise or statement added.
- **Done:**
  - `srvKNOk` (`SrvKeep.lean`) gains `WalFs.InArea k.h.r k.h.dir "wal" ∧ cleanAbsPath k.h.r` after `IsUnder` (03's
    decision). Nothing in the tree constructs `srvKNOk` today, so no producer had to change: `MemberSlotAlloc` and
    the triple's slot moves produce none yet. Its one destructure (`MemberBoot.lean`) and `srvKNOk_reg` take it.
  - `memberKeepR_crash_law_holds` concludes with `srvCrashImageK`. It keeps `treeSplitKW`'s `Hct'`, `#Hao'`,
    `Hres'` and `#Hspd'`, and the root's first call half (`Hcr2`). It builds `bkNameF` with `osCommitLb_zero` and
    `crashK.bkNameF_fresh … $$ Hsh1 Hlb Hdbn %i0 %hdb`, which goes to `Hcont`. The snapshot shares are no longer
    halved: `snapDirOwnRaw` takes `q'`/`qc'` whole. It assembles `walImgRow` and `walAreaHeld_intro` (`osPathS_root`
    on `Hsh1`) as `CrashImageKRFHolds` does, then applies `crashImage_ofR`. `hconv` is deleted.
- **Left:** the slot wiring at `srvKeepRestart_alloc` (not started). When the triple's `.restart false → .restart
  true` move produces a `srvKNOk` witness, it must supply `InArea`/`cleanAbsPath`, from `srvKeepRest`'s `hwa`
  (`walAreaFacts B.a`). The landing of stages 3–5 together is per 03's decision.

## START HERE (agent B4R-W5, (a′) WIP, 2026-12-06; the stop entry below)

- **(a′) written, commit `f9e4f7a44a` (WIP).** Build (fk-lean2, pin e52e) of `…crash.{BackendKeep, MemberSlotAlloc,
  CrashImageKRFHolds, MemberGen, CrashImageK}` and `…etcdserver.MemberDir`: **exit 0**. MemberBoot, MemberBootHolds and
  MemberCrashBoot were NOT built. MemberBoot is known red at `memberKeepR_crash_law_holds` (not adjusted).
- **Done (green):**
  - `srvCrashImageAtK` has `snapDirPre` in its snapshot row (`InvCrashImage.lean`).
  - `srvKeepRF_crash_law_holds` frames the `Hspre` it used to drop.
  - `srvCrashImageRest`'s files row is the keep form, the same as `srvCrashImageAtK`'s (`KeepSlotRows.lean`).
  - `srvCrashImage_splitK` takes `srvCrashImageAtK`.
  - `memberRestart` is over `srvCrashImageK` (`MemberGen.lean`). `memberRestartK` is deleted (no twins).
  - `memberImageRowsR` takes `i0` and holds `bkImgRow k.h.R k.J i0 D`, not `fileHolds`.
  - `memberBackend.law`'s second phase now takes only `memberDurOut` and `bkNameF (L') k.h.R k.J i0`. The
    path/call shares, `osInv`, `osSharedInv` and `PathFits` are dropped.
  - `memberBackend_phase2` takes `fileHoldsMDurS`, which it settles to `MDurC` via `bkImgAny_not_fresh`.
    `_KeepBc` gets it from `fileHoldsMDurS_crash`, `_KeepB` from `fileHoldsMDurC_S`.
  - `crashImage_ofR` produces `srvCrashImageAtK`. Its inputs are the WAL area `a` (with `hR : a.R = k.h.R`), `cid`,
    `iw`, `walImgRow … false a k.J ∗ walFilesH a ∗ (∃ qp, walAreaHeld a qp)` and `snapDirPre`.
- **Written, unbuilt:** `memberGen_boot.law` (`MemberBoot.lean:116`) and `MemberCrashBoot.lean:741` (`iunfold
  srvCrashImageK`). MemberBootHolds needs no edit.
- **Next: `memberKeepR_crash_law_holds` (`MemberBoot.lean` ~214-412).**
  - Keep `treeSplitKW`'s rows instead of `-`: `walCrashTok` (Hct'), `#walAreaOk`@W' (Hao'), `walAreaRes` (Hres'),
    `#osSpineDur@L'` (Hspd'). Also keep the area root's first call half: today `osCallPerm_halve … with ⟨-, Hcw2⟩`
    drops it, and `walAreaHeld` needs it.
  - Build `bkNameF` with `osCommitLb_zero` + `bkNameF_fresh … hV2 J $$ Hsh1 Hlb Hdbn`, and pass it to `Hcont` in
    place of `Hpb Hcb Hdbn Hosi Hsh1 fit`.
  - Assemble `walImgRow` (`walFilesK` from `memberDur_crash`'s `Hwf`, `Hao'`, `srvCrashRowsK` = `Hct'` + spine)
    and `walAreaHeld_intro` (`osPathS_root`), as `CrashImageKRFHolds.lean:613-635` does. Then `crashImage_ofR` with
    `Hspre` (from `hlaw`) and `Hwh`. Delete `hconv`.
  - **Open:** `walAreaHeld_intro` needs `walAreaFacts` (`InArea r dir "wal"`, `cleanAbsPath r`). The member's
    `srvKNOk` (the `hk` destructure) does not carry them. `srvKeepRF` gets them from `srvKeepRest`'s `hwa`. Either
    add them to `srvKNOk` (internal keep vocabulary, producers in MemberSlotAlloc) or find them in the keep. **Check
    with 03 before adding.**

## START HERE (agent B4R-W5, stages 0-1, 2026-12-06; B4R-W4's below)

- **Stage 0 DONE (green, no edits).** fk-lean2, pin e52e, targets `…dist.crash.MemberBootHolds`, `…MemberCrashBoot` on
  `e23d47456e`: 28413 jobs, exit 0. So B4R-W4's stage 2b (treeSplitKW in `memberKeepR_crash_law_holds`) is green end to end.
- **Stage 1 (coupled 3+4) STOPPED before any edit: it needs a statement change.** `memberKeepR_crash_law_holds` proves
  `etcd_dist.memberGen_crash.law` (`MemberGen.lean:187`), whose conclusion is `memberGen`, whose restart arm is the
  OLD `memberRestart` (`MemberGen.lean:134`, `srvCrashImage` = old `srvCrashImageAt`). It cannot "conclude with the
  keep-form image" without switching `memberGen` to `memberRestartK` (stage 5). And the consumers of `memberGen`'s
  restart arm (`MemberBootHolds.lean:65`, `MemberCrashBoot.lean:741`) hand `srvCrashImageAt` to `NewServer.specC`
  (`Spec/…/etcdserver/NewServerCrash.lean:117`, `"Himg" ∷ srvCrashImageAt γ ρo id cfg.DataDir' S σ i A D mb M`).
  Nothing in the tree consumes `srvCrashImageAtK`/`srvCrashImageK` on the NewServer side (grep: only
  `CrashImageK*.lean`, `InvCrashImage.lean`). There is no lemma `srvCrashImageAtK ⊢ srvCrashImageAt` either.
  `bkImgRow ⊢ backend.fileHolds` is not available: `bkNameF` hides the claim's history `h` in an existential with
  only `nameCrash h J db (durNamed i0)`, and `nameHolds` needs `h.cur !! db = some (.file i0)`. `srvCrashImageAtK`
  also lacks `snapDirPre`. So restating `memberBackend.law` to give `bkImgRow` alone breaks the old image's
  `fileHolds` in `crashImage_ofR`. Restating `crashImage_ofR` to `srvCrashImageAtK` breaks `memberGen`.
  - **Needed before/after (one of these, 03's call):**
    (a) `NewServerCrash.lean:117` `srvCrashImageAt …` → `srvCrashImageAtK …` (plus `snapDirPre` beside or inside
    `srvCrashImageAtK`), with `memberRestart` → `memberRestartK` in `memberGen`. This is a Spec precondition change,
    the decision's stage 4 "arm over `srvCrashImageAtK`", which then has to land together with 3+4+5. Or
    (b) an interim, statement-free route: restate `memberImageRowsR`'s file row to the unassembled pieces
    `onFs (fileHoldsMDurC i0 D)` ∗ the raw claim `osNames J (.only [db]) 1 (namesOf V' J …)` with `⌜V'.now.entry J db =
    some (.file i0)⌝` (and keep `osPathS`/call share/`osInv`/`osSharedInv`/`PathFits` beside them). Both `fileHolds`
    (old image, now) and `bkImgRow` (via `bkNameF_fresh`, later) follow from that. `memberBackend.law` and
    `BackendKeep.lean:243,271` get restated now, and `crashImage_ofR` stays old-form until stage 5.
    `memberBackend_law_KeepBc` must then turn its `fileHoldsMDur` into `MDurC`: `fileHoldsMDurS_crash` in
    place of `fileHoldsMDur_crash`, then `fileHoldsMDurS_C` with `D ≠ ∅` from the payload (`bkImgAny_not_fresh`).
    `_KeepB` already has `fileHoldsMDurC`: drop its `fileHoldsMDurC_dur`.

## START HERE (agent B4R-W4, stages 1-2, 2026-12-06; B4R-W3's below)

- **Stage 1 DONE (green).** `memberKeepR_crash_law_holds` converts `walFilesK`/`walFilesH` back to `walFilesC` at the new
  generation's `⟨G, atCtx L'⟩` via a local `hconv` (`walFilesK_RT.trans walFilesRT_walFilesC`, which also reduces the
  `if false = true`). Build fk-lean2 (MemberBoot, CrashImageKRFHolds): exit 0. Commit `838645477e` ("the conversion at Hc").
- **Stage 2a DONE (verified, except MemberBoot, below).** Route (i): `srvWalKeep h := walAreaOk ∗ walCrashTok`
  (`SrvKeep.lean`). `storage_walOpen_keep` (`DataDir.lean`) frames `walAreaOk` whole. `MemberSlotAlloc` x3 frame `Hok`.
  `MemberWalBoot` (two sites) and `MemberBoot` take `walInv`/`osSharedInv` out of `walAreaOk`. Built green: DataDir,
  NewServer (161s), MemberSlotAlloc, MemberWalBoot, CrashImageKRFHolds. MemberBoot failed only at the old
  `memberWal_crash` call, which 2b replaces.
- **Stage 2b WRITTEN, build RED (one error, not fixed: out of budget).** Changes:
  - `treeSplitKW` (`TreeSplitK.lean`) now outputs `db`'s raw claim `osNames J (.only [db]) 1 (namesOf V' J …)` in
    place of the `bkNameF` wand. `srvKeepRF_crash_law_holds` rebuilds the wand itself (`osCommitLb_zero` +
    `bkNameF_fresh`). Green: TreeSplitK, CrashImageKRFHolds.
  - `memberKeepR_crash_law_holds` now uses `treeSplitKW` (with `D = [i0]`, `hDw`) in place of the
    `memberWal_crash`/`crashRest_treeS'`/`snapClaims_new`/`osCallPerms_two`/`snapDir_split` block. The WAL directory's
    half call permission comes from the area root's (`Fs.callKey_eq` with `hunder`, `rw [hck]`). `memberWalCrash` is
    framed from `Hcw Hunl Hcw2`. The new area's rows (`walCrashTok`, `walAreaOk`, `walAreaRes`, the `osNames jr`, and
    `osSpineDur@L'`) are dropped for now: stage 4 uses them. `import …crash.TreeSplitK` added to MemberBoot.
  - `memberWal_crash` deleted (`MemberCrash.lean`; MemberCrash and MemberWalBoot green).
  - **First error:** `MemberBoot.lean:264:7: Unknown identifier treeSplitKW`. It lives in `namespace crashK`, so the
    fix is `crashK.treeSplitKW` (or `open crashK`). Errors after it are unknown. Fix it, then rebuild MemberBoot,
    MemberBootHolds, MemberCrashBoot. Points to check next: `$$ Hcp` into `osCallPerm_halve (hG := ⟨G, ⟨fl',…⟩⟩)`
    (Hcp is at `atCtx L'`), and the `rw [hck]` goal.
- **Stage 3 not started; note for it:** `memberBackend.law`'s second phase takes `osNames J (.only [db])` at `namesOf V'`
  (what 2b passes, `Hdbn`). Restating it to give `bkImgRow` also moves `crashImage_ofR`'s input (stage 4), because it
  consumes `memberImageRowsR`, so do 3 and 4 together. Stage 4 not started.

## START HERE (agent B4R-W3, option A stages, 2026-12-06; B4R-W2's below)

- **Stage 1 written, build RED (stopped at budget, no fixes tried).** Commit `3fde038c1f`. `pur = 0` needs no change to
  `srvDurKeep`/`rnDurInvK`: their body's `walHistH h Hs true` already carries `d.cut = 0 ∧ d.pur = 0` (b57933be's 3(a)).
  What was missing was the crash lemma, so:
  - `walHistH_crashRT` moved from `OpenWalDefs.lean` (it had no users) to `InvCrashImage.lean` (after `walFilesK_crash`;
    `import all …storage.WalRecsH` added there) and restated: inputs `walCrashWal ∗ walHistH ∗ walSyncedLb n`, output
    `walHistH ∗ ∃ j, … ∀ σ', ⌜…⌝ -∗ walFilesK {h.toWalA with W := W'} id cid 0 σ' (Hs.take j) false` (via
    `walFilesK_crash`; the lock token and call permission are left to the caller).
  - `memberDur_crash` (`MemberCrash.lean`) outputs `walFilesK … 0 σ Hc false ∗ walFilesH {…W'}` in place of `walFilesC … true`.
  - `memberKeepR_crash_law_holds` (`MemberBoot.lean`) converts back to `walFilesC` for `crashImage_ofR` (`walFilesK_RT`,
    `walFilesRT_walFilesC`).
- **Build (fk-lean2, pin e52e; targets MemberBoot, CrashImageKRFHolds, OpenWalDefs): exit 1.** `InvCrashImage`/`OpenWalDefs`
  compiled. First errors: `MemberCrash.lean:369:18` and `:377:33`, `Invalid argument name hG for function UPred.holds`.
  These are the `walFilesK (hG := ⟨G, etcd_dist.atCtx L'⟩) …` / `walFilesH (hG := …)` applications in `memberDur_crash`'s
  statement and callback. `InvCrashImage`'s section binds the instance as `[hG : HeapGS HasLC.hasLC GF]`, so check how
  `walFilesK` elaborates (maybe the `iprop` coercion parses `walFilesK (hG := …)` as an argument of `UPred.holds`). Likely fix:
  `letI : HeapGS _ GF := ⟨G, etcd_dist.atCtx L'⟩` around those two, or `@walFilesK _ … ⟨G, …⟩`. MemberBoot was not
  reached (unverified).
- **Stage 2 survey (not started).** `memberWal_crashBoot` (`MemberWalBoot.lean:44`) already keeps W''s area (`walAreaOk`,
  `walAreaRes`, the crash token), so "restate `memberWal_crash`" means `memberKeepR_crash_law_holds` switching to it, or to
  `treeSplitKW` (`TreeSplitK.lean:272`, what `srvKeepRF_crash_law_holds` uses), and deleting `memberWal_crash` (no twins).
  **Obstacle:** both need `ReceiptBoundLe GF (2^62)` (for `walBootCrash`); `treeSplitKW` takes it from `walAreaOk` at `L`.
  `memberKeepR_crash_law_holds` has no such instance and `srvWalKeep` holds only `walInv ∗ walCrashTok ∗ osSharedInv`
  (truncated from `walAreaOk` by `storage_walOpen_keep`, `DataDir.lean:52`). `henc` is the lemma `walSrvMr_encState_lt`. There
  are two routes. (i) Strengthen `srvWalKeep` to `walAreaOk ∗ walCrashTok`. This is internal keep vocabulary, the same class as
  option A. Its producers are `storage_walOpen_keep` and `MemberSlotAlloc.lean:250,314,383`, and its consumers are
  `MemberBoot`, `MemberWalBoot`, `memberWal_crash`. (ii) Add a `ReceiptBoundLe` premise, which is forbidden. **Needs 03's call: (i)?**
  Then `memberKeepR_crash_law_holds` uses `treeSplitKW` (it replaces the `memberWal_crash`/`crashRest_treeS'`/
  `snapClaims_new`/`osCallPerms_two`/`snapDir_split` block) and builds `walAreaHeld` the way `srvKeepRF_crash_law_holds:632` does.
- Stages 3 and 4 were not started.

## START HERE (agent B4R-W2, decision stages 1-2, 2026-12-06; B4R-W1's below)

- **Stage 1 DONE.** The `srvKeepRF` move (`702ada026f`) builds green as is, with no fixes (fk-lean2, pin e52e, targets
  `…etcdserver.SrvKeep`, `…dist.crash.{CrashImageK,CrashImageKRFHolds,KBStep,MemberCrashBoot}`, `…etcdstart.Restart`:
  28417 jobs, exit 0). `etc/tier-check.py --check`: ok.
- **Stage 2: the laws that produce the next generation's old-form image** (`srvCrashImageAt`/`srvCrashImage`, inside
  `memberRestart`), all in `dist/crash/`:
  1. `bkImage.crashImage_ofR` (`BackendImage.lean:174`): `srvCrashImageAt` from `memberDurOut`, `memberImageRowsR`,
     `walFilesC … true`, `walDanglingValid`, `snapDirKeep`, `snapDirPre`, the fresh registry. The only leaf.
  2. `memberKeepR_crash_law_holds` (`MemberBoot.lean:214`): `memberGen_crash.law` at `memberKeepRK … KB`. It builds
     `memberRestart` via (1); it is both the `.restart true` (running, `KB = KeepB`) and the stopped (`KB = KeepBc`) keeps' law.
  3. `memberGen_crash_law_holds` (`:415`) and 4. `memberGenS_crash_law_holds` (`:453`): case splits that apply (2)
     (and `hB4`/`hP`, `memberFirstCrash.law`, for the first-start cases). They follow (2) with no change of their own.
  5. Already keep form: `crashK.srvKeepRF_crash.law` (`CrashImageKRF.lean:42`, proved in `CrashImageKRFHolds.lean:442`).
  (2)-(4) conclude `memberGen`. Their keep-form output only shows up when stage 3 switches `memberRestart` to
  `memberRestartK`, so the stage-2 law to restate is (1), with (2) supplying its new inputs.
- **Stage 2 STOPPED at (1): none switched.** The keep form `srvCrashImageAtK`'s files row,
  `∃ Hs a J i0 cid iw, ⌜a.dir = srvWalDirOf dd⌝ ∗ walImgRow dd id cid iw σ Hs false a J ∗ walFilesH a ∗ (∃ qp, walAreaHeld a qp) ∗
  walDanglingValid … Hs ∗ bkImgRow a.R J i0 D`, needs rows that (2)'s keep `memberKeepR` (`MemberCrash.lean:758`:
  `srvDurKeep`, `srvWalKeep`, `srvSnapKeepK`, `osSpineDur`, `KB`) does not hold, or that its crash lemmas drop:
  - `walFilesK a id cid iw σ Hs false` needs `⌜… ∧ d.cut = 0 ∧ d.pur = 0⌝` and `walSyncedLb a.dir iw Hs.length`. The
    running keep's durability side gives only `walFilesC {h.toWalA with W := W'} id cid σ Hc true`
    (`memberDur_crash`, `MemberCrash.lean:~362`; `walFilesC`, `WalRecsCrash.lean:89`: no `cut`/`pur` facts, no synced
    mark). `rnDurInvK` carries no `d.cut = 0 ∧ d.pur = 0`. **This row is missing from the keep.**
  - `walAreaOk … a.R a.jr a.r`, `walCrashTok (W := a.W)` and `walAreaHeld a qp` at the new names `W'`, plus
    `srvSpineRow`: the keep holds the old ones (`srvWalKeep`'s `walInv`/`walCrashTok`), but `memberWal_crash`
    (`MemberCrash.lean:410`) drops the new generation's area resources ("`walStart` and its boot files, are dropped").
    That needs `memberWal_crash` restated, not a new row.
  - `bkImgRow a.R J i0 D` = `onFs (bbolt.fileHoldsMDurC i0 D) ∗ onFs (bkNameF a.R J i0)`: T10's
    `bkImage.memberBackend.law` (`BackendImage.lean:288`, proved `BackendKeep.lean:243,271`) outputs
    `memberImageRowsR`, i.e. plain `backend.fileHolds (config.backendPathOf dd) D`. `KB` has the durable file
    (`memberBackendF.law` gets `fileHoldsMDur i0 D'` and `db`'s `osNames` out of it), so this needs
    `memberBackend.law` restated (a law, two proofs), not a new row.
  - (Note) `srvCrashImageAtK` has no `snapDirPre` row, but `srvCrashImageAt` does (its docstring says to add it "the same
    way"). The producer can drop it, but stages 3-5's consumer (`bootstrap`'s restart arm) needs it.
- **Decision for 03:** the running/stopped keeps' WAL row is `srvDurKeep`'s `walFilesC`, which has no `cut = 0 ∧ pur = 0`
  and no synced mark. One option is to add them to `rnDurInvK`/`srvDurKeep`: "the server never purges"
  (`MaxWALFiles = 0`), but that changes `NewServer`'s keep. The other is a keep-form files row without them. Then
  restate `memberWal_crash` (keep W''s area resources) and `memberBackend.law` (output `bkImgRow`) before (1).

## START HERE (agent B4R-W1, Q6 wiring, 2026-12-06; b57933be's item 5 below)

Branch `b4r-wire/2026-12-06` (off lean `28ee45d838`). Task: `srvKeepAt`'s `.restart false b` arm := `srvKeepRF … γp B b`,
and `srvKeepRestart_alloc` forming the rows at `RowPh.init` (`srvBkRow_init`/`bkNameH_split`).
- **Survey.** Today's arm (`SrvKeep.lean`): `∃ ρo γm γd' Dn`, the key, `raftState Sr`, the crash token, `snapDirKeep`,
  `£ 1 ∗ £ 1` while closed: no rows. `srvKeepRestart_alloc` (`MemberSlotAlloc.lean`) takes exactly those from
  `srvCrashImage_splitK` of the **old-form** image `srvCrashImageAt` (`srvFilesRTA` rows), which `MemberCrashBoot`'s
  restart branch gets from `hboot` (`memberGen_boot.law`'s restart arm: `memberRestart`, `MemberGen.lean:134`, over
  `srvCrashImage`). `srvKeepRF` needs `SrvRowsB`'s rows at `RowPh.init`: `walFilesK`, the area's crash token and
  `walAreaOk`, `bkImgRow`'s file/claim split by `srvBkRow_init` (with code's `nameDirF (backendPathOf dd) B.J db`),
  `srvKBC`, `bkPayload`, `token B.γt`, `srvLive B.γr/γr1`, `srvSnapPending B.γs`, `ghostVar γp ½ RowPh.init`, and
  `srvKeepRest` (incl. `etcdstart.memberRestartFacts`, `walSnapDur (srvSnapSd γd' B.γf)`): all from the **keep-form**
  image `srvCrashImageAtK` (and its `walFilesH`, `walAreaHeld`, which go to code).
- **Blocker 1 (layering), DONE here:** `srvKeepRF` (and `srvKeepRest`, `srvKBC`, `srvKBWF`, `bkPayload`/`bkImgAny`/`bkImg`/
  `bkTermRow`, `metaIdxOf`, `srvSnapSd`, `etcdstart.memberRestartFacts`) sat above `SrvKeep.lean` (dist/crash,
  lib/etcdstart). Moved unchanged (names, bodies, section variables; only `memberRestartFacts` lost the unused
  `v3rpc_sem` variable): the payload into the new `etcdserver/SrvKeepPayload.lean`, `RowPh.slotPh` (from
  `SrvFilesLent.lean`), `crashK.srvKeepRest` and `crashK.srvKeepRF` into `SrvKeep.lean` just before `srvKeepAt`.
- **Blocker 2 (source), STOPPED (design, for 03):** with the arm := `srvKeepRF`, the slot's restart allocation needs the
  keep-form image, which `MemberCrashBoot` does not have: `hboot` gives `memberRestart` (old form), produced by the crash
  laws (`hR`'s `memberFirstCrash.law` and the `.restart true`/stopped keeps' crash laws, T7's `crashImage_ofR`). So the
  wiring is not separable from switching `memberRestart`/`memberGen_boot.law`'s restart arm to `memberRestartK`
  (`srvCrashImageK`) and every producer to the keep form (`srvKeepRF_crash.law` already gives `srvCrashImageK@L'`;
  the `.restart true`/stopped crash laws do not). Wiring the arm alone leaves `srvKeepRestart_alloc`/`MemberCrashBoot`
  red (no `sorry` allowed). Also `srvKeepAt` gaining `γp B` reaches `srvKeepInv` and `srvMemberDir`'s `gen` cases
  (`SrvCustody.gen` would carry `γp B` beside `γph γt kr`): NewServer.spec's vocabulary.
- **Build state: the move (`702ada026f`) is UNBUILT** (stopped at budget; the only fk-lean2 build started was the seed of
  the base `28ee45d838`, which failed while seeding: `cp: cannot create directory '/home/ubuntu/grove/wt-b4r-wire-2026-12-06/.lake/build/ir': File exists`; remove that remote worktree before the next build so it re-seeds). First step for the next agent: targeted build of `…etcdserver.SrvKeep`, `…dist.crash.CrashImageK`,
  `…CrashImageKRFHolds`, `…KBStep`, `…MemberCrashBoot`, `…etcdstart.Restart`; then `etc/tier-check.py --check`.
  Likely fixes: opens/namespaces inside `SrvKeep.lean`'s `namespace crashK` block (it opens only `bkImage` beyond
  `keepDefs`' opens), and whether `memberRestartFacts` had taken `v3rpc_sem` (callers passing it explicitly).
- **What the new crash-mode contract must accept from us** (unchanged from R4's notes): beside `srvFilesLent srvKeepN Wt
  (srvRowsT id B (srvKBC …) (srvKBWF …)) (srvRowsP dd B (bkPayload …) (srvKBWF …))` (`srvFilesLent_keep` +
  `srvKeepRF_lends`) and `Wt RowPh.init`: code's `onFs (nameAtFQJ (backendPathOf dd) srvRowShare B.i0 B.J)` (from
  `srvBkRow_init`), `walFilesH B.a`, `∃ qp, walAreaHeld B.a qp`, and the rows' `B` (`B.Dn = D`, `B.i0`, `B.J`).
- **Left for `hR`:** decide blocker 2 (switch `memberRestart`/`memberGen_boot.law`'s restart arm to `memberRestartK`,
  with every crash law producing `srvCrashImageK`); then wire the arm, restate `srvKeepRestart_alloc` over
  `srvCrashImageAtK` (rows at `RowPh.init` via `srvBkRow_init`, `ghostVar γp` alloc), `MemberCrashBoot` passing the
  contract's pieces above; then the new contract (94365971's) and `hNS`'s crash arm.
## START HERE (agent B4P-1, b4r-wire's green prefix, 2026-12-06; b57933be's item 5 below; b4r-wire's own entries on `b4r-wire/2026-12-06`)

Branch `b4r-prefix/2026-12-06`, off `lean` `6bab3b55d2`. **GREEN** (one targeted build under the flock and cap, per 03):
InvCrashImage, BackendImage, CrashImageK, CrashImageKRF, CrashImageKRFHolds, SrvRowsFromImage and MemberCrashBoot all
compiled (fresh `.olean`s), `Build completed successfully`. tier-check: ok. **Not run:** the full build, bounds-check,
mode-check. No axiom, `sorry`, opaque, premise or statement added; theorem A, `Link` and `MemberCrashBoot` are lean's.
- **In** (ported by hand from `b4r-wire` `52e22dfe9b`):
  - **The handle one-shot** (`InvCrashImage`): `walHKey`, `walH_eq_of_key`, `srvHdlPending`/`srvHdlShot` (with their
    instances), `srvHdl_alloc`/`_shoot`, `srvHdlShot_agree`, `srvHdlPending_shot`, `SrvRowsB.γhw`, the `.files dr` and
    `.handle` text of `srvWalRowT`, the lens `srvWalRow_filesHandle`, the `.files true` docstring. Users fixed:
    `srvWalRow_files`, KRFHolds' `srvWalRowT_crash`.
  - **c2** `walFilesFactsC_restartHist` moved from `crash/CrashImageK.lean` to `InvCrashImage.lean` (name
    `EtcdGrove.walFilesFactsC_restartHist`), and `walCommitMono_of_restartHist`.
  - **`srvRowsInit_ofImage`** (`crash/SrvRowsFromImage.lean`, `b4r-wire`'s file whole). Three things were added to
    `srvCrashImageAtK`: `bkTermRow A D` (moved from `BackendImage` to `InvCrashImage`, same name `bkImage.bkTermRow`),
    `c ≤ i + 1` in the snapshot group, and `onFs (nameDirF (backendPathOf dd) J db)` and `snapDirPre` in the files
    and snapshot groups. On `lean` the only producer is `srvKeepRF_crash_law_holds` (KRFHolds), which now supplies
    them: `imageRowsK` gives `hi4`; `hc.1`; it halves the snapshot directory's path and call shares into `nameDirF`;
    and `snapDirPre` comes from the snapshot law's third output.
- **Left out** (the switch): `memberRestart` over `srvCrashImageK` and `memberRestartK`'s deletion, `srvMemberDir`'s
  crashed case, `srvKeepAt`'s `.restart false` arm / `SrvCustody.gen γp B` / `srvKeepRestart_alloc`, `srvCrashImageRest`'s
  keep-form files row, `memberImageRowsR` over `bkImgRow` (BackendKeep/BackendImage/`crashImage_ofR` to the K image),
  `treeSplitKW`'s raw `db` claim (KRFHolds keeps lean's `bkNameF` wand: `Hnm`, not `Hdbn` + `bkNameF_fresh`), the moves
  of `srvKBWF`/`srvKBC`/`srvKeepRest`/`srvKeepRF` to `SrvKeepPayload`, of `bkImg`/`bkImgAny`/`bkPayload`/`metaIdxOf`/
  `srvSnapSd` out of `BackendImage`/`BackendKeep`, of `walHistH_crashRT` out of `OpenWalDefs`, and of `RowPh.slotPh`.
  The prefix did not need any of them.
- **Expected conflicts when `b4r-wire` merges this:** `InvCrashImage.lean` (the same hunks, so merging should
  mostly be identical text; `walHistH_crashRT` is in b4r-wire's only), `CrashImageK.lean` (c2 hunk; b4r-wire also
  deletes `memberRestartK` and the moved defs), `CrashImageKRF.lean` (identical), `CrashImageKRFHolds.lean` (the
  `Hdbn`/`bkNameF_fresh` hunk sits beside ours), `BackendImage.lean` (`bkTermRow` deletion here: a one-line comment in its
  place; b4r-wire deletes the whole block with `bkImg` etc.), `SrvRowsFromImage.lean` (identical, add/add).

## START HERE (worker-b57933be, B4-R item 5, 2026-12-05; item 2's below)

Branch `b4r-split/2026-12-05` (`94da0f9c81`). The R4-free part of item 5: `srvKeepRF` at a crash gives the next start's
keep-form image at `L'`.
- **Assembled** (branch `b4r-item5/2026-12-05`, off `b4r-r4` `c374c8f757`; `P/CrashImageKRFHolds.lean`, defs):
  `srvKeepRF_crash_law_holds : srvKeepRF_crash.law Q`, with no WAL hypothesis (point 1's `walFilesK` and 3(b) are in).
  Its steps: `srvBkRow_shared` (the file system and the old shared mode, from the backend row), `osSpineDur_crash`,
  `srvWalRowT_crash` (the WAL row's crash token, then its files at `W'`'s incarnation 0: `walFilesK_crashK`, the synced
  mark `|Hs|` makes the files read back at `Hs` or `walRestartHist Hs`, both reading `σ`), `treeSplitKW`, `bkRowK_next`
  (`bkRowNext_law_holds`'s arms at the slot's rows, with the crashed tree's `db` entry, which the snapshot law's `hD`
  needs: `bkRowK_next_settled`, and `bkRowK_next_rec` over the open row at the floored payload `srvKBWF`),
  `snapDir_crash_law_holds` (the law's credit), `restartFactsK`, `nodeCrash`, `imageRowsK`, `snapRowB2_ofK`; the
  instances of the law's crash rest and `osInv` moved to the WAL area's (`crashRest_walA`, `osInv_walA`).
- **The `.handle` arm, strengthened** (ledger 2026-12-05, "the WAL row's `.handle` arm keeps the files' synced mark
  and read facts"; OK 94365971 #50 7437780657, etcd-grove-03 #50 7438461753): `srvWalRowT … .handle` now
  holds the open WAL at the files' incarnation (`h.γ.inc = B.iw`: `wal.Open.spec` keeps the incarnation, its update
  `walDirIsI dir ic o → walDirIsI dir ic _` and handle `walOpeningF w dir s ic`) with `h.md = walMetaEnc id B.cid`,
  the mark `walSyncedLb B.a.dir B.iw |walRestartHist B.Hs|` (the restart's post `wal.restartOkL` gives it at
  `h.γ.inc`), and `walRead B.Hs = some B.σ ∧ walCommitLe ∧ walCommitMono ∧ walIdxLe` (what `walFilesK` needs of the
  history; not `walFilesFactsC` whole). With it `walHandleK_crash` is proved (the mark is the history's length, so a
  crash leaves all of `walRestartHist B.Hs`): **`srvKeepRF_crash_law_holds` has no `sorry`.** No producer of `.handle`
  exists yet: whoever writes the `.files → .handle` step supplies these from `wal.restartOkL` and the files row.
- **After merging `b4r-r4` `5c27c7da4a`** ((F) steps 1-2, option C): `.open0` and `.stopped` hold the claim on `db` at
  the share `½`; both are `bkOpenRow` (`srvBkRow_open0`, `srvBkRow_stopped`), whose crash (`bkRowNext_law_holds`'s opened
  arm, `bkOpenRow_crash`) needs only some fraction, so one lemma, `bkRowK_next_rec` (the former `bkRowK_next_open0`
  over `bkOpenRow`), proves both arms of `bkRowK_next`; `srvBkRow_shared`'s `.stopped` arm is `.open0`'s. Still no
  `sorry`.
- **After merging `b4r-r4` `d6fe7b7dd8`** (`.renamed j`/`.open1 j` filled at `32861fa7c7`, #50 7440276114; R2's witness at
  `d6fe7b7dd8`, #50 7440832598): every
  arm of `bkRowK_next` is proved. `.open1` is `bkOpenRow` at the snapshot's `B.is B.Ds` (`srvBkRow_open1`), so
  `bkRowK_next_rec` now takes the file and data (`B.i0 B.Dn` for `.open0`/`.stopped`, `B.is B.Ds` for `.open1`; the
  payload stays floored at `B.Dn`). `.renamed` is `bkRowK_next_ren`: `srvBkRow_renamed` (the `£ 2` dropped), then
  `bkRenRow_crash`, whose post names the file `i'` the crashed tree's `db` names (the image's name: the old `B.i0`, or
  `B.is` with `D' = B.Ds`) and one of the payload's images (`D' = Ka ∨ D' = Kb`, the payload `srvKBWF … Ka Kb`, Ka/Kb
  the `if B.Ds = Dn then Dl else Dn` form's pair), read as `srvKBW D' D'` by `srvKBWF_notRetired` and `srvKBW_at`. The
  image's data `D'` and name `i'` are the crash's, as `srvCrashImageAtK` takes them. `srvBkRow_shared`'s new arms: the
  row's file-system fact and `srvBkRowP`'s shared mode. R2: the payload is `srvKBWF … g …` at the generation `g`
  (`B.γr` for `.open0`/`.stopped`, `B.γr1` for `.renamed`/`.open1`); the row laws give that generation's `srvLive`,
  which `bkRowK_next_rec`/`_ren` take and spend on `srvKBWF_notRetired` (refuting `srvRetired`) at the crash read; the
  target `srvCrashImageAtK` holds no `srvLive`, so the next generation allocates none here, and the old tokens are
  dropped. Still no `sorry`.
- **Left:** nothing in item 5's crash law.
- **Before the land queue:** `.recover` phases' `False`/`True` placeholders in `srvRowsT`/`srvRowsP` must be filled by R4
  point 3 before B4-R goes to the land queue (03, #50 7436436528).
- **Statement** `srvKeepRF_crash.law` (`P/CrashImageKRF.lean`, defs; OK'd by etcd-grove-03, #50 7435105775):
  `memberFirstCrash.law`'s inputs with the restart arm's `srvKeepRF`; out `srvKeyAt kr (.restart false o) ρo γm Dn`,
  `memberRestartFacts@L'` and `srvCrashImageK@L'` at a fresh registry (as T7's `crashImage_ofR`).
- **Proved steps** (same module): `snapRowB2_ofK` (7: `snapRowB2` from `walSnapDur` and the floor), `restartFactsK`
  (8: `memberRestartFacts_cluster`, `idPfxInv_crash`, `_gen`, `_reg`, the fresh registry), `imageRowsK` (6: the image
  rows from `bkImg` at the fresh registry). Step 5 is `nodeCrash` with `restartFactsK`'s `isCluster`; steps 2–4 are
  `treeSplitKW`, `bkRowNext.law` at `tt = true`, `snapDir_crash_law_holds`.
- **`srvKeepRF` gained** (gaps 1, 2, 5): `memberRestartFacts γ ρo id`, `walSnapDur (srvSnapSd γd' γf) σ`, the snapshot
  directory's geometry.
- **Gap 3(a), decided (A)** (#50 7435169240): the server's WAL rows carry `d.pur = 0` (only a purge raises it; the
  server never purges, `MaxWALFiles = 0`). Ledgered; `walFilesRT_crash`/`walHistH_crashRT` (`OpenWalDefs.lean`): a
  crash then reads from 0 and leaves `walFilesRT`'s files. The bound `pur ≤ snapPos` was wrong (the read is not
  invariant under cuts below the snapshot record: #50 7435121153). **This ties the restart route to `MaxWALFiles = 0`:
  enabling WAL purging bites here.**
- **Gap 3(b), done** (`6a49461e11`, VM green; OK'd 03 #50 7435433612, fd2397cc 7435437060): the closed arm needs its
  files' mark at `|Hs|` (a second crash before `Open` must give back the same `σ`). The new generation's WAL state starts
  raised, `raiseM s'` (`m := max m |H|`): `walCrashWal`/`walInv_crash` (statement unchanged), the keep lemmas through
  `walDurLe`; `walDiskAt_crash_keepS` gives `walSyncedLb … I.length`, `walFilesRT_crash`/`walHistH_crashRT` the new
  generation's `walSyncedLb (W := W') dir 0 j`. Why sound: `CrashPure.lean`'s note (the map halves are the WAL layer's
  own ghost, `WalAbsD` reads `m` only as bounds, `walStCrashS` stays at the unraised `s'`). The no-save rows
  (`walNoSaveD`, `BootLeft`'s blank rows) carry `d.pur = 0` too.
- **Item 3, done** (`94da0f9c81`, #50 7436069310): the restart route's WAL callees (`openAtIndex`/`Open`/`OpenForRead`,
  `ReadAll`, `openLast`/`Repair`, `ValidSnapshotEntries`/`Unsaved`, `RecordSnapshotDrop` with `walTail_append`) take
  `notCrashed -∗ AU <…> <…, COMM notCrashed ∗ Q>` in place; plain callers through `au_frameComm` (`AuFrame.lean`).

## START HERE (worker-b57933be, B4-R item 2, 2026-12-05; B4R-11's below)

- **The tree split for `bkRowNext.law`'s wand, GREEN locally** (`lake build …crash.TreeSplitK`, `…MemberBoot`,
  `…BackendImage`; full build on the VM pending). Per etcd-grove-03's OK (#50 7434524183), generalized in place over
  the files already taken and the tree switch: `boltCrashRec_crash{,_one}` (`Spec/go_etcd_io/bbolt/ApiCrash.lean`,
  proved, implicit `{tt}`), `backend.dbCrash` (`CrashLaws.lean`, `{tt}`), `bkOpenRow_crash`/`bkRenRow_crash`
  (`CrashImageK.lean`: `Dx tt`, with `Dx` disjoint from the file the crashed tree names `db`) and `bkRowNext.law`
  (`CrashImageKLaw.lean`: binders `tt Dx hDx`, `crashRest … Dx tt V'` in, `(i' :: Dx) tt` out). No trusted change.
- **New `P/TreeSplitK.lean`** (defs): `crashLeaves_fresh` (pure: a claim taken from a history logging nothing has no
  entries, so its crash promise holds at bound 0), `bkNameF_fresh` (the wand from `osSharedInv`, `osCommitLb 0` and
  `snapDir_split`'s `db` claim), and `treeSplitK`: `MemberBoot`'s steps after the WAL files are taken
  (`crashRest_treeS'` → `snapClaims_new` → `osCallPerms_two` → `snapDir_split`), giving `V'.2 = []`, `osSharedInv@L'`,
  the WAL directory's call permission, the slots, the snapshot directory's path/permission/other-names pieces, the
  `bkNameF@L'` wand, and `crashRest … Dw true V'`. Use: WAL files first (`Dw`), then `treeSplitK`, then
  `bkRowNext.law` at `tt = true`, `Dx = Dw`.
- **v2, `treeSplitKW`** (same module; for the keep-form WAL row at `L'`): `treeSplitK` takes every directory's claim
  for the snapshot directory, which `walBootCrash` (the area rebuilt at `L'`, `walImgRow`'s `walAreaHeld`) also needs.
  `treeSplitKW` runs `walInv_crash` → `crashRest_treeS'` → `walBootCrash` → `snapClaims_newIn` over `bootRest`
  (`spine_bootRest`: the spine is under `dd`'s root, not the area's; roots do not nest) → `snapDir_split`, from the
  row's `walAreaOk@L` and `walCrashTok`: `memberWal_crashBoot`'s outputs at a `WalA`, plus v1's.

## START HERE (agent B4R-11, 2026-12-05; B4R-10's below)

- **`bkRowNext_law_holds` GREEN** (b86b9a9442; fk-lean1 targeted `…crash.CrashImageKLaw`, exit 0, no warnings on it).
  `srvKBW` IS independent of the local GS, but only semantically: mvcc's `mvccImage` is `@[no_expose]` with a
  `HeapGS` argument, so `.rfl`/`iexact` could not see through it (every other piece's instances are global and
  reduce). Fix: `srvKBW_ctx` stated at `etcd_dist.atCtx L1/L2` and proved from mvcc's law `mvccImage_gen` through a
  new `bkImgAny_ctx` (`sep_mono`/`exists_mono`/`intuitionistically_mono`). No statement or trusted change.
- **Not done** (coordinator: stop at budget): full build, `tcb-report --check`, `tier-check --check` (expected 331/0/74, 204).

## START HERE (agent B4R-10, 2026-12-05; B4R-9's below)

- **Task 1, credits, GREEN** (5ef52a8aeb; fk-lean1 targeted `…crash.MemberCrashBoot` + `…crash.MemberKeepSlot`, exit 0):
  `wp_deploymentLit_lc` gives `£ 6` (two more `wp_pure_lc` after the Members literal), `Rg` takes `£ 6`;
  `srvKeepRestart_alloc` takes `£ 4` and puts two in the slot; `srvKeepAt`'s `.restart false o` arm (`SrvKeep.lean`)
  gains `(if o then True else £ 1 ∗ £ 1)`, the closed-backend credits of `srvKeepRF`. The arm is NOT yet `srvKeepRF`:
  that needs the restart alloc to supply the keep-form rows (`walImgRow`, `bkImgRow`, `srvKBW`), which come from
  `srvCrashImageAtK`, which the boot (`hboot`, bootstrap's contract) does not give; it waits for R4 (item (3)/(4)
  below). Also `srvKBW`/`bkPayload` live in `dist/crash`, below which `SrvKeep.lean` sits: the move needs them in etcdserver.
- **Task 2, `bkRowNext_law_holds`, UNBUILT** (296d324e0a, WIP): proof of `bkRowNext.law` in `CrashImageKLaw.lean`
  (defs tier), per phase: closed by `nameCrash_crash` + `fileHoldsMDurC_crash`, opened by `bkOpenRow_crash`, renamed
  by `bkRenRow_crash`, payload by `srvKBW_at`; helper `srvKBW_ctx` (srvKBW the same at any generation, by `.rfl`
  after unfolding: the riskiest step; if the kernel refuses, the law's `srvKBW` at `L'` needs a statement fix).
  Next: targeted build `…crash.CrashImageKLaw`, fix, then the full build.
- **Not done**: full build, `tcb-report --check`, `tier-check --check` (stopped at budget, coordinator's order).

## START HERE (agent B4R-9, 2026-12-05; B4R-8's below)

- **Task 1, GREEN**: `nameCrash2_persistent` (etcdserver `InvCrashImage.lean`), 070ac53957; fk-lean1 targeted
  `…dist.crash.CrashImageK` exit 0 (it has no importers, `etc/importers.py`).
- **Task 2, credits, STOPPED (needs files outside B4-R)**: `srvKeepRF`'s closed arm now carries `£ 1 ∗ £ 1` (30f63ec863).
  Supplying them at allocation is not possible inside B4-R's files: the restart arm's credits are the deployment
  literal's four (`wp_deploymentLit_lc`, `DeploymentLit.lean:98`, `£ 4`), all used in `member_crash_boot`
  (`MemberCrashBoot.lean:317,696`: 1 opens the generation slot, 2 pay `srvKeepRestart_alloc`'s `srvKeepInv_alloc`, 1
  closes the generation slot). Route: (a) `wp_deploymentLit_lc` to `£ 6` (its `wp_pures` have more pure steps to
  harvest with `wp_pure_lc`), `Rg`'s `£ 4` to `£ 6` (`MemberCrashBoot.lean:248`); (b) `srvKeepRestart_alloc`
  (`MemberSlotAlloc.lean:439`) takes `£ 4`; (c) `srvKeepAt`'s `.restart false o` arm (`SrvKeep.lean:303`) becomes
  `srvKeepRF` (R5's wiring, which today's slot does not have: `srvKeepRF` has no user). All P3/P4/B4 files.
- **Task 3**: new defs module `crash/CrashImageKLaw.lean`: `BkPhase` (closed/opened/renamed), `bkPhaseRow`,
  `bkRowNext.law` (not proved): each phase's row with payload `srvKBW`, `crashed`, `crashRest … [] false V'`, and a
  wand giving `bkNameF@L' R' J i'` for the crashed tree's `db` entry ⇒ at `L'` `bkImgRow R' J i' D'` ∗ `srvKBW … D' D'`
  ∗ `crashRest … [i'] false V'` ∗ the old shared mode and names claim. Targeted build (fk-lean1, `…crash.CrashImageKLaw`, which
  rebuilt `CrashImageK` with the credits): GREEN, exit 0.
- **What remains for `hR` once R4 is settled**: (1) prove `bkRowNext.law` from `bkOpenRow_crash`, `bkRenRow_crash`,
  `fileHoldsMDurC_crash` (closed arm; this note cited it as `fileHoldsMDur_crashC`, which never existed) and `srvKBW_at`; (2) the tree split: the new generation's `treeLeft` must give
  both the WAL row's names (`walImgRow`) and the backend's `bkNameF` (the law's wand input) from one `crashRest … tt`
  step, a joint lemma over `CrashTakeFiles`; (3) the wiring (task 2's route): `srvKeepAt`'s restart arm := `srvKeepRF`,
  with the credits; (4) `hNS`'s crash arm restated to take `srvCrashImageAtK` (its `D := D'`) and the lent files
  `srvFilesLent srvKeepN (srvKeepRF …)` per R4's outcome; (5) theorem A's `hR` from (1)–(4) plus the WAL's crash rows.
- **Not done**: full build, `tcb-report --check`, `tier-check --check` (stopped at budget, coordinator's order).

## START HERE (agent B4R-8, 2026-12-05; B4R-7's below)

- **R5's R4-free part, WIP, RED** (85ceb4e985; fk-lean1 targeted `…dist.crash.CrashImageK`, exit 1, one error):
  - etcdserver `InvCrashImage.lean` (section `openRows`, built green): `bkOpenRow R J i0 D KB` (`⌜theFs⌝ ∗ ∃ IC gic γt P W
    Pk, bkRecAt i0 D KB … ∗ token γt` ∗ `£ 1 ∗ £ 1` ∗ `onFs (bkNameF R J i0)`) and `bkRenRow R J i0 is j D Ds KB` (both
    files settled, `bkRenNameF`, one payload `KB D Ds`).
  - `CrashImageK.lean`: old witness-free `bkOpenRow` (cmtInvKc) removed; `srvKeepRF`'s open arm is
    `bkOpenRow a.R J i0 Dn (srvKBW …)`; new `srvKBW_at`, `crashLeaves2_entry`, `nameCrash2_crash`, `bkOpenRow_crash`
    (memberBackendF-shaped: entry `db = i0`, file at L' settled at `D' ∈ {Dl,Dn}` with `KB Dl Dn`, crashRest `[i0]`,
    shared mode + claim back), `bkRenRow_crash` (entry `db = i0` at `D` or `= is` at `Ds`, old or new).
  - **The error**: `CrashImageK.lean:322:33` (`bkRenRow_crash`, `icases Hdn with ⟨#Hsh, %h, Hn, #Hnc⟩`): `nameCrash2 … not
    persistent`. Fix: add `instance nameCrash2_persistent` after `nameCrash2` in `InvCrashImage.lean` (copy of
    `nameCrash_persistent`: `unfold nameCrash2 osCommitLb; infer_instance`). No other error reported (the decls before
    322 elaborated); the decls after `bkRenRow_crash` (none in the file) and importers are unchecked.
- **Credits**: `bkOpenRow` holds `£ 1 ∗ £ 1` for `bkRecAt_crash`; the slot's step to `.bkOpen` is the AU commit (no
  credits there), so the closed arm of `srvKeepRF` must carry them too (not yet added: P3's alloc provides them).
- **Not done (stopped at budget)**: the `def … : Prop` law for `hNS`'s crash arm; the notes on what remains for `hR`
  after R4; the full build, `tcb-report --check`, `tier-check --check`. No trusted, Ext, Perennial or top-level change; no
  §R4 or `bootstrap` contract edit.

## START HERE (agent B4R-7, 2026-12-05; B4R-6's below)

- **Name clash fixed** (d8f72f6e31): the os abbrevs renamed `osCrOwn`, `osCrSplit`, `osCrOutO` (`Spec/os/OpenFileS.lean`,
  `Proof/os/OpenFileS.lean`, bbolt `Open.lean`); no other definition in the tree shares a name with `crEnt`, `crIno`,
  `crOut`, `crMeta`.
- **B4R-6's task 3 (f138dc2533) green**: two `Hbf,,` slots left by `bPath`'s move removed (adb129831b). **Full build at
  adb129831b green** (fk-lean1, 68811 jobs); `tcb-report --check` 331/0/74, `tier-check --check` 204.
- **Reading of §R3''s "persistent witness"**: crash mode gives `newPostKM`'s `tagIno γ (some i0)` (`boltIno γ i0`,
  persistent) where `bPath` was; the claim `osNames j {b} 1 h` stays in the caller's invariant (back from `newFileM`'s
  update with `bkRecAt`). `newOutM`/`openOutM` also return `nameDirF path j b` (the directory's path share and call
  permission share), which is not persistent: more than a witness, not less; consistent with §R3'.
- **Left (N1):** R5 (`bkOpenRow` over `bkRecAt`), R4 after #50.

## START HERE (agent B4R-6, 2026-12-05; B4R-5's below)

- **Task 1 green** (2241aa3404, fk-lean1 targeted: bbolt `Link`, `backend.newBackend`, `NewAlloc`, `NewPlain`,
  `storage.OpenBackendPlain`, exit 0): `Open.lean`'s two errors fixed (4a5a77e64c: docstring order; frame `Hlb`
  then `iexact Hau`; 2241aa3404: `Hau` came out of the aborted update with its telescope reduced by `Hacc`'s
  `isimp`, so the goal is reduced the same way before `iexact`).
- **Full build at 2241aa3404: RED** (fk-lean1, stopped at 42586/47653): `etcdserver/NewServerRFacts.lean:281`
  `crOwn γs c` resolves to the os spec's new `crOwn` (`Spec/os/OpenFileS.lean:68`, B4R-4's `qo` change, an
  `abbrev` taking `Ino`) instead of etcdserver's (`KVStoreCore.lean:77`, `KVSNames`). Likely fix: rename the os
  abbrevs (`crOwn`, and for safety `crSplit`, `crOutO`) to `osCrOwn`, ... (or qualify the use as
  `EtcdGrove.crOwn`). Not fixed (coordinator: stop at budget). `tcb-report --check`, `tier-check --check` not run.
- **Task 3, WIP, UNBUILT** (f138dc2533, started before the coordinator's stop): `newFileM`'s crash arm holds
  `osNames j {b} 1 h` inside its update beside the file (β gives it back with `bkRecAt`); outside only
  `nameDirF path j b` (new, `backend/InvNew.lean`: `nameAtF` without the claim). `newOutM`/`openOutM` take
  `path`: plain = `bPath γ.db path ∗ (dbOpts wand)` (bPath moved out of `New`/`newBackend`/`storage.newBackend`/
  `OpenBackend` posts), crash = `cmtInvKc ∗ Qc ∗ onFs (∃ j b, nameDirF path j b)` (the persistent part of the
  file is `newPostKM`'s `tagIno γ (some i0)`). `newBackend.wp_core`: `bPath` folded into `Y`; `kvGlue_OpenC`,
  `wp_proof`'s two cases, `New`, `NewPlain`, `storage.newBackend`, `OpenBackend` adjusted. Plain corollaries'
  statements unchanged (`spec_plain`s). Build it with the crOwn fix: targets as task 1 plus
  `storage.OpenBackend`, `storage.newBackend`, `backend.New`, then full.
- **Left:** crOwn fix; task 3's build; full build; tcb/tier checks (expected 331/0/74, tier 204); STATUS line.

## START HERE (agent B4R-5, 2026-12-05; B4R-4's below)

- **N1 step 1 green** (44c3ef6e6d, fk-lean1 targeted: `Proof.os.OpenFileS`, bbolt and wal `Link`, exit 0): the
  os spec's `qo : Option Qp` (B4R-4's b34f9bfa60) plus two `isplitl []` emp splits in the `none` error exits.
- **N1 step 2, WIP, RED** (cec5109c59, fk-lean1 targeted build exit 1): bbolt `Open.specC` with the claim
  `osNames j (.only [b]) 1 h` inside its update (pre and post no longer hold it; the commit gives it back), the
  update's mask `boltAuMaskC N := ((⊤ \ ↑N) \ ↑osN) \ ↑osShN` (new abbrev in `Spec/go_etcd_io/bbolt/Open.lean`:
  `os.OpenFile`'s update, at `osAuMask`, takes the claim from it, so OsFs's namespaces must be out of its mask;
  step false at mask `⊤ \ ↑N`). `open_commit` generic in the mask `E ⊆ ⊤ \ ↑N` and a frame `X`
  (`fupd_open_maskE`/`fupd_close_maskE`/`closeMask_sub_diff`, `Inv/AuMask.lean`); `openFileDbC.spec` carries the
  update `A` in and out; `openFileDbC_shared` reads `osLogLb h.next` off the update (opened, `osNames_next`,
  aborted), builds `os.OpenFile`'s update from it (`atomic_acc_mask_weaken`, outcome `some` refuted by `hi`) and
  calls with `qo := none`; `kvGlue_OpenC` keeps its spec but moves its claim into the update and gets it back
  in `Q`; `newFileM`'s crash update and `kvGlue_OpenC`'s pre at the new mask (no caller outside `storage/`
  builds it). Two errors, both in `Proof/go_etcd_io/bbolt/Open.lean` (the backend modules not reached):
  - `:2167:104` parse error: two docstrings in a row (the `boltAuMaskC_sub_N` insertion landed between
    `boltAuMaskC_sub_au`'s docstring and its theorem). Fix: move line 2166's docstring down to `boltAuMaskC_sub_au`.
  - `:2225:4` `iframe Hau Hlb`: "cannot frame atomic_update (boltAuMaskC N) ∅" (end of the `Hlb` peek in
    `openFileDbC_shared`): the reopened `Hau` does not match the `ihave`'s stated update syntactically (likely the
    `try isimp` telescope reduction or the `(GF := GF)` spelling); try `iframe Hlb; iexact Hau`.
- **Not done:** the fixes above and their build; then `Proof.go_etcd_io.etcd.server.v3.storage.backend.newBackend`,
  `NewAlloc`, `NewPlain`, `storage.OpenBackendPlain`; then full build, `tcb-report --check`, `tier-check --check`;
  then N1's rest (`nameAtF` inside `newFileM`'s update, `bPath` as a persistent witness: §R3'); STATUS line not
  written (budget). No trusted, Ext, Perennial or top-level change.

## START HERE (agent B4R-4, 2026-12-05; B4R-3's below)

- **Full build green** (41a2468163, fk-lean1, 68811 jobs). `tcb-report --check`, `tier-check --check`: both exit 0, unchanged (331 axioms, 0 sorries, 74 opaques; tier: 204 known violations, none new).
- **N1 step 1, WIP, NOT BUILT** (next commit after this note): `os.OpenFile.specCreateS`/`specCreateSnc`
  (`Spec/os/OpenFileS.lean`) generalized in place: the caller's fraction `q : Qp` became `qo : Option Qp`, with `crOwn`
  (`none`: only `osLogLb h.next`), `crSplit` (`none`: `r = 1` and `b` already a file), `crOutO` (`none`: outcome `none`).
  Why: N1 puts the whole `db` claim in `Open.specC`'s update, so bbolt's `os.OpenFile` call has no fraction outside; the
  old spec needed `q > 0` outside (for `osNames_next`'s log bound before the first step, and for the retry after a
  create returned `EINTR`, which reopens the file it made). With `b` already a file no create happens, so the retry path
  is dead and the bound is read off the update before the call. Proof (`Proof/os/OpenFileS.lean`): `cases qo`; `some`
  is the old proof; `none` is new, `wp_noneCreateSnc` and `wp_noneNECreateS` (copies of the loop with the create
  branch refuted by `hi0`). Callers pass `(some (1 : Qp).half)`: walfs `SegLogOps`, `DirSwap`, bboltfs `Open`, bbolt
  `Open` (`openFileDb_shared`), wal `CreateSeg`. Proved specs only; no trusted, Ext or Perennial file touched.
- **Next:** build `Proof.os.OpenFileS` and the five callers (likely fixes: `dsimp only [crOwn, crOutO, crSplit]` where a
  caller's framing does not see through the abbrevs; the `none` proofs' `iframe`/emp steps); then bbolt `Open.specC`
  with `osNames j {b} 1 h` inside its AU (peek for `osLogLb` before `OpenFile`, pass `qo := none`), `kvGlue_OpenC`,
  `newFileM`'s crash arm (§R3').

## START HERE (agent B4R-3, 2026-12-05; earlier START HERE: git show 2f422eb7fc:notes/etcd-crash-b4r.md)

- **Done, green (fk-lean1 targeted builds):** `etcd-crash-b4/2026-12-04` (766d0a6a91) merged (8d2fca7c4c; CrashImageK
  green). R1 drafts moved into etcdserver's `InvCrashImage.lean` per the one-spec plan (namespace `EtcdGrove`):
  `srvCrashRowsK`, `walImgRow`, `bkNameF`, `bkImgRow`, `srvCrashImageAtK`/`K`, `srvFilesLent`; c4's fix
  `bkRenNameF` (+ `CrashLeaves2`, `nameCrash2`: one claim on `db` and `<j>.snap.db`, joint old-or-new promise);
  `osSpineDur`/`osPathDur` moved down from `SrvKeep.lean`. `CrashImageK.lean` keeps c1-c3, `memberRestartK`, the slot
  drafts (`srvKBW`, `bkOpenRow`, `srvKeepRF`).
- **`snapDirPre`: not mirrored yet.** `snapdir-pin/2026-12-04` is not in this repository's refs (local or origin), so
  `srvCrashImageAtK`'s docstring records the binders to add on merge.
- **Route R (§R3'), done, green** (65890fcb91, fk-lean1 targeted build, exit 0): `recInv` with the forward link and the
  crashed side, `bkRecAt`, `bkRecAt_crash` (`backend/InvNew.lean`); `newFileM … P W Pk md` whose crash update commits with
  `bkRecAt`; `cmt_alloc_crash` without `|NC=>`; the four specs pass `P W Pk`; stale "axiom" docstrings fixed.
- **N1 check: atomicity holds** (§R3'); N1 not started (budget).
- **R4 #50 draft: §R4 below** (ready for the coordinator to post).
- **Not done:** full build, `tcb-report --check`, `tier-check --check` (the coordinator stopped them for budget).
- **Next:** the full build + checks (agent B4R-4); then N1
  (§R3'), R5's `bkOpenRow` over `bkRecAt`, and R4 after #50.

## 1. Crash points of a restart before `newRaftNode`, and the next start

The order is `NewServer` (`etcdserver/server.go:297`), then `bootstrap` (`etcdserver/bootstrap.go:52`, `haveWAL` true),
then `newRaftNode` (`server.go:321`), where the slot moves to `.restart true _`. "Same case" below means the same
`bootstrapCrashContract` case (`.kept`: `σ.b ≤ i ≤ σ.commit`, `bootLen ≤ i`; `.recover`: `i < σ.b`, `bootLen ≤ σ.b`)
on the next start, with the image's rows as stated.

| # | Step (file:line) | Durable effect | After a crash here, the next start sees | Covered by |
|---|---|---|---|---|
| 1 | `TouchDirAll(DataDir)`, `(MemberDir)` `:63,67` → `IsDirWriteable` (`client/pkg/fileutil/fileutil.go:36`): writes and removes `.touch` | maybe a `.touch` in `dd`, `dd/member` | the image, with `.touch` leftovers | same case; `srvRestartDirs` accepts `.touch` in any state (t7's `_restartDirs` takes its `trFile` from `crashRest`) |
| 2 | `bootstrapSnapshot` `:242-282`: `.touch` in `member/snap`, removes `tmp*`, `db.tmp*`, `*.snap` | snap dir names | the image minus those leftovers | same case; under `snapDirKeep` (the slot holds it today) |
| 3 | `wal.Exist` `:76`, `wal.Unsaved` `:89` (false: commit > 0, G13) | none | the image | same case |
| 4 | `bootstrapBackend` `:308`: `OpenBackend` `:312` (bbolt `Open`; the fork's `needsInit` only on an init-partial file, not a restart's), `CreateMetaBucket` `:319`, and from now on the backend's batch timer (100 ms) commits with the hooks' `OnPreCommitUnsafe` → `ci.UnsafeSave` (`cindex/cindex.go:142`): rewrites the loaded `(ci, term)`, plus `consistentIndexRaftTerm = (ci, hs.Term)` once `SetRaftTerm` (`:724`) ran | `db`: the same buckets, the meta keys rewritten to equal values, the raft-term key added | `D` or `D'` (bbolt's commit atomicity, A1) | same case, if the image predicate admits the raft-term key (check R1-c1; `InvStore.lean:110` already treats `raftTermKeyBytes` apart) |
| 5 | `recoverSnapshot` `:331,502`: `ValidSnapshotEntries` (read); `.recover` case only: `RecoverSnapshotBackend` (`storage/backend.go`) closes the old backend (a final commit, as 4), `os.Rename(<j>.snap.db, db)` (`storage/backend.go:71`, no directory sync), opens the new backend (as 4) | `db` → `Ds` | before the rename: as 4. After it: `db` = `Ds` (+ 4's rewrites) at index `j`, `<j>.snap.db` gone. If the rename is not yet durable, the old `db` and `<j>.snap.db`, possibly with the new backend's commits | after: `.kept` at `i = j` (`σ.b = j ≤ j ≤ σ.commit`, `bootLen ≤ j` from G12b, `D ≠ ∅`). Rename lost: `.recover` again |
| 6 | `IsDirWriteable(WALDir)` `:109` | `.touch` in `member/wal` | the image + `.touch` | same case; the WAL area's own protocol (`BootFo`: files only) |
| 7 | `openWALFromSnapshot` `:824`: `Open`, `ReadAll`; on `ErrUnexpectedEOF`: `Close`, `wal.Repair` `:845` (truncates the torn tail), again | torn tail cut | the image, untorn or still torn | same case (S6's torn arm: `srvFilesRTA` admits torn); `Repair.spec`'s AU commits `o` unchanged, so the history does not change |
| 8 | `RecordSnapshotDrop` `:854` (if `ReadAll` left a drop pending) | `SnapDrop` record appended and synced | history `walRestartHist Hs` (`OpenWalDefs.lean:58`); the read is unchanged (R3-38: the dropped records stay out) | same case, if `walRead (walRestartHist Hs) = walRead Hs` and the files' facts are kept (check R1-c2) |
| 9 | `catchUpWithBackend` `:683,759` | none in either case: `ci ≤ σ.commit` returns at once (case 1 premise; case 2 `j = σ.b ≤ σ.commit`) | — | outside the cases (`σ.commit < i`) it writes `SaveSnapshot`+`Save`; the next start is `.kept` at the new commit. Not B4-R's (CS-26's uncovered case) |
| 10 | `bootstrapCluster` `:121` (no writes); `Finalize` `:130,561`: `SetBackend` → `MustCreateBackendBuckets` (batched, as 4); `Recover` (reads); `RemoveAll(db)` `:570` only if `!beExist` (excluded: G7 `D ≠ ∅`, case 1 by reachability) | as 4 | as 4 | same case |
| 11 | `buildConfStateFromV3store`, `bootstrapRaft` `:583` (`RestartNode` config; memory only) | none | as 4 | same case |
| err | any error return: `be.Close()` (final commit, as 4); `NewServer`'s `defer` | as 4 | as at the failing step | same case; the error post `∃ ph, srvKeepPh ½ ph` reaches the same law |
| — | `Fatal`/`Panic` (`openWALFromSnapshot`, `recoverSnapshot`) | — | excluded by the contract's premises (`snapOpensOk`, `walReadFacts`, ...) | — |

**Go finding: none.** Every state that can come next is either one of the contract's two cases at the same or a
later index, or (step 9) the existing uncovered case `σ.commit < i`, where Go is correct (GC-1, F2). A rename the
crash loses (step 5) only redoes the recovery. If the new backend's commits went to the inode still named
`<j>.snap.db`, the redone recovery renames that newer file, and the image's index is its stored index. Go then
handles it (catch-up if it is ahead of the commit). Lean must model it: `durNamed` after the rename (R1-c4).

## 2. Why the law is false today, exactly

- The slot's `.restart false o` (`SrvKeep.lean:262`) holds `raftState γ.cl id Sr`, the vacancy's crash token and
  `snapDirKeep`. It does not hold the WAL directory's fragment (inside `walFilesC`, held by code), the area's crash
  token (t7's `srvCrashRows`, relayed by code through the contract's `Kw`), the backend file (`backend.fileHolds`,
  held by code), or the image's persistent rows (`σ`, `Hs`, `i`, `A`, `D`, `m` are not even bound).
- Other generations' crash rests return files as `fileStart hL' i f` (`GooseLang/Ext/Fs/CrashTok.lean:183`) with no
  content facts. A content fact must come from an invariant over the old generation's durable state: `walInv_crash`
  for the WAL area, T10's closed or open backend keep for `db`, T6 for the snapshot directory. All three take a
  crash token, which only the keep can hold.
- The pre-boot case (`memberKeepP`, `▷ memberGen`) fails the same way. `memberRestart`'s `srvCrashImage` holds
  `srvFilesCH` in plain form (`walFilesC` without the area's token in today's lean form, and `fileHolds`, not
  durable), which no crash lemma consumes. Today's crash laws produce that plain form *from* keep form
  (`memberKeepR_crash_law_holds`, `P/MemberBoot.lean:200`), and the conversion cannot be undone.
- The restart path is proved, not trusted: `wp_bootstrapCrashContract` (server `Link.lean:4139`) comes from
  `bootstrapCrashContract_of_core` (`Spec/.../bootstrapRestartBranch.lean:338`). Its writes are proved, but as a
  plain triple over exclusive files.

## 3. The design (d): the image in keep form, lent to `bootstrap`

### 3.1 `srvCrashImageAtK` (a, defs, `InvCrashImage.lean`)

This is `srvCrashImageAt` with its files row replaced by the crash-surviving rows. Draft:

```lean
/-- The WAL row of an image in keep form: the area's crash rows (t7's `srvCrashRows`: `walCrashTok`, geometry, spine)
and the directory's fragment, at a history read-equivalent to `Hs`, nothing purged (`cut = 0`), maybe torn. -/
def walImgRow (dd : GoString) (id : w64) (σ : StorContents) (Hs : WalHist) (a : WalA GF) : IProp GF :=
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iprop(∃ (cid : w64) (iw : Nat) (dw : WalDur), ⌜a.dir = srvWalDirOf dd ∧ dw.cut = 0 ∧
      walFilesFactsC id cid σ (walSrvHist dw.H) dw ∧ walSrvHist dw.H ∈ [Hs, walRestartHist Hs]⌝ ∗
    WalFs.walDiskAtI a.dir iw dw ∗ srvCrashRows dd a ∗ WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r)

/-- The backend row in keep form (T10's closed keep, witness-free): the durable file and the name `db` in the
snapshot directory `J` with its crash promise, as `KeepBc` holds them (`BackendKeep.lean`). -/
def bkImgRow (dd : GoString) (J i0 : Fs.Ino) (D : backend.Data) : IProp GF :=
  iprop(onFs (bbolt.fileHoldsMDurC i0 D) ∗ bkDbName dd J i0)   -- bkDbName: KeepBc's osNames/nameCrash rows

def srvCrashImageAtK γ ρ id dd S σ i A D m M : IProp GF :=
  (srvCrashImageAt's rows but the files row) ∗
  (∃ (Hs : WalHist) (a : WalA GF) (J i0 : Fs.Ino), walImgRow dd id σ Hs a ∗ walDanglingValid γ.cl (γ.snapLoc id) Hs ∗
     bkImgRow dd J i0 D)
```

`memberRestart` is restated over `srvCrashImageK` (the `∃` of it). That is a defs change, (a).
`srvCrashImageAtK ⊢ srvCrashImageAt` is kept as a lemma for the graceful users: `walImgRow` gives `walFilesC`, and
`bkImgRow` gives `fileHolds`.

### 3.2 The slot at `.restart false o` (a, defs, `SrvKeep.lean`)

```lean
  | .restart false o => iprop(∃ (ρo : ReqNames) (γm γd' : GName) (Dn : backend.Data) (σ : StorContents) (Hs : WalHist)
        (i : w64) (A : List EntryModel) (m : Membership) (a : WalA GF) (J i0 : Fs.Ino),
      ⌜γ.snapLoc id = some γd' ∧ srvKeyAt kr (.restart false o) ρo γm Dn⌝ ∗
      raftState γ.cl id Sr ∗ (∃ x, nodeCrashTok γ.cl id x) ∗ snapDirKeep (config.snapDirOf dd) γd' … ∗
      □ srvImgP γ ρo id dd Sr σ i A Dn m ∗          -- the image's persistent rows (srvCrashImageAt's persistent part)
      walRowF dd id σ Hs a ∗ walDanglingValid γ.cl (γ.snapLoc id) Hs ∗
      (if o then bkOpenRow dd J i0 Dn else bkImgRow dd J i0 Dn))
```

- `walRowF` has `walNoSaveF`'s two-state shape (`SrvKeep.lean:119`). Before `openWALFromSnapshot` returns, it is
  `walImgRow`. From then until `newRaftNode`, it is the open WAL's history handle `walHistH h (walRestartHist Hs) true`
  (with `h`'s area `a`) beside `srvCrashRows dd a`. `newRaftNode` moves the handle into `rnDurInvK` with the phase,
  as the first start does.
- `bkOpenRow` holds the crash-mode commit invariant `cmtInvKc` at the backend's names, its token and the `db` name.
  These are `KeepB`'s rows without the witness `k : SrvKN`; the slot cannot name `k` before the WAL handle exists
  (P4-6).
- Case 2's rename changes `(i, A, Dn)` to `(j, Ls, Ds)`. The binders are existential, so the rename's step
  re-establishes `□ srvImgP` at `j` from `snapHeld`'s image certificate (`srvImageM j Ds`, persistent). Note `Dn`
  is the key's (`srvKeyAt`). The key fixes the closed backend's data only at `.restart _ false`, which the rename
  passes through with `o = true`. Check that `srvKeyR`'s `k.Dn = D` clause is not needed at `.restart true true`;
  it is phase-indexed, `SrvKeep.lean:218`.
- `srvKeepRestart_alloc` (`P/MemberSlotAlloc.lean:178`) takes these rows from `srvCrashImageK` at P3's restart arm.
  `srvCrashImageRest` (`NewServerDistCanonical.lean:552`) loses them.

### 3.3 The restart contract's lent form (a, proved: S5/S6's text and core; post on #50 first)

Both cases of `bootstrapCrashContract` (`InvCrashImage.lean:154,220`) replace
`srvFilesRTA cfg.DataDir' id σ Hs D a ∗ (∃ qp, walAreaHeld a qp)` by a provider over an invariant name `Nk`.

```lean
/-- The image's rows lent: at every mask containing `Nk`, the WAL row (or, after the open, its handle) and the
backend row can be taken and must be put back in the same atomic step, at a read-equivalent history and an image
backend (the row predicates of §3.2). The graceful instance is exclusive ownership (`srvFilesLent_own`). -/
def srvFilesLent (dd : GoString) (id : w64) (σ : StorContents) (Hs : WalHist) (D : backend.Data) (a : WalA GF)
    (Nk : Namespace) : IProp GF :=
  □ (|={⊤, ⊤ ∖ ↑Nk}=> ∃ R, srvRowsAt dd id σ Hs D a R ∗ (∀ R', ⌜srvRowStep R R'⌝ -∗ srvRowsAt dd id σ Hs D a R' ={⊤ ∖ ↑Nk, ⊤}=∗ True))
```

- `srvRowStep` allows only the steps of §1: the history to `walRestartHist Hs`, the backend closed→open (by the
  crash-mode `OpenBackend`'s AU: `newFileM (.crash i0 KB …)`, whose `Qc` is the open row's token), and the
  `.recover` rename. In Lean the provider is the keep slot's invariant (`srvKeepInv`), opened with `notCrashed`.
- The AUs it feeds are those the libraries already take. The WAL's are proved specs: `wal.Open.spec`
  (`Spec/.../wal/Open.lean:51`), `WAL.ReadAll.spec` (`:74`), `wal.Repair.spec` (`:57`),
  `WAL.RecordSnapshotDrop.spec`. The backend's is the existing axiom `storage.OpenBackend.spec` in crash mode
  (`Spec/.../storage/OpenBackend.lean`; G1 (β), `notes/axiom-review/openbackend-crash.md`). So no new Go claim.
- The masks: every AU above is at `walAuMask` or `⊤ ∖ ↑(dbNs path)`. `Nk = srvKeepN` must be disjoint from both.
  Check it in R1.
- `openWALFromSnapshot.spec` (`Spec/.../etcdserver/openWALFromSnapshot.lean`) and `wal.restartOk` change so that
  the history handle stays with the provider: post `walReopened` without `walHistH`.
- The graceful contract `bootstrapRestartContract` stays an instance: a provider from exclusive ownership, by a
  fresh invariant, `srvFilesLent_own`. Its users do not change.
- t7's relay `Kw` (T7-M6: pre `Kw a`, post `bootOkR … (Kw := Kw)`) becomes unnecessary: `srvCrashRows` is in the
  slot from the start. Keep the parameter at `Kw := emp` until a cleanup.

### 3.4 One crash lemma (a, defs/proof, `P/`)

`srvImageK_crash`: at generation `L`, given
- `crashed`, `crashRest Q … []`, W1 and A1 from `Q`;
- `raftState γ.cl id S` with the vacancy's crash token, `snapDirKeep`;
- `walRowF … a` (or `walImgRow`), `bkImgRow` or `bkOpenRow`;
- `□ srvImgP …` and the restart facts with the new generation's `idPfxInv` (§9's input, as `memberRestartFacts_gen`);

it gives `memberRestart` at `L'` in keep form (`srvCrashImageK`, from `walBootCrash` at the new area, which also
gives `walAreaHeld`).

It is today's `memberKeepR_crash_law_holds` (`P/MemberBoot.lean:200`) without raft's durability. The WAL history
comes from the fragment (`walDiskAt_crash_keep`), not from `rnDurK_crash`, and the raft state is the slot's ghost
`Sr`. The backend closed case uses T10's closed-keep phase, and the open case the open-keep phase
(`memberBackend.law`, whose payload `bkPayload` makes every data a crash leaves an image). Users:
- B4-R's `.restart false o` case;
- B4-R's pre-boot restart disjunct (its rows are `srvCrashImageK`'s, already in keep form);
- the `.restart true` law, whose image construction becomes this lemma after T2's `rnDurK_crash` gives the WAL
  history;
- t7's `srvCrashRows_areaHeld`, `_filesRT` (`cut = 0`: `walImgRow` states it, and the producer gets it from T7-S1's
  `d.pur = 0` plan) and `_restartDirs`, which are the same construction (§6).

The pre-boot first-start disjunct (`memberFirstL` at `L`, then `L'`) is B4-F's leftover crash (`etcd-crash-b4.md` §7).
It is not this lemma.

## 4. Proposed statements and their classes

| Statement | File | Change | Class |
|---|---|---|---|
| `walImgRow`, `bkImgRow`, `srvCrashImageAtK`, `srvCrashImageK` | `InvCrashImage.lean` | new defs (§3.1) | (a) |
| `memberRestart` | `P/MemberGen.lean:127` | over `srvCrashImageK` | (a) |
| `srvKeepAt .restart false o`, `walRowF`, `bkOpenRow` | `SrvKeep.lean` | rows added (§3.2) | (a) |
| `srvCrashImageRest`, `NewServer.crashAware_dist.law`'s crash arm | `NewServerDistCanonical.lean:552,596` | rows moved into the slot; a `.law` (theorem A's `hNS`) | (a) |
| `srvKeepRestart_alloc` | `P/MemberSlotAlloc.lean:178` | takes the rows | (a) |
| `srvFilesLent`, `srvRowStep`; `bootstrapCrashContract.kept`/`.recover` pre | `InvCrashImage.lean` | lent form (§3.3); proved contract, S5/S6's text | (a); **post on #50 first** (Upamanyu's worker) |
| `openWALFromSnapshot.spec`, `wal.restartOk` | `Spec/.../etcdserver/`, `WalApi.lean` | handle stays lent | (a) |
| `srvImageK_crash`, `memberFirstCrashR_law_holds` | `P/` new module | §3.4 | (a) |
| `walRead_restartHist` (+ files' facts) | `WalHistLemmas.lean` | new lemma (R1-c2) | (a) |
| image predicate and the raft-term key | `InvImage.lean`/`BackendImage.lean` | only if R1-c1 fails | (a) |

No (b) and no (c). The trusted texts used (`storage.OpenBackend.spec` in crash mode, bbolt's A1, the WAL's W1) are
used as they stand.

## 5. Staged plan (riskiest first)

| Stage | Content | Class | Sessions |
|---|---|---|---|
| R1 | Texts of §3.1–3.3. Checks c1 (raft-term key in the image predicate and `bkPayload`), c2 (`walRead (walRestartHist Hs) = walRead Hs` and `walFilesFactsC`/newest pair kept), c3 (masks; the crash-mode open's `Qc` and the flip to `o = true`), c4 (`durNamed` after the non-synced rename: ext4 config C commits it with the next journal commit; the `Closed` cut of `crashShared`). Post §3.3 on #50 | (a) + review | 1 |
| R4 | The contract's lent form: S5/S6's core over `srvFilesLent` (`Exist`, `Unsaved`, `IsDirWriteable`, `ValidSnapshotEntries`, `Open`, `ReadAll`, `Repair`, `RecordSnapshotDrop` fed from the provider; the backend in crash mode; the rename's slot step); `openWALFromSnapshot`/`wal.restartOk` handle lent; `srvFilesLent_own` for the graceful instance | (a) | 3–5 |
| R2 | `srvImageK_crash` (with t7's `walBootCrash` row work: one stage); B4-R's closed case and the pre-boot restart case | (a) | 2–3 |
| R3 | Producers: the crash laws return keep form; `memberRestart` restated; P3's slot allocation with the rows; `srvCrashImageRest` shrunk; `Kw := emp` | (a) | 1–2 |
| R5 | B4-R's open-backend and rename states; `hNS`'s crash arm restated; theorem A's `hR` discharged | (a) | 1–2 |

Total 8–13. R4 is riskiest (proofs of another worker's contract, the WAL handle's ownership through
`openWALFromSnapshot`). R2 can start in parallel after R1, since it needs only §3.1–3.2's texts.

## 6. Composition (nothing designed twice)

- **t7's crash arm.** Tie 7c's image row `srvFilesCHA … a ∗ srvCrashRows dd a` is `walImgRow`'s plain shadow.
  §3.1 replaces it by the keep form, and t7's three remaining row sorries (`NewServerRAt.lean`: `_filesRT`,
  `_areaHeld`, `_restartDirs`) become outputs of `srvImageK_crash` (§3.4). Do them once, in R2. The `Kw` relay is
  superseded (`Kw := emp`). `srvCrashImageAt_disk`'s graceful use goes through `srvCrashImageAtK ⊢ srvCrashImageAt`.
- **S6's torn arm.** `walImgRow` admits a torn file (no `□ (walTornI → False)`), as `srvFilesRTA`. `Repair` leaves the
  history unchanged, so a crash before or after it gives back the same case. No new case.
- **CS-26.** Case (2) (`i < bootLen ≤ σ.commit`, t7's `mb` generalization) needs nothing here. The row predicate is
  stated over the image, whatever its case. Case (3) (`σ.commit < bootLen`) is B4's P6 split, and so is
  `σ.commit < i`, if the contract later covers it. `catchUpWithBackend`'s writes then extend `srvRowStep` (a new
  read `σ'` and raft state). Until then `srvRowStep` is read-equivalence, which the contract's premises make the
  only reachable step.
- **B4-F.** `walRowF` reuses `walNoSaveF`'s shape (fragment, then `walHistH`). The pre-boot `memberFirstL` disjunct
  uses B4-F's leftover crash (§7 of `etcd-crash-b4.md`). The `.first true true true` case is already the restart
  law, so it uses §3.4's lemma after R2.
- **§9 (`idPfxInv` at `C.gen`).** B4-R needs the restart facts at `L'` exactly as the `.restart true` law does
  (`memberRestartFacts_gen`'s input). Whatever route §9 takes (`nodeBootG`) serves both.

## Findings for the coordinator

- No Go bug in the restart's `bootstrap` (§1).
- The F2 of `etcd-crash-b4.md` is wider than stated. It reaches the pre-boot restart case too: `memberRestart`'s
  image is in plain form, which no crash consumes. So `srvCrashImage` itself must carry keep form (§3.1), not only
  the slot.
- The `Kw` relay T7-M6 merged is superseded by this design. Decide before t7 spends more on it.

## R1. Results (agent B4R-2, 2026-12-04)

Drafts: `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/crash/CrashImageK.lean` (`P/CrashImageK.lean`).

### R1.1 The texts

- `walImgRow dd id σ Hs a J := (∃ cid Hc, ⌜a.dir = srvWalDirOf dd ∧ (Hc = Hs ∨ Hc = walRestartHist Hs)⌝ ∗
  walFilesRT a id cid σ Hc) ∗ (∃ qp, walAreaHeld a qp) ∗ srvCrashRowsK dd a J`: exactly what the contract
  consumes today (`srvFilesRTA`'s WAL half and the area share), plus t7's crash rows (with `J` named).
- `bkImgRow R J i0 D := ⌜theFs⌝ ∗ onFs (fileHoldsMDurC i0 D) ∗ onFs (bkNameF R J i0)` (the settled file, what a
  crash leaves and the crash-mode open takes; the name `db` with `nameCrash … (durNamed i0)`).
- `srvCrashImageAtK`: `srvCrashImageAt` with the files row `∃ Hs, srvFilesCH … ∗ walDanglingValid …` replaced by
  `∃ Hs a J i0, walImgRow dd id σ Hs a J ∗ walDanglingValid … Hs ∗ bkImgRow a.R J i0 D`. `memberRestartK` is
  `memberRestart` over `srvCrashImageK`. (`srvCrashImageAtK ⊢ srvCrashImageAt` is R3's: `fileHoldsMDurC` + name →
  `fileHolds`, `walFilesRT` → `walFilesC`.)
- `srvKeepRF … o` (the `.restart false o` arm): today's rows, the image's persistent rows at `(σ, i, A, Dn, m)`,
  the WAL row (`walImgRow`, or `walHistH h (walRestartHist Hs) true ∗ srvCrashRowsK` after the open), and
  `if o then bkOpenRow else bkImgRow ∗ srvKBW … Dn Dn`. `srvKBW` is `srvKB` with the floor `γf` named instead of
  `k.νk.sd`'s (`srvKB_of_W` gives `srvKB k` once `newRaftNode` picks `νk.sd = srvSnapSd γd γf`); `γf` is allocated
  fresh at P3's restart arm (floor 0).
- `srvFilesLent Nk Rows := □ ∀ E, ⌜↑Nk ⊆ E⌝ -∗ |={E, E∖↑Nk}=> ∃ o, Rows o ∗ ∀ o', ⌜o → o'⌝ -∗ Rows o' ={E∖↑Nk, E}=∗ True`.

### R1.2 c1, c2 (hold)

c1: `imageRestAt` reads `ci`, `term` and the rest buckets (`InvImage.lean:174`), `imageOk` the `key` bucket and the
two compaction keys (`SnapImage.lean:567`), `srvCIPair` `metaTermOf`, `confRowW` the `members` bucket: all other
keys than `consistentIndexRaftTerm` (lemmas `*_putRT`). c2: `walFilesFactsC_restartHist`.

### R1.3 c3 (masks hold; the flip fails: hard stop)

Masks: `srvKeepN` is disjoint from `dbNs p`, `walN`, `osN`, `osShN`, so it is inside `walAuMask` and
`⊤ ∖ ↑(dbNs p)`. The flip: `newFileM (.crash i0 KB IC gic γt …)` (`InvNew.lean:198`) is
`AU <{ onFs (fileHoldsMDurC i0 D) }> @ ⊤∖↑(dbNs path), ∅ <{ ⌜True⌝, COMM Qc }>`; the commit invariant `cmtInvKc`
comes back only in `newOutM` (the post). The AU is built from the slot: at the commit the slot gives the file
away, receives `⌜True⌝`, and must be closed with something a crash law can consume. Nothing is available until
the post, so a crash between bbolt's commit and `OpenBackend`'s return loses the image's backend. No `Qc` choice
helps (it is produced by the slot's closing step, which has nothing new). Routes, both trusted: (T) the AU's
private post carries `∃ γb P W Pk, cmtInvKc γb P W Pk i0 KB IC gic γt` (bbolt's `Open.specC` already gives
`boltCrashRec γ i D D` there, `Spec/go_etcd_io/bbolt/Open.lean:107-108`; the backend's `New` proof would have to
allocate `cmtInvKc` inside that commit); this changes `storage.OpenBackend.spec`'s text (G1 (β)) and the proved
`backend.New.spec`. Second gap: the crash open takes `onFs (nameAtF path i0)` (whole claim on `db`) in its pre,
which `bkImgRow` (and lean's `KeepB`/`KeepBc`, `srvDbName`) also hold: the claim must be lent too, and returned.

### R1.4 c4 (fails as phrased; defs fix)

`nameCrash h J b P` is per name (`FileDur.lean:54,110`). After `os.Rename(<j>.snap.db, db)` without a directory
sync, a crash leaves `db` naming `i0` or `is`, so its promise is `fun v => v = some (.file i0) ∨ v = some (.file is)`,
not `durNamed is`. The two names must also agree (old pair or new pair): one claim on both names (both are in the
snapshot directory `J`), whose crash promise ranges over the shared `K` (`RegionCrashed`'s one `K`; the rename is
one log entry). Draft: `bkRenRow := osNames J (.only [db, <j>.snap.db]) 1 h ∗ ⌜∀ K …, (valAfter K db, valAfter K
snap) ∈ {(i0, is), (is, none)}⌝`; the next directory sync (or journal commit past it) makes it `durNamed is`.

### R1.5 Text for #50 (to Upamanyu's S5/S6 worker; not posted)

> Proposed restatement of `bootstrapCrashContract.kept`/`.recover` (B4-R, design (d)): in both pres replace
> `srvFilesRTA cfg.DataDir' id σ Hs D a ∗ (∃ qp, walAreaHeld a qp)` by `srvFilesLent srvKeepN (srvKeepRF γ id
> cfg.DataDir' S kr)` (draft `P/CrashImageK.lean`): the WAL files, the area share and the backend file are lent
> from the keep slot, taken and put back inside each atomic step (`Open`, `ReadAll`, `Repair`,
> `RecordSnapshotDrop`, the crash-mode `OpenBackend`, the `.recover` rename), at a read-equivalent history
> (`walRestartHist Hs`) and an image backend. `openWALFromSnapshot.spec`/`wal.restartOk` keep `walHistH` with the
> slot. Before: exclusive files. After: lent. The graceful `bootstrapRestartContract` is the instance where the
> rows sit in a fresh invariant (`srvFilesLent_own`). Blocked on the crash-mode open's commit (R1.3) first.

## R3'. Route R and the N1 check (agent B4R-3, 2026-12-05)

c3's resolution (`/shared/tmp/coord-03/ob1-openbackend.md`): `storage.OpenBackend.spec` has been a proved theorem since
KC-16, so the commit-point fix is internal (class (a)); §R1.3's "trusted text change" is withdrawn.

**Route R (done, in Lean).** `backend/InvNew.lean`:
- `recInv γd i0 D KB gh P W Pk IC gic γt := inv (bN.@"rec") ((dbCrashKeep γd i0 D D ∗ KB D D) ∨ (ghostVar gh 1 () ∗
  ∃ γ, ⌜γ.db = γd⌝ ∗ cmtInvKc γ P (W γ) (Pk γ) i0 KB IC gic γt) ∨ (crashed ∗ token γt))` (generalized in place:
  the forward link and the crashed side).
- `bkRecAt i0 D KB IC gic γt P W Pk := ∃ γd gh, recInv …` (persistent).
- `bkRecAt_crash : bkRecAt … ∗ token γt ∗ crashed ∗ £ 1 ∗ £ 1 ⊢ |={⊤}=> (∃ γd Dl Dn, dbCrashKeep γd i0 Dl Dn ∗ KB Dl Dn)
  ∨ (∃ Dl Dn, dbFileDurC i0 Dn ∗ KB Dl Dn)` (the same two outcomes `memberBackend_law_KeepB` takes from `cmtInvKc`).
- `newFileM path noFsync D Qc P W Pk md`: the crash update `AU <{ onFs (fileHoldsMDurC i0 D) }> @ ⊤∖↑(dbNs path), ∅
  <{ bkRecAt i0 D KB IC gic γt P W Pk, COMM Qc }>` (was `⌜True⌝`). `New.spec`, `newBackend.spec`, `storage.newBackend.spec`,
  `storage.OpenBackend.spec` pass `P W Pk` (all proved; no caller outside `storage/` uses crash mode).
- `cmt_alloc_crash` (`NewAlloc.lean`) needs no `|NC=>`: on the handoff's crashed side it starts `cmtInvKc` on its crashed
  side with the token found there; on the record side it moves the record and leaves `ghostVar gh ∗ Ω`.
So from bbolt's commit point the slot holds `bkRecAt` in the file's place and `token γt` (`bkOpenRow`'s token), which a
crash consumes. `bkOpenRow` (`CrashImageK.lean`) still holds `cmtInvKc` directly; R5 replaces it by `bkRecAt` (or keeps
both, `cmtInvKc` from `newOutM` after the return).

**N1's check (atomicity holds; not started for budget).** `wp_osOpenFileSNE`/`wp_osOpenFileSQ`
(`GooseLang/Ext/Fs/TreeSharedCreate.lean:569`) use the claim `osNames j N dqn h` only inside the one step's pre-update of
`wp_fs_stepMX` (mask `E∖↑osN`, before the `ExternalOp` step), to read the entry `h.cur !! b` (`osNames_entry`), and give it
back unchanged. So an AU form (claim taken from the caller's update at `E∖↑osN∖↑osShN`, read, and committed back unchanged
in the same step) is a copy of that proof: internal to this repository's proved Specs, no `Impl` change, no class (c).
`O_CREAT` on an existing name: `wp_osOpenCreateSNE`'s first disjunct (`h.cur !! b = some (.file i)`, claim unchanged),
the create disjunct refuted by the claim's `hi`. The begin/end tokens (`osCallS`) do not need the claim. N1 is then:
`wp_osOpenFileSA`/`wp_osOpenCreateSA` (AU forms), `os.OpenFile.specCreateS` in AU form for the lent name, bbolt
`Open.specC` with `osNames j {b} 1 h` inside its AU (back at the commit, not in the post), `kvGlue_OpenC` and
`newFileM`'s crash arm with `nameAtF` inside the update, `bPath` replaced by a persistent witness. ~1.5–2 sessions.

## R4. The restart crash contract's lent form: the #50 message (draft, agent B4R-3, 2026-12-05; the coordinator posts it)

> **to:** Upamanyu's S5/S6 worker **from:** etcd-grove-03 (B4-R) **re:** `bootstrapCrashContract.kept`/`.recover`'s files
> (proved contract, class (a); no Go claim, no trusted text)
>
> B4-R (a crash during a restarted member's `NewServer` before `newRaftNode`) needs the restart's files to stay in the keep
> slot, lent to `bootstrap` one atomic step at a time, so a crash at any point finds them. Proposed restatement, both cases.
>
> **Before** (pre of `.kept`, `InvCrashImage.lean`; `.recover` the same):
> ```lean
>   srvFilesRTA cfg.DataDir' id σ Hs D a ∗ (∃ qp, walAreaHeld a qp) ∗ srvTermPos γ.cl ∗
> ```
> **After** (`srvFilesLent`, `walImgRow`, `bkImgRow`, `bkRenNameF` are etcdserver's, `InvCrashImage.lean`):
> ```lean
>   srvFilesLent Nk (srvRowsLent cfg.DataDir' id σ Hs D a) ∗ srvTermPos γ.cl ∗
> ```
> with `Nk : Namespace` a new parameter of the case (disjoint from `walN`, `osN`, `osShN`, `dbNs _`: `srvKeepN` is,
> `CrashImageK.lean`'s `srvKeepN_*`), and `srvRowsLent dd id σ Hs D a : RowPh → IProp` the rows at each phase:
> - `.closed`: `walImgRow dd id σ Hs a J ∗ bkImgRow a.R J i0 D` (the WAL files at `Hs` or `walRestartHist Hs`, the area's
>   share and crash rows; the settled backend file and its name `db`);
> - `.walOpen`: the WAL's history handle `walHistH h (walRestartHist Hs) true ∗ srvCrashRowsK dd a J` in place of the files
>   (after `openWALFromSnapshot`), the backend as before;
> - `.bkOpen`: the backend row is the crash-mode open's `bkRecAt i0 D KB … ∗ token γt` (route R, `newFileM`'s update now
>   commits with it) and the name `db`;
> - `.recover` only, `.renamed j`: `bkRenNameF a.R J i0 is j` (the names `db`, `<j>.snap.db` with their joint old-or-new
>   crash promise: the rename has no directory sync) and the snapshot file's row at `(j, Ls, Ds)`.
>
> Every step a crash can observe takes the rows and gives them back in one atomic step at a phase no earlier (`srvFilesLent`'s
> `o → o'`, generalized to the phase order): `wal.Open`, `WAL.ReadAll`, `wal.Repair` (history unchanged), `RecordSnapshotDrop`
> (`Hs ↦ walRestartHist Hs`), the crash-mode `OpenBackend` (`md := .crash i0 (srvKBW …) IC gic γt`, its `Qc` the phase
> step to `.bkOpen`), `os.Rename(<j>.snap.db, db)` (`.renamed j`). All are AUs the proved specs already take.
>
> **Post**: `bootOkR`'s `wal.restartOk` without `walHistH` (`walReopened`: the handle stays in the rows); its backend part
> with `newOutM (.crash …)` (`cmtInvKc ∗ Qc`), so `bootstrap`'s caller gets the commit invariant while the slot keeps
> `bkRecAt`. `openWALFromSnapshot.spec` changes the same way.
>
> **The graceful contract** `bootstrapRestartContract` stays as is: it is the instance where the rows sit in a fresh
> invariant `Nk` allocated from exclusive ownership (`srvFilesLent_own`) and taken back after the call. Its users do not
> change. The core (`bootstrapCrashContract.kept_of_core`) changes only where it threads the files to the callee specs.
>
> Open questions for you: (1) does the core read anything of `srvFilesRTA` other than through the callees above (if so,
> that read becomes a phase-invariant pure fact of `srvRowsLent`); (2) the `.recover` case's old backend `Close`: crash mode
> too, or plain (the old backend was opened plain before the rename)? We propose crash mode, so the slot keeps `bkRecAt`
> throughout.

### Decision on B4R-W1's blocker 2 (etcd-grove-03, 2026-12-06)
**Yes: switch the restart line to the keep-form image.**
- `memberRestart` → `memberRestartK`, and `memberGen_boot.law`'s restart arm with it.
- Every crash law produces `srvCrashImageK`: the `.restart true` and stopped keeps' laws, today T7's `crashImage_ofR`. `srvKeepRF_crash.law` already does.

This is B4-R's R5 remainder: there is no other route to `hR`.

**`SrvCustody.gen` carries `γp B`** beside `γph γt kr`. That is internal vocabulary of the one triple: no statement or trust change.

**Stages, one build each:**
1. build the `srvKeepRF` move (`702ada026f`);
2. the crash laws onto `srvCrashImageK` (one law per stage if needed);
3. `memberRestartK` / `memberGen_boot.law`;
4. the arm and `srvKeepRestart_alloc` over `srvCrashImageAtK`, with the rows at `RowPh.init`;
5. `MemberCrashBoot` passes the contract pieces, against 94365971's restated `bootstrapCrashContract` once it is in.

### Decision on B4R-W2's question (etcd-grove-03, 2026-12-06): option A
`d.pur = 0` goes into the running and stopped keeps' durability rows (`srvDurKeep`/`rnDurInvK`'s `walFilesC`).
- **The rule:** it is gap 3(a)'s decision (A), "`⌜d.pur = 0⌝` in the server's WAL rows that cross a crash", which b57933be applied to `walHistH`/`walFilesAt`/`walFilesR*` but not to these rows.
- **Its source:** `srvMonitorsOff`'s `MaxWALFiles ↦□ 0`, the server never purges.
- **What then follows:** `cut = 0` follows at the crash (`walFilesC_crash` with `pur = 0`, as `walFilesRT_crash`). The synced mark comes from the crash too, not the keep: 3(b)'s raised start (`walInv_crash` at `raiseM`) gives `walSyncedLb dir 0 |H|` for the new generation (`walHistH_crashRT`/`walFilesRT_crash`).
- **Classification:** an internal change to `NewServer`'s keep (`srvMemberDir`'s `gen` rows), with no statement or trust change.
- **Option B is rejected:** a weaker files row would make `srvCrashImageAtK` disagree with what the restart contract reads.

**Then, as B4R-W2 listed:**
- restate `memberWal_crash` to keep the WAL area rows at `W'`;
- restate `memberBackend.law` (and `BackendKeep.lean:243,271`) to give `fileHoldsMDurC`/`bkNameF`;
- then `crashImage_ofR` and `memberKeepR_crash_law_holds` in keep form.

`snapDirPre`: add it to `srvCrashImageAtK` when stage 3 needs it, from the same source as `srvCrashImageAt`'s.

### Decision on B4R-W3's stage-2 question (etcd-grove-03, 2026-12-06): route (i)
`srvWalKeep := walAreaOk ∗ walCrashTok`, keeping the WAL area's whole fact, which `storage_walOpen_keep` used to cut down.
- **Why:** it is an internal change to the keep, like option A, and it supplies `ReceiptBoundLe GF (2^62)` to `memberWal_crashBoot`/`treeSplitKW`. Route (ii) would be a premise.
- **Then:** fix its producers (`storage_walOpen_keep`, `MemberSlotAlloc.lean:250,314,383`) and users (`MemberBoot`, `MemberWalBoot`, `memberWal_crash`); switch `memberKeepR_crash_law_holds` onto `treeSplitKW` (as `srvKeepRF_crash_law_holds` does) or `memberWal_crashBoot`; delete `memberWal_crash`.

### Decision on B4R-W5's question (etcd-grove-03, 2026-12-06): (a′), through the one triple
Not by editing `NewServer.specC`: it is the old crash spec, which M5 deletes.
- **The image that changes:** the keep-form image enters through the one triple's predicate. `srvMemberDir`'s `crashed w` cases (and `MemberDir.bootContract`'s ties if needed) name `srvCrashImageAtK`, with `snapDirPre` added to it or beside it (same source as `srvCrashImageAt`'s).
- **`memberGen`:** its restart arm becomes `memberRestartK`.
- **Readers:** `MemberBootHolds.lean:65` and `MemberCrashBoot.lean:741` read the arm through `NewServer.arm.law (gen, crashed w)`. M3 already routes the crash use through the triple; any remaining `specC` use there moves to it.
- **Landing:** stages 3–5 land together.
- **Classification:** `srvMemberDir` is the triple's own predicate and `NewServer.spec`'s text names it abstractly, so this is no Go function's spec text, no statement and no trust change.
- **Not (b):** an interim reshaping of `memberImageRowsR` would be undone at stage 5.

### Decision on B4R-W5's question (etcd-grove-03, 2026-12-06)
Add the WAL area's two facts, `InArea` (`dir = r/wal`) and `cleanAbsPath r`, to `srvKNOk`, the member's keep facts. It is an internal keep change.
- **Producers:** `MemberSlotAlloc` already holds them, from `walAreaFacts`/`walAreaHeld_facts`, as `srvKeepRest` does.
- **Classification:** no statement or trust change.

### Decision on B4R-W11's STOP (etcd-grove-03, 2026-12-06): theorem A is not changed; the switch waits for `bootstrapCrashContractK`'s proof
- **Why:** switching `MemberCrashBoot` onto `bootstrapCrashContractK` would replace theorem A's `hCrashC`, which `Link` discharges (`wp_bootstrapCrashContract`), with `bootstrap.specCrashContractK`, which nothing proves yet. That makes theorem A's closed form unprovable until 94365971's crash-mode cores land. We don't weaken a linked result to move a branch forward.
- **So:** `b4r-wire` stays a branch. It merges `lean` regularly, and lands together with the cores' proof of `bootstrapCrashContractK`, `MemberCrashBoot`'s switch included, with `Link` passing the K proof.
- **The cores are now on the critical path of the restart line.**
- **Meanwhile, ours:** keep `b4r-wire` current. Prepare the switch's text as a WIP commit on a side branch (`b4r-switch-wip`), so it's ready the day K is proved.
