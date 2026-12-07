# d6 (2)+(3a) backend half and (3b) step 4: plan (read-only, lean `6610f9a4c0`, 2026-12-07)

Paths as in d6-3b-plan.md: `P/` = `Proof/go_etcd_io/etcd/server/v3/`, `S/` = `Spec/go_etcd_io/etcd/server/v3/`, `D/` = `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/crash/`.

## 1. What of (a) is on lean (checked against the code)

- **`kbIcLaw_srvICF`: 0 hits in `Proof/`/`Spec/`.** It is only in the notes (d6 :4218, :5107, 13.10.4's sketch).
- **`srvLink`: defined, not wired.**
  - `P/etcdserver/SrvLink.lean:162` defines it, with the movers (`:206-:316`), `srvLink_publish` (:319), `srvLink_open` (:359) and `srvNxT` (:387).
  - No `srvLink` or `latePub` in `NewServer`, `NewServerR` or `NewServerRAt`.
  - `NewServer.lean:481` still does `ispecialize Hboot' $$ %TLink.triv %(fun _ => iprop(True))`; `NewServerRAt.lean:192` and `:206` do the same.
  - The contracts' `∀ Lk Ir` (13.12.4) **is** on lean.
- **`isServerCI`: not on `srvLink`.** `P/etcdserver/InvServer.lean:88-91` is `… ∗ inv applyN (consInv γ Rw) ∗ bootEnded γ` and has no `Lk` parameter. It has 41 mentions in 25 files, one of them a Spec file: `S/etcdserver/EtcdServer__getTxPostLockInsideApplyHook.lean:33`.
- **`consInv`: generic in `Lk`, default `TLink.triv`** (`P/etcdserver/InvApply.lean:585`). There are 112 `consInv γ…` mentions, all at the default except the boot records: `bootOkK` `InvBoot.lean:493`, `BootParts:470`, `InvRestart:875`, `BootBackendR:43`, `BootRestartR:264` (`#Hcons … (consInv γA Rw Lk)`).
- **`batchLockInv`'s `Ir`: not instantiated.**
  - `batchLockInv` (`InvApply.lean:716-718`) has no `Ir`. The row `Ir` lives in its `TM`, i.e. `metaTMR cl π γB P (Ir : IProp)` (`P/etcdserver/CindexBackend.lean:344-350`, "the hooks frame it").
  - Every server instantiation is `fun _ => iprop(True)`.
  - `srvRow` and `srvImgIr` are **not defined** (0 hits; text only at d6 :5562-5578). B3's `srvShare`/`shareN` are on lean (`InvApplier`).
- **The crash-mode certificate premise exists as a Spec definition, and nothing discharges it.**
  - `bootIcLaw` is at `S/etcdserver/bootstrapBackendRestartAt.lean:197-200`. It quantifies `∀ γA π γB gx (Ir' : BNames → IProp)`.
  - It is a premise of `bootstrapContractK` (`P/etcdserver/FirstContractK.lean:162`, an open law, `bootstrap.firstK.law`, not an axiom) and of `CrashContractK.lean:197/200/277/279`.
  - It is consumed by `bootstrapBackend.lean:307/548/645` (`bootIcLaw_fresh`).
- **Summary: (a) has its definitions (the link) and nothing else.** All four listed items remain. The 13.12.7 "Steps left" list also has a frontend half (the apply loop's link steps, `stq` ⅛, `srvNxT` in `srvEnvOk`, `au_end_tie_srv`, `ci_swap_auR`, tightening `ixLinkOk`). It is **coupled** to "pass `srvLink` to `bootstrap`": once `bootOk`'s `#Hcons` is at `srvLink`, every `γs.st` mover needs its `lkStep` at `srvLink` (13.12.3).

Steps 1-3 of d6-3b-plan are confirmed on lean:
- `kbStepI` relational (`P/storage/backend/InvBackend.lean:2146`), `kbSyncI` (:2157), `kbIcLaw` with `KB` (:2190), `kbIcLaw_lift` (:2202).
- `newFileM` and `newOutM` carry `.crash i0 KB IC Out gic gout γt` (`InvNew.lean:453-470`).
- `srvKBWF_sync` exists at `Out := True` (`D/KBStep.lean:85`), waiting for step 4.

## 2. Design choice for step 4: where `γ.mq` lives

The law has `KB Dl Dn` and `obsInX S X`; `Pk` gives `metaIs S mm`, so `idx S = mm.1` (by `metaIs.1` + `metaIdxOf_encMeta`). It must prove `idx Dn ≤ idx S`. That needs a lower bound in `KB` and an authority in `Pk` that moves at the hook (`ci_hook_backend_run`, `CindexBackend.lean:928-950`, where `Hmono : k ≠ 0 → mm.1 ≤ k` from `commit_save_au`).

- **(A) `ApplyPhys.mq` + authority in `batchLockInv`.** Rejected.
  - `bootstrap` allocates `γA` inside axiom text, so the four `bootstrap.wp_proof*` posts would claim the new authority (stronger posts).
  - `KB` (fixed by the caller before `bootstrap`; `srvKPayEq`) cannot name `γA.ph.mq` without an extra agreement token.
- **(B) Recommended: a caller-named authority through `metaTMR`.**
  - `metaTMR` gains `(Q : w64 → IProp GF := fun _ => iprop(True))`, held as `∗ Q m.1`.
  - Hooks move it via a premise `□ ∀ a b, ⌜uint.Z a ≤ uint.Z b⌝ -∗ Q a ==∗ Q b` (default trivial).
  - The server's crash instance is `Q a := monoNatAuthOwn k.γq 1 (uint.nat a)`, with a new `SrvKN.γq` (`P/etcdserver/SrvKeep.lean:208-229`, added to `srvKPayEq` `FirstContractK.lean:66`).
  - Plain mode and every axiom keep the default, so `bootOk = bootOkK none` stays `rfl`.
  - The text change the axioms reach is `metaTMR`'s body only (`∗ Q m.1` at `Q = True`).

## 3. The steps

### Step 0 (read, ~1 h, de-risks step a3)
Read these four things:
1. `mvcc.api.mvccImage_commitE.law`'s statement: its mask, and whether it needs the whole share or `½`.
2. Whether `bkPreImage D → metaIdxOf D = 0` (`P/etcdserver/BootLeft.lean`). This is needed for `srvKBF`'s boot window in 4b's floor.
3. `bootIcLaw_fresh` (`bootstrapBackend.lean:154-175`), to see whether a `consInv` premise can be supplied at `:307`. `consInv` must already be allocated there.
4. How the first-start opener fixes `m0.1 = 0`: `bootCfgFresh` vs `bkBootData`. That is what lets the caller allocate `γq` at 0 before `bootstrap`.

### (b) step 4a: `Q` in `metaTMR`, the hook mover (backend-adjacent, Spec-reaching). ~100-160 lines
- `CindexBackend.lean:344-350`:
  - old: `… ∃ rt, …⌝)) ∗ Ir)`
  - new: `… ∃ rt, …⌝)) ∗ Ir ∗ Q m.1)`, with the binder `(Q : w64 → IProp GF := fun _ => iprop(True))` before `(m : MetaCI)`.
- `metaTMR_unfold` (:361) and `metaTMR_agree` (:369-379) return `Q mm.1`.
- `metaTMR_after_save` (:390-415) gains `(hQ : □ ∀ a b, …)` and `(hk : k ≠ 0 → uint.Z mm.1 ≤ uint.Z k)`. It consumes `Q mm.1` and produces `Q (metaAfterSave mm k tm).1` (by `metaAfterSave_fst`, :304).
- The four hook theorems (`:890`, `:965`, `:1027`, `:1076`) take `(Q := …) (hQ := …)`. At :936 the call passes `Hmono`.
- Threading, all defaults:
  - `bootOkK` (`InvBoot.lean:339-343`, and its `HmetaSnap` `∀ Ir'` at :537 gains `∀ Q'`, or keeps `Q` at the default);
  - `bootBackendNewM` (`S/…/bootstrapBackendRestartAt.lean:184-187`);
  - `bootIcLaw` (:197-200): `kbIcM … (metaTMR … (Ir' γB) (Q γB))` with `Q` a parameter.
- Breakage: `metaTMR` has 323 mentions in 40 files. Most are positional-safe because `Q` defaults. The places that rebuild it by `iframe` need the extra `True` conjunct (~10 sites: `metaTMR_after_save`/`_agree` users, 10 hits).
- **Sign-off.**
  - Spec files: `bootstrapBackendRestartAt.lean` (`bootIcLaw`, `bootBackendNewM`).
  - Reached text: `metaTMR`, through `bootOk*` → the four `bootstrap.wp_proof{One,Restart,Unserved,_dist}` (`P/etcdserver/bootstrap{One,Restart,Unserved,Dist}.lean`) and `InvRest.lean`'s axiom (it names `bootOk`). Also through Spec `EtcdServer__applyAll`, `EtcdServer__applySnapshot`, `recoverSnapshot`, `backend__Snapshot`.
  - Semantically, `∗ True` is no change. Run the scan `nomention metaTMR metaTMR_after_save bootIcLaw bootBackendNewM bootOkK`.

### (b) step 4b: payload floor and lower bound, relational `srvICF`, sync law (dist-internal). ~150-250 lines
- `D/BackendKeep.lean:84-89` `srvKB`:
  - add `∗ monoNatLbOwn k.γq (uint.nat (metaIdxOf Dl)) ∗ monoNatLbOwn k.γq (uint.nat (metaIdxOf Dn))`;
  - use per-data bounds so `srvKB_at` (:93) still holds.
- `D/CrashImageK.lean:165-169` `srvKBWF` (**b4r-wire moves it to `P/etcdserver/SrvKeepPayload.lean:112`**):
  - floor old: `(∃ f, monoNatAuthOwn γf 1 f ∗ ⌜f ≤ idx D0⌝)`;
  - floor new: `(∃ f, monoNatAuthOwn γf 1 f ∗ ⌜f ≤ idx Dl ∧ f ≤ idx Dn⌝)`;
  - plus the two `γq` lower bounds, with a new parameter `γq`.
- `D/KBStep.lean:41-42` `srvICF`:
  - old: `(γ ρo γr D0 S) := srvRetired γr ∨ □ bkImgAny γ ρo S ∗ ⌜idx D0 ≤ idx S⌝`;
  - new: `(γ ρo γr γq D0 Dn S) := srvRetired γr ∨ □ bkImgAny γ ρo S ∗ ⌜idx D0 ≤ idx S ∧ idx Dn ≤ idx S⌝ ∗ monoNatLbOwn γq (idx S)`.
- `srvKBWF_step` (:57-80) at `fun Dn S => srvICF … Dn S`: the floor is kept via `idx Dn ≤ idx S`.
- `srvKBWF_sync` (:85-100) at `Out D := ∀ j, ⌜uint.nat j ≤ idx D⌝ → srvSnapSd γd γf j`: raise `f` to `idx Dn` (`mono_nat_own_update`), then `monoNatLbOwn_le`. `srvKB`'s `γf` is existential, so its `Out` is `∃ γf, ⌜k.νk.sd = srvSnapSd k.γd γf⌝ ∗ …`, or simply `□ ∀ j ≤ idx D, k.νk.sd j`.
- New `srvKB_step`/`srvKB_sync`, and `srvKBF_*` for hf0e's boot window (`idx = 0` there, from step 0 read 2).
- Breakage:
  - `srvICF` has 22 mentions (`KBStep` 16, `RecPreK.lean:35/86/141/186` 5, `InvCrashImage` 1). The lambdas `fun _ S` become `fun Dn S`.
  - `srvKBWF` has 87 mentions in 6 files (`γq` is an extra argument everywhere).
  - `srvKB` has 30 mentions in 5 files.
  - `KBStep.lean:418/574/770-803` (`srvOpen1Lent` with `Out := True`) now gets the real `Out`.
- No Spec file and no axiom: none of these names is mentioned by an axiom (grep), and 13.12's scans found them unreached. Confirm with a `nomention srvKB srvKBWF srvICF SrvKN` scan.

### (b) step 4c: the floor half of the law, and a conjunction lemma (backend-internal). ~60-100 lines
- New in `InvBackend.lean`, after :2215: `kbIcLaw_conj : kbIcLaw … KB IC1 ∗ kbIcLaw … KB IC2 ⊢ kbIcLaw … KB (fun Dn S => IC1 Dn S ∗ IC2 Dn S)`. Run the two updates in sequence; both certificates are persistent.
- New `kbIcLaw_floor` (beside `KBStep`, server side) at `Pk = batchLockInv γA' (metaTMR cl π γB P Ir (fun a => monoNatAuthOwn γq 1 (uint.nat a)))`:
  - `KB`'s `monoNatLbOwn γq (idx Dn)` and `TM`'s authority at `mm.1 = idx S` give `idx Dn ≤ idx S` and `monoNatLbOwn γq (idx S)`;
  - no `consInv` is opened;
  - `obsInX` comes back unchanged.
- No text change to reached definitions.

### (a) step a1: `isServerCI` generic in `Lk` (internal). ~20-40 lines
- `InvServer.lean:88-91`: add `(Lk : TLink GF := TLink.triv)`, with `inv applyN (consInv γ Rw Lk)`. The instance is at :93.
- Users stay at the default, so close to 0 breaks. The Spec file `EtcdServer__getTxPostLockInsideApplyHook.lean:33` text is unchanged (default).
- Unreached: 13.12.3's scan, `isServerCI` "None".

### (a) step a2: `srvImgIr`, `srvRow` (internal). ~100-180 lines
- New in `SrvLink.lean` after :386 (or a new `P/etcdserver/SrvRow.lean`): 13.10.4's text, as built after G2 (no `γx` retired arm; `srvShare γm bk γl`).
- Laws: `srvRow_alloc` (`γp0` at `false`), `srvRow_publish` (flip `γp0`, `latePub`, `□ srvImgIr`), `srvRow_pending_excl`.
- `Ir` is still not passed anywhere, so this is landable alone.

### (a) step a3: `kbIcLaw_srvICF`, image half, unary (internal; **riskiest**). ~250-450 lines
- New file `D/KBLaw.lean` (or `P/etcdserver/SrvIcLaw.lean`).
- Hypotheses: `inv applyN (consInv γA TRow.triv (srvLink γ γw))`, `Ir := srvRow …`.
- Proves the unary law `□ ∀ S X, obsInX … S X -∗ |={⊤∖γ.db.ns∖cmtN}=> obsInX … ∗ □ (srvRetired γr ∨ □ bkImgAny γ ρo S)`, following 13.10.4's sketch, steps 1-9.
- The pending-row arm (the boot, restore and stop windows) and the retired-backend arm (F2) are left as explicit premises. They are (2b)'s.
- Then `kbIcLaw_lift` (:2202) + `kbIcLaw_conj` with 4c give the relational `kbIcLaw … KB (fun Dn S => srvICF … Dn S)`. **This is (b)'s "kbIcLaw_srvICF relational" (step 4d, ~20-40 lines).**
- Open issue (13.10.5 Q2): `srvICF` names `ρo`, which the server makes after `bootstrap`. Either take `ρo` from `latePub`'s `nm`, or have B4-R fix it first. Decide this in step 0 with B4-R's owner.

### (a) step a4: `bootIcLaw` at the caller's `Lk Ir` (Spec). ~60-120 lines
- `S/…/bootstrapBackendRestartAt.lean:197-200`:
  - old: `□ ∀ γA π γB gx (Ir' : BNames → IProp), kbIcM … (metaTMR … (Ir' γB)) md γB`;
  - new: `bootIcLaw cl P md Lk Ir Q := □ ∀ γA π γB gx, inv applyN (consInv γA TRow.triv Lk) -∗ kbIcM … (metaTMR … (Ir γB) (Q γB)) md γB`.
- Snapshot opens (`bmJ`, :548/:645) keep a `∀ Ir'` variant.
- Proofs: `bootstrapBackend.lean:307/548/645` (supply `#Hcons`), `FirstContractK.lean:162`, `CrashContractK.lean:197-279`.
- **Sign-off:** a Spec file. It reaches no axiom (no axiom mentions `bootIcLaw`; `bootstrapContractK` is an open law), but it changes the open law `bootstrap.firstK.law` (`D/../BootFirstK.lean:46`).

### (a) step a5: pass `srvLink`/`srvRow` to `bootstrap`; `isServerCI` at `srvLink` (co-lands with the frontend half)
- `NewServer.lean:481`, `NewServerRAt.lean:192/206`:
  - allocate `γw` (½ none) and `γp0` (½ false) before `bootstrap`;
  - `%(srvLink γ γw) %(srvRow γ γw γl (fun _ => γp0))`;
  - publish (`srvLink_publish`) before `start`.
- `isServerCI … (Lk := srvLink γ γw)` at every construction (25 files).
- **It cannot land without** the movers' `lkStep_srvLink_*` (hook, skipId, advance, doneBumped/relink at `writes_done`), `stq` ⅛, `au_end_tie_srv` and `ci_swap_auR`, which are the 13.12.7 frontend steps.
- Backend part ~150-300 lines; with the movers 600-1000 (13.12.3).
- Reach: `consInv`/`TLink` → the four `bootstrap.wp_proof*` (quantified over `Lk`, so no text change). `apply.AEnv.stq` → the four of 13.7 (frontend, ledger). Ledger entry plus sign-off on the `stq` value.

## 4. Can (b) go before (a)?
Mostly yes. 4a, 4b and 4c need nothing from (a): the floor half (4c) opens no `consInv` and uses only `Pk` (via `metaTMR`'s `Q`) and `KB`. Only **4d** (the relational `kbIcLaw_srvICF`) needs a3. The real consumer (the `bootIcLaw` discharge at `srvFirstMd`/`srvBootMd*`) needs a4, plus a5 for the boot backend's live link.

Recommended order: 4c → 4a → (b4r-wire lands) → 4b → a1 → a2 → a3 → 4d → a4 → a5 (with the frontend). 4a and a1/a2 are independent and can run in parallel.

## 5. Overlaps
- **hf0e-d1 (being merged).**
  - It touches `D/BackendKeep.lean` (`KeepB`/`KeepBc` over `srvKBF`, `srvKBF_shot`) and `memberBackend.law`.
  - Its base predates `Out`/`gout` (`cmtInvKc … (srvKBF k) IC gic γt`), so its merge must adapt those call sites.
  - 4b changes `srvKB`'s body under `srvKBF`. `srvKBF_shot` and `srvKB_at` survive because the lower bounds are per-data, but `memberBackend_phase2`'s `icases` patterns on `srvKB` (`BackendKeep.lean` ~:150) gain a component.
  - **4b goes after hf0e-d1.**
- **b4r-wire/2026-12-06: not on lean** (`git merge-base --is-ancestor` false; its last merge of lean is `07de9882c2`).
  - It moves `metaIdxOf`, `srvSnapSd`, `bkImg`, `bkImgAny`, `bkPayload`, `srvKBWF` and `srvKBC` into `P/etcdserver/SrvKeepPayload.lean`, and edits `BackendKeep.lean` (-64), `CrashImageK.lean` (-74), `SrvKeep.lean` (+130, not `SrvKN`) and `MemberCrash.lean`.
  - Step 4 touches the same things: `srvKBWF`'s text (4b), `srvKB` in `BackendKeep.lean` (4b), `metaIdxOf` users (4c's `idx S = mm.1` lemma), and `srvSnapSd` in the sync `Out` (4b).
  - b4r-wire does not touch `KBStep.lean`, `RecPreK.lean`, `CindexBackend.lean` or `InvBackend.lean`, so 4a and 4c are free.
  - **4b goes after b4r-wire.**
- Neither branch touches `InvServer.lean`, `SrvLink.lean`, `InvApply.lean`, `NewServer*.lean` or `bootstrapBackendRestartAt.lean`, so a1-a5 are free of both.

## 6. Sizes and risk
| step | lines | kind |
|---|---|---|
| 4c | 60-100 | internal |
| 4a | 100-160 | Spec + `metaTMR` (axiom-reached, `∗ True`) |
| 4b | 150-250 | dist-internal |
| a1 | 20-40 | internal |
| a2 | 100-180 | internal |
| a3 | 250-450 | internal |
| 4d | 20-40 | internal |
| a4 | 60-120 | Spec / open law |
| a5 | 150-300 backend (+ frontend 600-1000) | ledger, `stq` |

Total for (a)+(b) without the frontend: ~900-1650.

**Riskiest: a3**, opening five invariants (`applyN`, `srvRowN`/row, `kvsN`, `shareN`, `mvccN`) inside `⊤∖γ.db.ns∖cmtN` under an update with no program step, which the notes flag (d6 :5333) needs everything timeless or a later credit. Step-0 read: `mvccImage_commitE.law`'s statement (mask, share), `kvStoreInv`'s timelessness, and `srvShare`'s arms (`InvApplier.lean`). Second risk: 4a's initial `Q (m0.1)` at `bootstrap`. The caller allocates `γq` before the open, which is right only if the opened index is known (first start: 0; restart: `B.Dn`'s index). Step-0 read 4 covers it.

## 7. Step-0 read results (2026-12-07, read-only at 6610f9a4c0)
- **A (changes a3):** `srvShare` (`InvApplier.lean:936`) holds `mvccBackend`, which is not timeless; opening `inv shareN` inside `kbIcLaw` (no `£`) gives only `▷ mvccBackend`, while `mvccImage_commitE.law` (`mvcc/EtcdBackend.lean:415`, any mask ⊇ mvccN, any fraction) needs it in hand. Options: (i) a fraction of the share in `srvRow`/`Ir` (so in `Pk`, which `obsInX` holds), reconciled with `srvShare_lend`'s whole-share windows; (ii) `£ 1` in `kbIcLaw` from the commit step (backend-wide text); (iii) an mvcc law stripping the later given `isMvcc`. Decide before a2 fixes `srvRow`. `applyN` (`consInv_timeless`), `kvsN` (conjunct-wise timeless), `mvccN` are fine.
- **B (4a list):** also `ci_hook_freeze_run` (`CindexBackend.lean:1104`, `:1158`) and `ci_saveFreeze` (`:1177`).
- **C (4a):** initial-`Q` site `snap_create` (`SnapApplyOpen.lean:91`) needs a `Q γB π0.m0.1` premise threaded like `HIr`; `bootstrapContractK` (`FirstContractK.lean:141`) gains a `Q` binder (open-law text, sign-off with a4). Other construction sites: `SnapApplyOpen.lean:144` (extra itrivial), `SnapSendBranch.lean:192` (frame `Q` from `metaTMR_agree`).
- **D (restart):** allocate `γq` at the surviving backend's index (`m0.1` or `ms.1`, decidable before the call) and split `Q` like `Ir0`/`IrN` (`bootstrapBackend.lean:222-234`).
- **E:** `bkPreImage D → metaIdxOf D = 0` holds directly (~5 lines, `BootLeft.lean`); `bootIcLaw_fresh`'s three sites have `inv applyN (consInv …)` in hand (`bootstrapBackend.lean:270`, `:328`), so a4's premise is suppliable.
