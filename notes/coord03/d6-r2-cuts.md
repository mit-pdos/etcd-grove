# Round 2 cut comparison for coordinator-E (#84 7518294350)

Read at `d6-r2` `bce842ff6a`; `lease-s5b` at `fd0f4c0c8f`. Axiom reach comes from `.lake/tcb.json` (head `7a6378068b`, deep-fingerprint graph), checked against the 311 baseline axioms. Nothing was edited.

## 1. What step 4 actually uses from us (question 3)

- **The claim row at restart is already an interface.** On `lease-s5b`, `bkImg` (`BackendImage.lean:75`) and `srvCrashImageAt` (`InvCrashImage.lean:188`) already carry `claimNum (dget D Meta claimKey) = kvClaim (pre ++ A)`. `srvClaimLoad_tie` is proved, over a reader tied to the stored bytes. `loadLeaseClaim` at restart reads the claim from the crash image, which `hR` supplies. Certifying the claim at a commit happens inside `kbIcLaw` at `srvICF`, and that law is still open: it is "the open part (R1-c1)", `KBStep.lean:10`. No proof today supplies `bootIcLaw` at a concrete `IC`:
  - `bootstrapContractK` takes `∀ KB IC Out`.
  - The `.gen` crash arms belong to the open laws `hBK` and `NewServer.arm.law`.
  - So a certified claim row is not something step 4 consumes. It makes `hR` provable later.
- **The sync output is the one thing step 4 needs built.**
  - It needs `Out D := monoNatLbOwn pf_m (idx D)` (plus 4b's `srvSnapSd`) and `kbSyncI srvKB Out` proved. That is 4b, which is dist-internal and reached by no axiom.
  - The server does not yet consume `bSynced` anywhere. The lease's `ApplyLeasePrimary` would be the first consumer, so the server needs a handle that turns `bSynced γB D` into the `pf` lower bound. That handle can be an `isServer` conjunct: `isServer` and `srvBeHooked` are reached by 0 axioms. It is filled from the mode's `gout`/`Out` in the crash arms, and from a plain-mode `pf` invariant in the plain arms, which is lease's side.
- **`pf ≤ metaIdxOf D` at restart** is `srvKB` at `(D, D)` (4b). Where the restart is proved, 4b discharges it; otherwise it becomes one more conjunct that `hR` carries.
- **`kbStepI` with `pf`** needs `idx Dn ≤ idx S` as a conjunct of `IC` (4b's relational `srvICF`). Proving the step law only assumes that conjunct; it does not need the floor law proved.
- **The stage B note says this itself.** §1.3 says 03's side "neither gates this branch's landing". Only its header lists the `pf` floor and the claim row as holds.

## 2. Dependency analysis for (A)

**Floor (question 1).**
- `kbIcLaw_floor` and `kbIcLaw_conj` have landed (`37dd194b2f`). With them, `IC := floor ∗ srvICF_old` is proved for the floor half while the image half stays open, as it is today. It is green alone, and it does not need owned `Hk`, P1 or the per-entry closes.
- **It does need 4a′.** `bootIcLaw` (Spec `:197`) and the server's `Pk` (`bootOkK`, `srvBeHooked`'s `E.Pk B = batchLockInv γ (metaTMR … B.P)`, `HmetaSnap`) all sit at the default `Q = True`. At that default, `kbIcLaw_floor` has no `γq` authority to read.
- 4a′ changes the text of `bootOkK` and `bootOkRK`, which moves the 4 `bootstrap.wp_proof*` fingerprints (still `∗ True`).
- The snapshot backend needs `Q` threaded through `HmetaSnap`, `specSnapM` and `srvBeHooked` (0 axioms) and through `srvRecMode`.
- 4b overlaps b4r-wire, which is not on this branch yet (`SrvKeepPayload.lean` is absent), so 4b waits on it.

**Claim row (question 2).**
- **Taken literally (`kvMC` inside `ixLinkAt`, addendum (a)), (A) collapses into (B).** The forcing dependency is `ixLinkAt`'s eighth of the KV mirror, `ghostVar nm.γs.st ⅛`. Once `srvLink` sits in the server's `consInv`, every `γs.st` mover has to move it (13.12.13, "why the rest is one step"):
  - `au_end_tie` needs `stq ⅛`, P1's `pending = true`, and the KV close (b) with Finding 5 (α).
  - `au_restore_tie` needs gap (ii)'s lent arm.
- **A claim-only link avoids that.** `IL π s := ∃ nm A, latePub ∗ dghostVar π.ck ⅛ (kvClaim (pre ++ A)) ∗ srvRLogLb A ∗ ⌜ixLinkOk s _⌝ ∗ claim identity rows` has no `γs.st` eighth.
  - Its steps are hook, `skipId`, advance, and `closeId` for non-claim entries. Each of these is pure, read off the entry at `hook_pre`; none needs the applier's outcome.
  - `claimBump` happens at `ApplyLeasePrimary`.
  - P1, (S)-closes, Finding 5 and gap (ii) are not touched.
  - It still needs:
    - part 1's wiring (`NewServer`/`NewServerRAt`, `isServerCI` at its 25 constructions, the step sites);
    - `TLink.IL : ApplyPhys → …` (Finding A1 (a): `consInv`/`TLink` text, the same 4 bootstrap axioms);
    - a4 (`bootIcLaw` gains the `consInv` premise);
    - gaps (1) and (2): swap, and the frozen backend's row.
- **Missing from E's (A): dirty-state exclusion.**
  - `ApplyLeasePrimary`'s put moves `ck` under the lock before the next save. At that point `S` has `c_new` and `mi = j-1`, so the exact claim certificate is false.
  - `kbIcLaw`'s `∀ obsInX` includes that state. That is the same reason owned `Hk` exists for the KV image.
  - So a certified claim row needs owned `Hk` (about 800 lines, and it moves all **27** axioms that reach `kbIcLaw`, `bModeTag` and `hooksSpec`), or something equivalent.
  - An unverified cheaper variant: put the flag's half in `Pk` (`metaTMR`'s `Q`) instead of threading it through the backend. `commit_save_au` sets it and `writes_doneR` resets it (the close holds `Pk`). That would be server-internal and move no backend text. It needs a 1-hour read before anyone relies on it.

## 3. The table

| | **(A) minimal cut (floor + certified claim row)** | **(B) full round 2 as scoped** | **(C) interface cut (recommended now)** |
|---|---|---|---|
| Contents | 4a′ + snapshot `Q`; 4b; floor conj lemma; claim-only link + `IL(π)`; part 1 wiring at it; a4; claim `kbIcLaw` (opens `applyN` only); gaps (1)(2); owned `Hk` | P1 (67 `backendIs` / 57 `applierSpec` files, 30 Spec binders); KV close (b) + Finding 5 (α); `stq ⅛`; part 1; per-entry closes, `skipId`; gap (ii) lent arm; owned `Hk`; claim addendum; 4a′/4b/4d/a4; `kbIcLaw_srvImgK` | `SrvKN.γq`/`γpf`; 4b (`srvKB`/`srvKBWF` with `pf` and floor, relational `srvICF`, `Out` with `pf`, step/sync laws); the `isServer` `bSynced → pf` conjunct at its two instantiations; the restart premise `pf ≤ idx D`; optionally 4a′ |
| Files / lines | about 30–45 files; floor 400–700 + claim 1.1k–1.7k + `Hk` 800 = **2.3k–3.2k** (about 1.7k–2.6k with the `Pk`-flag variant) | about 110–130 files; **3.0k–4.5k** (P1 300–500, (b)+(α) 200–350, closes/wiring/`stq` 400–700, gap (ii) 200–350, `Hk` 800, claim 210, floor/a4 400–700, `srvImgK` 250–450) | 8–12 files; **250–450** (+150–300 if 4a′ rides along) |
| Fingerprints moved | 4 bootstrap (4a′, `TLink`) plus **27** with owned `Hk` (only the 4 with the `Pk` flag) | **27**: the 4 §13.7 axioms (P1, (b)), the 4 bootstrap (`TLink`, 4a′), all 27 (`Hk`) | **0**; 4 bootstrap only if 4a′ is included, which should share lease's M6 round (it moves the claim-tie group, bootstrap included) |
| Stands alone? | Only with a claim-only link: no `sorry`, no new open law. With addendum (a) as written: **no**; the KV eighth forces P1, the closes, (α) and gap (ii) | Yes, once Finding 5 is ruled and gap (ii) designed (both still undesigned) | Yes: no `sorry`, no new law. Existing open laws (`hR`, `NewServer.arm`/`hBK`) carry more content; `bootIcLaw` stays a premise |
| Cost when deferred work comes later | Low with a product `TLink` (`claimLink ⊗ srvLink`, behind one `srvLk` abbreviation): (B) adds the KV component and redoes nothing. If (B) folds the claim into `ixLinkAt` (`kvMC`), about 250–400 lines are thrown away plus a second 4-bootstrap review | — | None on our side: 4b is part of (B) and `hR` gets discharged later. One exception, on lease's side: if step 4 keeps `ck` at ½/½, the later claim eighth means redoing the ½ + ⅜ + ⅛ split in lease's 150–300 lines. Fix the split in step 4, with the ⅛ parked |

## 4. Recommendation

1. **Do (C) now.** It is 4b plus the two interface conjuncts, at 0 fingerprints. It waits only on b4r-wire. Step 4 is then `sorry`-free, and `hR`/`hBK` carry the restart premise and the crash-arm sync law, as they already carry the claim row.
2. **Put 4a′ (text ready in `d6-4a-text` §1c) in lease's single fingerprint round**, so the bootstrap axioms get one review instead of two.
3. **(B) remains the plan.** Design its claim part as a product-`TLink` component, or rule now that the addendum's `kvMC` form is final. Either way, step 4 should allocate `ck` as ½ + ⅜ + ⅛ from the start.
4. **Don't do (A).** It costs about 60–75% of (B)'s lines and, with owned `Hk`, the same 27-axiom review. Step 4 doesn't consume its certified claim. As E worded it, it cannot stand alone.
5. **If E wants the claim certified before lease lands:** use (A) with a claim-only link, but first spend an hour checking the `Pk`-flag variant of `Hk`, so the move stays at 4 fingerprints instead of 27.

### Critical Files for Implementation
- /shared/etcd-grove-ba0/Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/crash/KBStep.lean
- /shared/etcd-grove-ba0/Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/crash/BackendKeep.lean
- /shared/etcd-grove-ba0/Spec/go_etcd_io/etcd/server/v3/etcdserver/bootstrapBackendRestartAt.lean
- /shared/etcd-grove-ba0/Proof/go_etcd_io/etcd/server/v3/etcdserver/SrvLink.lean
- /shared/etcd-grove-ba0/Proof/go_etcd_io/etcd/server/v3/etcdserver/InvApplier.lean