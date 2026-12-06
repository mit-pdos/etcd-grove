# One `NewServer` triple, one predicate per subsystem: the plan (v2, for #50)

From etcd-grove-03 (agent OS-2), branch `one-spec-v2/2026-12-04` off GitHub `lean` `e8865c7b29`, 2026-12-04. It answers
Upamanyu's direction (#50 comment 7419937191, via coordinator-E): **one** `NewServer` Hoare triple for every use, no
top-level disjunction or `match` of triples; the situations differ only in what the precondition's abstractions hold;
one predicate per subsystem, each its owner package's exported abstraction with its laws; fresh ghost state allocated
inside the proofs where no caller needs the names; the ~35 configuration premises folded into the configuration's
well-formedness. Design only. No Lean changed. The texts below were **not compiled** (sketches over today's
definitions). The CS-1..CS-8 plan (`specCanon`, a `match` of arms) is superseded and kept verbatim at the end.

## START HERE

- **BUILD RED after the lean merge (2026-12-06, fk-lean2 build of `d10c30e139`, exit 1; agent OS-M2g):** the first
  errors, all in `Proof/go_etcd_io/etcd/server/v3/etcdserver/NewServerAlloc.lean`, `… has already been declared` at
  640:8 `newServerNames_alloc`, 669:8 `etcdKV_congr`, 674:8 `srvPropMint_congr`, 679:8 `nodup_of_map`, 699:8
  `snapDirs_alloc`, 740:8 `bootEntries_toLE`, 776:8 `srvClusterBoot_allocG`, 1003:8 `srvClusterBoot_alloc`, 1073:8
  `srvBootRow_unbundle`, 1099:8 `srvMemberBoot_allocK`, 1175:8 `srvMemberBoot_alloc`. Cause: the merge resolution's
  splice that replaced lean's `srvMemberBoot_alloc` corollary cut at the file's first `end alloc` (line 56), not the
  one after the corollary, so the file from line 56 to the corollary is duplicated. Fix: delete the duplicate copy
  (from the second `end alloc` block after the first `srvMemberBoot_alloc` on, up to the second copy's end: keep one
  copy of each declaration, the `srvMemberBoot_alloc` with `x` and the `idMember` output), then rebuild. No other
  module reached yet (the build stopped at NewServerAlloc's importers).

- **M3e (2026-12-06, agent OS-M3e): tasks 1-3 written, build RED at one name (the crash post), budget; WIP commit
  `773d6de2e8`.** Done: (1) M3 decision 2 in `MemberDir` (`srvModeOk`: `.stopped` `on = false ∧ cmp = false`,
  `.crashed` `on = false`; `cfg.AutoCompactionRetention' = W64 0` last of `bootContract … (.crashed _)`'s ties);
  `MemberDir` built green. (2) The crash use (MemberCrashBoot l.~860-1130) rewritten as the fresh use: lessor by
  `lessorSlot_allocH` after `iframe Hnc`; `hNS … (srvKeyR ρo γm D) (.crashed ⟨ρo, S, σ, ix, A, D, mb, Mi⟩) false
  ρ.rd.kv.cmp` (cmp is the names' own, so `hkcmp := rfl`; no `Hkc` needed), `srvModeOk` by `rfl`; `hCCi` now proves
  `isPkgInit ⊢ MemberDir.bootContract emp … (.crashed _)` (crash contract from `hCrashC` plus the ten ties, the last
  from `Hret`); `#Henv`/`#Hcfg` by the intro laws (`HU8`, `HnL` added to the crash branch); `Hdir` by `simp only
  [srvMemberDir]` + ⌜Hrno, Hnsn⌝ + γm γd' ⌜rfl, Hsl⌝ Hrest x Hva Hkinv Hph; `srvReqIds_intro`; `kvMember_intro false ρ E₀
  hc0' hch' hlog' hcmp0 hNx` from Hkvinv Hkvs Hcokm Hrev Hrd; post as the fresh one with `startKV false ρ.rd.kv A'` as
  `memberBuiltLK`'s x₀ and `HEl`/`γl`. (3) `hNS` restated in `ClusterStartCC` (l.130) and `EtcdBootCOff` (theorem A,
  l.83) to M3b's form. Build fk-lean2 e52e (targets MemberCrashBoot, ClusterStartCC, EtcdBootCOff), exit 1, 569s:
  first errors MemberCrashBoot.lean:1078:45 and 1080:43 `Unknown identifier startKV` (in `ihave Hsb`; also used at
  l.1113-1114): **fix = `MemberDir.startKV`** (4 places). Every later error (1085 isDefEq timeout, 1082/1088/1147/1156
  tactic timeouts, 264:31 and 131:0 whnf timeouts) is downstream of it (the theorem's end). No error before l.1078, so
  the fresh use and the crash use's precondition elaborated, but are not verified until the theorem closes.
  ClusterStartCC/EtcdBootCOff not reached. Next: the 4-name fix, one build of the three targets; then step 4 (delete
  the draft corollaries once unused; `etc/tier-check.py --check`). Process note: one command of this session wrote a
  `/dev/stdin` heredoc path (sed `r`), against the brief's rule; no other effect.
- **M3d (2026-12-06, agent OS-M3d): STOPPED at a second mismatch (crash use, `cmp`), budget. WIP commit `ae90f5f51c`.**
  Done: (1) `MemberDir.bootContract`'s `.crashed` case is `bootstrapCrashContract … ∗ ⌜ties⌝` (M3 decision b;
  `NewServerOneProof` needed nothing: `(solo, crashed)` is `hU`); (2) M3c's two fresh-use fixes (MemberCrashBoot
  l.554 `simp only [MemberDir.bootContract]` before `iapply bootstrapContractF_of`; l.572 `⟨trivial, Hsloc⟩`).
  Build: fk-lean2 e52e, exit 1; `MemberDir`, `MemberDirLaws`, `NewServerOneProof` built green; the only errors
  MemberCrashBoot.lean:851:46 `Unknown constant Iris.GName.crash` / `Nat.crash` (the crash use's old `hNS … (.crash …)`).
  MemberCrashBoot failed in 6.5s, so the theorem's tactic block was likely not elaborated: the fresh use (both fixes
  and everything M3c listed as unverified) is still UNVERIFIED; rewrite the crash use, then rebuild.
  Crash use (l.~850) NOT rewritten. **Mismatch (hard stop, decision needed):** `srvModeOk (.crashed _) on cmp` is
  `on = false ∧ cmp = false`, and `cfgOk` ties `ρ.rd.kv.cmp = cmp` (`hkcmp`), so the crash use needs
  `ρ.rd.kv.cmp = false`, i.e. `(memberClD c d boot).γk.cmp = false` (via `Hkc.1`'s `kvCongr`). Nothing gives it:
  theorem A sets `c.γk.cmp = (cmpOf d).1`, which is `true` for a deployment with a `compact` workload (kind 3) even at
  retention 0 (`Hcls` has only `auth = false`, `lmOf d = .none`, retention 0). The old crash arm
  (`specArmC_distK`) took any `ρ.rd.kv.cmp` with `cfg.AutoCompactionRetention' = W64 0`. Proposed (no premise added,
  coverage = the old law's): `srvModeOk`'s `.crashed` case `on = false` (cmp free; `.stopped` unchanged, so the proved
  `(solo, stopped)` is untouched), and `cfg.AutoCompactionRetention' = W64 0` added to `bootContract … (.crashed _)`'s
  ⌜ties⌝ (the compactor off, which the old law required). Before: `| _, on, cmp => on = false ∧ cmp = false`; after:
  `| .stopped _, on, cmp => on = false ∧ cmp = false | .crashed _, on, _ => on = false`. Alternative: add a premise
  `¬ d.hasKind 3` (rejected by the rules here: a premise). Then the crash use per M3b's map (lessor: allocate as the
  fresh use does, `lessorSlot_allocH`, l.374; `kvMember_intro … Hkvs … Hrd`; `cmp := (memberClD c d boot).γk.cmp`,
  `hkcmp := Hkc.1.2.2.2.2.2.2.1`). Steps 3 (`EtcdBootCOff`/`ClusterStartCC` hNS) and 4 not started.
- **M3c (2026-12-06, agent OS-M3c): STOPPED at a mismatch (crash use), budget. WIP commit `01fb808afe`, RED.**
  Written: `member_crash_boot`'s `hNS` restated (MemberCrashBoot.lean l.181: `∀ L γph γt kr (ds : DirState) on cmp,
  NewServer.arm.law (hG := ⟨G, atCtx L⟩) (.gen ⟨inferInstance, inferInstance, inferInstance⟩ L γph γt kr (memberKbOf …)
  (memberKbcOf …)) ds on cmp`); imports `NewServerArm`, `MemberDirLaws` added (`NewServerDistCanonical` kept); the fresh
  use rewired (l.462-715) over the intro laws, post over `srvBuiltS`/`srvServed`/`netUp`/`srvLeaseRun`
  (`srvLeaseRd_of_srvInvAt`, `isServerBuiltC` unfolded, `srvStop.slot_intro`). Build (fk-lean2 e52e, exit 1), errors:
  (1) l.554 `iapply bootstrapContractF_of` against `MemberDir.bootContract emp … (.fresh _)`: unfold it first
  (`simp only [MemberDir.bootContract]` or `iunfold`); (2) l.571 `⟨rfl, Hsloc⟩` in `srvMemberDir`'s pure: `simp only
  [srvMemberDir]` made `srvKeyF ρ = srvKeyF ρ` into `True`, so `⟨trivial, Hsloc⟩`; (3) l.850 the crash use, not rewired
  (still the old law). Verified: `envOk`/`cfgOk` rows (no error in their bullets). Unverified: everything after the two
  errors in their bullets (the dir's other rows, `srvReqIds`, `kvMember`, `lessorFresh`, `namesFresh`, `memberNet`/
  `peerAddrsOk_of_facts`, the whole post).
  **Mismatch (crash use, hard stop):** `MemberDir.bootContract R … (.crashed _)` is `bootstrapRestartContract cfg U γ id N
  dir ∗ ⌜ties⌝` (the graceful contract), but `member_crash_boot` has only `hCrashC : bootstrap.specCrashContract`
  (giving `bootstrapCrashContract`, which does not entail the graceful one; M3b's note "from `hCCi`" is wrong). Options
  (decision needed): (a) add a premise `hRestartC : ∀ L, ∀ [MemStorReg …], bootstrap.specRestartContract (hG := ⟨G, atCtx
  L⟩)` (the server Link proves it, `wp_bootstrapRestartContract`), passed by the linking modules as `hCrashC` is; or
  (b) change `MemberDir.bootContract`'s `.crashed` case to `bootstrapCrashContract ∗ ⌜ties⌝` (what the old law took),
  which moves the graceful contract into the `(solo, crashed)` core's own obligation. Steps 2 (crash use) and 3
  (`EtcdBootCOff`/`ClusterStartCC`) not started.
- **M3b (2026-12-06, agent OS-M3b): step 2 stage 1 done, **built green** (fk-lean2 e52e, exit 0); stages 2-4 not started
  (budget).** New defs module `Proof/go_etcd_io/etcd/server/v3/etcdserver/MemberDirLaws.lean` (imports `MemberDir`,
  `NewServerRAt`; nothing imports it yet): instances `MemberDir.envOk_persistent`, `cfgOk_persistent`,
  `bootContract_persistent` (by `cases ds`); `MemberDir.envOk_intro hvoff htb hrb hbuq hdisk : isPkgInit ∗
  context.isClosedchanInit ⊢ envOk`; `MemberDir.cfgOk_intro cfg U γ id dir ρ on cmp m N` + 28 pure premises in
  `cfgOk`'s conjunct order (hbco hbcf hbl hmrb hmto hrn hmmap hfnc hwd hsce hfg | hcmpc hcmpon hkcmp hauth hlease |
  hraft hrule hbootl hpd hpf hcf | hrbN hwb) `: isFeatureGate ∗ featureIs … "LeaseCheckpoint" false ∗ zapLoggerOk ∗
  bootCfgRO ⊢ cfgOk`; `MemberDir.kvMember_intro on ρ E₀ hc0 hch hlog hcmp hNx : kvInvM ∗ newServerStoreFreshA ∗ cok ∗
  rev ∗ srvReadNamesFreshNK ⊢ kvMember`. Build: fk-lean2, target `…etcdserver.MemberDirLaws`.
  **What stages 2-3 need (read nothing else first):**
  - New `hNS` (MemberCrashBoot.lean l.177, EtcdBootCOff.lean l.83, ClusterStartCC.lean l.130 with `(i : Nat)` first):
    `∀ (L : GooseLocalGS etcdDistGF) (γph γt : GName) (kr : SrvKeepKey etcdDistGF) (ds : DirState) (on cmp : Bool),
    NewServer.arm.law (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) (.gen ⟨inferInstance, inferInstance, inferInstance⟩ L γph
    γt kr (memberCrash.memberKbOf (memberIdD d i) KeepB) (memberCrash.memberKbcOf (memberIdD d i) KeepBc)) ds on cmp`
    (the generation tied to the instance's `L`, as both use sites already apply it; weaker than today's). Import
    `Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerArm` + `MemberDirLaws` in place of `NewServerDistCanonical`.
  - Fresh use (MemberCrashBoot.lean l.466-700): `hNS ⟨fl, lctx, nh, gs, th, cr⟩ γph γt (srvKeyF ρ) (.fresh (distCtxs
    d)) false (memberClD c d boot).γk.cmp`, applied to cfg U γ id ρ E₀ (2^48-1) γn (dirD d) .none γl (c.au id)
    (R := emp) and `trivial` (srvModeOk fresh). Keep the `rw`/`generalize hcfgv` dance (P4-29/30). Pre: `#Henv` by
    `envOk_intro HEnvOff Htb Hrb48 Henv.underQuota Henv.disk` $$ Pesrv Hcci; `#Hcfg` by `cfgOk_intro` (premises are
    today's l.494-508 args, plus hfnc/hwd from `bootCfgOk_of`'s facts) $$ Hfg Hflc Hzlg (bootCfgRO as l.548-556);
    `#Hboot` = `bootstrapContractF_of emp …` $$ Hbp-proof (l.530-538, unchanged); `Hdir` = `srvMemberDir (.gen …)
    (.fresh ctxs)`: iexists γd, ⌜rfl, Hsloc⌝, Hwa (the 3-way disjunction, l.564), Hva, Hkinv, Hph, Hnb, Hreg;
    `Hids` by `srvReqIds_intro ρ E₀ id hpfx` $$ Hidc Hpfxi Hidk HNZ0 Hids Hwtok Hpmint Hrdctx (old `Φs`/`hΦs` drop);
    `Hkv` by `kvMember_intro false ρ E₀ hc0' hch' hlog' hcmp0 hNx` $$ Hkvinv Hidx Hcokm Hrev Hnk; `Hlease` by
    `lease.lessorFresh_intro γl` $$ Hlh Hls; `Hauth` by `auth.namesFresh_off`; `Hnet` by `rafthttp.memberNet_intro γn
    (srvNet γ) γ.vs id (dirD d) Hγn0.1 Hγn0.2 Hdok Hbc` $$ Hnet Hpeers (Hpeers is the `bootRTOk` row, l.536).
    Post (l.616-): destructure `R ∗ (err | ok)`; ok gives `⌜envAgree… ∧ dsStart (.fresh _) A' D'⌝` (so A' = [], D' = ∅),
    `srvBuiltS false γa srv … (W64 0)?at₀ [] N (rnWalTokLM true …)`, `srvServed`, `netUp`, `srvLeaseRun`, `srvStop.keep`,
    `srvDirRun (.gen …)`. Replace `isServerBuiltC_of_gapK` by: unfold `isServerBuiltC`, `srvBuiltS`; `startKV false []`
    = `bootKVOf false` = `bootKV` (`bootKVOf_false`, `srvErM_false`); the slot by `srvStop.slot_intro … $$ Hkeep`.
    Lease: `srvLeaseRun` gives `∃ recs ls mt, … ∗ lease.srvInvAt false srv E .none σ` then `srvLeaseRd_of_srvInvAt`
    (etcdstart/Defs.lean:380) — no `srvInv` needed. `memberBuiltLK`'s at₀/c₀/x₀ are existential, so `at₀` is fine.
  - Crash use (l.824-1030): same with `(.crashed ⟨ρo, S, σ, ix, A, D, mb, Mi⟩)`, `srvModeOk` = `⟨rfl, rfl⟩`, `Hboot` =
    `bootstrapRestartContract ∗ ⌜bootGo ties⌝` (from `hCCi`/the crash contract, l.902), `Hdir` = ⌜restartNames, ¬noSnap⌝
    ∗ ∃ γm γd, ⌜kr = srvKeyR ρo γm D ∧ Hsloc⌝ ∗ Hrest ∗ Hva ∗ Hkinv ∗ Hph; post as fresh but `dsStart` is
    the image's or a longer log (startKV/A' general: memberBuiltLK takes x₀ existential).
  - Stage 4 (unchanged from the task): delete `NewServerDistCanonical`'s, `NewServerCanonical`'s, `NewServerDistK`,
    `NewServerCDist`, `DataDir`'s corollaries once unused; `etc/tier-check.py --check`.
- **M3a (2026-12-06, agent OS-M3a): step 1 done, step 2 STOPPED (not definitional).** Step 1 (commit `13a88d37cd` on
  `one-spec-m3/2026-12-06`, **built green**, fk-lean2 seed e52e, target `NewServerOneLinked`, exit 0): `srvMemberDir (gen …) (fresh ctxs)` now holds a first start's leftovers, `wal.bootResLeftK`'s
  three-way disjunction less its tie (`walAreaFreshK ∗ dataAreaLeftK dd false ∨ walAreaBlankK ∗ dataAreaLeftK dd true ∨
  walAreaUnnamedK ∗ dataAreaLeftK dd false`), in place of `walAreaFreshK ∗ dataAreaFresh dd` (`wal.bootResK`'s rows), so
  the case is the crash-aware law's fresh `Pre` as lean has it since B4 S3. Step 2 is not the "definitional" 0.5 of §4:
  `member_crash_boot`'s two `hNS` uses (`MemberCrashBoot.lean` ~466-700 fresh, ~824-950 crash) apply
  `specArmF_distK`/`specArmC_distK` with ~45 explicit premises and ~30 named rows; `NewServer.specCase` takes them
  bundled (`envOk`, `cfgOk`, `bootContract R`, `srvReqIds`, `kvMember`, `lessorFresh`, `namesFresh`, `memberNet`), and its
  post is `srvBuiltS` (`srvBuiltRC`, after the gap) and `srvLeaseRun` where the continuation now takes `srvBuiltGK ∗
  srvBuildGap` (then `isServerBuiltC_of_gapK`) and `lease.srvInv`. So each use site needs M4's work: the bundles' intro
  laws (only `srvReqIds_intro`, `memberNet_intro`, `lessorFresh_intro`, `namesFresh_off` exist; and `bootstrapContractF_of`;
  `envOk`/`cfgOk`/`kvMember` are unfolded in place or get intros) and the continuation over `srvBuiltS` (drop
  `isServerBuiltC_of_gapK`; `lease.srvInvAt` at the empty history to `lease.srvInv`). No design mismatch found in the
  statements (every old premise has a home in a bundle); estimate 1-1.5 sessions, as one M4 user. Theorem A's `hNS`
  unchanged (still `crashAware_dist.law`).
- **The triple** (§1): `NewServer.spec`, ∀ `κ ds on cmp`. `ds : DirState` is the data directory's state (`fresh` |
  `stopped w` | `crashed w`, where `w` is the image's witnesses). `κ : SrvCustody` says who holds the directory:
  `solo` (the caller, no crash) or `gen L γph γt kr` (the generation's keep slot `srvKeepInv`). The precondition
  has ten conjuncts: env, config, thread token, data directory, raft log, request ids, KV, lessor, auth names,
  network. The post is one text. Its built part is `isServerBuiltC`'s form (`srvBuiltRC`) at the start point
  `dsStart ds A' D'` (first start `A' = []`). Its keep row is `srvDirRun κ …`: `emp` at `solo`, the slot's phase
  at `.restart true true` with `srvKeepRowF` at `gen`. The loop runs at `rnWalTokLM κ.keeps`.
- **Every current form is an instance** (§1.3): `specGAtA/GAt/G/At/AtA/M` = `(solo, fresh)`; `specR` = `(solo,
  stopped)`; `specC` = `(solo, crashed)`; `specG_dist` = `(solo, fresh)` (it is already a theorem from `specGAtA`);
  `crashAware_dist.law` = `(gen, fresh | crashed)`; `specG_distK`/`specC_dist`/`specCanon*` are deleted.
- **The one proof** (§1.4): `NewServer.wp_proof (κ ds on cmp) (hU : ¬ dsProved κ ds → NewServer.arm.law κ ds on cmp)`.
  The cases are Go's `haveWAL` branches. `(solo, fresh)` comes from `wp_proofGAtA_keeps` and `(solo, stopped)` from
  `wp_proofRG`. The unproved cases are a gated law: `(solo, crashed)` (today `wp_proofC`'s window `sorry`) and
  `(gen, _)` (today theorem A's hypothesis `hNS`). A solo user discharges `hU` vacuously, so **no linked result
  gains a `sorry` or a hypothesis**, and `wp_proofC`'s `sorry` leaves the code.
- **The predicates** (§2): `srvMemberDir` (etcdserver; built from storage's areas, raft's `raft.nodeStartAt`,
  snap's directory, the images and the slot), `srvRaftLogInv` (as is), `srvReqIds` (etcdserver over `idutil.idMember`
  and `wait`), `srvKVMember` (etcdserver's KV API), `lease.lessorFresh`, `auth.namesFresh`, `rafthttp.memberNet`,
  `srvCfgOk` (§3), `srvEnvOk`. Each is sealed and has its intro and alloc laws at the producers
  (`srvClusterBoot_alloc`, `srvMemberBoot_alloc`, the crash laws, `srvStop`).
- **Migration** (§4): M0 drafts and the #50 post (0.5), M1 the bundles and laws (1.5), M2 the triple and the
  one proof (1-1.5), M3 the crash line onto it (0.5, on B4's branch), M4 the users (2-3), M5 deletions (0.5-1).
  Total **6-8 sessions**. The crash line (B4, B4-R, task A) keeps going meanwhile against `srvMemberDir`'s
  `gen` cases. **From M2 on, no new variant**: B4-R's R3/R5 restatements of `hNS` become edits to `srvMemberDir`'s
  body, and task A becomes the proof of `arm.law (gen, fresh)`.
- **B4-S25's backend finding** (§2.1a): recommended **(a′)**, a disjunctive first-start payload
  `srvKBF := srvKB ∨ bkPreImage`, with no flag and no server certificate. It comes with a pre-image case of the
  crash image (`i = 0`, the backend empty or meta-only), which is Go's real state after a crash between
  `wal.Create` and the first image commit. (b) still needs a non-`srvKB` payload, so it saves nothing.
  The triple's text does not change. Only `srvMemberDir`'s crashed case and the backend keep's definition do.
- **For Upamanyu** (§5): the triple and the predicate list, ready to post. Not posted.
- **M0 (2026-12-05), done; built**: OS-M0 stopped at five mismatches, which etcd-grove-03 decided ("M0 decisions", end of file). OS-M0b (§4, "M0b") moved the `gen` rows into etcdserver's `KeepSlotRows.lean` and wrote the drafts `MemberDir.lean` (state, custody, `srvMemberDir`, the bundles in namespace `MemberDir`) and `NewServer.specOne` (`NewServerOne.lean`). OS-M0c built them (fk-lean2, seed e52e): `KeepSlotRows`, `MemberDir`, `NewServerOne`, `NewServerDistCanonical`, `MemberSlotAlloc`, `MemberCrashBoot` all green; the one fix, `MemberDir.bootContract` takes the storage registry's instance from `γ.reg` (as `srvMemberDir` does). `etc/tier-check.py --check` ok (`MemberDir` defs, `NewServerOne` spec, nothing imports the latter). No trust or statement change. (a′)'s Go check: Go keeps the backend at `i = 0`, but `bootstrapCrashContract.kept` excludes `i = 0` (AR-11, G13), so (a′) needs a third contract case, `.preImage`.
  **Drafting choices for M1 to confirm** ("M0b"): (1) `Φs` dropped from `reqIds` (its only occurrence is the premise `Φs ρ.ids.pfx = srvFloorFact E₀`); (2) `γd` existential inside the directory (`snapDirFresh`, the `gen` cases); (3) the snapshot and fresh-config premises split: `¬ clusterNoSnap γ.cl` in the image cases, `clusterNoSnap → 2^48 ≤ SnapshotCatchUpEntries`, `bootCfgFresh` and `ForceNewCluster = false` unconditionally in `cfgOk` (§3's open check against the restart contract stands). (`startKV`'s two cases are §1.5.1's open check.)
  **Next: M1**: decision 3's move is done (`KeepSlotRows`); seal the bundles in their owners' modules (`idutil`, lease, auth, rafthttp, snap's `dirFresh`), with their intro/alloc laws, against `NewServer.specOne` as the user.
- **M1a (2026-12-06, agent OS-M1a), built green** (fk-lean2, seed e52e, commit `fa7c5d0da1`: `LessorFresh`, `NamesFresh`,
  `MemberDir`, `NewServerOne`): `lease.lessorFresh` (`lease/LessorFresh.lean`) and `auth.namesFresh`
  (`auth/NamesFresh.lean`) sealed (`@[no_expose]`), each with intro/elim (`namesFresh_on_iff`, `namesFresh_off`) and
  alloc laws (`lessorFresh_alloc` also returns the slot for clients; `namesFresh_alloc` is `srvAuthNamesFresh_alloc`'s
  proof). Each is a new module beside the one §2.5/§2.6 names, because editing `LessorSlot`/`AuthSrv` rebuilds 1713/1636
  modules. `namesFresh` restates `srvAuthNamesFresh`'s body, because auth cannot import etcdserver. The bridge is
  `MemberDir.namesFresh_true_iff_srv`; M5 moves/deletes `srvAuthNamesFresh` and `authNamesFreshD`. `specOne` uses both.
  No trust or statement change; tier check ok.
  `rafthttp.memberNet`: done in M1b (below).
- **M1b (2026-12-06, agent OS-M1b), built green** (fk-lean2, seed e52e, commit `0d5c3b16c4`; targets `MemberNet`,
  `InvBoot`, `NewServerOne`, `MemberSplit`, `AllocNOn`; other importers of `InvApRes` not rebuilt, names unchanged):
  rafthttp's new `MemberNet.lean` holds `netDirOk` (moved from `InvApRes`, same statement), `peerAddrsOk`,
  `rafthttp.memberNet γn N vs id dir` (sealed) with `memberNet_intro`/`_elim`; `peerAddrsOk` at the producers:
  `etcd_dist.peerAddrsOk_of_facts` (MemberSplit) and `etcdstart.netHttp_reserveLP` (AllocN; `netHttp_reserveL` its
  corollary, callers unchanged). `MemberDir.memberNet` deleted, `memberNetUp` renamed `MemberDir.netUp`; `specOne` writes
  `rafthttp.memberNet γn (srvNet γ) γ.vs id dir`. No trust/premise/statement change; tier check ok.
  Its three layering mismatches were decided ("M1 decisions 2") and done in M1c.
- **M1c (2026-12-06, agent OS-M1c), built green** (fk-lean2, seed e52e; commits `a0d9ccb377`..HEAD): sealed, with
  intro/elim laws: `idutil.idMember ids key pfx Φs` (`pkg/idutil/IdMember.lean`), `srvReqIds ρ E₀ id` (etcdserver
  `InvReqIds.lean`, passing `srvFloorFacts`), `snap.dirFresh loc` (`api/snap/DirFresh.lean`), `raft.nodeStartAt cl N
  vs id st` over `raft.NodeStart` (`raft/v3/NodeStartAt.lean`, added to `etc/api/raft.txt`, api-check ok). `srvMemberDir`'s
  `(solo, fresh)` case and `specOne` use them; `MemberDir.reqIds`/`snapDirFresh` deleted. `srvClusterBoot_alloc`'s
  member row now returns `raft.nodeStartAt … (.boot ctxs) ∗ snap.dirFresh (γ.snapLoc id)`; today's users (`Alloc`,
  `Alloc3`) unbundle it with `srvBootRow_unbundle` (NewServerAlloc). Tier check ok. No trust/premise/statement change.
  `srvMemberBoot_alloc`: done in M1d (below).
- **M1d (2026-12-06, agent OS-M2a), built green** (fk-lean2, seed e52e, commit `1c11c53a0a`; targets `NewServerAlloc`,
  `Alloc`, `Alloc3`): `srvMemberBoot_alloc` per decision 3, over the key `x : GName`: it takes the cluster's rows at
  `γk.ids` (`idClusterInv … srvFloorFacts`, `idPfxInv`, `idKeyFactAt … x`, `idNoZero`, all persistent) and returns
  `idutil.idMember ρ.ids x (idPfxOf id) srvFloorFacts` in place of `idShare ∗ idWaitTok`. `Alloc`/`Alloc3` rewrite their
  cluster rows to `γk.ids` before the call and `idMember_elim` after it (their own `ihave` conversions gone). Left as is:
  `srvMemberBootOn_alloc` (NewServerAllocOn, the mode-`on` sibling, old form; M4 folds it when its users move).
  **The `gen` cases (M1's last piece): no change, the bundles do not fit.** `raft.nodeStartAt (.boot ctxs)` is
  `nodeBoot ∗ raftState init ∗ nodeVacant`, but the `gen` cases hold the armed `∃ x, nodeVacantA γ.cl id x`, and the raft
  state is inside the keep slot (`srvKeepInv … γd Sr …` holds `srvKeepAt … Sr`). Likewise `snap.dirFresh` holds
  `ghostMapAuth γd 1 ∅`, which the `gen` cases keep inside `srvKeepInv` too (only `γ.snapLoc id = some γd` is outside).
  A `gen` bundle would be a raft-owned armed form (`nodeBoot ∗ ∃ x, nodeVacantA`); not made: no second user yet.
  Tier check ok. No trust/premise/statement change. **M1 is done.**
- **M2's concrete plan** (not started; OS-M2a, 2026-12-06). Order, one build per step:
  0. `etc/importers.py --count` on `Spec/…/NewServer.lean` and `MemberDir.lean` first (the rebuild budget). The current
     `NewServer.spec` (`∀ cmp, specG false cmp`) has users (`wp_NewServer`: etcdstart `newServerMode`,
     `StartMemberAuth`, grpcdriver `Server`, auth `startServer`, auth3 `startMember`, etcdserver `Results`; the k8s
     apimodel's `wp_NewServer` is another function's). Repoint them to `NewServer.specG false cmp` (`wp_NewServerG`, already
     a theorem) so the name `NewServer.spec` is free; no text changes.
  1. Spec: move `specOne`'s body into `Spec/…/NewServer.lean` as `NewServer.spec := ∀ κ ds on cmp, NewServer.specCase κ ds
     on cmp`, `specCase` its body (the instance a gated law and a user name; it is the one spec's body, not a variant).
     Delete `NewServerOne.lean`. Defs module `NewServerArm.lean` (beside `MemberDir`): `dsProved κ ds := κ = .solo ∧ ¬
     ds.isCrashed` and `abbrev NewServer.arm.law κ ds on cmp : Prop := NewServer.specCase κ ds on cmp`.
  2. Proof (new proof-tier file, e.g. `Proof/…/etcdserver/NewServerOneProof.lean`): `NewServer.wp_proof (callees: the union
     of `wp_proofGAtA_keeps`'s and `wp_proofRG`'s, i.e. today's list plus `lease.NewLessor.spec`) (κ ds on cmp) (hU : ¬
     dsProved κ ds → NewServer.arm.law κ ds on cmp) : NewServer.specCase κ ds on cmp`. Cases on `κ, ds`:
     `(solo, fresh ctxs)`: prelude `iNamed`; `srvMemberDir`'s case reduces (`simp only [srvMemberDir]`), then
     `raft.nodeStartAt_boot_iff`, `snap.dirFresh_elim`, `srvReqIds_elim`, `lessorFresh`'s elim, `namesFresh_on_iff`/`_off`,
     `memberNet_elim`, `MemberDir.cfgOk`/`envOk`/`kvMember`/`bootContract` unfolded; apply `wp_proofGAtA_keeps`'s triple
     (`wp_apply`), post: `srvBuiltS` from `srvBuiltG` (`isServerBuiltM_C`), the keep row dropped (`srvDirRun .solo = emp`,
     `rnWalTokLM false`), `dsStart (fresh _) [] D'`. `(solo, stopped w)`: the same prelude over `wp_proofRG`
     (`NewServer.specRAt`, graceful contract). `(gen, stopped)`: `srvMemberDir` is `False`. `(solo, crashed)`,
     `(gen, fresh)`, `(gen, crashed)`: `hU (by simp [dsProved])`. Write the `(solo, fresh)` arm first, the others `hU`
     temporarily only where `dsProved` fails (never a `sorry`); build; then `(solo, stopped)`.
  3. Link: the linked result takes `hU` (`wp_NewServer (κ ds on cmp) hU`). Check first whether `etc/gen-link.py` can emit a
     linked theorem with a hypothesis; if not, the Link exports the theorem at `hU` and a hand-written linking module
     (listed in `etc/tier-linking.txt`) gives solo users `NewServer.specCase .solo ds on cmp` for `¬ ds.isCrashed`.
     `etc/link-lean-first-server.txt`: `etcdserver_NewServer` gets `lease_NewLessor` beside `lease_NewLessor+At`.
  4. `wp_proofC` (NewServerCrash.lean, not linked, two `sorry`s) deleted: its case is `arm.law (.solo, .crashed _)`; the
     `sorry` lines leave `etc/tcb-baseline.txt` (`--check --update`, a decrease). Its users (if any outside the file) take
     the law.
  5. `etc/tier-check.py --check`, `etc/api-check.py etc/api/raft.txt --check`, the server's tcb collection. M3–M5 as §4.
  Open before step 2: `MemberDir.bootContract … ds` vs the cores' own bootstrap premises (decision 5: the `bootGo` ties
  move into `cfgOk` in M2); `startKV`'s two cases (§1.5.1).
- **M2b (2026-12-06, agent OS-M2b): STOPPED before any Lean change, at a design mismatch in `(solo, stopped)`.**
  Open checks: (1) `MemberDir.bootContract` matches the cores: `.fresh ctxs` is `specGAtA`'s `bootstrapContractF R … ctxs
  N dir`; `.stopped _` is `specR`'s `bootstrapRestartContract` (`wp_proofRG` proves `specRAt`, `specR_of_RAt` converts).
  Decision 5's move of the `bootGo` ties into `cfgOk` would edit those contract definitions, which the cores take as they
  are, so `bootContract` stays a conjunct through M2. (2) `startKV`: no mismatch. `restartKV kv [] = ⟨kvModel kv [],
  kv.ch0, crevOf kv []⟩` equals `bootKVOf false` under `kvMember`'s `log0 = [[], []]` and `ch0 = alarmChain false false
  false` (a lemma is needed for the stopped case at `A' = []`, not definitional).
  **The mismatch**: `specOne`'s post cannot come from `wp_proofRG` at `(solo, stopped)`. (a) `MemberDir.srvLeaseRun` holds
  `leaseTTLRowR srv γ.vs`, whose `nodeStartedFresh` (raft `InvNodeRule`: `nodeBoot` and `nodeStartTag n γ true`) is a
  first start's. A restarted node is `RestartNode`'s, and `specRAt`'s post has no such row. So the row is false of Go's
  restart, not just unproved. (b) The post's `mvcc.api.mvccLeases E.γ = γl` (with `lease.lessorFresh γl` in the pre):
  `wp_proofRG` takes `lease.NewLessor.spec` (its own name), not `.specAt`. That is a proof edit inside the 3305-line
  core (switch `h24` to `specAt`, which covers the recovered `recs`, and carry `γl` to the post), not a prelude.
  Proposed: `srvLeaseRun`'s `leaseTTLRowR` only at a first start (e.g. `⌜ds.isFresh⌝ → leaseTTLRowR srv vs`, or
  `srvLeaseRun` taking `ds`), a statement change for the coordinator; (b) as proof work in `wp_proofRG`. Also: the
  `(solo, fresh)` arm should come from `wp_proofGAtA` (`srvBuiltG`, loop at `rnWalTokL` = `rnWalTokLM false`), not
  `wp_proofGAtA_keeps` (`srvBuiltGK`, keep mode). Rebuild budget (step 0): `Spec/…/NewServer.lean` 1630 modules (286k
  lines); `MemberDir.lean` 2 modules.
- **M2c (2026-12-06, agent OS-M2c): task 1 built green, task 2 RED (one error, unfixed: budget).**
  Task 1 (commit `5c02b64ff5`, fk-lean2 e52e, target `NewServerOne`, green): decision (a), `MemberDir.srvLeaseRun … ds D'`
  has `leaseTTLRowR srv vs` only at `.fresh _` (`True` otherwise); `specOne` passes `ds`; `MemberDir.restartKV_nil`
  (`restartKV kv [] = bootKVOf false` from `log0 = [[], []]` and `ch0 = alarmChain false false false`).
  Task 2 (commit `3617bc3391`, WIP): decision (b). `NewServer.specRAt` (NewServerRAt, defs) takes `(γl : GName)` after `M`,
  `"Hlslot" ∷ (ghostMapAuth γl ½ ∅ ∗ lease.lessorSlot γl)` first in the pre, and `∧ mvcc.api.mvccLeases E.γ = γl` last in
  the post's pure conjunct; `wp_proofRG` (and `wp_proofRAt`/`wp_proofR`) take `lease.NewLessor.specAt`, pass `γl`, frame
  `Hlslot`, and prove the post with `Hγl`; `specR_of_RAt` and `wp_proofC` allocate the slot (`lessorSlot_alloc`) and drop
  the new conjunct; Link regenerated (`etcdserver_NewServer+R`/`+RAt` take `lease_NewLessor+At`). `specR`'s text unchanged.
  **Build red** (targets server `Link`, `NewServerCrash`): `NewServerRAt.lean:479:19`, `iintro %srv %err Hpost`: the
  goal is `▷ (…)`. Fix: `inext` before that `iintro` (as `wp_proofC` does). `NewServerR`/`NewServerCrash` not reached
  yet (they import `NewServerRAt`); wp_proofC's same post code already has its `inext`.
  Next: that fix and a rebuild of the same targets; then task 3 (M2 steps 0–1) and step 2 as planned above.
- **M2d (2026-12-06, agent OS-M2d): steps 0-1 committed (`761f5c5f3f`), build launched** (fk-lean2, seed e52e, the 45
  `--leaves` of `Spec/…/NewServer.lean` + `NewServerArm.lean`; result: see the next entry). Step 0: plan's `wp_NewServerG`
  did not exist, so today's `NewServer.spec` is **renamed** `NewServer.specOff` (same text; the generated Link needs a
  spec name), its proof `NewServer.wp_proofOff : ∀ cmp, NewServer.specG false cmp`, `newServerMode.wp_proof` takes `∀ cmp,
  NewServer.specG false cmp`; lists: `etcdserver_NewServer+Off` (server, common `@`); Links regenerated. Step 1:
  `NewServer.specCase κ ds on cmp` (specOne's body) and `NewServer.spec := ∀ κ ds on cmp, specCase …` in
  `Spec/…/NewServer.lean` (imports `MemberDir`); `NewServerOne.lean` deleted; `NewServerArm.lean` (defs): `dsProved` (a
  match: `(solo, fresh|stopped)` True), `abbrev NewServer.arm.law := specCase`. Tier check ok. No trust/premise/statement
  change. **Step 2 not written** (budget). What it needs, found: (1) post, `(solo, fresh)`: `srvBuiltG ∗ srvBuildGap` ⊢
  `isServerBuiltM` (`isServerBuilt_of_gapM`, StartOn) ⊢ `srvBuiltRC`: `isServerBuiltM_C` (AuthCompRows) only frames its
  `srvStop.slot`, but the slot's `∃ cfg γk` loses `γk`, so a slot-free copy `isServerBuiltM_RC` (its proof less `iframe
  Hsk`) is needed (a lemma in the proof file or AuthCompRows); its `hC : E.authMode = C.mode` from `E.authOn = on`
  (`AEnv.authOn := authMode.isOn`) and `on → authMode = .on γa`; then `MemberDir.srvBuiltS … []` is it at `startKV on kv [] =
  bootKVOf on` (definitional), `at₀ = 0`, `LW = rnWalTokLM false … = rnWalTokL` (`bif`). (2) `srvLeaseRun … (.fresh _) ∅`:
  `recs = ls = []`, `lease.srvInv` is `srvInvAt … (∅,∅,∅)` (sealed: `lease.srvInv` unfold needs `import all` of LeaseApi, or
  a law `srvInv_iff_at` there), with `recMap [] = ∅`, `recTTLs mt [] = ∅` to check. (3) pre: `wal.bootRes_intro` (WalApi)
  from `memberAreasFresh cfg.DataDir'` and `cfgOk`'s WAL tie; `raft.nodeStartAt_boot_iff`, `snap.dirFresh_elim` (γd),
  `srvReqIds_elim` (gives `ρ.ids.pfx`; `Φs := fun _ _ _ _ => srvFloorFact E₀`-style choice for `Φs ρ.ids.pfx = srvFloorFact
  E₀`), `lease.lessorFresh_elim`, `auth.namesFresh_on_iff`/`_off`, `rafthttp.memberNet_elim` (netHttpOk, `γn.N/dir`,
  `netDirOk`, `rafthttp.bootCfg`). (4) Link (step 3): `etc/gen-link.py` emits `theorem r : spec := wp_proof args` with
  instance binders only (SEM_PREMISES), no ordinary hypothesis; so `hU` needs the plan's hand-written linking module.
  **Build result (fk-lean2, commit `a889cd0c9a`, 44 targets; the 45th, `notes.axiom-review.c-i1-swap.SwapRev`, is no
  Lake target): RED, one module.** Only `NewServerArm` failed: `NewServerArm.lean:25:39`, `:25:55`, `:33:59` "failed to
  synthesize instance" (the `SrvCustody GF` binders of `dsProved` and `dsProved_solo_*`, declared outside the `section law`
  variables; `SrvCustody` needs the section's instances). Fix, not applied: move `dsProved` and its two lemmas inside
  the `section law` variables. Lake listed no other failed target, so the spec edit (`specOff`, `specCase`, `spec`), the
  `wp_proofOff` rename, `newServerMode` and both Links built. Written and unverified: nothing else. Not written: step 2's
  proof file, steps 3-5.
- **M2e (2026-12-06, agent OS-M2e): step 2 built green** (fk-lean2, seed e52e, commit `6871eb9815`, target
  `NewServerOneProof`; stages 1-3 each built). New proof-tier module `Proof/…/etcdserver/NewServerOneProof.lean`:
  `NewServer.wp_proof (hF : ∀ on cmp, NewServer.specGAtA on cmp) (hR : NewServer.specRAt) (κ ds on cmp) (hU : ¬ dsProved
  κ ds → NewServer.arm.law κ ds on cmp) : NewServer.specCase κ ds on cmp`. **Shape choice**: the cores enter as their
  specs (`hF`, `hR`; as `specR_of_RAt` takes `specRAt`), not as the union of their ~135 Go callees, so the module imports
  defs only (tier `proof`, tier check ok) and the Link passes `wp_proofGAtA …`/`wp_proofRG …`. Cases: `wp_proof_fresh`
  (`(solo, fresh)`, from `hF`), `wp_proof_stopped` (`(solo, stopped)`, from `hR`, `startKV_false` from `restartKV_nil`),
  `wp_proof_gated` (`(gen, stopped)`: `srvMemberDir_gen_stopped`, `False`; the other three: `hU`). Lemmas there: the
  bundles' cases as entailments (`envOk_elim`, `kvMember_elim`, `bootContract_fresh/_stopped`, `srvMemberDir_solo_*`,
  `namesFresh_ite`, `srvServed_off`, `srvLeaseRun_fresh/_stopped`, `srvDirRun_solo`, `srvDirErr_solo`), `srvBuiltR_S`,
  `srvBuiltG_S`, and `isServerBuiltM_RC` (`isServerBuiltM_C` less the slot: a copy of its proof, kept in the proof file
  because adding it to `AuthCompRows` rebuilds its ~2000-module cone; M5 can move it there and derive `_C` from it).
  `import all` of etcdserver's `LeaseApi` (same package) to unfold `lease.srvInv` to `srvInvAt` at the empty recovery.
  Note: the spec's `"#Henv"`, `"#Hcfg"`, `"#Hboot"` have no `Persistent` instance (`iNamed` refuses them); the proof
  destructures them by `icases` (`envOk`/`cfgOk`/`bootContract` instances would let `iNamed` work; not added).
  No trust/premise/statement change. **Left**: step 3 (a hand-written linking module, listed in `etc/tier-linking.txt`,
  that applies `NewServer.wp_proof (wp_proofGAtA …) (wp_proofRG …)` and gives solo users `hU` vacuously; gen-link
  cannot emit `hU`), step 4 (`wp_proofC` deleted, its `sorry`s out of `etc/tcb-baseline.txt`), step 5 (checks).
- **M2f (2026-12-06, agent OS-M2f): M2 done, steps 3-5, full build green** (fk-lean2, seed e52e, commit
  `49cf9c96f8`, 73937 jobs). Step 3: `Proof/…/etcdserver/NewServerOneLinked.lean` (linking by its name `*Linked`,
  so not listed in `etc/tier-linking.txt`): `wp_NewServerOne κ ds on cmp hU : NewServer.specCase κ ds on cmp`
  (`NewServer.wp_proof wp_NewServerGAtA wp_NewServerRAt`, the general form over the gated law), and
  `wp_NewServerSoloFresh ctxs on cmp` / `wp_NewServerSoloStopped w on cmp` (`hU` vacuous by `dsProved_solo_*`, no
  hypothesis). Not a `proof_roots` root (not `Link`/`Results`): its results rest exactly on the cores' linked results,
  which are roots; they become exported results when M4 moves the users onto them. Step 4: `NewServerCrash.lean`
  (`wp_proofC`) deleted; every lemma it used has other users. `etc/tcb-report.py --check`: **matches the baseline
  unchanged** (309 axioms, 0 sorries, 62 opaques): `wp_proofC` was unlinked, so its two `sorry`s were never in
  `etc/tcb-baseline.txt`; no `--update`. Step 5: tier check ok (202 known), `api-check etc/api/raft.txt` ok.
  **Next: M3** (on B4's branch): the crash line onto the triple. It applies `wp_NewServerOne` at `(gen, fresh |
  crashed)` (and `(solo, crashed)` if used), proving `hU`'s `NewServer.arm.law` there in place of theorem A's `hNS`
  and the `specC` route. B4-R's R3/R5 restatements become edits to `srvMemberDir`'s `gen` cases, and task A becomes
  the proof of `arm.law (gen, fresh)`. Still pending from the M2 decision: the `Persistent` instances for
  `#Henv`/`#Hcfg`/`#Hboot` (next `MemberDir` edit). Docstrings that still mention `wp_proofC` (`NewServerArm`, the
  `specC` spec) go at M5.
- Open checks, before M2: §1.5.
- **Modes** (§Modes, 2026-12-04, for Upamanyu's #50 7420414025): none of `on`/`cmp`/`m` is cheap to remove now (`on`:
  no-mode N3–N5 in progress; `m`'s `mono`: #89; `cmp`: 3–5 weeks, no owner). The triple binds none of them: they are read
  off the cluster names, `srvModeOk` becomes `srvScopeOk ds γ ρ`, and `Haf`/`Hbuq` stay out (#89's approval).

## 1. The single triple

### 1.1 The data directory's state and custody (etcdserver, new defs module `MemberDir.lean`)

```lean
/-- The image's witnesses (today's binders of `specR`/`specC`): its writer's names `ρo`, raft's durable state `S`,
the WAL's records `σ`, the consistent index `i`, the applied log `A`, the backend's data `D`, the membership `mb`,
the storage registry `M`. -/
structure DirImage where (ρo : ReqNames) (S : RaftState) (σ : StorContents) (i : w64) (A : List EntryModel)
  (D : backend.Data) (mb : Membership) (M : GMap Loc MemStorNamesRec)

inductive DirState | fresh | stopped (w : DirImage) | crashed (w : DirImage)

/-- Who holds the member's data directory during the call: the caller (`solo`: the directory is the call's,
nothing crashes it), or the generation's keep slot (`gen`: `srvKeepInv` at the generation `L`, its phase's name
`γph`, its crashed side's token name `γt` and its key `kr`; the backend's keeps are the fixed definitions
`KeepB`/`KeepBc` of K-1, never binders). -/
inductive SrvCustody (GF) | solo | gen (L : GooseLocalGS GF) (γph γt : GName) (kr : SrvKeepKey GF)

/-- The member's data directory `dd` in state `ds`, held per `κ` (sealed; §2.1 gives the body). -/
@[no_expose] def srvMemberDir (κ : SrvCustody GF) (γ : SrvRaft) (ρ : ReqNames) (id : w64) (dd : GoString)
  (ds : DirState) : IProp GF
/-- What the directory is after a successful call (`solo`: `emp`, since the directory is inside the server,
`srvStop.keep`; `gen`: the slot's phase half at `.restart true true` and `srvKeepRowF γ id dd γrn`). -/
@[no_expose] def srvDirRun (κ) (γ id dd) (γrn : RNNames GF) : IProp GF
/-- After an error (`solo`: `emp`; `gen`: `∃ ph, srvKeepPh γph ½ ph`). -/
@[no_expose] def srvDirErr (κ) (γ id dd) : IProp GF
def SrvCustody.keeps : SrvCustody GF → Bool | .solo => false | .gen .. => true
/-- The start point a successful call reaches: a first start's empty applied log and data; an image's own, or
(R3-34 S2) the revived `.snap.db`'s longer committed log. -/
def dsStart : DirState → List EntryModel → backend.Data → Prop
  | .fresh, A', D' => A' = [] ∧ D' = ∅
  | .stopped w, A', D' | .crashed w, A', D' => (A', D') = (w.A, w.D) ∨ (w.A <+: A' ∧ w.A.length < A'.length)
/-- The modes proved so far (scope; widening deletes a case): an image restarts with auth off, without compaction. -/
def srvModeOk : DirState → Bool → Bool → Prop | .fresh, _, _ => True | _, on, cmp => on = false ∧ cmp = false
```

### 1.2 The triple (`Spec/go_etcd_io/etcd/server/v3/etcdserver/NewServer.lean`, replacing every variant)

```lean
abbrev NewServer.spec : Prop :=
  ∀ (κ : SrvCustody GF) (ds : DirState) (on cmp : Bool)
    (cfg : config.ServerConfig) (U : BootURLs) (γ : SrvRaft) (id : w64) (ρ : ReqNames) (E₀ : apply.AEnv GF)
    (N : Nat) (γn : NetNames GF) (dir : w64 → List GoString) (m : lease.Mode) (γl : GName) (γa : auth.AuthNames)
    (R : IProp GF),
  srvModeOk ds on cmp →
  letI : MemStorReg GF := ⟨γ.reg⟩
  {{ "#Henv"  ∷ srvEnvOk ∗                                   -- the environment (§2.9)
     "#Hcfg"  ∷ srvCfgOk cfg U γ id dir on cmp m N ∗         -- the configuration's well-formedness (§3)
     "Htok"   ∷ threadTok ∗
     "Hdir"   ∷ srvMemberDir κ γ ρ id cfg.DataDir' ds ∗     -- the data directory: WAL area, backend, snapshot
                                                             --   directory, raft's durable state (§2.1)
     "#Hsrl"  ∷ srvRaftLogInv ρ.rd.raft ∗                    -- raft: the server's raft log invariant (§2.2)
     "Hids"   ∷ srvReqIds ρ E₀ id ∗                          -- the request-id machinery (§2.3)
     "Hkv"    ∷ srvKVMember on ρ E₀ ∗                        -- the KV and apply state (§2.4)
     "Hlease" ∷ lease.lessorFresh γl ∗                       -- the lessor's name (§2.5)
     "Hauth"  ∷ auth.namesFresh on γa ∗                      -- the auth names (§2.6)
     "Hnet"   ∷ rafthttp.memberNet γn γ id dir R ∗ R }}      -- the network; R its lent frame (§2.7)
    (App (Val (@! NewServer)) (Val #cfg))
  {{ (srv : Loc) (err : GoInterface), RET (PairV #srv #err); R ∗ (
      (⌜srv = null ∧ err ≠ GoInterface.nil⌝ ∗ threadTok ∗ srvDirErr κ γ id cfg.DataDir') ∨
      ⌜err = GoInterface.nil⌝ ∗ threadTok ∗
        ∃ (γA : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (γrn : RNNames GF)
          (b : GoInterface) (γk : GName) (τ : SrvTr GF) (at₀ : w64) (A' : List EntryModel) (D' : backend.Data),
          ⌜envAgree E E₀ ∧ E.authOn = on ∧ (on = true → E.authMode = .on γa) ∧
            mvcc.api.mvccLeases E.γ = γl ∧ dsStart ds A' D'⌝ ∗
          srvBuiltS on γa srv γA ci TM E ρ γn γk γrn b at₀ A' N (rnWalTokLM κ.keeps γrn (srvRAddr srv)) ∗
          srvServed srv E cfg on ∗                       -- serve stock, watch, serve-built, SV, monitors, ready
                                                         --   closer, ClientCertAuth cell, auth store when on
          rafthttp.memberNetUp γn srv id τ ∗             -- srvNetMember, srvTrTok, the httpProcSlots serve rows
          srvLeaseRun on srv E m γ.vs D' ∗               -- lease.srvInvAt at D''s `lease` bucket, leaseTTLRowR
          srvStop.keep srv cfg E γrn γk ∗
          srvDirRun κ γ id cfg.DataDir' γrn) }}
```
- `srvBuiltS` (etcdserver, `BuiltRestart.lean`'s neighbour): `srvBuiltRC (authC on γa) srv γA ci TM E ρ ρ.rd (srvErM
  on ρ E₀ 0 0 (startKV on ρ.rd.kv A') id (srvTrKey γn γk) (srvTrStopK γk)) γrn b 0 at₀ 0 (startKV on ρ.rd.kv A') N LW`,
  with `startKV on kv [] = bootKVOf on` and `startKV false kv A' = restartKV kv A'` for `A' ≠ []`. Check whether
  `restartKV kv [] = bootKVOf false` makes it one equation. The first start reaches it through
  `isServerBuiltM_C`/`srvBuiltRestartR_first` (one way, proved), and `srvBuildGap` is inside it
  (`rnSnapOnceR`). `EtcdServer.Start.spec` already takes this form (`isServerBuiltC … (rnWalTokLM K …)`), so the
  post feeds `Start` at `K := κ.keeps` unchanged.
- `srvServed`, `srvLeaseRun`, `rafthttp.memberNetUp` are bundles of today's post rows (sealed, with elimination
  laws for `Start`, `Serve`, `RaftHandler`, `http.Serve`). `srvLeaseRun` at a first start: `D' = ∅`, so the
  history is empty (`lease.srvInvAt_first`).
- The frame `R`: `bootstrapContractF R` (restartN's first boots, `bootstrap.specUnserved`: the other members'
  unserved peer addresses). `bootstrap`'s contract leaves the precondition, because the proof takes `bootstrap`'s
  specs as callees and the crash contract is already proved from code (`bootstrapCrashContract_of_core`). So `R`
  is now the network's: `rafthttp.memberNet … R` says what `bootstrap` may read of it. Open: whether it folds
  into `memberNet` (§1.5).
- **To fold into `rafthttp.memberNet` at the migration** (deferred there so they're not added twice): `peerAddrsOk γn
  := □ ∀ id h, ⌜"http://" ++ h ∈ γn.dir id⌝ -∗ http.httpProtoAt h (raftProto (netRh γn))`, every listed member's peer
  URL answers the peer protocol (#89 T5, worker fd2397cc; agreed 2026-12-05, #89 7440654482). Until then
  `RenewHTTP.wp_proof` stays an axiom and `TimeToLiveHTTP`'s follower arm is unwired.
  **When `rafthttp.memberNet` lands, `leasehttp.RenewHTTP` follows** (branch `renewhttp-at/2026-12-05`, worker
  fd2397cc; #89 7441220939, coordinator-E 7441115605):
  - `RenewHTTP.spec` takes its URL's host protocol: `∃ host P, url = urlOf host "/leases"`, `leaseProtoOk P`,
    `httpProtoAt host P` and `transport.peerRtOk rt`;
  - it is proved over `ClientDo`, retiring the axiom `RenewHTTP.wp_proof` and closing F3 (`notes/audit.md`);
  - `LeaseRenew` and `PromoteMember` discharge the host fact through `peerAddrsOk` (`srvPeerRt` already gives
    `peerRtOk`);
  - `TimeToLiveHTTP`, proved at the host's protocol on `t5b/2026-12-05`, gets the same discharge in
    `leaseTimeToLive`'s follower arm.
  The server side is ready on `t5b/2026-12-05` (`transport.peerRtOk` in `bootOk`/`srvPeerRt`; `NewRoundTripper`'s
  post holds of every network), so the migration only adds `peerAddrsOk` at the members' URLs.

### 1.3 Each current use as an instance

| Today | Instance | How |
|---|---|---|
| `specGAtA on cmp` (proved, `wp_proofGAtA`) | `κ = solo`, `ds = fresh` | `srvMemberDir solo … fresh` is `wal.bootRes cfg ∗ nodeBoot ∗ raftState init ∗ nodeVacant ∗ γd's empty map ∗ memStorRegAuth ∅` (§2.1). The other rows are the bundles of §2. The post's `srvBuiltS` comes from `srvBuiltG` (`isServerBuiltM_C`). `srvDirRun solo = emp` |
| `specGAt`, `specG`, `spec`, `specAt`, `specAtA`, `specM` | the same instance | `γa`, `γl` come from `auth.namesFresh_alloc`/`lease.lessorFresh_alloc` at the caller, and `on`/`cmp` are instantiated. The names are deleted (M5); users call `NewServer.spec` |
| `specR` (proved, `wp_proofRG`) | `solo`, `stopped w` | `srvMemberDir solo … (stopped w)` is `restartNames w.ρo ρ ∗ srvDiskImageAt γ w.ρo id dd …`. `bootstrapRestartContract` becomes a callee (`bootstrap.specRestart`) |
| `specRAt` | none | an internal lemma of the restart core |
| `specC` (`sorry` in `wp_proofC`, not linked) | `solo`, `crashed w` | `srvCrashImageAt` and the crash-only facts (`M = ∅`, G7 `i < σ.b → D ≠ ∅`) are inside the dir predicate. Its post tokens (`nodeCrashTok`, `srvSnapKeep`) are dropped: a crash-aware user takes `gen`. The `sorry` becomes `arm.law (solo, crashed)` |
| `specG_dist` (theorem since #84 S4) | `solo`, `fresh` | `authNamesFreshD` is `auth.namesFresh` (`authNamesFreshD_iff_srv`). The `π` binder is unused. `NewServer_dist.wp_proof` is deleted and `AdequacyMember` applies `NewServer.spec` |
| `crashAware_dist.law ds on cmp KeepB KeepBc` (theorem A's `hNS`) | `gen L γph γt kr`, `fresh` or `crashed w` | `srvMemberDir (gen …) fresh` is the law's fresh `Pre` (`kr = srvKeyF ρ ∗ wal.bootResK ∗ nodeVacantA ∗ srvKeepInv … ∗ srvKeepPh ½ (.first false false false)`). The crashed case is its crash `Pre` (`srvCrashImageRest`, later B4-R's keep form). `srvDirRun` is the law's `Ok` and `srvDirErr` its `Err`. `rnWalTokLM true` is the keep-mode loop |
| `specG_distK`, `specC_dist`, `specArmF/C(_dist)(K)`, `specCanon(_dist)` | none | drafts, deleted. Their corollaries (`specCanon_GAtA`, …) are not needed |
| keep-mode `K` (G2's `srvBuiltGK`, `memberUpLK K`) | `K = κ.keeps` | one parameter, read off the custody |

**The keep slot in the post.** At `gen`, the keeps (`srvDurKeep`, `srvWalKeep`, `srvSnapKeepK`, the spine,
`KeepB`) are **in the slot**, at phase `.restart true true`. The post states only the phase half and the pure ties
`srvKeepRowF`, as the law does today. At `solo` the run owns the directory and `srvStop.keep` returns the stopped
image. CS-1's "keeps always in the success post" is dropped. It made every solo user carry and drop crash
tokens, and the slot is where the crash handler finds them (P4-2, P4-4).

### 1.4 The one proof

`NewServer.wp_proof (κ ds on cmp) (hU : ¬ dsProved κ ds → NewServer.arm.law κ ds on cmp) : NewServer.spec`'s
instance at `κ ds on cmp`. `dsProved κ ds := κ = solo ∧ ¬ ds.isCrashed`. `arm.law` is the triple at that instance,
an `abbrev … : Prop` in a defs module ("a proof takes a linked lemma as a law"). This is CS-1's `hC` pattern
widened. The cases:
- `(solo, fresh)`: `wp_proofGAtA_keeps` (its keep row dropped), after unbundling §2's predicates (one
  `*_elim` per bundle at the top). Proof edits: the prelude only.
- `(solo, stopped)`: `wp_proofRG`, with the same prelude.
- `(solo, crashed)`: gated. `wp_proofC`'s window `sorry` (`i < σ.b`, `i < bootLen`, `σ.commit < i`) leaves the
  file. Its discharge is T10/T4's window work.
- `(gen, fresh)`: gated. This is task A, the crash-aware first `NewServer` (2.5-4.5k lines, B4 §4).
- `(gen, crashed)`: gated. This is B4-R plus the restart's crash-aware core.
Users at `solo` pass `hU` by `absurd`. Theorem A (`EtcdBootCOff`) takes `arm.law (gen, _)` in place of
`crashAware_dist.law`, unchanged in substance. When a gated arm is proved, its law's `_holds` goes into the Link and
the gate shrinks. The text does not change.

### 1.5 Open checks (before M2)

1. `startKV`: one definition or two cases (`restartKV kv [] = bootKVOf false`?).
2. `R`: fold into `rafthttp.memberNet` (needs `bootstrap.specUnserved`'s resource read off the network
   predicate) or keep it as an explicit frame.
3. `srvModeOk`'s crashed and stopped cases: theorem A's class is exactly auth off and `.none`. Keep it a scope premise.
4. `authRecordsFit` stays unconditional in `srvEnvOk` (CS-3: `NewAuthStore`'s axiom needs it at either mode).
   The five opaque `Prop`s keep their separate retirement plan.
5. #87's dead-decls report (94365971): rows of `NewServer` the proof never uses are dropped from the bundles
   before M1 freezes them.

## 2. The subsystem predicates

Each predicate is `@[no_expose]` in its owner's API module. `NewServer`'s proof and the producers `import all`.
Every client goes through the listed laws ("A client does not unfold the spec's definitions").

### 2.1 The data directory: `srvMemberDir κ γ ρ id dd ds` (etcdserver, `MemberDir.lean`, new)

| `(κ, ds)` | Body (today's pieces) |
|---|---|
| `solo, fresh` | `memberAreasFresh dd` (storage; `wal.bootRes`'s rows less its directory tie, which moves to `srvCfgOk`) `∗ raft.nodeStartAt γ.cl id (.boot ctxs)` `∗ snap.dirFresh γ id` `∗ memStorRegAuth ∅` |
| `solo, stopped w` | `⌜restartNames w.ρo ρ⌝ ∗ srvDiskImageAt γ w.ρo id dd w.S w.σ w.i w.A w.D w.mb w.M` |
| `solo, crashed w` | `⌜restartNames w.ρo ρ ∧ w.M = ∅ ∧ (w.i < w.σ.b → w.D ≠ ∅)⌝ ∗ srvCrashImageAt γ w.ρo id dd …` |
| `gen …, fresh` | `⌜kr = srvKeyF ρ⌝ ∗ wal.bootResK ∗ (∃ x, nodeVacantA γ.cl id x) ∗ srvKeepInv γ id dd γd init KeepB KeepBc kr γph γt L ∗ srvKeepPh γph ½ (.first false false false)` (the law's `Pre`) |
| `gen …, crashed w` | the law's crash `Pre` (`srvCrashImageRest`), and after B4-R, `srvCrashImageAtK`'s rest with the slot at `.restart false false` holding B4-R §3.2's rows |

- `raft.nodeStartAt cl id st` is new in raft's API (`InvNode`, sealed): `.boot ctxs ↦ nodeBoot cl srvClusterN vs
  ctxs id ∗ raftState cl id init ∗ nodeVacant cl id`, `.restart S ↦ raftState cl id S ∗ nodeVacant cl id`.
  Laws: `_boot_alloc` (inside `cluster_alloc`), `_restart_of_dur` (from `rnDurK_crash`/the stop), and `_arm`
  (`nodeVacant_arm` behind it). The images' `raftState ∗ nodeVacant` rows are rewritten over it.
- `snap.dirFresh γ id := ∃ γd, ⌜γ.snapLoc id = some γd⌝ ∗ ghostMapAuth γd 1 ∅` (snap's API, beside `snapDirKeep`).
  It replaces `Hsloc`, `Hsdir` and the binder `γd`.
- `wal.bootRes` also carries `cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir'`. That tie moves to `srvCfgOk`
  (§3), and the directory holds `memberAreasFresh`.
- **Laws** (users): `srvMemberDir_fresh_intro` (etcdstart's `newServerMode`, `BootDist`, `MemberNames`, restartN's
  first boots: from `srvClusterBoot_alloc`'s member share and `walAreasFresh_boot`); `_stopped_intro` (restartN,
  restart1 `BuildServer`: from `srvStop`'s stopped image); `_crashed_intro` (the crash laws' `memberRestart`);
  `_gen_alloc : srvMemberDir solo γ ρ id dd ds ∗ … ==∗ ∃ γph γt, srvMemberDir (gen L γph γt kr) … ds ∗ token γt ∗ …`
  (`MemberSlotAlloc`'s `srvKeepRestart_alloc` and the first allocation, moved here); `srvDirRun`/`srvDirErr`'s
  elimination for the crash handler (`memberGen_crash`, theorem A).
- **Replaces** `Hwdf`, `Hnboot` (`nodeBoot`, `raftState`, `nodeVacant`), `Hsloc`, `Hsdir` (raw `ghostMapAuth γd`),
  `Hrauth`, `Himg`, the image facts among the premises (`M = ∅`, G7, `restartNames`), and the crash law's three
  `Pre` lambdas.

#### 2.1a The backend in the crash-aware first start (B4-S25's finding)

The finding: the crash-mode open needs `KB D D` at the opened data. With `KB = srvKB`, that is `bkImgAny`. A first
start's data is empty or meta-only until `NewServer`'s constructors commit the rest buckets, after `wal.Create`
(`bkImgAny_not_fresh`, proved). So `.first _ _ true` with `KeepB` at `srvKB` cannot be established.

- **(b) does not avoid the problem.** Keeping the open backend's crash record in the `e = false` row means the
  record still lives in `cmtInvKc` at *some* payload `KB`, and `KB D D` must hold of the empty data at the open.
  It needs a non-`srvKB` payload exactly as (a) does, and it adds a phase flip the slot must track.
- **(a) with a flag** needs a certificate for the flip's commit, a server-level one that does not exist. The flag's
  only job would be to tie "pre-image" to "no WAL snapshot past the boot".
- **Recommended (a′): `srvKBF k Dl Dn := srvKB k Dl Dn ∨ (bkPreImage Dl ∧ bkPreImage Dn)`, with no flag.**
  `bkPreImage D := D = ∅ ∨ D = {meta ↦ ∅}` (the meta-only file `CreateMetaBucket` leaves, consistent index 0).
  The data directory's crashed case gains the honest pre-image row: `i = 0` with the backend pre-image, in place of
  `mvccImage`/`imageRestAt`. This is Go's actual state after a crash between `wal.Create` and the first image commit.
  Go then restarts with `haveWAL` and an existing `db` at index 0, and replays from the WAL. The tie that a flag
  would carry is already in the image: `snapRowB2 γ dd σ i γd c` orders the WAL's snapshot against the backend's
  index, so a pre-image (`i = 0`) has no snapshot above it. Check that `snapRowB2` at `i = 0` gives `σ.b ≤
  bootLen`. If it does not, that row is the place to add it, not a flag. `kbStep.law` gains the pre-image to image
  step, which any commit of the rest buckets makes, and that needs no certificate.
- Effects: K-1's `KeepB`/`KeepBc` are defined at `srvKBF`. The restart's crash contract and B4-R's §3.1
  (`bkImgRow`) admit the pre-image `D`, a new case of `bootstrapCrashContract`. Check against `bootstrap`'s Go for
  a meta-only existing `db` with a WAL (`beExist` true, `ci = 0`): it should be the `.kept` case at `i = 0` with
  `bootLen ≤ i` false, so it is CS-26's case (2)/(3) territory. **This is the one place (a′) can fail; check it
  first, R1-sized (0.5).**
- Also check `.restart true true` at `NewServer`'s return: if the constructors' commit is not yet durable when
  `NewServer` returns (batch timer, no `ForceCommit`), the post's `KeepB` needs `srvKBF` there too. Under (a′)
  it has it.
- **The triple's text is unaffected.** Only `srvMemberDir`'s `crashed` body, `KeepB`'s payload and the crash
  contract's cases change. This is why the custody and the state are predicate parameters and not arms.

### 2.2 Raft's log: `srvRaftLogInv ρ.rd.raft` (etcdserver, `SrvRaftLog.lean`, unchanged)

It is already one persistent predicate of the server's raft wrapper. The names' well-formedness premises it needs
(`ρ.rd.raft = ⟨γ, [], 0⟩`, `γ.rule = srvRule 0 γ.boot`, `γ.boot.length ≤ 2^60`) move into `srvReqIds`/`srvCfgOk`'s
name ties. Raft's node state is in the directory (§2.1, `raft.nodeStartAt`), since it is durable state.
Producer: `srvClusterBoot_alloc`.

### 2.3 The request-id machinery: `srvReqIds ρ E₀ id` (etcdserver, `InvReqIds.lean`, new)

```lean
@[no_expose] def srvReqIds (ρ : ReqNames) (E₀ : apply.AEnv GF) (id : w64) : IProp GF :=
  idutil.idMember ρ.ids E₀.γs.slog (idPfxOf (W16 (uint.Z id))) ∗       -- idutil's API
  srvPropMint ρ.rd.raft ρ.ids ∗ srvRdCtxInv ρ.rd.raft ρ.ids.issued      -- the server's request path
-- idutil (`pkg/idutil/Defs.lean`, sealed): the member's share of the cluster's claims
@[no_expose] def idutil.idMember (ids : IdNames) (key : GName) (pfx : w64) : IProp GF :=
  ⌜ids.pfx = pfx⌝ ∗ idClusterInv ids.issued ids.cnt ids.wn ids.fs ids.gen srvFloorFacts ∗ idPfxInv ids.gen pfx ∗
  idKeyFactAt ids.fs ids.key key ∗ idNoZero ids ∗ idShare ids ∗ idWaitTok ids
```
- `idWaitTok` is `pkg/wait`'s registry entry. If `wait` owns it, `idMember` takes it through `wait`'s API
  predicate. Today it is defined in `idutil/Defs.lean`, so it stays there unless `wait` exports it.
- The premise `Φs ρ.ids.pfx = srvFloorFact E₀` goes into the body (the claimers' facts at the member's prefix).
  `Φs` stops being a `NewServer` binder.
- **Laws**: `srvReqIds_intro` from `srvClusterBoot_alloc`'s per-member row and `srvMemberBoot_alloc`'s post
  (restated to return it). `srvReqIds_restart` takes the stopped incarnation's to the restarted one's under
  `restartNames` (today the callers rebuild `idShare`/`idWaitTok`, restartN). `idutil.idMember_split` is for
  `pkg/idutil`'s own `Generator` proofs (internal).
- **Replaces** `Hidc`, `Hpfxi`, `Hidk`, `HNZ0`, `Hpmint`, `Hrdctx`, `Hids`, `Hwtok` and the premises
  `ρ.ids.pfx = …`, `Φs … = …`.

### 2.4 KV and apply: `srvKVMember on ρ E₀` (etcdserver, `KVStoreApi.lean`)

```lean
@[no_expose] def srvKVMember (on : Bool) (ρ : ReqNames) (E₀ : apply.AEnv GF) : IProp GF :=
  ⌜ρ.rd.kv.c0 = 0 ∧ ρ.rd.kv.ch0 = apply.alarmChain on false false ∧ ρ.rd.kv.log0 = [[], []] ∧
    E₀.cmp = ρ.rd.kv.cmp ∧ E₀.Nx = srvApi.kvNx ρ.rd on⌝ ∗
  kvInvM on ρ.rd.raft ρ.rd.kv ∗                                  -- the cluster's KV invariant, persistent
  srvKVFresh ρ.rd E₀                                             -- this incarnation's fresh store names
@[no_expose] def srvKVFresh (γr : ReadNames) (E₀ : apply.AEnv GF) : IProp GF :=
  srvApi.newServerStoreFreshA E₀.γs ∗ ghostMapAuth γr.kv.cok 1 ∅ ∗ ghostMapAuth E₀.γrev 1 ∅ ∗ srvReadNamesFreshNK γr
```
- **Why the names are not allocated inside:** `kvInvM` (and so the cluster) is over `ρ.rd.kv` including `cok`, and
  the id facts over `E₀.γs.slog` (§2.3). Both are fixed before the call by the cluster's allocation. The principle
  allows a caller-named fresh state where the cluster needs the names. What changes is that callers allocate
  through `srvKVFresh_alloc : ⊢ |==> ∃ γs γrev cok …, srvKVFresh …` (one law, KV's), never four raw ghost maps.
- **Laws**: `srvKVMember_intro` (from `srvMemberBoot_alloc` and `srvKVFresh_alloc`); `_restart` (`kvInv_restartNames`
  at `ρo → ρ`); `kvCongr` facts for `Serve_dist` (exported pure).
- **Replaces** `Hkvs`, `Hcok`, `Hrev` (raw `ghostMapAuth`s), `Hrd`, `Hkvinv` and the premises `c0`, `ch0`, `log0`,
  `ρ.rd.kv.cmp = cmp`, `E₀.cmp`, `E₀.Nx`.

### 2.5 The lessor: `lease.lessorFresh γl` (lease, `LessorSlot.lean`)

`ghostMapAuth γl ½ ∅ ∗ lease.lessorSlot γl`, the precondition's `Hlslot`, named. Law: `lessorFresh_alloc` (the dist
start's per-member allocation and etcdstart). `newLessor_alloc_at` already consumes it inside. Replaces `Hlslot`.

### 2.6 The auth names: `auth.namesFresh on γa` (auth; moved from etcdserver's `AuthSrv.lean`)

`if on then srvAuthNamesFresh γa else True`. Laws: `namesFresh_alloc` (today's `srvAuthNamesFresh_alloc`);
`authNamesFreshD` becomes this (deleted). Replaces `Hγa`.

### 2.7 The network: `rafthttp.memberNet γn γ id dir R` (rafthttp, `TransportState.lean`)

`netHttpOk γn id ∗ ⌜γn.N = srvNet γ ∧ γn.dir = dir ∧ netDirOk dir ∧ rafthttp.bootCfg dir γ.vs⌝` (and `R`'s reading,
§1.5). Post: `rafthttp.memberNetUp γn srv id τ` (`srvNetMember`, `srvTrTok`, the `httpProcSlots` serve rows). Laws:
`netHttpOk_of_facts` (dist, exists), the in-process allocation (restartN, putget), `memberNetUp_elim` for
`RaftHandler`/`http.Serve`/`CutPeer`. Replaces `Hnet`, `Hγn`, `netDirOk`, `rafthttp.bootCfg`, `peerURLsDir`.

### 2.8 The WAL area

It sits inside the directory (§2.1: `memberAreasFresh`, B4's `walNoSaveF`/`dataKeepF` in the slot, the images'
WAL rows). It is not a separate conjunct, because Go's WAL lives under the data directory (`srvWalDirOf dd`) and
`srvCfgOk` forces the dedicated directory to be that one. Owner of the area predicates: storage (`WalAreaFresh.lean`,
B'-restated `walAreaFreshA`), wal (`walInv`, `walCrashTok`).

### 2.9 The environment: `srvEnvOk` (etcdserver, `InvBoot.lean`)

`isPkgInit etcdserver ∗ context.isClosedchanInit ∗ ⌜EtcdVerifyOff ∧ threadBound GF ≤ backend.rdPoolN ∧ receiptBound
GF ≤ 2^48 ∧ authRecordsFit ∧ apply.backendUnderQuota ∧ storage.diskOk⌝`. These are the logic's constants and the
deployment's environment assumptions, the same for every member and every call. The opaque `Prop`s among them are
retired by their own plan, which then edits only this definition. Replaces `Hpkg`, `Hcci`, `Hvoff`, `Haufit`,
`Hbuq`, `Hdisk` and two bound premises.

## 3. The configuration's well-formedness: `srvCfgOk cfg U γ id dir on cmp m N` (etcdserver, `CfgOk.lean`, new)

A persistent `IProp`: one predicate per package's configuration, which stay their owners' (`mvcc`, `v3rpc`,
`v3compactor`, `raftNode`, `rafthttp`, `lease`), and etcdserver's ties of the configuration to the deployment.

```lean
@[no_expose] def srvCfgOk (cfg) (U : BootURLs) (γ : SrvRaft) (id : w64) (dir) (on cmp : Bool) (m : lease.Mode)
    (N : Nat) : IProp GF :=
  -- the configuration's own fields (pure)
  ⌜bootCfgOk cfg ∧ bootCfgFresh cfg U ∧ mvcc.batchLimitOk cfg.CompactionBatchLimit' ∧ v3rpc.etcdMaxRequestBytesOk (uint.nat cfg.MaxRequestBytes') ∧
    v3rpc.maxTxnOpsOk (sint.Z cfg.MaxTxnOps') ∧ raftNode.bootCfg cfg ∧ storage.openMmapOk cfg ∧
    cfg.ForceNewCluster' = false ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' ∧
    (clusterNoSnap γ.cl → 2^48 ≤ uint.Z cfg.SnapshotCatchUpEntries') ∧
    (∃ p : Loc, p ≠ null ∧ cfg.ServerFeatureGate' = interface.mkOk (featureGate ptr) #p)⌝ ∗
  -- the modes (pure)
  ⌜v3compactor.bootCfg cfg.AutoCompactionMode' cfg.AutoCompactionRetention' cmp _ ∧ (cmp = true → on = false) ∧
    (on = true → cfg.AuthToken' = "simple" ∧ 0 < uint.Z cfg.TokenTTL' < 2^32) ∧ lease.bootCfg _ m on⌝ ∗
  -- the deployment's ties (pure): as `bootstrap`'s specs take them
  ⌜γ.vs = bootGo.ps U cfg.InitialClusterToken' ∧ γ.vs ≠ [] ∧ γ.vs.Nodup ∧ 0 ∉ γ.vs ∧ id ∈ γ.vs ∧
    srvBootLogOk γ.vs γ.boot ∧ γ.boot.length ≤ 2^60 ∧ γ.rule = srvRule 0 γ.boot ∧ id = bootGo.id cfg U ∧
    bootGo.idRaftOk cfg U ∧ peerURLsDir dir id U.peer ∧ etcdURLsFit U.peer ∧ etcdURLsFit U.client ∧
    (∀ f ∈ γ.vs, ((memBoot γ.boot).lookup f).map peerURLs = some (dir f))⌝ ∗
  -- the write budget (pure)
  ⌜receiptBound GF ≤ N + 1 ∧ N + 7 + bootWB ≤ backend.wbInit⌝ ∗
  -- read-only cells
  isFeatureGate cfg.ServerFeatureGate' ∗ featureIs cfg.ServerFeatureGate' "LeaseCheckpoint" false ∗
  zapLoggerOk cfg.Logger' ∗ bootCfgRO cfg U
```
- The first start's `bootCfgFresh cfg U` (`NewCluster`, no discovery, UTF-8 names, `DirFits`) is added
  unconditionally. Every deployment uses one configuration for a member's first start and its restarts
  (etcdstart's `memberCfg`, dist), and a restart with `haveWAL` takes the restart branch whatever `NewCluster`
  says (it only warns, `bootstrap.go:415-420`). Check that against `bootstrap`'s restart spec, which must then
  accept it. If it does not, the fact goes in `srvMemberDir`'s fresh case with `cfg U` as arguments.
- The `ForceNewCluster = false` and `DedicatedWALDir` ties are today the restart's only. For the fresh case they
  hold in every deployment (etcdstart, dist: `memberCfg`), so they are added. Check `wal.bootRes`'s
  `BootParts.lean:304` already forces the second.
- **Laws**: `srvCfgOk_intro` from the per-field facts (etcdstart's `memberCfg` lemmas, `BootDist`), and projections
  for the proof (internal). Replaces about 33 pure premises and `Hfg`, `Hlcp`, `Hzlg`, `Hcfgro`, `Hmmap`.

## 4. Migration (smallest risk first)

| Step | Content | Re-proves | Sessions |
|---|---|---|---|
| **M0** | spec-tier drafts: `MemberDir.lean` (`DirState`, `SrvCustody`, `dsStart`, `srvModeOk`), the bundles of §2/§3 as `def`s over today's pieces, `NewServer.specOne` (the §1.2 text) beside today's; compile; the #50 post (§5). (a′)'s Go check (§2.1a) | none | 0.5 |
| **M1** | the bundles sealed in their owners' modules, with their intro/alloc laws; `srvClusterBoot_alloc`/`srvMemberBoot_alloc` restated to return them; `raft.nodeStartAt` in raft's API (`etc/api/raft.txt`) | the two alloc lemmas' posts; images rewritten over `nodeStartAt` | 1.5 |
| **M2** | `NewServer.spec` := the §1.2 text; `wp_proof` by cases, solo arms from `wp_proofGAtA_keeps`/`wp_proofRG` behind an unbundling prelude, the rest the gated `arm.law`; `wp_proofC`'s `sorry` removed into the gate; `srvBuiltS` from `srvBuiltG` (`isServerBuiltM_C`) | the two cores' preludes and conclusions (about 100 lines each); `wp_proofC` | 1-1.5 |
| **M3** | the crash line onto it: theorem A and P3/P4 (`EtcdBootCOff`, `ClusterStartCC`, `MemberCrashBoot`, `MemberSlotAlloc`) take `arm.law (gen, _)` for `crashAware_dist.law`; delete `NewServerDistCanonical`/`NewServerCanonical`/`NewServerDistK`/`NewServerCDist`/`DataDir`'s draft corollaries. **Done on B4's branch** (worktree `/shared/etcd-grove-b4`) at a quiet point between its sessions, so that B4 rebases nothing | definitional; the `Pre` lambdas become `srvMemberDir`'s cases | 0.5 |
| **M4** | the users: etcdstart (`newServerMode` specF/specAt, `BuildServer` specR), dist (`MemberNames`, `BootDist`, `MainLogger`, `AdequacyMember`), restartN/restart1, auth (specM users), putget/k8s in process; each builds the bundles by the intro laws | about 20 proof files, mostly argument lists and allocation lines | 2-3 |
| **M5** | delete `specG/GAt/GAtA/spec/At/AtA/M/R/RAt/C/G_dist` and `NewServer_dist.wp_proof`; Link, `etc/link-lean-first-server.txt`; tcb collections' text only; `notes/decisions.md` entry superseding CS-1 | none | 0.5-1 |

Total **6-8 sessions**. No trust change in any step: no axiom, `sorry` (one fewer), opaque or premise added.
Top-level statements do not change, only the premises' packaging inside `NewServer`'s callers.

**Sequencing with B4-R and the crash-aware first `NewServer` (task A).** Both reshape exactly the `gen` cases'
bodies.
- **Until M2 lands** (about 3 sessions): B4/B4-R continue as they are. B4-R's R1 drafts (`P/CrashImageK.lean`)
  should land in etcdserver (`InvCrashImage.lean`), because `srvMemberDir` names them. Ask B4-R to put them there
  from R2 on.
- **From M2**: B4-R's R3 ("`srvCrashImageRest` shrunk") and R5 ("`hNS`'s crash arm restated") are edits to
  `srvMemberDir (gen …) (crashed w)`'s body. They need no spec edit and no axiom review. Task A is the theorem
  `arm.law (gen, fresh) _holds`, written against `NewServer.spec`'s text. No `specArmF_distK` and no new variant
  (coordinator-E's rule).
- **(a′)** (§2.1a) is decided before task A's backend work (B4 F0 at `e = true`). It changes K-1's `KeepB`
  definition and the crashed case, both inside the predicates.
- **What is not done twice:** the arms' text (CS-2/3's `specArmF/C` copies) is not ported; the keep rows are
  stated once (`srvDirRun`, `srvMemberDir`'s `gen` cases); the dist/in-process pair is gone (dist is the solo
  instance).
- Later, independent: `bootstrap`'s own specs (`spec`, `specRestart`, `specCrashContract`, `specUnserved`) fold to
  one over `DirState` the same way (1-2 sessions); `srvModeOk`'s widening (auth-on restart: Condition C) deletes a
  case.

### M0 (2026-12-05, agent OS-M0 of etcd-grove-03): STOPPED at the type-check against today's pieces, no Lean committed

Checked §1.1/§1.2/§2/§3's text against `lean` 9a0bef5920 before writing the drafts. Five places do not typecheck
against today's pieces in a way that needs a design decision (the brief's hard stop), so no draft module was
committed. M1 (or a re-scoped M0) decides these first:

1. **`SrvCustody.gen` cannot fix the backend keeps in etcdserver.** `KeepB`/`KeepBc` are dist's
   (`Proof/.../examples/etcd/dist/crash/BackendKeep.lean`, over `etcd_dist.atCtx L`, `srvDbName`, `osSharedInv`), and
   today's law takes them as parameters (`crashAware_dist.law … KbL KbcL`, P4-3). An etcdserver `MemberDir.lean` can
   name them only as fields of `gen` (`gen L γph γt kr KbL KbcL`, today's parameterization) or by moving `KeepB`'s
   pieces down into etcdserver. §1.1's "fixed definitions, never binders" picks neither.
2. **The `gen` cases need the file-system extension's instances.** `srvKeepInv` (`SrvKeep.lean`, section `keepDefs`)
   takes `[ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]`; today's `NewServer.spec*` contexts have none (the solo
   pieces carry their extension inside: `memberAreasFresh`'s `WalA.ext`). A `srvMemberDir` over all of `SrvCustody`
   puts those instances in the triple's context for every solo user (in-process putget/k8s/restartN included).
   Either the triple's context gains them (check every user has them) or `gen` packs its extension as `WalA` does.
3. **The `gen` bodies' pieces are in a dist spec file above `NewServer`.** `wal.bootResK`, `srvCrashImageRest`,
   `srvKeepRowF` are in `Spec/.../examples/etcd/dist/NewServerDistCanonical.lean`, which imports
   `Spec/.../etcdserver/NewServer.lean`: `MemberDir.lean` cannot import them (cycle) until they move down into
   etcdserver defs (a pure move, names unchanged: M1 or M3's first commit).
4. **`ctxs` is free in §2.1's `(solo, fresh)` body** (`raft.nodeStartAt γ.cl id (.boot ctxs)`), and §1.2 binds no
   `ctxs`. Today it is a binder tying `nodeBoot … ctxs id` to `bootstrapContractF R cfg U γ id ctxs N dir`, which §1.2
   drops from the precondition. Either `ctxs` is a function of the cluster (`γ.boot`'s conf-change contexts: a new
   field or definition) or it stays a binder of the triple.
5. **§3's `srvCfgOk` does not close over today's pieces.**
   - Its parameters lack `ρ`, but `v3compactor.bootCfg … cmp ρ.rd.kv.cret` and `lease.bootCfg ρ.rd.kv.lm m on` need it
     (§M.4's `srvCfgOk cfg U γ id dir ρ N` adds it: take M.4's list).
   - The deployment ties `bootGo.ps`, `bootGo.id`, `bootGo.idRaftOk` are etcdstart's
     (`examples/lib/etcdstart/BootRestart.lean`), not etcdserver's, and `peerURLs` does not exist. Today these ties are
     inside `bootstrapContractF`/`bootstrapRestartContract`. Dropping the contract from the precondition (§1.2) is
     M2's proof change (`bootstrap`'s specs as callees). Until then a draft triple must keep the contract (with `R`,
     `ctxs`, item 4) or state ties that do not exist yet.
   - Name clashes: `srvEnvOk` (`InvApplier.lean:742`) and `srvCfgOk` (`InvCfgView.lean:159`) are already
     `EtcdGrove` definitions with other meanings. The bundles need other names (or a namespace) before M1.

What typechecks as written (checked by reading, not compiled): `DirImage`/`DirState`/`dsStart`/`srvModeOk`;
`srvMemberDir`'s three solo cases (`wal.bootRes cfg` is `⌜DedicatedWALDir tie⌝ ∗ memberAreasFresh cfg.DataDir'`,
`WalApi.lean:709`; the stopped image `srvDiskImageAt`; the crashed `srvCrashImageAt` with `NewServerCrash.lean`'s
`M = ∅`, G7 and `restartNames` premises); `srvReqIds`, `srvKVMember`/`srvKVFresh`, `lease.lessorFresh`,
`auth.namesFresh` as written in §2.3-2.6; the post's `srvBuiltS` over `srvBuiltRC` with `AuthC` (`.off | .on γa`;
no `authC on γa` helper exists yet); `srvLeaseRun` over `lease.srvInvAt` (its first-start case is `lease.srvInv`).

**(a′)'s Go check (§2.1a): done by OS-M0b, below.**

### M0b (2026-12-05, agent OS-M0b of etcd-grove-03): the drafts per the M0 decisions, and (a′)'s Go check

**Lean** (branch `one-spec-m0/2026-12-05`):
- M1's first step (decision 3): `walAreaFreshK`, `wal.bootResK`, `srvCrashImageRest`, `srvKeepRowF` moved, names and
  statements unchanged, from dist's `NewServerDistCanonical.lean` to the new etcdserver defs module
  `Proof/.../etcdserver/KeepSlotRows.lean` (same section context, the file extension's instances included), which
  `NewServerDistCanonical.lean` imports.
- `Proof/.../etcdserver/MemberDir.lean` (defs, not sealed): `DirImage`, `DirState` (`fresh ctxs | stopped w | crashed
  w`, decision 4), `dsStart`, `srvModeOk`, `SrvKeepCtx` (the three fs instances, decision 2), `SrvCustody` (`solo | gen X
  L γph γt kr KbL KbcL`, decision 1), `SrvCustody.keeps`, `srvMemberDir`'s six cases over today's pieces (`gen,
  stopped` is `False`: no run keeps a stopped image), `srvDirRun`, `srvDirErr`; the bundles in namespace `MemberDir`
  (decision 5): `envOk`, `cfgOk … ρ …`, `bootContract R … ds` (today's contracts by the state, the crash case with
  `specC`'s `bootGo` ties, until M2), `reqIds`, `kvFresh`, `kvMember`, `lessorFresh`, `authNamesFresh`, `memberNet`,
  `snapDirFresh`, and the post's `startKV`, `srvBuiltS`, `srvServed`, `memberNetUp`, `srvLeaseRun`.
- `Spec/.../etcdserver/NewServerOne.lean`: `NewServer.specOne` (§1.2 with the decisions; the bootstrap contract a
  conjunct `#Hboot` until M2; `R` explicit). Nothing imports it.
- Drafting choices M1 should confirm: `Φs` is dropped (its only occurrence is the premise `Φs ρ.ids.pfx = srvFloorFact
  E₀`, so `∀ Φs, Φs x = y → P` is `P`); `γd` is existential inside the directory (`snapDirFresh`, the `gen` cases);
  `¬ clusterNoSnap γ.cl` is in the image cases, `clusterNoSnap → 2^48 ≤ SnapshotCatchUpEntries` in `cfgOk`; `cfgOk`
  takes §3's `bootCfgFresh` and `ForceNewCluster = false` unconditionally (§3's open check against the restart
  contract stands); `startKV` has two cases (§1.5.1).

**(a′)'s Go check** (§2.1a; pinned fork `.lake/go-src/etcd.proph`, `server/etcdserver/bootstrap.go` unless named).
The case: a member crashed between `wal.Create` and the first image commit restarts with a WAL (`wal.Create`'s empty
snapshot record, index 0) and a `db` that exists, empty or meta-only (consistent index 0).
- **Go takes the backend-kept path at `i = 0`.** `haveWAL` (77); `bootstrapBackend` (259): `beExist` true (260), the
  meta bucket created (270), `recoverSnapshot` (281-282). There `ValidSnapshotEntries` returns the index-0 record, so
  `snapshot` is non-nil at index 0 (465-480), and `RecoverSnapshotBackend` (484-485; `server/storage/backend.go:106-113`)
  returns the old backend because `0 <= consistentIndex = 0` (no `.snap.db` revival). The `beExist` check (492-504)
  passes, since `kvindex = 0` is not `< 0`. `schema.Validate` (296) returns nil on a `db` whose version it cannot detect
  (`server/storage/schema/schema.go:36-40`). The cluster starts with no members (`bootstrapClusterWithWAL`,
  427), `Finalize` (512-526) recovers the backend's empty membership, and `databaseFileMissing` is false (`beExist`).
  So Go restarts with `σ.b = 0 ≤ i = 0` and the old backend: CS-26's case (1), the kept case.
- **The Lean `.kept` case excludes it.** `bootstrapCrashContract.kept` (`InvCrashImage.lean:146`) assumes
  `γ.cl.bootLen ≤ uint.nat i` (AR-11, line 156) and `0 < γ.cl.bootLen` (G13, line 159), which are false at `i = 0`. AR-11's
  reason is exactly this case's Go behaviour: below the bootstrap log, `Members()` is the backend's prefix (here empty)
  until the replayed conf changes apply. `.recover` needs `i < σ.b`, also false.
- **So (a′) needs a third crash-contract case, `.preImage`** (`i = 0`, the backend pre-image, `σ.b = 0`), proved over
  `bootstrap`'s code with an empty starting membership. This is new proof work in the restart core: the bootstrap log
  replayed from the WAL rather than read from the backend. It is not a Go bug. A sub-case to bound: if the crash also
  came before raft's first `Ready` was saved, the WAL has no committed `HardState` (commit 0). G13's premise then fails
  as well, and Go restarts raft with an empty configuration (no voters: the member never campaigns, but does not
  panic). That sub-case needs its own decision: either G13 extended, or the pre-image restricted to `0 < σ.commit`.
  **Verdict: (a′) holds Go-wise, but it is not free. It costs the `.preImage` case of `bootstrapCrashContract` (with
  AR-11's member-list question at `i = 0`), and G13 at `σ.commit = 0`.**

## 5. For Upamanyu's review (ready to post; not posted)

> **`NewServer`: one triple** (etcd-grove-03, the one-spec plan v2, `notes/etcd-one-spec-plan.md` on
> `one-spec-v2/2026-12-04`).
> ```lean
> NewServer.spec := ∀ κ ds on cmp cfg U γ id ρ E₀ N γn dir m γl γa R, srvModeOk ds on cmp →
>   {{ srvEnvOk ∗ srvCfgOk cfg U γ id dir on cmp m N ∗ threadTok ∗
>      srvMemberDir κ γ ρ id cfg.DataDir' ds ∗ srvRaftLogInv ρ.rd.raft ∗ srvReqIds ρ E₀ id ∗
>      srvKVMember on ρ E₀ ∗ lease.lessorFresh γl ∗ auth.namesFresh on γa ∗ rafthttp.memberNet γn γ id dir R ∗ R }}
>     NewServer cfg
>   {{ srv err, R ∗ ((⌜srv = nil ∧ err ≠ nil⌝ ∗ threadTok ∗ srvDirErr κ γ id cfg.DataDir') ∨
>      ⌜err = nil⌝ ∗ threadTok ∗ ∃ E γrn … A' D', ⌜envAgree E E₀ ∧ E.authOn = on ∧ (on → E.authMode = .on γa) ∧
>          mvccLeases E.γ = γl ∧ dsStart ds A' D'⌝ ∗
>        srvBuiltS on γa srv … A' N (rnWalTokLM κ.keeps γrn srv) ∗ srvServed srv E cfg on ∗
>        rafthttp.memberNetUp γn srv id τ ∗ srvLeaseRun on srv E m γ.vs D' ∗ srvStop.keep srv cfg E γrn γk ∗
>        srvDirRun κ γ id cfg.DataDir' γrn) }}
> ```
> - `ds : DirState := fresh | stopped w | crashed w` (`w` the image's witnesses), the data directory's state;
>   `κ : SrvCustody := solo | gen L γph γt kr`, who holds it: the caller, or the generation's crash-keep slot.
> - `srvModeOk`: an image restarts with auth off, no compaction (the proved scope; widening deletes a case).
> - Every current use is an instance: first start (in process, dist, auth on/off, compaction on/off) `(solo,
>   fresh)`; graceful restart `(solo, stopped)`; crash restart `(solo, crashed)`; the crash line's crash-aware
>   boots `(gen, fresh | crashed)`.
>
> **The predicates** (each sealed in its owner, with intro/alloc laws at the producers):
> | Predicate | Owner | Replaces |
> |---|---|---|
> | `srvMemberDir κ γ ρ id dd ds` | etcdserver (over storage's areas, raft's `nodeStartAt`, snap's directory, the images, the keep slot) | `wal.bootRes`, `nodeBoot ∗ raftState ∗ nodeVacant`, `ghostMapAuth γd`, `memStorRegAuth`, the images, the crash law's slot rows |
> | `srvRaftLogInv` | etcdserver's raft wrapper | (unchanged) |
> | `srvReqIds ρ E₀ id` | etcdserver, over `idutil.idMember` | `idClusterInv ∗ idPfxInv ∗ idKeyFactAt ∗ idNoZero ∗ idShare ∗ idWaitTok ∗ srvPropMint ∗ srvRdCtxInv` |
> | `srvKVMember on ρ E₀` | etcdserver's KV API | `kvInvM` and the raw `ghostMapAuth`s for `cok`, `γrev`, the store and read names |
> | `lease.lessorFresh γl` | lease | half `ghostMapAuth γl ∗ lessorSlot` |
> | `auth.namesFresh on γa` | auth | `srvAuthNamesFresh` / `authNamesFreshD` |
> | `rafthttp.memberNet` / `memberNetUp` | rafthttp | `netHttpOk`, `γn` ties, `netDirOk`, the transport rows |
> | `srvCfgOk cfg U γ id dir on cmp m N` | etcdserver, over each package's config predicate | about 33 pure premises and 5 read-only config rows |
> | `srvEnvOk` | etcdserver | package init, `closedchan`, `EtcdVerifyOff`, the logic's bounds, the environment `Prop`s |
>
> One proof by Go's two `bootstrap` branches. The arms not yet proved (the crash image's windows, the crash-aware
> boots) are a gated law that solo users discharge vacuously, so no result gains a `sorry`.

## Modes (2026-12-04)

Upamanyu's question (#50 7420414025, via coordinator-E): do we need the run-wide modes `on`, `cmp` and `m` in
the triple? Why is auth state not just part of the replicated state? Read-only survey of `lean` at `8197ab3e07`.
Sources: the no-mode plan's notes (`notes/nomode-{n1,n1b,n2,n3,x}.md`; packet `handoff/nomode-packet.md` on
dsverify-lab's branch `handoff/coordinator-E-2026-11-28`), #89's plan as approved (#89 7420524559, 18:32Z), and
`notes/decisions.md`. Entries marked [I] are inference.

**Short answer.** None of the three is a fact about Go. Each is a proof-scope limit that the cluster's ghost names
carry (`SrvRaft.authOn`, `KVNames.cmp`, `KVNames.lm`). None can be removed cheaply now. Two are already being
removed under approved plans: `on` by the no-mode plan's N3–N5, and `m`'s `mono` by #89. The cheap thing is to keep
them out of the triple's text. The triple binds no mode, reads each one off the cluster names inside the bundles,
and states the restart restriction as a named scope premise. When a removal lands, it then edits bundle bodies and
deletes a field, never the triple. Separately, per #89's approval, `authRecordsFit` and `apply.backendUnderQuota`
(`Haf`/`Hbuq`) stay out of the triple from the start.

### M.1 `on`: auth enabled for the whole run, or never

**Why it's a mode.** The server has two KV invariants and two apply stacks: `kvInvM on` = `kvInv` (on = false)
or `kvInvOn` (on = true) (`KVAuthModel.lean:888`). Each pins `γ.raft.authOn` (`InvRequest.lean:1025`,
`KVAuthModel.lean:879`).
- `kvInv`'s logs exclude every admin entry (`plainLogM`, `noAuthEnable_of_plainLogM`). So with `on = false`,
  `AuthEnable` has no law: the auth-off apply proof (`apply.wp_proofOff`, `applyEntryNormal`'s off proof) never meets
  one.
- `kvInvOn` tracks the auth history (`KVNames.hist`, `kvAuth`), and its apply proof (`wp_proofOn`) carries the auth
  applier.
- Other things also branch on `on`:
  - the token provider (`on → AuthToken = "simple"`);
  - the auth names (`auth.namesFresh on γa`);
  - the post's `E.authMode = .on γa`;
  - `Serve_dist`'s `memberUpL`/`memberUpOnL` (Condition C);
  - the lease tie `on → m = .revocable → leasesNoExpiry`;
  - `cmp → ¬ on`: the compaction arm was proved only on the off stack.
- `etc/mode-check.py` counts 445 such findings today (match-mode 84, twin 9, lit-mode 352).
- The restart restriction `srvModeOk`'s `on = false` has a separate cause. `auth.NewAuthStore`'s axiom only accepts
  auth buckets that are empty or `authBoot` (`Spec/.../auth/NewAuthStore.lean:140`). An image whose log enabled auth
  or added users cannot be reopened, and `Serve_dist` covers first incarnations only (Condition C).

**What removing it takes: the no-mode plan (Upamanyu's D1–D3, 2026-11-27).** This plan is exactly his proposal:
- the auth state is the fold of the replicated log (`kvFold`/`kvAuth`, start `srvAuthSt0`);
- `AuthEnable`/`AuthDisable` and the six other admin kinds are modelled steps (D3);
- the verdict is `auth.coversX` over the auth state at the apply index: Go's own verdict, including the
  interval tree's shape (`nomode-x.md`);
- while auth is disabled, every request is granted.

Done so far:
- N1, N1b-1..4, N2: the model has one fold and no shape premises;
- N3 m1: `st₀` dropped;
- N3 m2: the examples' Go configs set `AuthToken "simple"`, TTL 300;
- N3 m3a: the compaction arm and the leased-restore facts, stated over the auth-on model.

Left (`nomode-n3.md`, "The remaining milestones"):
- m3b–3d: the auth-on stack takes the auth-off logs, with the compaction arm ported (~350 lines);
- m4: `kvShareInv`, the lessor's revoke with no client update; decided option (B);
- m5: one `kvInv` and one apply stack. The off proofs are deleted, along with `NewServer.wp_proofM`/`specM` and
  `SrvRaft.authOn`. `memberUpL`/`memberUpOnL` are merged in `Serve_dist`/`NewServer_dist` and Condition C is restated
  (D1: the etcd_safe lead's sign-off);
- m6: one lease/applied table over the fold;
- N4: one client spec per method;
- N5: one dist axiom per function.

The estimate accepted on 2026-11-28 was 3–4 weeks for one lead in total (m1, m2 and m3a are small). Left: about
2.5–3 weeks [I]. Trusted texts change at m3 (`kvInvOn`'s meaning), m4 and m5, each with a before/after and an axiom
review. Files: `KVAuthModel*.lean`, `InvRequest.lean`, `apply/*`, `applyEntryNormal`, `NewServer*.lean`,
`RevokeCtx.lean`, `LeaseApi.lean`, `etcdstart/MemberLessor.lean`, the dist `ServeDist`/`NewServerDist`/`ClusterStartD`,
`client/v3/KVServiceOn.lean`.

After m5, the restart restriction is no longer a mode. It is a fact about the image's state: the image's auth state
is the boot state (`kvAuth γk A = srvAuthSt0`). Removing that fact takes:
- `NewAuthStore` restated for any auth buckets (enabled flag, revision, users and roles decoded by
  `refreshRangePermCache`), with an axiom review;
- the auth-on restore in `wp_proofRG`;
- Condition C dropped, so that a restarted member serves with its recovered auth store.

That is about 1–2 weeks [I], on the restart line, after m5.

**Cheapest end state.** Not cheap now, but in progress. Don't add a parallel removal. The one triple binds no `on`.
It reads it as `γ.authOn` in the bundles (`kvInvM γ.authOn`, `auth.namesFresh`'s guard, the post's auth tie), which
is equivalent today: a caller's `on` can only be `γ.authOn` (`kvInvM_authOn` gives `γ.raft.authOn = on` under an update), and `ρ.rd.raft = ⟨γ, [], 0⟩`. When N3 m5 drops the
field, only those bodies change. N3 m5's own deliverable "one `NewServer.spec`" is then the one-spec plan's triple,
so only one of the two plans writes it.

**Effect on the triple, after m5.**
- Goes: `on`, `(cmp = true → on = false)`, `(on = true → cfg.AuthToken' = "simple" ∧ TTL)` (becomes unconditional:
  m2 made every config meet it), and `E.authOn = on`.
- `auth.namesFresh γa`: the names are always allocated (Go always builds the auth store).
- The post: `E.authMode = .on γa` and the auth store's contract hold unconditionally.
- `srvKVMember ρ E₀`: the merged `kvInv`, `ch0 = alarmChain true`.
- `srvModeOk`'s auth half: becomes the image fact above, then goes with the auth-on restart.

### M.2 `cmp`: compaction admitted in the cluster, or never

**Why it's a mode.** `cmp` is not the compactor's configuration: `v3compactor.bootCfg` allows the compactor to be off
in either mode. It is the cluster-wide promise that no compaction entry is ever committed. `cmpEntryOk` requires
`cmp = true` for any compaction entry, client `Compact`s included (`InvRequest.lean:571`). What depends on it:
- **mvcc's physical mode.** `StoreNames.cm`/`kbCmpM` (`InvStore.lean:2165`) gate the compaction machinery: the
  scheduler queue, `compactJobResM`, frozen readers (`wsFrozenM`) and `crevRightM`.
- **Clients that rely on "never compacted".** The watch laws `isWatchServer_noCompactor(_env)`, and the `hoff :
  V.R.E.γ.cm = false` premises of `etcd_cache_served`, watchkv's `wk_served` and linkv3p (about 25 files). Their
  watches and old-revision reads never meet `ErrCompacted`.
- **Snapshot restore.** It happens only with the mode off: D22's received backends have `cm = false` ("no restore in
  compaction mode", backend-cmp Q5-4 (a)). M2's step 2, restore in compaction mode, was drafted on 2026-10-30 and never
  started. `SnapSendBranch.srvBeSnapOk_cmpRecs` is a `sorry` (#7-cmp), and its fix F2 (a restated `backend.Snapshot`)
  is drafted.
- **Restart.** `NewServerR` is proved at `cmp = false` only (`srvModeOk`'s cmp half).
- `cmp → ¬ on`: compaction was proved on the auth-off stack only. N3 m3 ports it.

**What removing it takes.** The compaction revision is already replicated state in the model (`crevOf γk A`, from the
compaction entries in the log). What has to go is the promise. Steps:
1. Compaction with auth on: N3 m3, already planned.
2. Restore in compaction mode: M2 step 2 and #7-cmp's F2. About 1.5–2 weeks [I], with a restated `backend.Snapshot`
   axiom.
3. Restart in compaction mode: `wp_proofRG` at `cmp = true`. About 1 week [I].
4. The store always in compaction mode (`cm` always true; mvcc's `New`/`NewStore` posts lose the mode).
5. The `cm = false` clients take "no compaction yet" from state or resources, not from a mode. The KV invariant already
   admits a compaction only with a permit (`kvCmpPermit`, `Cp`). A deployment whose compactor is off and whose drivers
   never compact owns every permit, and from that derives `crevOf γk A = 0`. About 1 week [I].

Total: 3–5 weeks. No plan or owner today. The M2, image-cmp and k8s-compactor stages were Frans's sessions.

**Cheapest end state.** Keep it as a documented proof-scope limit, carried as the cluster names' `ρ.rd.kv.cmp` and not
as a parameter of the triple, with steps 1–5 as the removal plan. Step 1 comes free with N3. Steps 2–3 go with the
restart/snapshot line. Steps 4–5 come last.

**Effect on the triple.** Now: the `cmp` binder goes. `srvCfgOk` reads `ρ.rd.kv.cmp`, and `v3compactor.bootCfg`'s
argument becomes `ρ.rd.kv.cmp`. After N3: `(cmp → ¬ on)` goes. After steps 2–5: `KVNames.cmp`, `srvModeOk`'s cmp
half and `v3compactor.bootCfg`'s `cmp` argument all go (the slot keeps only the retention against `cret`).

### M.3 `m : lease.Mode` (none, monotone, revocable)

**Why it's a mode** (`InvLessor.lean:61`, `LeaseApi.lean:69`, `KVNames.lm`).
- **What the log may hold.** Each mode admits different requests (`plainReqL lm`, `logShape γk.lm`). With `none`, no
  lease request at all. With `revocable`, puts and transactions with leases.
- **`mono`** means leases are granted but never expire (`lease.bootCfg`'s `m = .mono → leasesNoExpiry`). The lessor is
  monotone: live leases stay live, there is no revocation or restore, and `LeaseLeases` reads rely on it. Users: k8s
  (`k8s/{all,compactor,dist}`), leasegrant, leasecatchup, txnwork, cluster3.
- **`revocable`** adds the server's expiry revoke (`srvRevokeOpen`, `srvRevokeLevels`). With auth on it also needs
  `leasesNoExpiry` (auth-lease S3c). Users: leaseexpiry, authlease, authN, dist.
- **`none` vs a granting mode.** This decides who holds the KV state's ghost variable (`kvStQ`): the whole of it in a
  granting cluster, so that the server's revoke can step it with no client update.
- **Restarts** are proved only at `.none` (theorem A's class, §1.5 item 3).

**What removing it takes.**
1. **#89 retires `leasesNoExpiry`**, approved 2026-12-04 (zeldovich-coordinator). The target is expiry proved in
   every mode. `Lease.expired`'s axiom becomes a theorem, the driver TTLs get short, and `WellFormed` widens.
   Estimate: L, 2–4 weeks. That deletes `mono`'s reason to exist (`mono` = revocable minus expiry). Its users move to
   `revocable`: the `LeaseLeases`/TTL read laws are restated over a model where leases expire, and k8s's lease use
   counts too [I]. The auth-on expiry conjunct goes with it. That needs the revoke proved with auth possibly enabled
   (`WithRoot`'s root token), which is N3 m4's open point.
2. **N3 m4** (`kvShareInv`: the KV state is always half-and-half, plus a trivial-invariant third holder) removes
   `kvStQ`'s case split on `lg`.
3. **N3's decided (ii), leased restore** (+2–3 days; 3d-i done), plus a restart at `revocable`, removes the `.none`
   restart scope.
4. **One log shape** admitting every lease request (`plainReqL`'s revocable form, always), with the lessor always
   revocable (Go's only lessor). `none` then means only that the state's lease table is empty, a fact a client
   derives from its own keys' ownership, not a mode. About 1 week after 1–3 [I].

**Cheapest end state.** Not cheap now. Its biggest piece, #89's expiry target, is approved and has an owner. Keep it as
`ρ.rd.kv.lm`, not as a parameter of the triple. `mono` disappears with #89. `none` vs `revocable` disappears with N3
m4, the leased restore and step 4.

**Effect on the triple.**
- Now: the `m` binder goes, and `srvCfgOk`/`srvLeaseRun` read `ρ.rd.kv.lm`.
- After #89: `lease.bootCfg` loses `(on → m = .revocable → leasesNoExpiry)` and `(m = .mono → leasesNoExpiry)`.
- After step 4: `lease.bootCfg` is `srvRevokeLevels ∧ srvRevokeOpen` with no mode argument. The first is a
  logic-constant bound, the second a law hypothesis that a proof discharges. `srvLeaseRun srv E γ.vs D'` is mode-free,
  and `lease.lessorFresh γl` is unchanged (it never had a mode).

### M.4 The triple, mode-free in its text (proposed for M0/M1, before the bundles freeze)

```lean
NewServer.spec := ∀ κ ds cfg U γ id ρ E₀ N γn dir γl γa R,
  srvScopeOk ds γ ρ →                     -- proof-scope limit (was `srvModeOk ds on cmp`): `.fresh` → True; an image →
                                          --   γ.authOn = false ∧ ρ.rd.kv.cmp = false ∧ ρ.rd.kv.lm = .none
  {{ srvEnvOk ∗ srvCfgOk cfg U γ id dir ρ N ∗ threadTok ∗ srvMemberDir κ γ ρ id dd ds ∗ srvRaftLogInv ρ.rd.raft ∗
     srvReqIds ρ E₀ id ∗ srvKVMember ρ E₀ ∗ lease.lessorFresh γl ∗ auth.namesFresh γ γa ∗
     rafthttp.memberNet γn γ id dir R ∗ R }}
    NewServer cfg
  {{ … ⌜envAgree E E₀ ∧ srvAuthTie E γ γa ∧ …⌝ ∗ srvBuiltS γa srv … ∗ srvServed srv E cfg ∗
       srvLeaseRun srv E γ.vs D' ∗ … }}
```

- **Gone from the text.** The binders `on`, `cmp`, `m`. Every `on`/`cmp`/`m` argument of a bundle, which now reads the
  field. `srvAuthTie E γ γa := E.authOn = γ.authOn ∧ (γ.authOn → E.authMode = .on γa)`, the post's auth tie, bundled.
  `srvModeOk`, which becomes `srvScopeOk`: one named scope premise that each removal above weakens, and nothing else
  in the text changes.
- **`srvEnvOk` without `authRecordsFit` and `apply.backendUnderQuota`** (#89's approval: "leave `Haf`/`Hbuq` out from
  the start"). Until #89 retires them, they are hypotheses of `NewServer.wp_proof (hAF : authRecordsFit) (hBQ :
  apply.backendUnderQuota)`, passed by the `Link` from the callers that hold them today. They are the premises of
  `NewAuthStore`'s and `NewBackendQuota`'s axioms. Once #89 retires them (`NewBackendQuota` a theorem; `NewAuthStore`
  keeping only bbolt's per-put bound), the hypotheses go and no statement changes. This supersedes §1.5 item 4 and
  §2.9's `authRecordsFit ∧ apply.backendUnderQuota`.
- **`lease.bootCfg`'s `leasesNoExpiry` conjuncts** stay inside `srvCfgOk`'s sealed body until #89's target lands.
  They are not in the triple's text, and the interim marked premise is approved for etcd/dist only.
- **Cost.** Inside M1/M2's budget (definitional: the fields are tied to the old parameters by `kvInvM_authOn`,
  `lease.bootCfg_lm` and the `ρ.rd.kv.cmp = cmp` premise). M4's callers already build `ρ` with these fields.
- **Coordination.** N3 m5 (zeldovich-coordinator) and the one-spec M2 both write `NewServer.spec`/`srvKVMember`. N3 m5
  adopts this triple and edits only `srvKVMember`'s body and `SrvRaft.authOn`. #89's `authRecordsFit` route uses
  "`.off` means never enabled" (`stepOk_of_fuel` at `.on γa`). After N3 m5 every server is `.on γa`, and the cap
  argument holds over the one history [I]; check this with the #89 lead.

### M.5 Owners

| Mode | Removal | Owner (whom to ask) |
|---|---|---|
| `on` | no-mode N3 m3b–m7, N4, N5 | zeldovich-coordinator (N3 lead since 2026-11-29, with dsverify-net), under coordinator-E. D1/Condition C: the etcd_safe lead (upamanyus worker 3ed02d4d). N3 m3b–6 waited on etcd-grove-03's row3 integration (row3 branches are on lean since 2026-11-30, e.g. `6ea55a69ec`; whether that unblocks m3b is unconfirmed). Nothing has landed since m3a (11-28): ask whether it resumes |
| `on` (restart) | `NewAuthStore` for any auth buckets, auth-on restore, Condition C | the restart/crash line (etcd-grove-03's B4/B4-R) after m5; an axiom review |
| `cmp` | restore and restart in compaction mode, store always `cm`, permit-based clients | none active (M2, image-cmp and the k8s compactor were Frans's sessions) |
| `m` | #89's expiry target; N3 m4; leased restore; one log shape | zeldovich-coordinator (#89 claimed 18:14Z; N3 m4). The auth-lease/lease-expiry stages were Frans's etcd-grove-81/82 |

## Superseded: the CS-1..CS-8 plan (2026-12-02), verbatim

Superseded by v2 above (Upamanyu's direction, #50 7419937191: no `match` of arms). Kept for its findings (CS-4's spine,
CS-7's (B'), CS-8's slot law), which v2 reuses inside `srvMemberDir`.

## One spec per function for `NewServer` and `Serve`: the plan (for #50)

From etcd-grove-03 (agent CS-1), branch `etcd-crash-t7/2026-12-01` @ `511e011716`, 2026-12-02. This answers Upamanyu's
ask (via coordinator-E, #50 08:42Z): one canonical spec each for `NewServer` and `Serve` instead of approving the twins
`NewServer.specC_dist`, `NewServer.specG_distK` and `Serve_distR.spec` (`notes/etcd-restart-axioms-packet.md`). It is
design and estimate only. No Lean changed. The pattern is bbolt's 2026-11-28 fold (G1, `notes/etcd-dist-d6.md` "G1"):
one spec generic in the mode, the old texts kept as instances, and one restated axiom (`storage.OpenBackend`, its plain
instance `OpenBackend.spec_plain` word for word).

### 1. Inventory

Spec paths are under `Spec/go_etcd_io/etcd/server/v3/etcdserver/` (in process) and `Spec/.../examples/etcd/dist/` (dist).

| Spec | Written out? | Status | Parameters | Users |
|---|---|---|---|---|
| `specGAtA on cmp` | yes, ~100 lines | **proved**: `wp_proofGAtA`, the first-start core (`Proof/.../NewServer.lean`, ~2.6k lines) | fresh dir; auth `on`, `cmp`; the caller's `γl` and `γa`; `bootstrapContractF R` | `specAtA`; restartN's first boots (`newServerMode.specF`) |
| `specGAt on cmp` | yes, a copy | proved: `wp_proofGAt`, from `GAtA` (`R = emp`, allocates `γa`) | as above, without `γa` | `specAt`, `MemberLessor` |
| `specG on cmp` | yes, a copy | proved: `wp_proofG`, from `GAt` (allocates `γl`) | as above, without `γl` | `spec`, `specM`; the diff source of `NewServer_dist` (`etc/dist-axiom-diff-allow.txt`) |
| `spec`, `specAt`, `specAtA` | no: `∀ cmp, specG* false cmp` | proved; each linked (`wp_NewServer{,At,AtA}`) | auth off | etcdstart's `newServerMode`, putget/k8s in process |
| `specM on` | no: `specG on false` | proved (`wp_proofM`) | compactor off | auth, auth3, authN, `StartMemberAuth` |
| `specR` / `specRAt` | yes (`NewServerR.lean`) | **proved**: `wp_proofRG`, the restart core (~2.9k lines); linked | graceful-stop image `srvDiskImageAt`; auth off, `cmp = false` | restartN, restart1 (`BuildServer.specRestart`) |
| `specC` | yes (`NewServerCrash.lean`) | **`sorry`, not linked**: `wp_proofC`, over `specRAt`. The `sorry` covers the image windows `i < σ.b`, `i < bootLen`, `σ.commit < i` | crash image `srvCrashImageAt`; auth off, `cmp = false`; post adds `nodeCrashTok`, `srvSnapKeep` on every path | `MemberCrashBoot` (a hypothesis) |
| `specG_dist on cmp` | yes, `specG` plus the diff | **axiom `NewServer_dist.wp_proof`** (approved) | as `specGAt` plus the network change | `BootDist`, `MemberNames`, `MainLogger` → `etcd-dist`, `putget-dist`, `k8s-dist` |
| `specG_distK on cmp` | yes, proposed (D3-2/3) | spec-tier draft; AR-3 refuted it, fixed by T1 | `specG_dist` plus the first-start keeps, loop in keep mode (`srvBuiltGK`) | none yet (P4) |
| `specC_dist` | yes, proposed (D3-1) | spec-tier draft; AR-1 SOUND WITH CAVEATS | `specC` plus the network change | none yet (P4) |
| `etcdstart.Serve.spec` | — | **proved** (`Serve.wp_proof`), in process | one text for both auth modes, incarnation-agnostic (takes views) | every in-process `Main` |
| `Serve_dist.spec` | — | **axiom `Serve_dist.wp_proof`** (approved) | `memberUp(On)L … (Γ.ls mid)`, so first incarnations only (Condition C) | putget/putgetk/server `Member` and adequacy (the same three collections) |
| `Serve_distR.spec` | — | proposed; AR-2 SOUND WITH CAVEATS (Condition L) | auth off, `.none`, any `γl` | none yet (P4) |

So there are four independent `NewServer` texts in process (`GAtA`, `GAt`, `G`, `R`/`RAt`) plus `C`. The other five
are abbreviations. There are two independent proofs, the first-start core and the restart core, matching Go's two
branches of `bootstrap` (`haveWAL`). The dist setting has one approved axiom per function, and the D3 line proposes
two more (`NewServerC_dist`, `Serve_distR`) plus a restatement (`specG_distK`).

### 2. The canonical `NewServer` spec

**The data-directory state** (new, in a defs module beside `InvCrashImage`): the image's witnesses are today's
binders of `specC`.
```lean
inductive DataDir (GF) | fresh
  | crash (ρo : ReqNames) (S : RaftState) (σ : StorContents) (i : w64) (A : List EntryModel)
          (D : backend.Data) (mb : Membership) (M : GMap Loc MemStorNamesRec)
```
**The statement** is `specGAtA`'s binders, pure premises and post. The arm-specific pieces are three dispatch
definitions (rows of one spec: PRINCIPLES "one spec, a gated row") and one keep row:
```lean
abbrev NewServer.spec (ds : DataDir GF) (on cmp : Bool) : Prop :=
  ∀ cfg U γ id ctxs ρ E₀ N Φs γn dir γd m γl γa R, <specGAtA's common pure premises> →
  dsCfgOk ds cfg U γ ρ on cmp →           -- fresh: bootCfgFresh, the bootKV start, noSnap→catch-up≥2^48;
                                          -- crash: on = false ∧ cmp = false, restartNames ρo ρ, ¬clusterNoSnap,
                                          --   ¬ForceNewCluster, the dedicated WAL dir the default
  {{ <common rows: Hpkg Htok Hfg Hlcp Hzlg Hvoff Hcfgro Hsrl Hidc … Hkvinv Hnet Hγn Haufit Hbuq Hdisk …> ∗
     dsBoot ds cfg U γ id ctxs N dir R ∗   -- fresh: bootstrapContractF R; crash: bootstrapCrashContract
     dsPre ds cfg γ id γd γl γa }}        -- fresh: wal.bootRes cfg (T1: walCrashTok inside walAreaFresh),
                                          --   nodeBoot ∗ raftState init ∗ nodeVacant, γd's empty map, Hlslot, Hγa;
                                          -- crash: srvCrashImageAt γ ρo id cfg.DataDir' S σ i A D mb M
    NewServer cfg
  {{ srv err, dsErrKeep ds γ id cfg ∗ R ∗  -- fresh: emp (B4 (ii) later: the areas back); crash: specC's tokens
     ((⌜srv = null ∧ err ≠ nil⌝ ∗ threadTok) ∨ ⌜err = nil⌝ ∗ threadTok ∗ ∃ … γrn …,
        dsBuilt ds … (rnWalTokLK γrn.wal (srvRAddr srv)) ∗   -- fresh: srvBuiltG on + srvBuildGap + leaseTTLRowR
                                                            --   + lease.srvInv; crash: srvBuiltR + srvInvAt recs
        <common post rows: srvServeStock … srvNetMember … srvStop.keep> ∗
        -- the keeps, ONE row for both arms (the generation's next crash):
        ∃ νk h cid jd J, ⌜γrn.node = γ ∧ γrn.id = id ∧ νk = γrn.walK ∧ h = γrn.wal.h ∧ <geometry>⌝ ∗
          srvSnapKeep γ id cfg.DataDir' ∗ srvDurKeep γ id νk h ∗ srvWalKeep h ∗
          osSpineDur jd [member, snap] J) }}
```
- **The keeps are always in the success post, in one text.** It is `specG_distK`'s row with AR-3's ties and T1's token:
  `srvWalKeep h` holds `walCrashTok (W := h.W)`, which the fresh arm gets from `walAreaFresh` through `bootOk`, and
  the crash arm from the image's crashed `walInv`. The token has one owner, as in the packet. The loop runs in keep
  mode in both arms (`srvBuiltG`/`srvBuiltRC` at `LW := rnWalTokLK`, G2-3's parameter); the stop's token is in
  `srvDurKeep`. **This strengthens the crash arm:** `specC` gives only `nodeCrashTok`/`srvSnapKeep`. The generation's
  keep slot (`srvKeepAt … (.restart o)`, `SrvKeep.lean`) asks for all four pieces, so a restarted generation's next
  crash needs them.
- **The variants are instances, or are deleted** (corollaries by instantiation and weakening, `<fn>.spec_X`):
  - `specGAtA on cmp` is `spec .fresh on cmp`. Its post's `srvBuiltG` comes from `srvBuiltGK` plus the stop's token,
    split off `srvDurKeep` (a separate conjunct `token νk.ν.stop`; then `rnWalTokL_keep` backwards), and the rest of
    the keep is dropped (affine).
  - `specGAt` and `specG` follow as today (allocate `γa`, `γl`). `spec`, `specAt`, `specAtA` and `specM` stay
    abbreviations.
  - `specR` is `spec (.crash …) false false` through `srvDiskImageAt ⊢ srvCrashImageAt` (stated in `specC`'s header,
    to be proved). `specRAt` is deleted (it becomes an internal lemma of the restart core).
  - `specC` is the crash arm with the keep weakened; it is deleted (its one user, P4, moves to the dist spec).
  - **Deleted with nothing in their place:** `specG_distK`, `specC_dist` (proposals only).
  - Goal: one written-out text instead of five. The four abbreviations stay as names, or are inlined where they are used (about 70
    code mentions of the variants' names and `wp_NewServer*`), whichever is cheaper.
- **The one proof:** `NewServer.wp_proof (ds) (on cmp) (hC : ds.isCrash → crashWindow.law) : NewServer.spec ds on cmp`,
  by cases on `ds`. These are Go's two `bootstrap` branches, the two cores becoming internal lemmas, not specs. The
  fresh arm is `wp_proofGAtA` plus the keep exports AR-3 listed (`token νk.tk` from
  `rnDurK_alloc_fresh`/`newRaftNode`, `nodeVacant_arm`, `osSpineDur` from `bootOk`). The crash arm is `wp_proofC`,
  whose `sorry` becomes the gated law `crashWindow.law` (its exact statement: the image outside the graceful window).
  A fresh-arm user discharges `hC` vacuously, so **no linked result gains a `sorry`**. `specR`'s corollary also needs
  the law, so restartN keeps `wp_proofRG` as its proof until the window is proved (T10/T4). That is a schedule
  constraint, not a second spec.
- **The dist axiom: ONE**, `NewServer_dist.wp_proof : ∀ ds on cmp, NewServer.spec_dist ds on cmp`. It restates the
  approved `NewServer_dist` as `NewServer.spec`'s text plus today's listed network deviations (`[π]`, `∃ γn` in the
  post, `Hpeers` + `noProxyEnv` for `netHttpOk`). The `pair` line in `etc/dist-axiom-diff-allow.txt` moves to
  `NewServer.spec`, so the gate checks that the axiom adds nothing but the network. It replaces `NewServer_dist`
  and the proposed `NewServerC_dist`/`specG_distK`. **Not zero:** the in-process proof cannot cover the dist setting
  until phase 7 S5 (rafthttp over the net extension), so the network rows stay a trust boundary. Its crash arm's
  in-process pair still rests on `crashWindow.law` (AR-1's caveat (a), unchanged).
- **Mode coverage:** the crash arm is `on = false ∧ cmp = false` (`dsCfgOk`), as `specC` and `etcd_safe`'s class
  (`ClusterStartC.lean`: auth off, `.none`, no compaction). Widening it later is a premise deleted, not a new spec.

### 3. The canonical `Serve` spec

In process, `etcdstart.Serve.spec` is already one spec: proved, both auth modes, and incarnation-agnostic (it takes
the member's views, and `srvLeaseRd` has the restart branch). No change.

In the dist setting there is ONE axiom, `Serve_dist.wp_proof`, restated: `Serve_dist.spec` with the binder `γl` and the
lessor tie **gated** where an axiom can read it:
```lean
  (Γ.auth = true ∨ Γ.kv.lm ≠ .none → γl = Γ.ls mid) →        -- lessor-name option (3)
  {{ … ⌜… ∧ (Γ.auth = true → grpcRepliesFit) ∧ …⌝ ∗          -- k8s KC-9's guard (§4)
     (if Γ.auth then memberUpOnL s ρ E₀ lg γn mid (Γ.au mid) Γ.kv.lm γl
      else memberUpL s ρ E₀ lg γn mid Γ.kv.lm γl) ∗ etcdAddrAt a Γ mid }} Serve s a {{ True }}
```
- Today's `Serve_dist` is the instance `γl := Γ.ls mid`. `Serve_distR` is the instance at auth off and `.none`
  (deleted). A first start other than the very first, and every restart, serves at its own `γl` (option (3), AR-2:
  no refutation).
- **Condition L** goes into the docstring verbatim: no axiom may read `Γ.ls`/`Γ.au` at auth off and `.none`. Any
  change that would (a lease axiom at `.none`, mode-agnostic lease axioms, `kvCongr` dropping `lm`) re-reviews the
  gate. **Condition C** stays: auth-on serving needs `memberUpOnL … (Γ.au mid)`, so restarted auth-on members remain
  outside it (`authNamesFreshD` needs the history at `[bootState]`). That is a scope edge, stated in the docstring.
- The graceful-stop route (`serve_dist`, `GracefulStop_dist`, the Go change) stays out (packet §4, route (c)).

### 4. Effects

- **P4 (`member_crash_boot`) and `clusterStartDCC`:** P4 takes two hypotheses instead of four: `NewServer.spec_dist`
  at `.fresh` and at `.crash …` (memberGen's two cases select `ds`), and `Serve_dist.spec` with or without the tie.
  The proof is the same; the instances are definitional. `clusterStartDCC`'s statement is unchanged. Its proof (P3 +
  P4) waits on C-I1 as before.
- **T1** (done, `f731c4ca70`): unchanged. Its `walAreaFresh`/`bootOk`/`Create.specSrv` texts become part of the fresh
  arm's precondition and contract. Upamanyu reviews them once, in the restated `NewServer_dist`, instead of in
  `specG_distK`.
- **G2** (done, G2-1..G2-3): unchanged. The canonical post states the keep-mode `LW` in both arms; the
  in-process users take `K = false` after recombining the token (above).
- **k8s's premise changes** (`k8s-crash-scope/2026-12-01`, KC-8/KC-9): the canonical dist texts carry both,
  `"%Haufit" ∷ ⌜on = true → authRecordsFit⌝` in `NewServer.spec_dist` and `Γ.auth = true → grpcRepliesFit` in
  `Serve_dist`, with AR-4's/AR-5's caveats in the docstrings. **Observation:** on that branch `NewServerDist.lean`'s
  `Haufit` changed but `etc/dist-axiom-diff-allow.txt` did not, while in-process `specG` keeps it unconditional. So
  `etc/dist-axiom-diff.py --check` (in `etc/gates.sh`) should flag it. The fold needs either a listed deviation or the
  same guard in process (only if the in-process proof does not use `authRecordsFit` at auth off; not checked).
  Whichever lands second rebases onto the other; the edits are a few lines each.
- **Trust base:** `NewServer_dist.wp_proof` and `Serve_dist.wp_proof` are restated (their names stay, and their texts
  change: the user's approval). Two axioms before and after; with the twins it would have been four. `etc/tcb-baseline.txt`
  and the three collections change only by text. One re-review (`axiom` skill) of the two restated texts replaces
  AR-4 on `specG_distK` and the planned reviews of `NewServerC_dist`/`Serve_distR`.

### 5. Estimate (agent sessions; riskiest first)

1. **The fresh arm's keeps proved in process** (risk: the construction must hand out `srvDurKeep`/`osSpineDur`; AR-3's
   internal exports; `wp_proofGAtA`'s post at keep-mode `LW`; the backend's crash record `dbCrashKeep` is **not** in
   the keep and waits on C-I1, as today): **1.5-2.5**. A first scratch check that the token split
   (`srvDurKeep ⊢ token νk.ν.stop ∗ …`, `rnWalTokL_keep` backwards) gives `specGAtA` from the new post: **0.25**.
2. **The statement:** `DataDir`, `dsCfgOk`/`dsBoot`/`dsPre`/`dsBuilt`/`dsErrKeep` (defs), `NewServer.spec`,
   `Serve_dist` restated, and the two axioms' texts and docstrings, as spec-tier drafts (as the D3 drafts): **0.5**.
   The axiom review (one `axiom` skill run on both): **0.5**.
3. **The crash arm in process:** `wp_proofC` over the canonical post (the stronger keep: `srvDurKeep`/`srvWalKeep`
   from the image's crashed `walInv` and the loop at keep mode in `srvBuiltRC`), with the `sorry` turned into
   `crashWindow.law`; `srvDiskImageAt ⊢ srvCrashImageAt`: **1-2**.
4. **The fold:** `wp_proof` by cases; the variants as corollaries (`specGAtA`/`GAt`/`G` instances, `specR` once the
   window law is proved, otherwise kept on `wp_proofRG`); the deletions; the Link and `etc/link-lean-first-server.txt`;
   the `pair` line; the users: **1**.
5. **The dist side:** the axioms restated; P4 over the two (with P3, after C-I1): **0.5** for the switch alone.

Total: **5-7 sessions**, about the same as completing the twins route (G2 is already done, `specG_distK` would still
need AR-4, and the crash arm's keep would still be owed), with one text left to maintain.

**What can proceed before Upamanyu answers:** step 2 as drafts (spec-tier `abbrev`s, no axiom, as D3's), the 0.25
scratch check of step 1, and step 1 itself (internal lemmas and a stronger internal post, no trust change). Steps 3
and 4 change no trust either, but they delete approved names' users, so they wait for the decision. Step 5 is the
restatement itself: his.

### CS-2: drafts (2026-12-02, agent CS-2 of etcd-grove-03)

Spec-tier and defs-tier drafts of steps 1 (scratch check) and 2; no existing spec, axiom or trusted text changed, no
`axiom`/`sorry`/`opaque`. Statements are in the files (generated from today's texts by `/shared/tmp/cs2/gen_ns.py`,
`gen_nsd.py`, `fixserve.py`, so they are the originals with only the listed edits).
- **Scratch check (§5 step 1): holds.** `Proof/go_etcd_io/etcd/server/v3/etcdserver/DataDir.lean` (defs): `DataDir`
  (`fresh` | `crash ρo S σ i A D mb M`), `srvKeepRow γ id dd γrn` (the one keep row: `srvSnapKeep` and `∃ νk h cid jd J`,
  AR-3's ties, `srvDurKeep`, `srvWalKeep`, `osSpineDur`), and proved: `srvKeepRow_stop` (keep row ⊢ `token
  γrn.wal.stop ∗ (∃ x, nodeCrashTok γ.cl id x) ∗ srvSnapKeep`), `rnWalTokL_unkeep`, `srvBuiltGK_unkeep` (stop token ∗
  `srvBuiltGK` ⊢ `srvBuiltG`), `srvBuiltRK_unkeep` (stop token ∗ `srvBuiltRC .off … rnWalTokLK` ⊢ `srvBuiltR`).
- **Canonical in-process `NewServer`:** `Spec/go_etcd_io/etcd/server/v3/etcdserver/NewServerCanonical.lean`:
  `NewServer.specArmF on cmp` (`specGAtA`'s text, `srvBuiltG` → `srvBuiltGK`, `∗ srvKeepRow γ id cfg.DataDir' γrn` after
  `srvStop.keep`), `NewServer.specArmC ρo S σ i A D mb M` (`specC`'s text at the image's witnesses, `srvBuiltR` →
  `srvBuiltRC .off … (rnWalTokLK γrn (srvRAddr srv))`, the keep row on success, `specC`'s two tokens moved into the
  error arm), `NewServer.specCanon (ds : DataDir) on cmp` (`match ds`: fresh arm; crash arm under `on = false → cmp =
  false →`). **Proved corollaries:** `NewServer.specCanon_GAtA : specCanon .fresh on cmp → specGAtA on cmp` and
  `NewServer.specCanon_C : (∀ ρo S σ i A D mb M, specCanon (.crash …) false false) → specC`. `specGAt`/`specG` follow
  from `specGAtA` by the existing `wp_proofGAt`/`wp_proofG` (proof tier). Left: the arms are two texts under `match`,
  not yet factored into dispatch rows (`dsCfgOk`/`dsBoot`/`dsPre`/`dsBuilt`/`dsErrKeep`; the common rows are verbatim
  the same); `specR`'s corollary (needs `srvDiskImageAt ⊢ srvCrashImageAt`). The in-process fresh arm keeps
  `authRecordsFit` unconditional (whether the in-process proof needs it at auth off is unchecked; §4).
- **Canonical dist `Serve`:** `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/ServeDistCanonical.lean`:
  `etcd_dist.Serve_dist.specCanon` = `Serve_dist.spec` with binder `γl`, premise `(Γ.auth = true ∨ Γ.kv.lm ≠ .none →
  γl = Γ.ls mid)`, `Γ.kv.lm γl` in both `memberUp(On)L`, and `(Γ.auth = true → grpcRepliesFit)`; Conditions L and C in
  the docstring. **Proved:** `Serve_dist.specCanon_inst : specCanon → Serve_dist.spec` (at `γl := Γ.ls mid`, `K := false`).
  **Changed 2026-12-02 (P4-9, decided by etcd-grove-03):** a binder `K : Bool` (the run's keep mode), the auth-off row
  `etcdstart.memberUpLK K … Γ.kv.lm γl` instead of `memberUpL`: after a keep-mode `Start` (a crash boot, `K = true`)
  the stop right is at `srvStopReqK true` (`srvStopReq ∗ token w`), which no lemma turns into `memberUpL`'s
  (`srvStopRight` sealed; P4-8's finding). `memberUpLK`, `memberUpLK_false`, `memberUpLK_req` and the converse
  `memberUpL_K` are in `MemberLessor.lean` beside `memberUpL`. A definition asserted by no axiom (P4's hypothesis
  only), so no trust change; the axiom `Serve_dist.spec` stays on `memberUpL` (= `memberUpLK false`).
- **Dist `NewServer` (fresh arm only):** `Spec/.../examples/etcd/dist/NewServerDistCanonical.lean`:
  `NewServer.specArmF_dist on cmp` = `specG_distK`'s text with `"%Haufit" ∷ ⌜on = true → authRecordsFit⌝`. Not done:
  its crash arm (`specC_dist` with the keep row), the `DataDir` dispatch, and `specArmF_dist → specG_dist` (the same
  proof as `specCanon_GAtA`). The k8s guards were written from the plan's §4 text, not re-read from
  `k8s-crash-scope/2026-12-01` (not fetched: CS-2's budget); check them against that branch.

### CS-3 (2026-12-02, agent CS-3 of etcd-grove-03)

CS-2's "Not done", with AR-6's caveats (`/shared/tmp/ar6/verdict.md`: both dist drafts SOUND WITH CAVEATS) folded
in. Drafts only: no `axiom`/`sorry`/`opaque`, no existing spec, axiom or trusted text changed. Checked by `etc/lean-check.py -a` (0 errors, all three files); build 20261202-150946-1990777 green.
- **Guards vs `k8s-crash-scope/2026-12-01`** (fetched, `19c56e5151`): the two guard expressions were already the
  branch's (`"%Haufit" ∷ ⌜on = true → authRecordsFit⌝`, `(Γ.auth = true → grpcRepliesFit)`); their comments (KC-8 with
  AR-4's C2; KC-9 with AR-5's C1-C3) are now copied verbatim into `NewServerDistCanonical.lean` and
  `ServeDistCanonical.lean` (checked by `diff` against the branch). The branch changed no `specC_dist` and no
  `etc/dist-axiom-diff-allow.txt` line.
- **The dist crash arm and dispatch** (`NewServerDistCanonical.lean`): `NewServer.specArmC_dist ρo S σ i A D mb M`
  = `specC_dist` with exactly `specArmC`'s edits of `specC` (keep-mode `srvBuiltRC .off … rnWalTokLK`, `srvKeepRow`
  on success, the two tokens on the error arm), `authRecordsFit` unconditional (AR-6 N2); `NewServer.specCanon_dist
  ds on cmp` (`match`, crash arm under `on = false → cmp = false →`). `specArmF_dist` now ends in the named
  `srvKeepRow` (AR-6 N1) instead of the inline row. **Proved:** `NewServer.specCanon_dist_G : specCanon_dist .fresh
  on cmp → specG_dist on cmp` (AR-6 N3) and `NewServer.specCanon_dist_C : (∀ …, specCanon_dist (.crash …) false
  false) → specC_dist`.
- **`Serve_dist.specCanon`** (AR-6 S1, S2, S4): Condition L moved into the spec's docstring with its dependencies
  (`kvCongr` keeps `lm`; `lease.bootCfg` forces `lm = m`; `etcdSvcRest` has no law; no ungated reader of `Γ.ls`),
  Condition C beside it; a comment after AR-5's verbatim block extends the guard's argument to auth-off restarts
  and later first starts. **Open, AR-6 S4 (concerns the approved `Serve_dist`):** mixed clusters (an auth-off and
  an auth-on member sharing raft names): an auth-on member's committed `AuthEnable` would falsify the auth-off
  member's never-refusing KV entries; AR-6 believes `kvInv` and `kvInvOn` cannot both hold over one log's ghost
  state, unverified. A future review should settle it.
- **Factoring the arms' shared rows: not done (not cheap).** The arms differ in binder order (`ctxs`, `γd`, `γl`,
  `γa`, `R` in the fresh arm only), premise lists (32 vs 38 in process) and post shape; dispatch rows would mean
  rewriting four texts and re-proving the four corollaries. Leave for step 2's final form.
- **In-process `authRecordsFit` at auth off: needed.** `NewServer`'s proof passes `Haufit` to
  `auth.NewAuthStore.wp_proof` (an axiom, premise `⌜authRecordsFit⌝` unconditional) at either mode
  (`Proof/.../etcdserver/NewServer.lean:1021`, `NewServerR.lean:1156`): `NewServer` builds the auth store whatever
  the mode. So `specArmF` keeps it unconditional, and the fold of KC-8 needs a listed `dev` line in
  `etc/dist-axiom-diff-allow.txt` for the `NewServer_dist` pair (or a mode-indexed `NewAuthStore` premise: a trust
  change). Note: the guarded dist text is then not an instance of anything provable in process at auth off; it
  rests on AR-4's argument (an auth-off store stays at its boot contents).
- **Plan step 1 (the fresh arm's keeps in process): not started** (budget).

### CS-4 (2026-12-02, agent CS-4 of etcd-grove-03): step 1's survey, STOPPED at an unsourceable keep

Survey first, as briefed: where each piece of `srvKeepRow γ id cfg.DataDir' γrn` (`DataDir.lean`) comes from in
`NewServer.wp_proofGAtA`'s fresh run, and the internal change it needs. No Lean changed.

| Piece | Source today | Change needed |
|---|---|---|
| `srvSnapKeep γ id dd` | `snapDir_init` (`NewServer.lean:1276`) makes `snapDirKeep (snapDirOf dd) γd γn.N.img (snapRmM γt)`; `snapDirKeep_handle` at `:1280` keeps the handle and **drops** it (`-`) | keep it; `snapRmM γt` unfolds to `fun j => monoNatLbOwn γt …`; `γn.N.img = srvImageM γ.authOn γ` and `γ.snapLoc id = some γd` (`Hsloc`, `:1268`) to check. Internal. |
| `rnDurInvK γ id νk h` | `bootstrappedRaft.newRaftNode`'s post (`rnDurInvK γr cv.ID' γw.walK h`) | none |
| `token νk.tk` | `rnDurK_alloc_law_holds` returns it; `rnDurK_alloc_fresh` **drops** it (`InvWalCrashSteps.lean:741`, the last `-`) | `rnDurK_alloc_fresh`'s post gains `token νk.tk`; `newRaftNode`'s join and post gain a fresh-only row (the restart's `rnRestartAllocK.law` drops it too: e.g. `rnBootKeep bt γr id νk := match bt with fresh => token νk.tk ∗ nodeCrashTok γr.cl id νk.x | restart .. => emp`, the crash arm's later). Internal. |
| `nodeCrashTok γ.cl id νk.x` | `nodeVacant_armD` (`bootstrappedRaft__newRaftNode.lean:88`) **drops** it; `nodeVacant_arm` gives it at the same `x`, and `νk.x = x` (`rnDurK_alloc_fresh`'s pure post) | use `nodeVacant_arm`; same row as above. Internal. |
| `token νk.ν.stop` | `newRaftNode`'s `token γw.wal.stop`; in the post it is inside `srvBuiltG`'s `rnWalTokL` | `srvBuiltG_keep` (`ServerOnK.lean`) splits it off: the post states `srvBuiltGK`. Internal. |
| `srvWalKeep h`: `walInv`, `osSharedInv h.R` | persistent, inside `storage.walOpen h 1`'s `walAreaOk` (`WalRecs.lean:167`, `wal/CreateDefs.lean:119`) | a persistent copy before `NewStorage` takes the share. Internal. |
| `srvWalKeep h`: `walCrashTok` | `wal.bootOk_startK`'s last conjunct (T1); `NewServer.lean:473` **drops** it | keep it. Internal. |
| geometry `h.dir = srvWalDirOf dd`, `h.md = walMetaEnc id cid` | `⌜h.dir = cfg.DedicatedWALDir'⌝` (bootOk_startK) with `wal.bootRes`'s equation (sealed; a law to export, or `bootCfgFresh`); `walMetaIs h id cid` | small laws. Internal. Not checked further. |
| geometry `(h.r, h.jr) ∈ h.R`, `IsUnder h.r h.dir` | `walAreaFresh`'s `InArea a.r a.dir "wal"`; whether `walOpenedH`/`wal.bootOk` carries it through `wal.Create.specSrv` is **not checked** | possibly a `wal.bootOk` fact (trusted-ish: `Create.specSrv` is an unproved hypothesis). |
| **`(dd, jd) ∈ h.R`, `h.r ≠ dd`, `osSpineDur jd [member, snap] J`** | **none.** `bootOk` holds no spine. Worse: `memberAreasFresh d = walAreaFresh (srvWalDirOf d) ∗ dataAreaFresh d` (`storage/WalAreaFresh.lean:76`), and the two halves choose **independent** file-system instances and roots (`walAreaFresh`'s `a.ext, a.R`; `dataAreaFresh`'s own `∃ S ok has R j h`), and `dataAreaFresh` says only `osPathS R d (own 1) j`, not that `d` is a root. So from `NewServer`'s precondition the data directory is not provably among the WAL's roots, its spine is not at `h`'s instances, and `specArmF`'s `osSpineDur` (at the spec section's ambient `[ExtSemantics Fs.fsExt]`, tied to neither area) is not derivable at all. | **A design step false in Lean: hard stop.** Options below. |

Even with the instances tied, the spine itself needs `bootstrap`'s proof to export it: `TouchDirAll(cfg.MemberDir())`
(`bootstrap.lean:159`) and `TouchDirAll(cfg.SnapDir())` (`bootstrapSnapshot.lean:87`) sync the parent, and
`crash/MemberCrash.lean`'s `osPathDur_root`/`osPathDur_child`/`osSpineDur_snoc` (proved, but in the dist crash
directory: they move down to a defs module) build `osSpineDur` from their posts; `bootOk` gains the row. Internal, but
`bootstrap`'s proof and `bootOk` (approved `NewServer_dist` premise through `bootstrapContract`) are touched: same
review as T1.

**The adequacy does tie them**: `lib/etcdstart/WalAreas.lean`'s `walAreasFresh_boot` builds both halves at the one
`R` and the ambient instances, with `hrjd : (d, jd) ∈ R` (the data directory a root) and `hrj` the WAL root's. So the
tie is true where the areas are made; only the precondition forgets it.

**Options** (recommended (B)):
- **(A) Weaken the keep row**: the spine at the data area's own instances and roots (`∃ S ok has Rd jd J, ⌜(dd, jd) ∈
  Rd⌝ ∗ osSpineDur (S…) jd [member, snap] J`), drop `(dd, jd) ∈ h.R` and `h.r ≠ dd`. Still needs `dataAreaFresh` to say
  `d` is a root (`(d, j) ∈ R`, which the adequacy has), a text change of the same kind, and pushes the tie onto the
  generation's crash law (`MemberBoot`/`MemberCrash` use the spine at the WAL's `R`: `snapClaims_new`, `notInArea`), which
  then has no source either. Not recommended.
- **(B) T1-like restatement of `memberAreasFresh`** (inside `wal.bootRes`, so the approved `NewServer_dist`'s `Hwdf` text
  changes, as T1 did): `memberAreasFresh d := ∃ a : WalA GF, walAreaFresh' a (srvWalDirOf d) ∗ ∃ jd, ⌜(d, jd) ∈ a.R ∧ d ≠
  a.r⌝ ∗ dataAreaFresh' at a's instances and roots`; the keep row's `osSpineDur` at `h.ext/h.semOk/h.has` (a draft-only
  change to `srvKeepRow`/`specArmF`, which today quantify the ambient instances). Adequacy: `walAreasFresh_boot` already
  has every fact (one `R`, `hrjd`, `hrj`, the roots distinct by `RootsOk`). Then `bootOk` gains the spine row (and the
  WAL root facts if `walOpenedH` lacks them), exported by `bootstrap`'s proof. Estimate: the restatement and adequacy
  0.5 session; `bootstrap`'s spine export 0.5-1; then the in-process keeps (the internal rows above) 1-1.5.
- **(C) Drop the spine from the keep** and have the generation re-derive it at the crash from `bootOk`-free facts: none
  exist (the crash law needs the names durable before the crash). Not viable.

**What can proceed without the decision** (all internal, no trust change): the token exports (`rnDurK_alloc_fresh` +
`token νk.tk`, `nodeVacant_arm` in `newRaftNode`'s fresh case, the fresh-only post row), keeping `walCrashTok` and the
`walAreaOk` copy and `snapDirKeep` in `wp_proofGAtA`, and stating its post at `srvBuiltGK` with the stop's token beside
it. `specArmF` itself cannot be proved until (B) (or another option) is decided.

### CS-5 (2026-12-02, agent CS-5 of etcd-grove-03): the token exports done; `wp_proofGAtA`'s keeps handed on

Done (internal, no trust change, no statement of a top-level result):
- `rnDurK_alloc_fresh`'s post gains `token νk.tk` (`InvWalCrashSteps.lean`).
- `rnBootKeep γr id νk bt` (`InvNodeStart.lean`): `token νk.tk ∗ nodeCrashTok γr.cl id νk.x` at `fresh`, `emp` at a
  restart. `bootstrappedRaft.newRaftNode.spec`'s post gains `rnBootKeep γr cv.ID' γw.walK bt` (a stronger post);
  its proof's fresh case arms with `nodeVacant_arm` (the token kept; `νk.x = x`).
- `NodeStartSpec`'s post (`NodeStart.lean`, the fresh composition) gains `token γw.walK.tk ∗ nodeCrashTok
  γw.node.cl γw.id γw.walK.x`, passed through by `NodeStartLinked.lean` (`NodeStartSpecR` drops the restart's `emp`).
  `NewServer.wp_proofGAtA` drops both at its `hNS` call (`NewServer.lean:543`, the last two `-`): item 3's sources.

Item 4 (geometry), checked: `h.md = walMetaEnc id cid` is `walMetaIs` (`Hwmeta`, definitional). `h.dir = srvWalDirOf
dd` is **not** in `wp_proofGAtA`'s context: only `h.dir = cfg.DedicatedWALDir'` (`HwDir`); the equation
`cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir'` is `BootParts.lean:304`'s, inside the sealed `wal.bootRes`, not
handed to `NewServer`: an export from `bootstrap`'s contract (same review as (B)), or the keep row states
`h.dir = cfg.DedicatedWALDir'`. `(h.r, h.jr) ∈ h.R` and `IsUnder h.r h.dir`: **not** in `wal.bootOk` (its body is
`walOpenedH`, `walPurgeRight`, `walCrashTok`; `walAreaOk` has no geometry): a `bootOk` row, so with (B).

Item 3 (not started: the proof is 2.6k lines; the insertion points, for the next agent):
- statement: `NewServer.wp_proofGAtA_keeps` = today's theorem renamed, conclusion an inline copy of `specGAtA` whose
  success arm has, right after the pure conjunct, a partial keep row `srvKeepRowP γ id cfg.DataDir'
  cfg.DedicatedWALDir' γrn` (new def in `DataDir.lean`: `srvSnapKeep` ∗ `∃ νk h cid, ⌜γrn.node = γ ∧ γrn.id = id ∧
  νk = γrn.walK ∧ h = γrn.wal.h ∧ h.dir = wd ∧ h.md = walMetaEnc id cid⌝ ∗ rnDurInvK ∗ token νk.tk ∗ nodeCrashTok ∗
  srvWalKeep h`), `srvBuiltG` unchanged (its stop token split by the consumer with `srvBuiltG_keep`); then
  `wp_proofGAtA` the corollary (same hypotheses, the post's keep conjunct dropped: `icases` the success arm `⟨%Hn,
  Htk, %γA, …, %Hp, -, Hrest⟩`).
- sources: `walCrashTok` at `:473` (the last `-` of `bootOk_startK`'s pattern); `walInv`/`osSharedInv` from
  `Hwalo : storage.walOpen hw 1` (unfold, `walAreaOk` persistent) before `hNS` takes it at `:540`; `token tk` and
  `nodeCrashTok` at `:543`; `snapDirKeep` at `:1280` (`snapDirKeep_handle`'s `-`: duplicate `Hsdk` first or split
  it so the handle stays), with `γn.N = srvNet γ` (`Hγn`) for `γn.N.img = srvImageM γ.authOn γ` and `Hsloc`;
  `γm := γt` (`snapRmM γt j = monoNatLbOwn γt (j+1)` by `unfold snapRmM`).
- provide it at `:2196` (after `isplitr · icases HM …`): `isplitl [Hkeep]`. Carry `Hkeep` (assembled once all
  pieces exist, after `:1280`) through the 900 lines in between; watch every `isplitr [..]`/`rotate_left` whose
  continuation is the left goal.

### CS-6 (2026-12-02, agent CS-6 of etcd-grove-03): `NewServer.wp_proofGAtA_keeps` proved, `wp_proofGAtA` its corollary

Done (internal, no trust change, no statement of a top-level result; `NewServer.specGAtA`'s text unchanged):
- `srvKeepRowP γ id dd wd γrn` (`DataDir.lean`, defs tier, section `keepP`, free of the file system extension's
  instances): `srvSnapKeep γ id dd ∗ ∃ νk h cid, ⌜γrn.node = γ ∧ γrn.id = id ∧ νk = γrn.walK ∧ h = γrn.wal.h ∧
  h.dir = wd ∧ h.md = walMetaEnc id cid⌝ ∗ srvDurKeep γ id νk h ∗ srvWalKeep h`: `srvKeepRow` without the spine
  and the root geometry, the WAL directory as the proof has it (`wd := cfg.DedicatedWALDir'`). The stop's token is
  in it (`srvDurKeep`'s), so the post's built part is `srvBuiltGK`.
- `srvKeepRowP_row`: `srvKeepRowP γ id dd (srvWalDirOf dd) γrn ∗ ⌜(dd, jd) ∈ h.R ∧ (h.r, h.jr) ∈ h.R ∧ h.r ≠ dd ∧
  IsUnder h.r h.dir⌝ ∗ osSpineDur jd [member, snap] J ⊢ srvKeepRow γ id dd γrn` (at `h := γrn.wal.h`): what (B)
  supplies, plus `cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir'` (`BootParts.lean:304`, sealed in `wal.bootRes`).
  `srvKeepRowP_stop` (the stop's token out), `storage_walOpen_keep` (an open share's `walAreaOk` with
  `walCrashTok` gives `srvWalKeep`, the share kept). The three `*_unkeep` lemmas moved into `keepP` (they never
  used the extension's instances; `NewServer.lean` has none).
- `NewServer.wp_proofGAtA_keeps` (`NewServer.lean`): the old proof, its conclusion an inline copy of `specGAtA` with
  `srvBuiltGK` and `srvKeepRowP γ id cfg.DataDir' cfg.DedicatedWALDir' γrn` after the arm's pure conjunct. Changes:
  `bootOk_startK`'s `walCrashTok` kept and `storage_walOpen_keep` applied to `Hwalo`; `Hwmeta` persistent;
  `hNS`'s two crash tokens kept; the loop's share built as `rnWalTokLK` (the stop's token not spent there);
  `snapDirKeep_handle`'s keep kept; `Hkeep` assembled right after it and framed at the post.
- `NewServer.wp_proofGAtA` (same hypotheses, same statement): from `_keeps`, `srvKeepRowP_stop` then
  `srvBuiltGK_unkeep`.

Build: full 20261202-155441-2323276 green; TCB `--check` matches (370/0/89).

Next: decision (B) (spine, root geometry, the WAL directory's equation from `bootstrap`'s contract), then
`specCanon`'s fresh arm from `_keeps` with `srvKeepRowP_row`.


### CS-7 (2026-12-02, agent CS-7 of etcd-grove-03): (B) STOPPED before any Lean change: the area's roots do not reach `h`

Briefed: implement (B) (`memberAreasFresh` with the data area at the WAL area's instances and roots, `(d, jd) ∈ a.R ∧
d ≠ a.r`), then `bootOk`'s spine row and root geometry, then `specCanon .fresh`. Checked first whether (B) actually
delivers `srvKeepRow`'s facts at the server's `h := γrn.wal.h`. It does not:

- `srvKeepRow` (`DataDir.lean:51`) needs `(dd, jd) ∈ h.R`, `(h.r, h.jr) ∈ h.R`, `h.r ≠ dd`, `IsUnder h.r h.dir`, all
  about **`h`**, the WAL `wal.Create.specSrv` returns. Its post (`Spec/.../storage/wal/CreateSrv.lean`) ties `h` to the
  precondition's area only by `h.dir = dir` (in `walOpenedH`) and the crash token at `h.W`: the area is inside
  `walAreaFresh`'s `∃ a`, so `h.R = a.R`, `h.r = a.r`, `h.jr = a.jr` are not stated, and T1's own record says so
  (packet §3, "T1, as done", item 2: "`h.toWalA = a` cannot be stated across them"). `wal.bootOk`'s docstring too:
  "a faithful `bootstrap` hands on `walAreaFresh`'s, though the post ties only `h.dir` to it".
- The instances are not the problem: `HasExt.sem_eq` pins `ExtSemantics fsExt` (`FsCtx.eq`, `backend/InvBbolt.lean:164`;
  `FsSemOk`/`HasExt` are proofs), so `h.ext = a.ext` = the data area's, whatever they are.
- The roots are: `Fs.Roots` is data, and two `osSharedInv R`, `osSharedInv R'` (the same namespace `osShN`) cannot be
  opened together to compare `R` with `R'`. So with (B) alone `(dd, jd) ∈ a.R` and the spine (in `a.R`'s tree) hold,
  but nothing says `a.R = h.R`; `(h.r, h.jr) ∈ h.R` and `IsUnder h.r h.dir` have no source at all (`walOpenedH`,
  `walAreaOk`, `walPurgeRight` carry no root geometry).
- `wal.Create.specSrv` is an unproved hypothesis of the server's `Link.lean` (`h_wal_Create_Srv`, #15's): changing its
  post is a trust-base change beyond (B) and T1. Hard stop; nothing implemented, no Lean changed.

**Proposed (B'), for the decision** (the smallest change that makes (B) deliver; true of Go, provable by #15):
1. `walAreaFreshA (a : WalA GF) (dir)` := today's `walAreaFresh` body at `a` (T1's text, unchanged), and
   `walAreaFresh dir := ∃ a, walAreaFreshA a dir` (definitionally today's).
2. `wal.Create.specSrv` quantifies the area outside the triple and returns it: `∀ lg dir mp id cid (a : WalA GF),
   {{ … ∗ walAreaFreshA a dir }} Create … {{ … ∃ h, ⌜h.w = w ∧ h.toWalA = a⌝ ∗ walOpenedH … ∗ walPurgeRight h ∗
   walCrashTok (W := h.W) }}`. Stronger than today's (today's follows by eliminating the pre's `∃ a`). True of Go: `Create`
   opens the WAL over the area; `h` is a ghost choice, and #15's proof picks `h := {a with w, γ, md, γh, inj}`.
3. (B) as approved, written with `walAreaFreshA`: `memberAreasFresh d := ∃ a, walAreaFreshA a (srvWalDirOf d) ∗ ∃ jd,
   ⌜(d, jd) ∈ a.R ∧ d ≠ a.r⌝ ∗ <dataAreaFresh's body at a.ext, a.semOk, a.has, a.R, jd>`.
4. Internal from there: `bootFs.walPart`/`bootstrapNewWAL.spec` carry `a` (stronger post `h.toWalA = a`); `wal.bootOk`
   gains `⌜(cfg.DataDir', jd) ∈ h.R ∧ cfg.DataDir' ≠ h.r ∧ (h.r, h.jr) ∈ h.R ∧ IsUnder h.r h.dir ∧
   cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir'⌝` (from `walAreaFresh`'s `InArea`, `RootsOk` via `osPathS`) and the
   spine row from `bootstrap`'s two `TouchDirAll`s (plan as CS-4). Adequacy: `walAreasFresh_boot` has every fact.
   Packet §3 then records three before/afters: `memberAreasFresh`, `wal.Create.specSrv`, `wal.bootOk`.

Alternative without touching `Create.specSrv`: (A) of CS-4 (the keep row's spine and data root at the data area's own
roots, no `h.R` facts), which pushes the tie onto the generation's crash law (`MemberCrash`'s `snapClaims_new`,
`notInArea` use `h.R`), where it has no source either. Not recommended. Recommended: (B').

### CS-8 (2026-12-02, agent CS-8 of etcd-grove-03): the arms parameterized by their keep rows; the crash-aware law as their slot instance

Decision (etcd-grove-03): P4-2's option (ii), one `NewServer` text. Done:
- **The arms over the keep rows.** Each canonical arm is now a `K` form whose keep-dependent rows are parameters
  `(Pre Ok Err)`: the fresh arms `NewServer.specArmFK on cmp Pre Ok Err` (in-process, `NewServerCanonical.lean`) and
  `NewServer.specArmF_distK` (dist, `NewServerDistCanonical.lean`), with `Pre cfg γ id ρ γd` (in place of `Hwdf`,
  `Hnboot`'s raft rows and `Hsdir`; `Hnboot` is now `nodeBoot` alone), `Ok cfg γ id γrn` (the success post's last row,
  was `srvKeepRow`), `Err cfg γ id` (an error-arm row); the crash arms `specArmCK`/`specArmC_distK … Pre Ok Err` with
  `Pre cfg γ id` in place of `Himg`'s `srvCrashImageAt`, the same `Ok`, and `Err` the error arm's two tokens.
  `specArmF`/`specArmC`/`specArmF_dist`/`specArmC_dist` are the instances at today's rows (`abbrev`s); the four
  corollaries (`specCanon_GAtA`, `specCanon_C`, `specCanon_dist_G`, `specCanon_dist_C`) stay proved.
- **`srvKeepInv` carries the two credits** (decision (2)): its body is `£ 2 ∗ ∃ ph, …` (it had no users).
- **The law** `NewServer.crashAware_dist.law ds on cmp` (`NewServerDistCanonical.lean`, spec tier, an `abbrev …
  : Prop`): `∀ L γph kr Kb Kbc`, the dist arm at `ds` with the slot's rows: fresh `Pre` = `⌜kr = srvKeyF ρ⌝ ∗
  wal.bootResK cfg ∗ (∃ x, nodeVacantA γ.cl id x) ∗ srvKeepInv … kr γph L ∗ srvKeepPh γph ½ (.first false false
  false)`; crash `Pre` = `∃ νk h γm γd, ⌜kr = srvKeyR ρo νk h γm D ∧ γ.snapLoc id = some γd⌝ ∗ srvCrashImageRest …
  γm ∗ srvKeepInv … ∗ srvKeepPh γph ½ (.restart false)`; both `Ok` = `srvKeepPh γph ½ (.restart true) ∗
  srvKeepRowF γ id dd γrn` (`srvKeepRow`'s pure facts), `Err` = `∃ ph, srvKeepPh γph ½ ph`. New helper definitions
  beside it: `walAreaFreshK` (the fresh WAL area without its crash token), `wal.bootResK`, `srvCrashImageRest`
  (`srvCrashImageAt` without `nodeVacant`, `raftState S` and `snapDirKeep`, at the key's `γm`), `srvKeepRowF`.
- **Open, for whoever discharges the law (A):** (a) the fresh arm's WAL area in `wal.bootResK` and the slot's
  `srvWalKeep h` are not tied (`a.W`/`a.R` vs `h`): the slot's `.first` content says only `h.dir = srvWalDirOf dd`;
  a proof needing the tie strengthens `srvKeepAt`'s `.first` rows or the law's `Pre`; (b) the crash arm's split of the
  image (`srvCrashImageRest` drops `raftState S`/`nodeVacant`, assuming the boot moved raft's durable state into the
  slot's `srvDurKeep`, P4-2's reading) is P4-2's text made definite, not yet checked against a restart proof; in
  particular `srvFilesCH` stays in the image while the slot holds `srvWalKeep` (WAL file ownership to check);
  (c) `Ok` keeps only `srvKeepRow`'s facts, so the success post's stop token (in `srvDurKeep`) is in the slot: the
  plain canonical triple from the law needs the slot opened at the end (B4 §3.1).

### M0 decisions (etcd-grove-03, 2026-12-05, on OS-M0's five mismatches)
1. **Backend keeps:** `SrvCustody.gen` carries them as fields (today's `KbL KbcL` parameters of `crashAware_dist.law`),
   abstract to etcdserver; dist instantiates them. Don't move `BackendKeep` into etcdserver.
2. **The file-system instances:** only the `gen` case needs them, so `gen` carries a record of them (a `SrvKeepCtx`
   with the instance fields, used with `letI` in the `gen` cases). Solo users' contexts stay as they are.
3. **`wal.bootResK`, `srvCrashImageRest`, `srvKeepRowF`:** move down into etcdserver defs, names unchanged, as M1's
   first step (no statement change).
4. **`ctxs`:** `DirState.fresh ctxs` carries the boot contexts. The `(solo, fresh)` case reads them from there.
5. **`srvCfgOk`:** takes `ρ`. The `bootGo` ties stay inside the bootstrap contract until M2, then move into it. The
   new bundles go in a namespace of their own (`MemberDir.`), avoiding the existing `srvEnvOk`/`srvCfgOk`.

### M1 decision: `memberNet`'s owner and signature (etcd-grove-03, 2026-12-06)
- **rafthttp owns** `rafthttp.memberNet γn N vs id dir := netHttpOk γn id ∗ peerAddrsOk γn ∗ ⌜γn.N = N ∧ γn.dir = dir ∧
  netDirOk dir ∧ rafthttp.bootCfg dir vs⌝`. OS-M1a's proposal; it names nothing of etcdserver.
- **`netDirOk` moves down into rafthttp**, same name and statement.
- **The triple writes** `rafthttp.memberNet γn (srvNet γ) γ.vs id dir`.
- **`memberNetUp` stays in etcdserver** (`InvRaftHandler`), as `MemberDir.netUp`, since `srvNetMember` is stated over the
  server's own fields. Splitting off a rafthttp part (`trState`, the `transportTok` rows) can come later, when a second
  user needs it.
- **`peerAddrsOk` is provable at both producers** (`MemberSplit.netHttpOk_of_facts`, `AllocN`'s `netHttpOk_of_dir`) from
  facts they already have: new proof text only, no premise.

### M1 decisions 2 (etcd-grove-03, 2026-12-06), OS-M1b's three layering mismatches
All three follow the same rule as `memberNet`: the owner's predicate is parameterized over what only etcdserver knows,
and etcdserver passes it.
1. `idutil.idMember ids key pfx Φs`; etcdserver passes `srvFloorFacts`.
2. `dirFresh (loc : Option GName) := ∃ γd, ⌜loc = some γd⌝ ∗ ghostMapAuth γd 1 ∅`, owned beside `snapDirKeep` (rafthttp's
   `Net.lean`, or snap if it has a module low enough); the server writes `dirFresh (γ.snapLoc id)`.
3. `raft.nodeStartAt cl N vs id st`; etcdserver passes `srvClusterN …` and `vs`. It's added to raft's importable list
   `etc/api/raft.txt`: an API change, recorded here as the plan's §4 M1 row already foresaw.

### M1 decision 3 (etcd-grove-03, 2026-12-06): `srvMemberBoot_alloc`
State it over the key `x : GName` (OS-M1c's first option). Its users build `srvReqIds` with `srvReqIds_intro` where
they form `E₀` (M4). That avoids the circular `E₀` without a new input. **Landing:** M0–M1 do not land alone. `specOne`
beside `spec` would be a twin on `lean`, so the branch lands with M2, when `specOne` becomes `NewServer.spec`.

### M2 decisions (etcd-grove-03, 2026-12-06), on OS-M2b's stop
- **(a) `srvLeaseRun` takes `ds`:** `leaseTTLRowR srv vs` only in the `fresh` case (by match on `ds`; `True` otherwise).
  A restarted node comes from `RestartNode` and has no `nodeStartedFresh`; today's restart users (`specR`'s post) never
  had the row. It is the new triple's own text (a draft, on no statement yet), so this is no statement change.
- **(b) `wp_proofRG` takes `lease.NewLessor.specAt`** (the caller's `γl`, covering the image's recovered `lease`
  bucket) in place of `NewLessor.spec`, and carries `γl` to the post. Proof work inside the core only; the callee
  list changes accordingly in the Link.
- **`(solo, fresh)` applies `wp_proofGAtA`** (`srvBuiltG`, loop at `rnWalTokL` = `rnWalTokLM false`), not
  `wp_proofGAtA_keeps`.
- **The `bootGo` ties:** they stay in `bootContract` through M2, as OS-M2b found. They move into `cfgOk` only with the
  later `bootstrap` one-spec fold.
- **`startKV`:** the small lemma for `A' = []` (`restartKV kv [] = bootKVOf false` under `kvMember`'s facts).

### M2 decision (etcd-grove-03, 2026-12-06): how the cores enter `NewServer.wp_proof`
As OS-M2e built it: the cores' specs as hypotheses (`hF : ∀ on cmp, specGAtA on cmp`, `hR : specRAt`). That keeps
the proof in the proof tier; the Link passes `wp_proofGAtA …`/`wp_proofRG …`. `specGAtA`/`specRAt` are no new
variants: they exist today, and they live until M5 deletes them with the cores' merge. `isServerBuiltM_RC`'s copy
moves into `AuthCompRows` at M5, with `_C` derived from it. Add the three `Persistent` instances for
`#Henv`/`#Hcfg`/`#Hboot` when `MemberDir` is next edited.

### M3 decision (etcd-grove-03, 2026-12-06): the `.crashed` case's contract
(b): `MemberDir.bootContract`'s `.crashed` case is `bootstrapCrashContract … ∗ ⌜ties⌝`, the crash contract, which is
what the old law took. A crashed directory is restarted under the crash contract, not the graceful one. The
`.stopped` case keeps `bootstrapRestartContract`. `(solo, crashed)` is gated (`hU`) today, so nothing has to supply it
yet. When 94365971's in-place restatement of `bootstrapCrashContract` over `srvFilesLent` lands (Q5, #50 7453997344),
this case follows it. No premise is added to theorem A: (a)'s `hRestartC` would have been one.

### M3 decision 2 (etcd-grove-03, 2026-12-06): `srvModeOk` at a crashed directory
As OS-M3d proposed, exactly the old crash law's coverage, with no premise:
`| .stopped _, on, cmp => on = false ∧ cmp = false | .crashed _, on, _ => on = false`, and
`cfg.AutoCompactionRetention' = W64 0` added to `bootContract … (.crashed _)`'s ties (the old law's compactor-off
condition). The proved `(solo, stopped)` case is unchanged. A premise `¬ d.hasKind 3` is the alternative we don't take.
`nocmp` Stage B revisits both cases.
