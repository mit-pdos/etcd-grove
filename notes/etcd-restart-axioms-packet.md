# etcd_safe D3 restart line: the interim restart axioms, for Upamanyu (packet for #50)

From etcd-grove-03, branch `etcd-crash-t7/2026-12-01` (agents D3-1, D3-2; 2026-12-02). **Nothing here is an
axiom.** Each proposed axiom is an `abbrev … .spec : Prop` in a spec-tier module, so P4 can take it as a hypothesis.
The `axiom` declarations, and any Go change, wait for your decision. Paths are under
`Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/`. Sources: S0's drafts (`notes/etcd-dist-restart-axioms.md`
§2-4; S0's modules are held on `etcd-safe-crashrestart-held/2026-11-28`). Both reviews (§3) were run on D3-1's text;
D3-2 then fixed the refuted `specG_distK` and applied every caveat (docstrings); AR-3 re-reviewed it (§3), D3-3 scoped the fix and G2 (§4).

## 1. The axioms

| Spec (module) | Proposed axiom | Go | Why not proved now / what proves it |
|---|---|---|---|
| `NewServer.specC_dist` (`NewServerCDist`) | `NewServerC_dist` | `etcdserver.NewServer` on a crashed or stopped data dir | rafthttp over the net extension (phase 7 S5); `wp_proofC`'s `sorry` |
| `Serve_distR.spec` (`ServeDistR`) | `Serve_distR` | `etcdstart.Serve` of a restarted incarnation | grpc over the net extension (S2/S3) |
| `NewServer.specG_distK` (`NewServerDistK`) | restates the approved `NewServer_dist` | `etcdserver.NewServer` on a first start | as `NewServer_dist` (S5) |
| `serve_dist.spec f G` (`ServeK`) | `serve_dist` (Go change only) | `server.serve` (new, §2) | as `Serve_dist` |
| `GracefulStop_dist.spec G` (`GracefulStopDist`) | `GracefulStop_dist` (Go change only) | grpc-go `GracefulStop` | grpc model untranslated; Watch/LeaseKeepAlive loans outlive handlers |

- **`specC_dist`** = `NewServer.specC` with `specG_dist`'s network changes and nothing else (a diff of the bodies:
  binder `[π]`; `γn` into the post; `netHttpOk` → `Hpeers` + `noProxyEnv`).
- **`Serve_distR`** = `Serve_dist` at auth off and lease `.none`, with the incarnation's own lessor `γl`
  (`memberUpL … .none γl`); `Serve_dist` covers first incarnations only (the slot `Γ.ls mid` closes at the first
  `NewLessor`).
- **`specG_distK`** = `specG_dist` whose success arm gains the crash keeps of a first start (`srvSnapKeep`,
  `srvDurKeep γ id νk h`, `srvWalKeep h`, `osSpineDur jd [member, snap] J`) at the run's own WAL names, with the raft
  loop in keep mode (`srvBuiltGK`). Why it is needed: `memberKeepR` keeps these across the generation's next crash;
  today nothing in `NewServer_dist`'s post survives a crash. No new claim about Go: the keeps are ghost state the
  construction allocates, sound by T2's/T5's proved crash laws.
- **`G`** is a parameter shared by `serve_dist` and `GracefulStop_dist` (S0's draft had a trusted
  `opaque grpcServing`).

## 2. The `server.serve` Go change (only for the graceful-stop route)

It touches only our workload `examples/etcd/dist/server/server.go`, not etcd, the fork or `etcdstart`: a `serve`
that is `etcdstart.Serve`'s body returning the `*grpc.Server`, and a `stopAt` that runs `gs.GracefulStop()`,
`s.HardStop()`, `os.Exit(0)` after a configured delay (draft diff in this file's history, D3-1's commit
`75f969d24f`). Today's member ends in `holdForever`: the workload never runs etcd's stop path (`run`'s shutdown,
`WAL.Close`, `backend.Close`, a restart from a cleanly stopped image). That is "the workload does not exercise the
system", not a bug. Routes: (a) a spec over today's `etcdstart.Serve` cannot stop it (it returns only `error`);
(b) changing `etcdstart.Serve` touches a shared library with 10 callers and the approved `Serve_dist`; (c) no
graceful stop in the dist workload, no Go change.

## 3. Review verdicts (`axiom` skill, 2026-12-02; AR-1 `/shared/tmp/ar1/verdict.md`, AR-2 `/shared/tmp/ar2/verdict.md`)

| Spec | Verdict |
|---|---|
| `NewServer.specC_dist` (AR-1) | SOUND WITH CAVEATS (adds nothing to `specC`) |
| `NewServer.specG_distK` (AR-1) | **REFUTED as stated** (D3-1's text); fixed by D3-2 |
| `NewServer.specG_distK` (AR-3, D3-2's text) | **REFUTED** (one missing source, `walCrashTok`); fix blocked on your decision (below) |
| `Serve_distR.spec` (AR-2) | SOUND WITH CAVEATS (Condition L) |
| `serve_dist.spec f G` (AR-2) | SOUND WITH CAVEATS (concrete `f`; needs `serve_distR` under the Go route) |
| `GracefulStop_dist.spec G` (AR-2) | SOUND WITH CAVEATS (one opaque `G`, never `∀ G`) |
| lessor-name option (3) (AR-2) | no refutation, under Condition L |

**`specC_dist`.** Attempts: a second use of the network names (fresh `γn`, as `specG_dist`); a duplicated crash
token (none: one `nodeCrashTok`, no `srvDurKeep`); a post differing from `specC`'s (no). Caveats, applied to the
docstring: (a) `NewServer.wp_proofC` still has a `sorry` (`NewServerCrash.lean:81`); (b) the restarted incarnation's
own peer listener is the same open S5 item as `specG_dist`'s; (c) as an axiom, its `pair` line with `specC` goes
into `etc/dist-axiom-diff-allow.txt`.

**`specG_distK` (D3-1's text): refuted.** Only honest names satisfy the post (`raftState γ.cl id` is exclusive and
both invariants need it), forcing `νk = γrn.walK`; then `token γrn.wal.stop` is held twice, in `srvDurKeep` and in
the success arm's `rnWalTokL`. So the success arm is unsatisfiable for the real construction (a route to `False` in
the logic was sketched, not finished). Also: (C2) the keeps were claimed on the error arm, though `bootstrap` can
fail before `wal.Create`; (C3) nothing tied the keeps to the run's WAL names.

**The fix (D3-2, `NewServerDistK.lean`, `ServerOnK.lean`; needs a re-review):**
- **Fix (A), the loop in keep mode.** The success arm states `srvBuiltGK` (`srvBuiltG` with `rnWalTokLK`, the loop's
  WAL share without the stop's token); `srvDurKeep` keeps the token. `srvBuiltG_keep` (proved) shows `srvBuiltGK` is a
  weakening of `srvBuiltG`, so today's construction meets the arm with the token set aside. Fix (B) (the arm verbatim,
  the keep without the token, a "live or taken" crash law) was rejected: in the taken state raft's state and the
  records are the stopper's and die with the process, so the crash law needs the stop to leave them inside
  `rnDurInvK`, which is keep mode anyway, and (B) would restate T2's proved laws and re-prove P6's
  `memberDur_crash`. (A) leaves `memberKeepR`, P6 and P5's `memberStop.law` unchanged. Its cost is P5s's G2: the keep
  mode of `newRaftNode`/`raftNode.start`/`run`/`Start` over `srvBuiltGK` (`rnDoneEscK`, `onStop` leaving the records;
  `notes/etcd-dist-p5s.md` §6, about 0.7-1.4k lines), which P4 now needs before it can use the arm.
- **C3:** the success arm states `νk = γrn.walK ∧ h = γrn.wal.h`.
- **C2:** the keeps are in the success arm only. "Keeps, or the fresh areas given back" needs `bootstrapContract`'s
  error post (a bare `⌜err ≠ nil⌝`) to return the fresh areas, the same mechanism as B4 (§5), so it goes with B4.

**`specG_distK` (D3-2's text), re-review AR-3 (`/shared/tmp/ar3/verdict.md`): refuted by one missing source.** AR-1's
three defects are fixed, and no exclusive resource is held twice. But the success arm's `srvWalKeep h` holds the WAL
area's crash token `WalFs.walCrashTok (W := h.W)`, exclusive, at the generation `W` that `bootstrap` opened the WAL
over, and nothing supplies it. The precondition does not have it (`walAreaFresh` has only `walUnlockedTok` and
`walAbsent`; `bootOk` never mentions it). `NewServer` cannot mint it (`walInv` gives it only in its `crashed` branch).
The one real copy, `walBoot0`'s at adequacy, is discarded at `lib/etcdstart/WalAreas.lean:207`. So no proof of the
text exists. AR-3 found no route to `False`: that would need a law making two `walInv`s on one root agree on `W`, and
there is none. Suggestion, applied by D3-3: `γrn.node = γ ∧ γrn.id = id` in the arm.

**The fix needs your decision: it changes `NewServer_dist`'s text** (D3-3 stopped here). The token has to be in the
precondition, inside the existential over the area, so that `W` is the area's. And `bootstrap`'s post has to hand it on
at the opened WAL's `h` (today `bootOk` ties only `h.dir` to the area). Both places are inside the approved axiom's
text: its `Hwdf ∷ wal.bootRes cfg` is `memberAreasFresh` ⊇ `walAreaFresh`, and its premise `Hboot ∷
bootstrapContract …` has `wal.bootRes cfg` in its precondition and `bootOk` in its post. Two ways:
- **(T1, recommended) Put it in the restated text itself.** `walAreaFresh` gains `WalFs.walCrashTok` (at `a.W`, next to
  `walUnlockedTok`). `bootOk` gains the token at its WAL's `h.W` (or `h.toWalA` equal to the area). `WalAreas.lean:207`
  keeps `walBoot0`'s copy, and `NewServer` hands it to `srvWalKeep`. Why `walAreaFresh` and not the sealed slot
  `wal.bootRes`: the token belongs to the area, the area's own allocation (`WalAreas.lean`) makes it, and
  `wal.Create`'s spec (`CreateSrv`, over `walAreaFresh`) is where it gets tied to the new WAL. Every holder of
  `walAreaFresh` passes it through. A stronger precondition only weakens `NewServer_dist`, and `bootstrapContract`'s
  post gains a resource the real `bootstrap` has. So it is no new claim, but it is a change to the approved text, as
  `specG_distK` is anyway. Cost: the area's users (22 modules name `walAreaFresh`/`memberAreasFresh`;
  the start specs `putget/putgetk Member`, `MainDeployment*`, `StartMemberDist`, `bootstrap*`, `CreateSrv`) and
  `bootstrap`'s proof (the token framed through `Create`, the area tied to `h`). About 150-400 lines, mostly
  mechanical.
- **(T2) Additive, the approved text untouched.** New `walAreaFreshK`, `wal.bootResK` and `bootstrapContractK` (whose
  post is `bootOk` with the token at its `h`, needing a `bootOk` variant that exposes `h`), used only by
  `specG_distK` and the crash adequacy, each with a weakening law to the old one. It duplicates the bootstrap
  contract, and it needs the same `bootstrap` proof work. It only pays if `NewServer_dist` must stay verbatim while
  `specG_distK` is a hypothesis.

Either way, the generation's own keep (`memberKeepR`; `memberGen_crash.law`'s `Keep` docstring at
`crash/MemberGen.lean:139` lists "`walInv` with `walCrashTok`") gets the token only through `NewServer`'s
`srvWalKeep`, never from the adequacy directly: there is one owner.

**T1, as done (agent T1-1, 2026-12-02; approved by coordinator-E for Upamanyu on #50, 01:23Z): the exact
before/after, for Upamanyu's review.** Two definitions inside the approved `NewServer_dist`'s text change, and one
unproved hypothesis of `bootstrapNewWAL`'s linked result; nothing else in the axiom's text or `bootstrapContract`.

1. `walAreaFresh dir` (`storage/WalAreaFresh.lean`; in `NewServer_dist`'s `Hwdf ∷ wal.bootRes cfg` through
   `memberAreasFresh`, and in `bootstrapContract`'s precondition through the same slot). Before:
   ```
   … Fs.osCallPerm (Fs.callKey a.R a.r) 1 ∗ WalFs.walUnlockedTok ∗ WalFs.walAbsent a.dir
   ```
   After (the area's generation `a.W`, by the `letI := a.W` already in scope):
   ```
   … Fs.osCallPerm (Fs.callKey a.R a.r) 1 ∗ WalFs.walUnlockedTok ∗ WalFs.walCrashTok ∗
     WalFs.walAbsent a.dir
   ```
2. `wal.bootOk cfg id cid w` (`etcdserver/WalApi.lean`, sealed; `bootOk`'s WAL slot `Hwal`, so in
   `bootstrapContract`'s post). Before:
   ```
   ∃ h : WalH GF, ⌜h.w = w⌝ ∗ walOpenedH h cfg.DedicatedWALDir' id cid walFresh [] true ∗ walPurgeRight h
   ```
   After:
   ```
   ∃ h : WalH GF, ⌜h.w = w⌝ ∗ walOpenedH h cfg.DedicatedWALDir' id cid walFresh [] true ∗ walPurgeRight h ∗
     (letI := h.ext; letI := h.semOk; letI := h.has; WalFs.walCrashTok (W := h.W))
   ```
   "Tie `h` to the area" is this: the token is the area's own exclusive `token W.γc`, so a post holding it at `h.W`
   says `h.W` is the generation the area's token was minted for (the post's `h` is existential and the precondition's
   area is inside `walAreaFresh`'s `∃ a`, so `h.toWalA = a` cannot be stated across them; nothing needs more).
3. `wal.Create.specSrv` (`Spec/.../storage/wal/CreateSrv.lean`; not proved, a `?` hypothesis of the server's
   `Link.lean`, #15's): the post's `… ∗ walPurgeRight h` gains the same `∗ (… WalFs.walCrashTok (W := h.W))`. True of
   Go: `Create` opens the WAL over the area, `h.W = a.W`, and the token is framed.

Consumers: `lib/etcdstart/WalAreas.lean` keeps `walBoot0`'s token (was `-`) and frames it into `walAreaFresh`;
`BootFsLaws` frames it through `Exist`; `bootstrapNewWAL` passes `Create`'s post into `wal.bootOk` unchanged;
`wal.bootOk_start`/`_startK` give the token out at the server's `h` (`NewServer`'s proof drops it: the in-process
specs need no keep). One owner: a proof of `NewServer.specG_distK` hands it to `srvWalKeep h`, and the generation's
keep (`memberKeepR`) gets it only from there. Not covered: C-I3's interim `wal.bootResLeft`
(`CrashInterim.lean`, not on `lean`) has a `walAreaUnsaved` branch with no crash token, so its contract's post
(now with the token) needs the token in `walAreaUnsaved` too, when C-I3 is taken up.

**`Serve_distR`.** Attempts: a forged `Γ` with a program-owned lessor name used against a lease axiom (none applies
at `.none`; `kvCongr` pins `lm`); a stale lessor fact at `Γ.ls mid` (no axiom mints one at `.none`); two servers on
one name (post `True`, nothing reads `γl`); two `Serve`s for one member (each consumes an exclusive `memberUpL`);
re-listen after a crash (an error at worst, no panic); cross-world entailment (none). Caveat C1, **Condition L**, now
in the docstring: sound only while no axiom reads `Γ.ls`/`Γ.au` at auth off and `.none`; any change that would
(a lease axiom at `.none`, mode-agnostic lease axioms, `kvCongr` dropping `lm`) restores `γl = Γ.ls mid` or
re-reviews it. C2 (a redundant conjunct) and C3 (also covers first incarnations) are harmless.

**`serve_dist`.** Attempts: a stop right on the auth-on arm (it is `True`); `GracefulStop` before `gs.Serve` runs
(grpc returns `ErrServerStopped`; 200 raced runs, no panic); an error after `Listen` (weaker post); the existential
`E` (pinned by the server's facts). Caveats, in the docstring: C4, an axiom only at the concrete translated
`f := @! …dist.server.serve`, never `∀ f` (an `f` returning `(nil, nil)` mints `G`); C5, the Go-change route also
needs a **`serve_distR`** (restarts serve too), or only first incarnations stop.

**`GracefulStop_dist`.** The 11-26 text with `G` for `grpcServing`. New attack: at `G := True` the spec is false
(readers from nothing, a doubled backend close), so: C6, each axiom at **one exclusive trusted `opaque G`** with no
law, never `axiom … : ∀ G, …` (the opaque enters `etc/tcb-baseline.txt`); C7, the axiom's docstring carries the
11-26 fixes F1, F4, F5.

**(B') and (B), as done (CS-9, 2026-12-02; approved provisionally by coordinator-E for Upamanyu on #50, 18:19Z).**
Three before/afters (the T1 text itself unchanged, now `walAreaFreshA a dir`, with `walAreaFresh dir := ∃ a,
walAreaFreshA a dir`, definitionally the old):
1. `memberAreasFresh d` (`storage/WalAreaFresh.lean`). Before: `walAreaFresh (srvWalDirOf d) ∗ dataAreaFresh d`
   (two areas, each at instances and roots of its own). After: `∃ a, walAreaFreshA a (srvWalDirOf d) ∗ ∃ jd h,
   ⌜(d, jd) ∈ a.R ∧ d ≠ a.r ∧ cleanAbsPath d ∧ d.length < 4096 ∧ ∀ b, h.cur !! b = none⌝ ∗ <dataAreaFresh's
   body at a.ext, a.semOk, a.has, a.R, jd>`. Adequacy (`walAreasFresh_boot`) has every fact (`hrjd`, `hdw`).
2. `wal.Create.specSrv` (`Spec/.../storage/wal/CreateSrv.lean`, a hypothesis of the server's Link, `?`). Before:
   `∀ lg dir mp id cid, {{ … ∗ walAreaFresh dir }} Create … {{ … ∃ h, ⌜h.w = w⌝ ∗ walOpenedH h dir … ∗ walPurgeRight
   h ∗ walCrashTok (W := h.W) }}`. After: `∀ lg dir mp id cid (a : WalA GF), {{ … ∗ walAreaFreshA a dir }} Create …
   {{ … ∃ h, ⌜h.w = w ∧ h.toWalA = a⌝ ∗ <the same> }}`; the old form is the corollary `wal.Create.specSrv_exists`.
   #15's proof of `wal.Create` must discharge the `h.toWalA = a` form.
3. `wal.bootOk` (`etcdserver/WalApi.lean`, sealed). Before: `∃ h, ⌜h.w = w⌝ ∗ walOpenedH h cfg.DedicatedWALDir' …
   ∗ walPurgeRight h ∗ walCrashTok (W := h.W)`. After: the same `∗ ⌜(∃ jd, (cfg.DataDir', jd) ∈ h.R) ∧ cfg.DataDir'
   ≠ h.r ∧ IsUnder h.r h.dir ∧ cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir'⌝`; `wal.bootOk_startK` gives it out.
   Internal on the way: `bootFs.walPart cfg` names the area and carries `∃ jd, (DataDir, jd) ∈ a.R ∧ DataDir ≠ a.r`
   (so the unproved law `bootFsTouchMember`, whose post holds `walPart`, means a little more: it frames the row
   from `wal.bootRes`).
**Not done, a design step false in Lean (hard stop):** (B')'s item 4 claimed `(h.r, h.jr) ∈ h.R` "from
`walAreaFresh`'s `InArea`, `RootsOk` via `osPathS`". It does not follow: `osPathS a.R a.r 1 a.jr` says only that
`a.r = joinPath r cs` below some root `(r, j0) ∈ a.R`, and nothing in `walAreaFreshA` says `cs = []`. The adequacy
knows it (`hrj : (walAreaOf d, j) ∈ R`). Smallest fix: add `(a.r, a.jr) ∈ a.R` to (B)'s row in `memberAreasFresh`
(beside `(d, jd) ∈ a.R`), carried by `walPart` like the others. Also open: the spine row `osSpineDur jd [member,
snap] J` at the same `jd`: `bootFs.memberDir`'s `dirFresh (DataDir/member)` (the unproved `bootFsTouchMember`'s
post) has roots and inode of its own, so `bootstrap`'s proof cannot tie the `TouchDirAll` posts to `jd` without
`dirFresh` at `a.R`/`jd` too. So `srvKeepRow` (step 5, `srvKeepRowP_row`) and `specArmF` are not derived yet.

**W1 in `etcdCQ` vs T1 (decided 2026-12-03).** `etcdCQ` became `BoltCrashDb ∧ WalFs.W1 walCodec` (commit
2493ac3540; Frans approved the exact text). T1's approval (#50, 7247025472) had asked for one short definition
saying exactly "no accidental CRC-32C collision on a torn WAL frame"; W1 is broader (it also excludes the
unannounced zero tail and non-encoder writes; 03's summary #50 7382390412). Upamanyu's decision (via
coordinator-E, #50 7385186410): Frans's approval of W1 as is stands, superseding T1's condition; `etcd-crash-p4`
lands whole. Recorded in W1's header (`storage/wal/W1.lean`). Kept open as a later tightening: a CRC-only
restatement of W1 (`notes/axiom-review/w1-etcdfssem.md`).

**`hNS`'s fresh `Pre` over a first start's leftovers (B4 S3, 2026-12-04; internal: `NewServer.crashAware_dist.law`
is a `.law`, a hypothesis of A, proved nowhere).** `NewServerDistCanonical.lean`, the law's `.fresh` arm. Before:
`iprop(⌜kr = srvKeyF ρ⌝ ∗ wal.bootResK cfg ∗ (∃ x, nodeVacantA γ.cl id x) ∗ srvKeepInv … ∗ srvKeepPh γph ½ (.first
false false false))`. After: the same with `wal.bootResLeftK cfg` (new, beside `wal.bootResK`: `⌜cfg.DedicatedWALDir'
= srvWalDirOf cfg.DataDir'⌝ ∗ ((walAreaFreshK wd ∗ dataAreaLeft dd false) ∨ (walAreaBlankK wd ∗ dataAreaLeft dd
true))`, `walAreaBlankK`/`dataAreaLeft` in `BootLeft.lean`, exactly `notes/etcd-crash-b4-trusted.md` §2.2), with
`wal.bootResK_bootResLeftK`. The law asks `NewServer` to start from more states (A's obligation grows; its fresh
arm needs the trusted §2.1 widening of `bootstrap.wp_proof_dist`, not applied, or the prove-from-code route). P4
passes it from P3's `wal.bootResLeftD` (`wal_bootResLeftD_splitK`). With it, internal: `memberGen`'s first disjunct is
`memberFirstL` (any key, prefix token or invariant, `wal.bootResLeftD`), `memberGen_boot.law`'s first case gives
`wal.bootResLeftD cfg` (was `wal.bootRes cfg`), `memberFirstCrash.law`'s target is `memberFirstL ∨ memberRestart`
(was `memberFirst ∨ …`: F1, false as stated).

**The WAL directory's disk fragment moves to the keep slot (B4 S4, 2026-12-04; internal: the same `.law`'s `.fresh`
`Pre`, and the slot's `.first` content).** Route 1+3 of `notes/etcd-crash-b4.md` §6. Before (S3): `walAreaFreshK dir`
ends `… ∗ WalFs.walUnlockedTok ∗ WalFs.walAbsent a.dir`, and `walAreaBlankK dir` ends `… ∗ ∃ (id cid : w64),
walFilesR a id cid walFresh []`. After: `walAreaFreshK` without `WalFs.walAbsent a.dir`; `walAreaBlankK` with
`∃ (id cid : w64), walFilesRK a id cid walFresh []`, where `walFilesRK` (new, `BootLeft.lean`) is `walFilesR` without
`WalFs.walDiskAtI a.dir i d` (`walFilesR_splitK`: `walFilesR ⊢ walFilesRK ∗ ∃ i d, walDiskAtI a.dir i d ∗
⌜walFilesFactsC … d⌝`). The fragment is in the slot instead: `srvKeepAt`'s `.first n s e` is now `⌜s = n ∧ (n = true
→ e = true)⌝ ∗ if n then <.restart true true's content at a witness k> else ∃ h, ⌜h.dir = srvWalDirOf dd⌝ ∗
srvWalKeep h ∗ walNoSaveF h ∗ raftState γ.cl id init ∗ (∃ x, nodeCrashTok …) ∗ ghostMapAuth γd 1 ∅ ∗ (if e then ∃ k,
⌜srvKNOk γ id dd k ∧ kr (.first n s e) k ∧ k.h = h⌝ ∗ osSpineDur … ∗ Kb k else True)`, with `walNoSaveF h :=
(∃ i o, walDirIsI h.dir i o ∗ ⌜∀ d, o = some d → walBlank (d.H.map WalOpG.toM)⌝) ∨ walHistH h [] true`
(`SrvKeep.lean`). `srvKeepFirst_alloc` puts the area's `walAbsent` or the blank WAL's `walDiskAtI` into it. So the
law's callee runs `Create`'s AU and `Discard` against the slot's fragment (opening the slot), and moves the slot to
`.first true true true` (raft's durability and the snapshot map's invariant together) at `newRaftNode`. No Go
claim, no trusted text (`wal.bootResLeftD` and §2.1 unchanged).

**`memberKeepFOf` records the key's KV agreement (B4 S5, 2026-12-04; internal: a weakening of A's `hB4`
hypothesis).** `MemberKeepSlot.lean`. Before: `memberKeepFOf C cfg id KeepB KeepBc L := (∃ r γd Sr kr ph, ⌜ph.preRaft⌝ ∗
srvKeepAt {C.γ with reg := r} id cfg.DataDir' γd Sr (memberKbOf id KeepB L) (memberKbcOf id KeepBc L) kr ph) ∨
▷ memberGen C cfg id`. After: the first disjunct is `∃ r γd Sr kr ph, ⌜ph.preRaft⌝ ∗ ⌜memberKrOk C.γk kr⌝ ∗ srvKeepAt
…` (`memberKrOk` moved above it). `hB4 : memberFirstCrash.law … (memberKeepFOf …) Q` takes `KeepF L` as a premise, so
the law asks less (one more pure fact given); `memberKeepS_of_srvKeepAt` already had `hkr`. Needed by the
`.first true true true` case (`memberKeepR`'s `kvCongr`). Proved with it: `memberKeepRK_of_firstT` and
`memberFirstCrash_firstT_law_holds` (`memberFirstCrash.law` at `memberKeepFT`: the cluster's facts, `£ 1` and the slot
at `.first true true true`, from `memberKeepR_crash_law_holds`). Not yet a split of `hB4`: the `n = false` case needs
the data-directory row (`notes/etcd-crash-b4.md` §7), and `memberKeepFOf` does not carry the cluster's facts and the
credit the `n = true` case takes (`memberKeep` has them: the split will pass them, B4-F's statement).

**`hB4` split into B4-F and B4-R; the pre-boot case leaves `memberKeepFOf` (B4 S6, 2026-12-04; internal: A's
hypothesis list, all named `.law`s, no Go claim, no trusted text).** `MemberKeepSlot.lean`, `MemberBoot.lean`,
`MemberCrash.lean`, `EtcdBootCOff.lean`.
- Before: `memberKeepFOf … L := (∃ r γd Sr kr ph, ⌜ph.preRaft⌝ ∗ ⌜memberKrOk C.γk kr⌝ ∗ srvKeepAt … ph) ∨ ▷ memberGen
  C cfg id`; `memberKeepS`'s third case `memberClusterFacts C ∗ KeepF L`; P6 (`memberGen_crash_law_holds`,
  `memberGenS_crash_law_holds`) took `hB4 : memberFirstCrash.law C cfg id KeepF Q`; A took `hB4` at `KeepF :=
  memberKeepFOf …`.
- After: `memberKeepFOf … L := ∃ r γd Sr kr ph, ⌜ph.preRaft⌝ ∗ ⌜memberKrOk C.γk kr⌝ ∗ srvKeepAt … ph` (no
  `▷ memberGen`); `memberKeepS`'s third case `memberClusterFacts C ∗ ▷ memberGen C cfg id` (the only case
  `memberKeepS_of_genSlot` builds); P6 takes `hB4 : memberFirstCrash.law C cfg id (memberKeepFC C KeepF) Q`
  (`memberKeepFC C KeepF L := memberClusterFacts C ∗ £ 1 ∗ KeepF L`, what `memberKeep` holds) and, in P6's stopped
  form, `hP : memberFirstCrash.law C cfg id (memberKeepP C cfg id) Q` (`memberKeepP := memberClusterFacts C ∗
  ▷ memberGen`, no credit). New laws: `memberFirstCrashF.law` (keep `memberKeepFF`: facts ∗ `£ 1` ∗ slot at
  `.first n s e`), `memberFirstCrashF0.law` (`memberKeepF0`: the same at `n = false`), `memberFirstCrashR.law` (keep
  `memberKeepRF`: facts ∗ (slot at `.restart false o` ∨ `▷ memberGen`), no credit). Proved:
  `memberFirstCrashF_law_holds` (F from F0; `n = true` is `memberFirstCrash_firstT_law_holds`, the phase rule gives
  `s = e = true`), `memberFirstCrash_split` (F and R give `hB4` at `memberKeepFC (memberKeepFOf …)` and `hP`).
- A (`etcdBootCOff_holds`): `hB4` replaced by `hF0 : memberFirstCrashF0.law …` and `hR : memberFirstCrashR.law …`
  (both at `KeepB`/`KeepBc`, `etcdCQ`). Why the pre-boot case moved: there the keep holds no second credit, and the
  `n = true` case needs two (`memberKeepRK`'s and the law's), so `hB4` at the old `memberKeepFOf` was not provable from
  F for a `.first` slot without its credit; the generation slot never puts a slot phase in that case.

**The generation slot records the member's ids, snapshot map and boot token; the restart chain tracks the prefixes'
map (B4 S8, 2026-12-04; internal: an unproved law's keep given more facts, a proved law's output strengthened; no Go
claim, no trusted text).** `MemberGen.lean`, `MemberBoot.lean`, `MemberKeepSlot.lean`, `MemberCrash.lean`,
`ClusterStartC.lean`, `etcdstart/{Alloc3,AllocN,Restart}.lean`.
- New: `memberNmOk γk ρ := kvCongr ρ.rd.kv γk ∧ ρ.ids.gen = γk.ids.gen`; `memberSlotIds C id γd L :=
  ⌜C.γ.snapLoc id = some γd ∧ idPfxOk (idPfxOf id)⌝ ∗ idPfxInv C.gen (idPfxOf id) ∗ nodeBootG C.γ.cl srvClusterN C.ps
  C.ctxs id C.bl` (persistent).
- `memberKrOk γk kr`: before `∀ ph k, kr ph k → kvCongr k.ρo.rd.kv γk`; after `… → memberNmOk γk k.ρo`.
  `memberKeepR`: before `⌜srvKNOk … k ∧ kvCongr k.ρo.rd.kv C.γk⌝`; after `⌜srvKNOk … k ∧ memberNmOk C.γk k.ρo⌝`.
  `memberRestart`: before `⌜(∃ r, γ' = …) ∧ kvCongr ρo.rd.kv C.γk⌝`; after `⌜(∃ r, γ' = …) ∧ memberNmOk C.γk ρo⌝`.
- `memberGen_boot.law` (proved, `memberGen_boot_law_holds`): first arm before `⌜kvCongr ρ.rd.kv C.γk⌝`, after
  `⌜memberNmOk C.γk ρ⌝`; restart arm before `⌜(∃ r, …) ∧ restartNames ρo ρ ∧ kvCongr ρ.rd.kv C.γk⌝`, after
  `⌜(∃ r, …) ∧ restartNames ρo ρ ∧ memberNmOk C.γk ρ ∧ ρo.ids.gen = ρ.ids.gen⌝`. `memberBoot_ofK`,
  `memberBoot_of_sliceK` (their pure output gains `ρ.ids.gen = γk.ids.gen`; the `_of`/`_of_slice` corollaries keep
  their statements) and `memberRestartFacts_alloc` (output `⌜restartNames ρ ρ' ∧ ρ'.ids.gen = ρ.ids.gen⌝`) supply it.
- `memberGenSlot`'s booted arm, `memberKeepFOf`'s `∃`, `memberKeepFF`, `memberKeepF0`: before `⌜memberKrOk C.γk kr⌝ ∗
  srvKeep…`; after `⌜memberKrOk C.γk kr⌝ ∗ memberSlotIds C id γd L ∗ srvKeep…`. So A's `hF0`
  (`memberFirstCrashF0.law` at `memberKeepF0`) is given the member's facts (weaker). The boot fills them at both arms
  (`MemberCrashBoot.lean`: `%Hsloc`/`%Hsl`, `idKeyFact_pfxOk` on the boot's key fact, `#Hpfxi` at `C.gen` by
  `memberNmOk` and `memberClOk`, `nodeBootG` from `memberDistFacts`).
- `memberDistFacts c d i` → `memberDistFacts c d boot i`, gaining `nodeBootG c.γ.cl srvClusterN (distPs d) (distCtxs d)
  (memberIdD d i) (toEntries boot 0)` (copied out of the start's slice in `memberFirst_of_share_law_holds`).
- Why: B4-F0's target `memberFirstL` at the new generation needs `idPfxInv C.gen _` (`idPfxInv_crash`), the snapshot
  map's `snapLoc` and `nodeBootG`; at a restart's slot the phase can be `.first _ _ _` (`notes/etcd-crash-b4.md` §9),
  so the facts are in the arm unconditionally, which needs the restart's `ids.gen` to be the cluster's (§9 option 1).

**A first start's leftovers settled; the data directory's claims in the first start's slot, half each (B4 S10,
2026-12-04; internal: proved laws' statements, an unproved law's (`hNS`'s) fresh `Pre` and the slot's `.first false`
content; no Go claim, no trusted text: `wal.bootResLeftD`, `dataLeft`, `memberAreasFresh`, `wal.bootRes` unchanged).**
`etcdserver/BootLeftS.lean` (new), `SrvKeep.lean`, `NewServerDistCanonical.lean`, `etcdstart/WalAreas.lean`,
`crash/{MemberGen,MemberBoot,MemberFirstShare,MemberSlotAlloc}.lean`.
- New (derived, each entailing its trusted original): `namesSettled j h := ∀ K b, h.valAfter j K b = h.cur !! b`;
  `memberAreasFresh0`/`wal.bootRes0` (the fresh claim settled; `⊢ memberAreasFresh`/`wal.bootRes`);
  `dataLeft0`/`memberLeft0`/`dataAreaLeftA0`/`memberAreasLeft0`/`wal.bootResLeftD0` (every claim on the data
  directory's names settled; `wal.bootResLeftD0_D : wal.bootResLeftD0 cfg ⊢ wal.bootResLeftD cfg`). The trusted
  definitions bind the claims existentially, so "settled" is a conjunct at each claim's binder, not one `∗`-conjunct.
- `walAreasFresh_boot` (proved): before `[∗list] d ∈ Ds, memberAreasFresh d`; after `… memberAreasFresh0 d`
  (`wp_walAreas`, whose statement is unchanged, weakens).
- `memberFirst`: before `… ∗ wal.bootRes cfg`; after `… ∗ wal.bootRes0 cfg`. `memberFirstL`: before
  `… ∗ wal.bootResLeftD cfg`; after `… ∗ wal.bootResLeftD0 cfg`. So `hF0` (`memberFirstCrashF0.law`, whose target is
  `memberFirstL`) must build the settled form (from the crash: `namesOf V'` with `V'.2 = []`, `namesOf_nil_settled`).
- `memberGen_boot.law` (proved): first arm before `… ∗ wal.bootResLeftD cfg`, after `… ∗ wal.bootResLeftD0 cfg`.
- `walNoSaveF h` → `walNoSaveF h blank`: left arm's fact before `walBlank (d.H…)`, after `walBlank (d.H…) ∧ blank =
  true`; right arm before `walHistH h [] true`, after `walHistH h [] true ∗ ⌜blank = true⌝`.
- `dataKeepF h dd blank`: before whole claims (`DFrac.own 1`); after half claims (`(1 : Qp).half`, the nested ones
  through `dataSubClaims q ms`).
- `srvKeepAt`'s `.first false s e`: before `∃ h, ⌜h.dir = …⌝ ∗ srvWalKeep h ∗ walNoSaveF h ∗ raftState … ∗ …`; after
  `∃ h blank, ⌜h.dir = …⌝ ∗ srvWalKeep h ∗ walNoSaveF h blank ∗ dataKeepF h dd blank ∗ raftState … ∗ …`.
- `wal.bootResLeftK` (`hNS`'s fresh `Pre`): before `(walAreaFreshK _ ∗ dataAreaLeft dd false) ∨ (walAreaBlankK _ ∗
  dataAreaLeft dd true)`; after the same with `dataAreaLeftK` (new: `dataAreaLeft` with half of `dd`'s claim and
  `dataLeftK`/`memberLeftK`, `dataLeft`/`memberLeft` with half of each nested claim; the `.touch`/`db` files whole).
  `wal.bootResK ⊢ wal.bootResLeftK` still holds (`dataAreaLeft_K` drops halves).
- `wal_bootResLeftD_splitK`/`srvKeepFirst_alloc` (proved): input `wal.bootResLeftD0`; the slot gets `dataKeepF` at
  `n = 0` (`dataLeft0_splitK`: settled claims leave their current names at every crash, which are `dataLeft`'s), and
  `blank` false in case (A), true in case (B).
- Why: `notes/etcd-crash-b4.md` §10.1: the data row cannot be established from `dataLeft`'s current entries alone;
  the claims are settled where they arise and nothing writes them before the slot's allocation. The halves tie the
  callee's files (`touchLeft`, `dbLeft`, at the claims' current entries) to the slot's claims by `osNames_agree`; a
  write by the callee joins the halves (opening the slot) and re-establishes the slot's `dataLeftH`.

**The `db` file in the first start's slot while the backend has not moved (B4 S14, 2026-12-04; internal: an unproved
law's (`hNS`'s) fresh `Pre`, proved laws' statements and the slot's `.first false` content; no Go claim, no trusted
text: `wal.bootResLeftD`, `dbLeft`, `snapLeft`, `memberLeft`, `dataLeft` unchanged).** `etcdserver/{DbKeep (new),
BootLeftS,SrvKeep}.lean`, `crash/MemberSlotAlloc.lean`.
- `memberLeftK` (inside `wal.bootResLeftK`'s `dataAreaLeftK`/`dataLeftK`): before `… ∗ osNames js _ ½ hs ∗ snapLeft js
  hs blank`; after `… ∗ osNames js _ ½ hs ∗ snapLeftK js hs` (new: `snapLeft`'s pure parts and `touchLeft`, `db` absent
  or a file, without `dbLeft`'s resources). `wal.bootResK ⊢ wal.bootResLeftK` still holds (`snapLeft_K` drops them).
- `dataKeepF h dd blank` → `dataKeepF h dd blank e`: after, also `dataDbRow e ms n blank` (`dbKeepF js hs n blank`
  when `e = false` and `ms` holds the snapshot directory's claim `(js, hs)`, else `True`); `srvKeepAt`'s `.first false
  s e` holds `dataKeepF h dd blank e`.
- `dataLeft0_splitK` (proved): before `⊢ dataLeftK hd blank ∗ ∃ ms, ⌜dataLeftH …⌝ ∗ dataSubClaims ½ ms`; after `(E) ⊢
  |={E}=> … ∗ dataSubClaims ½ ms ∗ dataDbRow false ms 0 blank` (`dbKeepF_alloc` from `snapLeft`'s `dbLeft`).
  `wal_bootResLeftD_splitK`: the slot's data row at `e = false`.
- Why: B4-F0's crash of the `db` file at `e = false` (`dbKeepF_crash`) needs the file in the slot, crash-aware.

**The slot's WAL row carries a blank WAL's facts (B4 S16, 2026-12-04, gap 2; internal: an unproved law's (`hNS`'s)
obligations on the slot's `.first false` content and a proved lemma's statement; no Go claim, no trusted text:
`wal.bootResLeftD`, `walAreaBlankA`, `walFilesR` unchanged).** `etcdserver/{SrvKeep,BootLeft,WalNoSaveCrash}.lean`,
`crash/MemberSlotAlloc.lean`.
- `walNoSaveF h blank`'s left arm: before `∀ d, o = some d → walBlank (d.H.map toM) ∧ blank = true`; after
  `∀ d, o = some d → walNoSaveD d ∧ blank = true`, `walNoSaveD d := d.H = [] ∧ d.cut = 0 ∧ (∃ id cid, d.metadata =
  walMetaEnc id cid) ∧ d.sized = true` (true of `Create`'s rename window too: `walDurFresh md`, AbsDisk `Impl.lean`).
  Right arm: before `walHistH h [] true ∗ ⌜blank = true⌝`; after `walHistH h [] true ∗ ⌜blank = true ∧ ∃ id cid,
  h.md = walMetaEnc id cid⌝`.
- `walFilesR_splitK` (proved): the disk fragment's part also says `d.cut = 0`. `wal_bootResLeftD_splitK` case (B)
  establishes the new left arm from `walFilesR`'s facts.
- Why: F0 must give `walAreaBlankA`'s `walFilesR _ id cid walFresh []` at the new generation; the old arm said nothing
  of metadata, sizing or history beyond `walBlank`. `memberFirst_walCrash` now gives `walNoSaveD` in both arms.

**Gap 3, the never-torn wand at a new generation (B4 S16, 2026-12-04; OPEN internal obligation, not trust; the
coordinator's decision).** `walNotTornBoot.law` (`etcdserver/WalNoSaveCrash.lean`, an `abbrev … : Prop`, used by
nothing yet): `walCrashWal h.W W' ∗ walNoSaveF h blank ⊢ (both back) ∗ □ (walTornI (W := W') h.dir 0 -∗ False)`.
F0 takes it as a hypothesis; to be discharged by WT-1's route (1) (`/shared/tmp/coord-03/wt1-nottorn.md`: a "clean
incarnation" ghost minted at the crash boot), scheduled after the WAL stuck-handle unit. Its premises may grow then
(the row gains the clean ghost). Route (2) (relaxing `walAreaBlankA` to `walFilesRT`) is rejected: false of Go.

**Case (C), a blank WAL whose name may not be durable (B4 S17, 2026-12-04, WN-1 Q4; internal: an unproved law's
(`hNS`'s) fresh `Pre` and the slot's `.first false` WAL row; the trusted counterpart, `memberAreasLeft`'s third
disjunct `walAreaUnnamedA`, is its own commit 0cc28fbe2d, `notes/etcd-crash-b4-trusted.md` §2).**
`etcdserver/{BootLeft,BootLeftS,SrvKeep,WalNoSaveCrash}.lean`, `Spec/.../dist/NewServerDistCanonical.lean`,
`crash/MemberSlotAlloc.lean`.
- `wal.bootResLeftK` (`hNS`'s fresh `Pre`): before `⌜…⌝ ∗ ((walAreaFreshK wd ∗ dataAreaLeftK dd false) ∨
  (walAreaBlankK wd ∗ dataAreaLeftK dd true))`; after `⌜…⌝ ∗ ((walAreaFreshK wd ∗ dataAreaLeftK dd false) ∨
  (walAreaBlankK wd ∗ dataAreaLeftK dd true) ∨ (walAreaUnnamedK wd ∗ dataAreaLeftK dd false))`, `walAreaUnnamedK`
  (new, `BootLeft.lean`) = `walAreaBlankK` with `walFilesRK`'s parts but `walNamed` (as `walAreaUnnamedA` is
  `walAreaBlankA`'s). `wal.bootResK ⊢ wal.bootResLeftK` still holds (left disjunct). `NewServer` must start from one
  more state (A's obligation grows).
- `walNoSaveF h blank`'s left arm: before `⌜∀ d, o = some d → walNoSaveD d ∧ blank = true⌝`; after `⌜∀ d, o = some d
  → walNoSaveD d⌝ ∗ (⌜o = none⌝ ∨ (⌜blank = true⌝ ∗ walNamed h.dir i) ∨ ⌜blank = false⌝)`: a WAL with `blank = true`
  is named; with `blank = false` (`Create` between its rename and its success, or its error-after-rename arm) it need
  not be. The data row's `blank` flips at `Create`'s success, not at its rename.
- `walFilesR_splitK` (proved) also gives `walNamed`; `memberAreasLeft0`/`dataAreaLeftA0_A` get case (C);
  `wal_bootResLeftD_splitK` case (B) picks the middle disjunct, case (C) the third; `memberFirst_walCrash` gives
  absent ∨ a `walNoSaveD` WAL ∗ (`blank = true ∗ ∃ i, walNamed (old W) h.dir i` ∨ `blank = false`).
  `walNotTornBoot.law`'s text unchanged (over `walNoSaveF`, so it covers the new arm).
- Why: a crash in `wal.Create`'s window between its rename and the parent's fsync, or its error-after-rename arm,
  leaves a blank WAL whose name AbsDisk does not count durable (`notes/etcd-crash-b4-trusted.md`, WN-1 Q4); the
  trusted widening admits it at boot, so the law's `Pre` and the slot must carry it.

**The slot's data row leaves `db` to the backend's keep from its move on (B4 S24, 2026-12-04, etcd-grove-03's
decision 1; internal: an unproved law's (`hNS`'s) obligation on the slot's `.first false _ true` content; no Go claim,
no trusted text).** `etcdserver/SrvKeep.lean` (c2c855e231).
- `dataKeepF h dd blank e`'s sub-claims: before `dataSubClaims ½ ms` (for `ms = some (jm, hm, some (js, hs))`:
  `osNames jm (.except []) ½ hm ∗ osNames js (.except []) ½ hs`) at every `e`; after `dataSubRow e ½ ms`: at
  `e = false` the same (`dataSubRow_false`), at `e = true` `osNames jm (.except []) ½ hm ∗ osNames js (.except
  ["db"]) ½ hs`.
- Why: at `e = true` the row also holds `Kb k` = `KeepB`, whose `srvDbName k` is `osNames k.J (.only ["db"]) 1`,
  and `k.J = js`: with both claims on `db` the row was `False` (`osNames_disj`), so `hNS` could never establish it
  (S23's finding). The obligation is now satisfiable; it is weaker on the `js` claim.

**The slot's `.first false` row carries the WAL area's pure facts (B4 S24, 2026-12-04; internal: `hNS`'s obligation
on the row grows; `memberAreasLeft0`/`memberAreasFresh0`, internal defs, grow too; no Go claim, no trusted
text).** `etcdserver/{SrvKeep,BootLeftS}.lean`, `crash/{MemberSlotAlloc,MemberWalBoot}.lean` (c2c855e231).
- `srvKeepAt`'s `.first false s e`: before `∃ h blank, srvWalKeep h ∗ walNoSaveF h blank ∗ …`; after `∃ h blank,
  ⌜h.dir = srvWalDirOf dd ∧ InArea h.r h.dir "wal" ∧ cleanAbsPath h.r ∧ h.Sio.path h.dir ∧ (h.r, h.jr) ∈ h.R⌝ ∗
  srvWalKeep h ∗ walNoSaveF h blank ∗ …`.
- `memberAreasLeft0`/`memberAreasFresh0`: also `⌜(a.r, a.jr) ∈ a.R⌝` (from `etcdWalAreas`' `hrj`;
  `memberAreas_crashLeft` gives it back); `wal_bootResLeftD_splitK` (proved) establishes the five facts.
- Why: `memberAreas_crashLeft` (F0's WAL half) needs them at the crash; `walAreaFreshA` has them at allocation and
  `srvKeepFirst_alloc` dropped them. True of every WAL handle `NewServer` allocates (the area's own facts).

**`memberBackendF.law`, the first start's backend crash law (B4 S24, 2026-12-04; internal: a new hypothesis `_hBF` of
the proved `memberFirstCrashF_law_holds`, discharged in `EtcdBootCOff.lean` by `memberBackendF_law_KeepB`/`_KeepBc`;
nothing else changes).** `crash/{BackendImage,BackendKeep,MemberKeepSlot,EtcdBootCOff}.lean` (89a9a33fd7; built
green at b8ef63bac9).
- `bkImage.memberBackendF.law KeepB`: `KeepB L k ∗ crashed ∗ crashRest [] false ⊢ ∃ i0 D', ⌜V'.now.entry k.J "db" =
  file i0⌝ ∗ crashRest [i0] false ∗ fileHoldsMDur (L') i0 D' ∗ osSharedInv (L) k.h.R ∗ ∃ h, osNames (L) k.J
  (.only ["db"]) 1 h`. Unused yet (F0 at `e = true` will use it).
- **Open (B4 S25): its `D'` does not meet `dbLeft i0 false`'s `D = ∅ ∨ D = {meta ↦ ∅}`, and cannot through `KeepB`.**
  `D'` is one of `cmtInvKc`'s body's data, each with `srvKB k`, hence `bkImgAny` (an image), and no image is empty
  or meta-only (`bkImgAny_not_fresh`, `BackendImage.lean`: every image has the `members` bucket, `bkRestAtL` +
  `restModel_isSome`). So "the data is empty or meta-only while `blank = false`" (etcd-grove-03's task-2 tie, GQ-1)
  contradicts `srvKB`, and the `.first false false true` row (`KeepB` at `srvKB` from the backend's open, which Go
  runs before `wal.Create`) is one `hNS` cannot establish: the open's data is not an image until `NewServer`'s
  constructors commit the rest buckets, after `Create`. Design decision pending (see `notes/etcd-crash-b4.md` S25).

**`hF0` split by the backend's move: `hF0e` and `hNT` (B4 S26-S27, 2026-12-04, coordinator's decision on S25's hard
stop; internal: theorem A's hypotheses, no axiom, no `sorry`).** `crash/{MemberFirstF0,EtcdBootCOff}.lean`.
- A (`etcdBootCOff_holds`), before: `(∀ [π] boot c i, memberCrash.memberFirstCrashF0.law (memberClD c d boot)
  (memberCfgD d i) (memberIdD d i) (bkImage.KeepB) (bkImage.KeepBc) etcdCQ) → …` (`hF0`, the whole `n = false` case).
- After: `(∀ [π] boot c i, memberCrash.memberFirstCrashF0e.law (memberClD c d boot) (memberCfgD d i) (memberIdD d i)
  (bkImage.KeepB) (bkImage.KeepBc) etcdCQ) → (∀ L : GooseLocalGS etcdDistGF, walNotTornBoot.law (hG := ⟨G, atCtx L⟩))
  → …` (`hF0e`, then the new `hNT`; `hR`, `hNS`, `hServe`, `hCrashC` unchanged).
- `memberFirstCrashF0e.law` is `memberFirstCrash.law` at `memberKeepF0e` (`memberKeepF0` with the slot at
  `.first false s true`): only the backend-open case, deferred to the crash-aware first `NewServer` (S25: over
  today's slot `KeepB` holds an image, `bkImgAny_not_fresh`). It is implied by `hF0` (a special case of it).
- `hNT` (`walNotTornBoot.law`, WT-1, no `π`): an internal obligation that `hF0`'s proof hid; the `e = false` case
  needs it at the new generation for the WAL area's leftovers (`memberAreas_crashLeft`). Not trust: a law of the WAL
  proof, to be proved there.
- The `e = false` case is proved, `memberFirstCrashF0_law_holds` (over `hQ`, `hwd` (by `rfl` in A), `hNT`,
  `ReceiptBoundLe GF (2^62)` (from A's `hb`), `hF0e`), and A derives `hF0` from it. Net: A's assumption shrinks
  from all of `n = false` to its `e = true` half, plus `hNT`.

**`hNT` proved: WT-1's route (1), the clean incarnation (2026-12-05, worker-b57933be; etcd-grove-03 #50 7436806235,
(c)(i); internal: one hypothesis of theorem A fewer, no axiom, no `sorry`).** `crash/{MemberWalBoot,MemberFirstF0,
EtcdBootCOff}.lean`, `etcdserver/WalNoSaveCrash.lean`.
- **A, before:** `… → (∀ L : GooseLocalGS etcdDistGF, walNotTornBoot.law (hG := ⟨G, atCtx L⟩)) → …` (`hNT`, after
  `hF0e`).
- **After:** the hypothesis is gone; `hF0e`, `hR`, `hNS`, `hServe` and `hCrashC` are unchanged. `walNotTornBoot.law`
  is deleted.
- **Why:**
  - `memberFirst_walCrash`'s WAL arm now gives `walCleanI (W := W') h.dir 0`, which gives the never-torn wand
    (`walCleanI_not_torn`).
  - The token's sources:
    - `wal.Create.spec` records the fresh incarnation clean, minted at the rename (ledger 2026-12-05).
    - The slot's row `walNoSaveF` and the leftover forms (`walAreaBlankA` via `walFilesRC`, `walAreaUnnamedA`/`K`)
      carry it.
    - The WAL's crash keeps it for a clean WAL with the empty history that survives (`walCrashCl`, from
      `walCrash_pure`'s F-Z conjunct).

## 4. Recommendation

**Route (c): no Go change now.** P4 (`member_crash_boot`) is proved over today's program from `specG_distK` (fixed, at
`on = false`), `specC_dist`, `Serve_dist` and `Serve_distR`, plus what it has (`hboot`, `hstop`, `hcrash`); it needs
neither `serve_dist` nor `GracefulStop_dist`. The cost: `etcd_safe` does not cover HardStop's shutdown on a member
machine (single-process, `restartN` and `restart1` do; a graceful stop's image is a crash image). The 11-26 decision
says `etcd_safe` should cover it, so the graceful stop (§2's diff, `serve_dist`, `serve_distR`, `GracefulStop_dist`)
is a later step if you want it there. Prerequisites of P4: AR-3's fix of `specG_distK` (T1 or T2, §3: your decision), and G2's keep-mode specs by (b) below.

**Lessor names: option (3).** At auth off and `.none`, each first start other than the very first allocates a
fresh lessor name (`lease.lessorSlot_alloc`; `Hγa` is `True` at auth off) and serves with `Serve_distR`, which takes
any `γl`. The keep slot needs no names, and no approved axiom changes. AR-2 found no refutation; it rests on
Condition L and does not extend to `.mono`/`.revocable` or auth on. (MG-4's option (2), the names in the keep slot,
fails on B4: `NewServer_dist` consumes `Hlslot`.)

**G2, the keep mode's obligation (AR-3's faithfulness point; scoped by D3-3, not implemented).** In keep mode the
loop runs without `token γrn.wal.stop`, but in Go every return from `EtcdServer.run` runs the deferred `s.r.stop()` →
`onStop`, which today spends the token (`rnDurK_take`: `walHistH` and `raftState` taken out of `rnDurInvK` for
`wal.Close` and the stop's escrow `rnStopImage`). `run` returns on two paths:
- `s.errorc`: **already refuted by today's proofs.** `run`'s view (`srvRunFieldsAt`, `InvRunRes.lean`) has `errorc` as
  a bag with predicate `False` (D19m), because its senders are `stopWithDelay`, which `apply` never calls, and the
  transport, which reports nothing (`rafthttp.Transport.Start`'s axiom, D21 M2). So self-removal is not a G2 case.
- `s.stop`: `HardStop`/`Stop` send on a bag with predicate `SP` (`False` by default; `srvStopReq` for a stoppable server,
  R2c-4).

The raft loop (`raftNode.start`) holds the token only for `onStop`'s `Close` (`raftNode__start.lean`: `Hwl`), and its
`onStop` runs only after `run`'s deferred `r.stop()`. So the options are:
- **(a) Close the WAL with its history inside `rnDurInvK`.** `Close` is not atomic and consumes `walHistH`, so this
  needs two things. First, a crash-aware `Close` spec in the WAL package (T5's), or a "closing/closed but kept" third
  branch in `rnDurBodyK` holding the closed files and `raftState`. Second, `rnDurK_crash.law` re-proved with that case
  (a crash image of closed files, `j = |Hs|`), P6's `memberDur_crash` adapted, and `onStop` re-proved. On top of that,
  the in-process stop's escrow (`rnStopImage`, which restartN's restart consumes) wants the same `raftState` and files
  out of the invariant, so the restart-after-stop route would change too. Estimate: 1.5-3k lines across T2, T5, P6 and
  restartN. It changes the proved laws.
- **(b) Rule out a keep-mode exit, by making the stop carry the token (recommended).** In keep mode the stop request
  carries `token γrn.wal.stop`: `run`'s stop bag at `SP := srvStopReq … ∗ token γrn.wal.stop`, `raftNode.stop`'s send on
  `stopped` passing it to the loop, and the loop's spec taking it from `stopped` instead of from `Hwl`
  (`rnWalTokLK`, already defined). A keep-mode holder can then stop only by spending the keep's token. That is
  AR-3's attempt 3 ("recombine `srvBuiltG`"), for which the crash law's `rnTakenK` disjunct is the honest answer. A
  member that never stops (route (c)'s `holdForever`) never needs it. Nothing about T2's invariant or crash law, P6 or
  `memberKeepR` changes. Work: the keep-mode specs of `raftNode.start` (token from `stopped`), `raftNode.stop`,
  `run` (the deferred stop forwards the token from `SP`), `Start`, and `srvStop.keep`'s `HardStop`/`Stop` (the token in
  the request), plus `newRaftNode`'s post over `rnWalTokLK`. All of it is threading, no new invariant. Estimate:
  0.5-1k lines (`notes/etcd-dist-p5s.md` §6 put G2 at 0.7-1.4k). Variant: move the token into `srvStop.keep` for
  in-process mode too, so that `srvBuiltG = srvBuiltGK` and only one loop spec is needed. That is the same total post,
  but it is a text change to the approved `NewServer_dist`/`specG`, so it is your call.

## 5. Open: a crash inside the first `NewServer` (B4), and its error arm

`specG_distK` is a triple, so its exclusive precondition (`raftState … init`, `nodeVacant`, the fresh areas,
`Hlslot`) is the callee's until it returns: a crash during the call, or an error return, leaves the generation's
keep slot with neither `memberFirst` nor the keeps. Options:
- **(i) Crash-aware precondition:** `NewServer`'s spec gives `memberFirst` back on a crash inside it (a Perennial
  crash-aware triple, or a keep slot invariant `NewServer` updates atomically at `wal.Create`). Most faithful, most
  work (B4's design).
- **(ii) Error arm gives the areas back:** `bootstrapContract`'s error post returns the fresh areas when no WAL was
  created, and `specG_distK`'s error arm returns them; covers the error path, not a crash mid-call.
- **(iii) Scope the class:** the closed theorem's crash premise excludes a crash during a member's first
  `NewServer` (a trace-level premise to state and justify).
Recommendation: (ii) now (an internal contract change, no trust), with (i) as B4's design; (iii) only if (i) is
judged too costly. This is a coordinator decision.
