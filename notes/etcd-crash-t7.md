# etcd_safe D6 T7 and the crash cluster start (branch `etcd-crash-t7/2026-12-01`)

Agent MG-1 of etcd-grove-03, from coordinator-E's assignment (#50, 2026-12-01 23:12Z): port the member-generation
modules of `row3-reader/2026-11-28` (`8c61990f29`) onto `lean` (`dc0999fbb2`), then state the crash cluster start
(interface first, no new axiom). Design: `notes/etcd-dist-d6.md` (T7, "Crash interim axioms"), the restart design
§4 quoted in `MemberCrashBoot.lean`'s header; k8s's need: `notes/k8s-crash-scope.md` on `k8s-crash-scope/2026-12-01`,
"Interface check" (option (a): etcd_safe states `clusterStartDCC`).

## START HERE (handoff)

**Current: § "T7-S1" at the end (tie 7c applied; `srvCrashRows_termPos` closed; the other rows mapped, the snapshot handles a hard stop), then § "T7-M5".** (Before: **Current: § "T7-M5" at the end (the merge of GitHub lean `4fc2033157` built green, TCB = lean's), then § "T7-M4" (the merge's resolutions).**) (Before: **Current: § "T7-M4" at the end (merge of GitHub lean `4fc2033157` committed, NOT built), then § "T7-M3", § "T7-M2".**) (Older pointers: **Current: § "T7-M3" at the end (build fixes; S6 not merged), then § "T7-M2" (the lean merge done, route (B); builds: see there), then § "T7-M" (the lean merge STOPPED on a design conflict; options there), then § "CS-26". Older: § "CS-9" ((B') in Lean; STOPPED on `(h.r, h.jr) ∈ h.R`), § "CS-8" (the crash-aware law in Lean), § "CS-7" (STOPPED: (B) needs (B')), § "CS-1" (the one-spec plan), § "TM-1" (state), § "T1-1" (the work and what is next).** (The bullets below are MG-1's, superseded.))

- Committed, checked (`etc/lean-check.py -a`, 0 errors): `crash/MemberGen.lean` (ported unchanged) and
  `crash/ClusterStartC.lean` (new: `memberPcD` and its pieces, moved verbatim from `MemberCrashBoot.lean`, and the
  statement `clusterStartDCC`). Sorries on the branch: **1**, `clusterStartDCC`'s proof. No axiom.
- Not committed (does not check yet): `crash/MemberCrash.lean`, the C-I1-free part (old lines 1-708), saved as
  `/shared/tmp/t7/mg1-wip.patch` (apply with `git apply`). Two errors, both row 3's in `memberDur_crash`: line
  383, `walFilesC`'s history facts now carry a fourth conjunct `walIdxLe (2 ^ 61 - 1) (List.take j Hs)`
  (`walFilesC_idxLe`); line 388, the frame now includes `walDanglingValid γn.cl (γn.snapLoc id) Hc`
  (`rnRestartWal`'s new `cl sl` rows). Fix those, then the rest of the file is unchecked past them.
- **Hard stop (new axiom):** `MemberCrash`'s keep (`memberKeepR`) and assembly (`memberGen_crash_law_holds`)
  rest on C-I1 (`backend/CrashInterim.lean`: 6 axioms `dbCrashKeep_new/_take/_putSame/_putStep/_close`,
  `dbCrash`, 2 opaques), **not on `lean`**. `MemberBoot`, `BackendImage`, `MemberCrashBoot` wait on it too.
  Options in "The C-I1 decision" (recommended: 2, the backend's crash as a named law, no axiom).
- Next once decided: finish MemberCrash's C-I1-free part (above), restate `crashImage_of` over row 3's
  `srvFilesC` (it used `snapRowB2`, gone), then the keep/assembly and the other three; then prove
  `clusterStartDCC` from `clusterStartDC` + P3 + P4. `notes/STATUS.md` not updated yet (stopped at the
  context limit).

## Survey (per module; paths under `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/crash/`)

All their imports exist on `lean` except `Proof/go_etcd_io/etcd/server/v3/storage/backend/CrashInterim.lean` (C-I1,
from `bbolt-crash-int/2026-11-25`, merged only into the row-3 branch). Changed underneath on `lean` since
`8c61990f29`: `InvWalCrash` (+248/-37: `walHistCertsK`, `rnRestartWal` take `cl`/`sl`, `walDanglingValid`,
`walRecvSaved`, `rnBaseRowK`), `InvWalCrashLaws` (+125/-34: `walFilesAt_walFilesC` at the history replaces
`walFiles_walFilesC`, `walFilesC_commitLe`), `WalRecsCrash` (+88/-19), `InvCrashImage` (-31: `snapRowB2` gone,
`ImgOk` unchanged in meaning), `FileDur` (`fileHoldsMDur` is the row-3 branch's own, not on `lean`), `CrashTok`
(+14), `AllocN`, `MemberDefs`, `BootSkel` (small).

| module | lines / real `sorry`s | depends on C-I1 | porting |
|---|---|---|---|
| `MemberGen` | 159 / 0 | no | done, unchanged; checks |
| `MemberCrash` | 1158 / 0 | yes: `memberKeepR` holds `backend.dbCrashKeep`; `memberGen_crash_law_holds` applies `backend.dbCrash` (line 1014) | C-I1-free part portable (fix-ups for `rnRestartWal`'s new `cl sl`, `walFilesAt_walFilesC`); keep and assembly blocked |
| `BackendImage` | 166 / 0 | yes (payload beside `dbCrashKeep`, `kbStep.law`/`kbSync.law` over `_take`/`_putStep`) | blocked |
| `MemberBoot` | 216 / 1 (`memberGenS_crash_law_holds`, P6) | through MemberCrash/BackendImage | blocked |
| `MemberCrashBoot` | 202 / 2 (`member_crash_boot` P4, `etcdBootCOff_holds` A) | through MemberBoot | its `memberPcD` part moved to `ClusterStartC`; the rest blocked |

The brief's count of 10 sorries counted docstring mentions; the old modules have **3** `sorry` proofs. None is
closable now: P6 needs T7's assembly (C-I1) and P5's stop law, P4 needs P3, P5, P6 and the restated
`NewServer_dist`, A needs P4.

## The C-I1 decision (hard stop)

C-I1 was reviewed four times (`notes/etcd-dist-d6.md` §7, "C-I1 finished", `notes/axiom-review/c-i1-*.md`) but
never landed; bringing it in adds 6 axioms and 2 trusted opaques to `lean`'s baseline. Options:
1. **Land C-I1 as reviewed** with the port (the D6 plan's A1; retired by bbolt's crash proof over `fsExt`). Needs
   the coordinator's/user's approval of the axioms (the brief says no new axiom).
2. **No axiom: make the backend's crash a named law** (recommended). `memberKeepR` takes the backend's crash keep
   as a parameter `KeepB : SrvKN GF → IProp GF` (as `MemberBoot` already does with `KeepBc`), and
   `memberGen_crash_law_holds` takes `dbCrash`'s statement as a hypothesis `hB : backend.dbCrash.law KeepB Q`
   (a defs-tier `abbrev`, the "proof takes a law" pattern). C-I1's text becomes the laws' statements, discharged
   later by bbolt's crash proof; `clusterStartDCC`'s proof then carries the law as a premise (as its other
   design gaps), and no axiom enters. Cost: about 1 session; the laws' statements need the same review as C-I1.
3. Wait for bbolt's crash proof (`Proof/go_etcd_io/bbolt/Crash/`) to prove C-I1's laws. Not soon.

## The crash cluster start (statement; `crash/ClusterStartC.lean`)

`clusterStartDCC`: at the first class (auth off, `lmOf d = .none`, `(cmpOf d).1 = false`), from `regCtx` and every
member's peer and client address unset, the same global post as `clusterStartDC` at `(.none, false, (cmpOf d).2)`
(names `c`, `clusterFactsOf c false`, `etcdKV c.γk (kvModelSt …)`, `clientSvcFacts (cmsD d) (c.view false)`, the
lessor slots), with each member's `memberShareD` replaced by (a) `Net.CrashBootWpGT etcdCQ … (serverProg d i)
(memberPcD c d boot i)` (pure, as in `EtcdBootC`) and (b) the first generation: `∀ L σ, ctx -∗ threadBound -∗
⌜ServerStart m σ⌝ -∗ fsStartResG L σ.world -∗ ownGoState ∅ ={⊤}=∗ memberPcD c d boot i L`. Its proof (later):
`clusterStartDC` at those parameters, then per member P3 (`memberFirst_of_share.law`: share → first `memberPcD`)
and P4 (`member_crash_boot`, over `memberGen_boot.law`, `memberStop.law`, `memberGen_crash.law` at the keep).
For k8s: `K8sBootC` is discharged by `clusterStartDCC` at `d.cluster` plus `k8s_startG`'s k8s half, `Pc i :=
memberPcD c d.cluster boot i`.

Forms decided: the statement is a theorem with a `sorry` (not an `abbrev … .law`), in the instance environment of
`member_crash_boot`; `memberPcD`'s pieces moved into the statement's module so that it imports neither
`MemberCrash` nor C-I1. Open for P3 (from `MemberCrashBoot`'s note): `memberFirst` drops `memberShareD`'s
`memberNamesShare`, which `NewServer_dist` needs on a first start.

## MG-2 (2026-12-01, agent MG-2 of etcd-grove-03)

**START HERE.** Committed and checked (`etc/lean-check.py -a`, 0 errors, no `sorry`): `crash/MemberCrash.lean`'s part
that does not depend on C-I1 (old lines 1-708). Row 3's two errors, fixed as follows:
- `rnDurK_crash.law` (`InvWalCrash.lean`) gets a stronger callback hypothesis: the crash prefix's `walIdxLe (2 ^ 61 - 1)
  (Hs.take j)`, which `walHistH_crash`'s continuation has asked for since row 3 item 2. Its proof
  (`InvWalCrashLaws.lean`) already had the fact (`walIdxLe_take Hhr.1 j`, the one it gives `walReadFacts_of_read`).
  Only `MemberCrash` uses the law (`etc/importers.py --uses`). (Forms decided: a stronger internal law, not a copy.)
- `memberDur_crash` now returns `walDanglingValid γn.cl (γn.snapLoc id) Hc` next to `walFilesC … Hc` (the restart
  image `srvCrashImageAt` wants it at the same `Hc`); `memberDurOut` now uses `StorageHoldsHF` (as
  `wal.crashImageR` does).

**Decision needed (stopped here): C-I1 is already on `lean`, and proved.** `Proof/go_etcd_io/etcd/server/v3/storage/
backend/CrashLaws.lean` (importable, `etc/api/backend.txt`) defines `dbCrashKeep`/`dbCrashHole` as bbolt's sealed crash
record (`boltCrashRec`) and **proves** all six laws as theorems (`dbCrashKeep_new/_take/_putSame/_putStep/_close`,
`dbCrash`; bbolt's crash proof, the C★ commits `7eb8901bfc`, `6478432fc7`). Nothing in it is trusted except the
premise `bbolt.BoltCrashDb`, which was already reviewed (it is in `etcdCQ`). MG-1's survey and the option (2)
decision both assumed C-I1 was not on `lean`. `lean`'s `dbCrash` differs from the reviewed C-I1 text: premise
`hQ : Q → bbolt.BoltCrashDb` (not `BoltCrashWhole (· = i0)`), `hN : bbolt.DbNamed V'.now i0` (the name `db`; not
`Named`), output `bbolt.fileHoldsMDurC` (stronger than `fileHoldsM`: `fileHoldsMDurC_dur`, then
`fileHoldsMDur_holds`), and an explicit `[sem]` at `L`. Options:
- (A, recommended) Use `lean`'s proved theorems directly: `memberKeepR` keeps `backend.dbCrashKeep` (now a definition),
  and `memberGen_crash_law_holds` applies `backend.dbCrash`. `hA1` becomes `∀ st st', Q st st' → bbolt.BoltCrashDb st
  st'`. `hN` is `⟨J, hdb⟩` from `memberDbNamed.law`. `Hfm` goes through `fileHoldsMDurC_dur`/`fileHoldsMDur_holds`.
  This needs no new law, axiom or opaque, and nothing new to review.
- (B, the coordinator's constraint as sent) `abbrev … .law`s in C-I1's exact reviewed text. They would be stated over
  `lean`'s `dbCrashKeep`, and are then dischargeable from `lean`'s theorems only through a bridge (`BoltCrashWhole
  (· = i0)` vs `BoltCrashDb`, `Named` vs `DbNamed`). This adds review and proof work for nothing.

Next (under A): add `public import …backend.CrashLaws` and port old lines 709-1158 (keep, image rows, B1/B4 laws,
`crashImage_of` over `∃ Hs, srvFilesCH … Hs D ∗ walDanglingValid …`, the assembly), then BackendImage, MemberBoot and
MemberCrashBoot (they import the `memberPcD` part from `ClusterStartC`). Sorries on the branch: `clusterStartDCC` only.

## MG-3 (2026-12-01, agent MG-3 of etcd-grove-03)

**START HERE.** All five T7 modules are ported, under option (A) (decided by etcd-grove-03): A1 is `lean`'s proved
`backend/CrashLaws.lean` (`dbCrashKeep`, `dbCrash`), with no new law, axiom or opaque.
- `MemberCrash` (whole, 1175 lines, no `sorry`): the keep `memberKeepR` holds `backend.dbCrashKeep`. B1/B4 laws
  and image rows unchanged. `crashImage_of` now also takes `walDanglingValid k.γ.cl (k.γ.snapLoc id) Hc` and
  fills `srvCrashImageAt`'s row 3 file row `∃ Hs, srvFilesCH … Hs D ∗ walDanglingValid …` (`snapRowB2` still
  exists on `lean`, so B2's row is unchanged). In `memberGen_crash_law_holds`, `hA1 : ∀ st st', Q st st' →
  bbolt.BoltCrashDb st st'`, `dbCrash … hA1 [] _ V' ⟨J, hdb⟩` (`hdb` from `memberDbNamed.law`), and `Hfm` goes
  through `bbolt.fileHoldsMDurC_dur`, then `bbolt.fileHoldsMDur_holds`. `memberDur_crash`'s `walDanglingValid`
  (old generation) carries over to the new one by `.rfl`, the same way `memberDurOut` does.
- `BackendImage`, `MemberBoot`: as on the row-3 branch, except that the crash premise is `bbolt.BoltCrashDb`
  (`memberBackend.law`'s premise, `memberGenS_crash_law_holds`'s `hA1`). At `etcdCQ` it is the identity.
- `MemberCrashBoot`: the row-3 file without its `facts` section (`memberDistFacts`, `memberPcD`, …), which it
  imports from `ClusterStartC`.
- Sorries on the branch (4): `memberGenS_crash_law_holds` (P6), `member_crash_boot` (P4), `etcdBootCOff_holds`
  (A), `clusterStartDCC`. These are the row-3 branch's three plus the statement. No axiom or opaque added.
- Stale, not a lake target: `notes/axiom-review/c-i1-swap/SwapRev.lean` (on `lean`) imports
  `backend.CrashInterim`, which is not on `lean`.
- Next: P6 (`memberGenS_crash_law_holds`, the stopped case: T7's restart case with `hBc`), then P3/P4, then
  `clusterStartDCC` from `clusterStartDC` + P3 + P4.

## MG-4 (2026-12-01, agent MG-4 of etcd-grove-03)

**START HERE.** Nothing proved; no Lean change. Stopped at a design step false in Lean (hard stop: a law restatement).
- **P6 is blocked: `bkImage.memberBackend.law` (`BackendImage.lean`) cannot be applied in any order.** It takes
  `crashRest Q L L' [] false V'` (nothing taken, tree not taken) together with `memberDurOut` and the new generation's
  `osPathS`/`osCallPerm`/`osNames … "db"` at `L'`. Those come only after the tree is taken: the snapshot claims from
  `snapDir_split` over `osShared (L := L')`, `memberDurOut` from `memberDur_crash`, whose `memberWalCrash` holds the
  WAL directory's call permission at `L'` (also from `osShared`). `osShared (L := L')` comes only from
  `crashRest_treeS'`, which turns the flag to `true`. Neither the flag nor `dbCrash` (it needs flag `false`) can go
  back. The proved restart case avoids this by splitting the take (`dbCrash`, first) from the image (`hB1`, last).
- **Proposed restatement (curried, same content, T10's planned proof unchanged in substance):**
  `KeepB L k -∗ crashed -∗ crashRest Q L L' [] false V' ={⊤}=∗ ∃ i0, ⌜V'.now.entry k.J "db" = some (.file i0)⌝ ∗
  crashRest Q L L' [i0] false V' ∗ ∀ S σ l q qc, (memberDurOut … -∗ osPathS … -∗ osCallPerm … -∗ osNames … ={⊤}=∗
  ∃ i A D m, memberDurOut … ∗ memberImageRowsR … k cfg.DataDir' σ i A D m)`. (Or two laws, take and image.) The same
  defect would hit T7's restart case when the design swaps `hB1`/`hB1n`/`dbCrash` for this law (d6 §2).
- With it, P6's stopped case is the restart case's script with the law's first phase in place of `hB1n` + `dbCrash`
  (its `i0` and entry give `hDw`, `hD` as now) and its continuation in place of `hB1`, plus one internal lemma
  `crashImage_ofR` (`srvCrashImageAt` from `memberImageRowsR`: `confRowW`/`snapRowB2` given; the `srvCIPair` row from
  `bkTermRow` and `srvRLogLb_ciPair`, with `metaTermOf` of `encMeta`). Estimate: 1 session.
- **P4 (`member_crash_boot`) is blocked on axioms that do not exist in Lean:** `NewServerC_dist`, `Serve_distR`,
  `serve_dist`, the restated `NewServer_dist` (`notes/etcd-dist-restart-axioms.md` §3-4, "not compiled"). Not started.
- **`memberNamesShare` (open, unresolved):** `memberFirst`/`memberPcD` have no row for it; `NewServer.specG_dist`
  takes the lessor name `γl` with its half and slot unconditionally (and `γa`'s fresh authorities with auth on), and
  B4 (`memberFirstCrash.law`) must return `memberFirst` after a crash inside the first `NewServer`, which consumed
  them. A persistent row cannot carry them and `memberPcD` is every generation's. Options for the coordinator: make
  `NewServer_dist`'s lessor precondition conditional on the lease mode (at `.none`, auth off, nothing needed), or
  keep the names in the generation's keep slot (`notes/etcd-dist-restart-axioms.md`, "Design findings").
- Sorries unchanged (4): `memberGenS_crash_law_holds`, `member_crash_boot`, `etcdBootCOff_holds`, `clusterStartDCC`.

## MG-5 (2026-12-01/02, agent MG-5 of etcd-grove-03)

**START HERE.** P6 proved; 3 sorries left (`member_crash_boot` P4, `etcdBootCOff_holds` A, `clusterStartDCC`). No axiom,
opaque or new law.
- **`bkImage.memberBackend.law` restated in two phases** (decided by etcd-grove-03, MG-4's proposal, curried, one law):
  `KeepB L k -∗ crashed -∗ crashRest Q L L' [] false V' ={⊤}=∗ ∃ i0, ⌜V'.now.entry k.J "db" = some (.file i0)⌝ ∗
  crashRest Q L L' [i0] false V' ∗ ∀ S σ l q qc, memberDurOut … -∗ osPathS … -∗ osCallPerm … -∗ osNames … "db" ={⊤}=∗
  ∃ i A D m, memberDurOut … ∗ memberImageRowsR … k cfg.DataDir' σ i A D m`. Its only user is P6 (`MemberCrashBoot`
  takes P6's conclusion, not the law).
- **New internal lemmas** (`BackendImage.lean`, section `image`): `metaTermOf_encMeta`, `bkTermRow_pair` (the
  committed-pair row `⌜i = 0⌝ ∨ srvCIPair cl i (metaTermOf D)` from `bkTermRow` + `srvRLogLb_ciPair`, at `ai0 = 0`,
  `pre = []`), `crashImage_ofR` (`srvCrashImageAt` from `memberImageRowsR`; no B2/B3 bound needed: `snapRowB2` and
  `confRowW` are T10's rows).
- **P6 `memberGenS_crash_law_holds`** (`MemberBoot.lean`): the running cases by `memberGen_crash_law_holds`; the
  stopped case its restart script with the law's first phase in place of `hB1n` + `dbCrash` (the old keep's own
  `k.i0` is unused: the law's `i0` serves) and its second phase in place of `hB1`, then `crashImage_ofR`.
- Build 20261202-003222-362961 (target `crash.MemberCrashBoot`) green; `etc/lean-check.py -a` clean on both files.
- Next: P4 (blocked on the questions to coordinator-E, MG-4's bullets); T10 proves the restated law at `KeepBc`'s
  instance; the restart case (`memberGen_crash_law_holds`) still uses `hB1`/`hB1n`/`dbCrash` (d6 §2's swap to this law
  would follow the stopped case's script).


## D3-1 (2026-12-02, agent D3-1 of etcd-grove-03)

**START HERE.** The D3 restart line's interim axioms are compiled as spec-tier definitions, with no `axiom` or
`opaque`. The packet for Upamanyu is `notes/etcd-restart-axioms-packet.md` (for #50; §3 "Review verdicts" is a
placeholder). Build `20261202-004717-422620` (the five modules) is green; `etc/lean-check.py -a` is clean; the tier
check is ok. Sorries are unchanged (3).

- **Modules:** `Spec/.../etcd/dist/`:
  - `NewServerCDist` (`NewServer.specC_dist`);
  - `ServeDistR` (`Serve_distR.spec`);
  - `GracefulStopDist` (`GracefulStop_dist.spec G`);
  - `ServeK` (`serve_dist.spec f G`, over the function value `f` until `server.serve` exists);
  - `NewServerDistK` (`NewServer.specG_distK`, the proposed restatement of `NewServer_dist`; the approved axiom
    is untouched).

  Changes from the drafts are in the packet §1. In short:
  - S0's opaque `grpcServing` is the parameter `G`;
  - the binders follow today's `Serve_dist` and `specC`;
  - the keep pieces are under their `SrvKeep.lean` names;
  - **the draft's duplicate `nodeCrashTok` is dropped** (a draft defect: two arms' tokens).
- **For the axiom review:** §1.5's open question, P5s's G1. Can `specG_distK`'s keeps (`rnDurInvK`'s live body:
  `raftState`, `walHistH`) be combined with `srvBuiltG`'s in-process loop state?
- **`server.serve`:** it touches only our workload `examples/etcd/dist/server` (draft diff in packet §2). The case
  is that the workload does not exercise etcd's stop path, not a bug. Recommended: route (c), P4 over today's
  program with no Go change, which needs neither `serve_dist` nor `GracefulStop_dist`. The graceful stop is a later
  step if Upamanyu wants it in `etcd_safe`.
- **P4 scope (`member_crash_boot`, not started).** Under (c) it takes these hypotheses:
  - `NewServer.specG_distK` at `on = false`, the compaction mode of the class;
  - `NewServer.specC_dist`;
  - `Serve_dist.spec`, `Serve_distR.spec`;
  - and those it has now (`hboot`, `hstop`, `hcrash`).

  It also needs:
  - **B4:** a crash inside the first `NewServer` must give `memberFirst` back. `NewServer_dist` is a triple, so
    its exclusive precondition is the callee's until it returns. This is open, and it is a coordinator decision.
  - **`memberNamesShare`:** MG-4's option (2), the names in the generation's keep slot, **fails on B4 the same
    way**: `NewServer_dist` consumes `Hlslot`, so the slot cannot get the names back after a crash inside the call.
  - **Proposed option (3), auth off and `.none`:** each first start other than the very first allocates a fresh
    lessor name (`lease.lessorSlot_alloc`, `LessorSlot.lean`; at auth off `Hγa` is `True`) and serves with
    `Serve_distR`, which accepts any `γl` at `.none`. The keep slot needs no names, and no approved axiom changes.
    This needs the coordinator's agreement, since coordinator-E said to try (2).
- **Next:** coordinator-E posts the packet; the `axiom` reviews (a separate step); then P4 over the `.spec`s as
  hypotheses.

## D3-2 (2026-12-02, agent D3-2 of etcd-grove-03)

**START HERE.** The restart-axioms packet `notes/etcd-restart-axioms-packet.md` is final (128 lines, postable): §3
holds both reviews (AR-1 `/shared/tmp/ar1/verdict.md`, AR-2 `/shared/tmp/ar2/verdict.md`), §4 the recommendation
(route (c), lessor option (3)), §5 the open item B4. No axiom, opaque or sorry added.

- **`specG_distK` fixed** (`NewServerDistK.lean`), AR-1's refutation (the stop's token twice) answered by **(A)**:
  the success arm states `srvBuiltGK` (new defs module `Proof/.../etcdserver/ServerOnK.lean`: `srvBuiltG` with
  `rnWalTokLK`, the loop's WAL share without `token γ.wal.stop`; `srvBuiltG_keep` proves it a weakening). (B) was
  rejected: its "live or taken" crash law needs the stop to leave raft's state inside `rnDurInvK` (keep mode anyway),
  and it would restate T2's laws and re-prove P6's `memberDur_crash`. The keeps moved into the success arm (AR-1's
  C2) with `νk = γrn.walK ∧ h = γrn.wal.h` (C3). **Needs a re-review** before P4 uses it.
- **Caveats applied** to the docstrings: Condition L (`ServeDistR`), concrete `f` and `serve_distR` (`ServeK`),
  one opaque `G` never `∀ G` (`GracefulStopDist`), `wp_proofC` sorry / S5 / allow-list pair (`NewServerCDist`).
- **P4 prerequisites now:** the re-review; G2's keep-mode specs of `newRaftNode`/`raftNode.start`/`run`/`Start`
  over `srvBuiltGK` (`notes/etcd-dist-p5s.md` §6); a B4 decision (packet §5: recommended (ii), `bootstrapContract`'s
  error post giving the fresh areas back, with (i) as B4's design).

## D3-3 (2026-12-02, agent D3-3 of etcd-grove-03)

**START HERE.** The re-review AR-3 (`/shared/tmp/ar3/verdict.md`) REFUTED D3-2's `specG_distK` by one missing source.
The success arm's `srvWalKeep h` holds `WalFs.walCrashTok (W := h.W)`, and no precondition supplies it:
`walAreaFresh` lacks it, `bootOk` never mentions it, and the adequacy's only copy is dropped at
`lib/etcdstart/WalAreas.lean:207`. **Hard stop, not fixed: the fix changes the approved `NewServer_dist`'s text.** Its
`Hwdf ∷ wal.bootRes cfg` is `memberAreasFresh` ⊇ `walAreaFresh`, and its premise `bootstrapContract` has
`wal.bootRes` in its precondition and `bootOk` in its post. Both are where the token must go: in the area's
existential, so that `W` is the area's, and in `bootOk` at the opened WAL's `h`. The options are in packet §3:
- **T1 (recommended):** `walAreaFresh` and `bootOk` gain the token, inside the restatement Upamanyu reviews anyway.
  About 150-400 lines over 22 modules plus `bootstrap`'s proof.
- **T2:** additive `walAreaFreshK`/`wal.bootResK`/`bootstrapContractK`, used only by `specG_distK`.

Either way the generation's keep gets the token only through `srvWalKeep` (one owner).

- **Done:** `specG_distK`'s arm states `γrn.node = γ ∧ γrn.id = id` (AR-3's suggestion), and its header records
  AR-3. Nothing uses `specG_distK` (`etc/importers.py`). `etc/lean-check.py -a` is clean. No Lean outside the Spec
  file, and no axiom, opaque or sorry.
- **G2 (packet §4), recommendation (b):** `run`'s `errorc` exit is already refuted (a bag with `False`,
  `srvRunFieldsAt`, D19m). The `s.stop` exit is handled by making the keep-mode stop request carry `token
  γrn.wal.stop`: `run`'s stop bag `SP` gets the token, the deferred `r.stop()` forwards it on `stopped`, and the loop
  takes it there instead of from `Hwl` (its only use is `onStop`'s `Close`). That is 0.5-1k lines, with no change to
  T2's invariant or crash law, P6 or `memberKeepR`. Option (a), closing the WAL inside `rnDurInvK`, needs a
  crash-aware `Close` or a "closed but kept" branch, re-proves T2/T5/P6, and conflicts with the stop's escrow
  `rnStopImage` that restartN consumes: 1.5-3k lines.
- **Next:** Upamanyu's decision on T1/T2. Then the token's threading: `WalAreas.lean:207` keeps `Hc`, `CreateSrv`
  ties the token to the new WAL, `bootOk`, `NewServer`. Then G2 by (b), then P4.

## G2-1 (2026-12-02, agent G2-1 of etcd-grove-03)

**START HERE.** G2 by route (b), the raft-wrapper half, done in the uniform form (no mode parameter below `run`):
the stop's claim `token γ.wal.stop` now always travels with the stop, in both modes.
- `rnStopBag` (`InvRaftNode.lean`): `stopped`'s payload ends in `(token γ.wal.app ∗ token γ.wal.stop)`.  `newRaftNode`'s bag allocation at the new payload.
  `rnWalTokLK`/`rnWalTokL_keep` moved here from `ServerOnK.lean` (unchanged).
- `raftNode.start.spec`: takes `rnWalTokLK` (was `rnWalTokL`); `onStop` gets the token from `stopped`. A
  weaker precondition, so the old spec is a corollary by weakening (no twin). Proof re-checked.
- `raftNode.stop.spec`: one more premise, `token γ.wal.stop` (sent on `stopped`). Its only caller is `run`.
- `run` (in process, statement unchanged): splits `rnWalTokL` by `rnWalTokL_keep` before `r.start`, keeps the token
  through its loop, gives it to the deferred `r.stop()`. No other spec changed (`Start`, `NewServer`, `srvBuiltG`,
  T2, P6, `memberKeepR` untouched).
- Why not a keep-mode variant of `isRaftNode`: the bag's predicate is fixed in `newRaftNode` before `γw` exists
  (`E.ST` cannot name `γw.wal.stop`), so a mode would need a new field in `RNEnv`/`RNNames`. The uniform form needs none.

**Left (steps 3-5, keep mode only):** generalize `run.spec` over `K : Bool`: `isServerRunC` gets a loop-share
parameter (default `rnWalTokL γn (srvRAddr s)`, `rnWalTokLK` in keep mode) and SP `srvStopReq … ∗ token γn.wal.stop`
in keep mode. The proof does a case split on `K` at the split before `r.start` (in keep mode: nothing kept) and at the
stop receive (in keep mode: the token comes out of `HSP`). Then `Start`/`start` over `srvBuiltGK`, `srvStop.keep`'s
`HardStop`/`Stop` putting the token in the request, and `newRaftNode`'s post (today it gives `token γw.wal.stop`
separately, so a keep-mode caller already gets `rnWalTokLK` plus the token for the keep: maybe no change).

## G2-2 (2026-12-02, agent G2-2 of etcd-grove-03): checkpoint only, no Lean changed

**START HERE.** Base `9816a95ca2` verified: full build green (build `20261202-015626-660226`), TCB matches the
baseline (355/0/86), tier check ok. Steps 2-4 not started (context limit). The plan, worked out against the code:
- **Vocabulary.** `rnWalTokLM K γ r := bif K then rnWalTokLK γ r else rnWalTokL γ r` (`InvRaftNode.lean`, with
  `rnWalTokLM_split : rnWalTokLM K γ r ⊢ (bif K then emp else token γ.wal.stop) ∗ rnWalTokLK γ r`, the `false` case
  `rnWalTokL_keep`); `srvStopReqK K s E ρ dd w := bif K then srvStopReq s E ρ dd ∗ token w else srvStopReq s E ρ dd`
  (`InvRestart.lean`, with `srvStopReqK_split : srvStopReqK K … w ∗ (bif K then emp else token w) ⊢ srvStopReq … ∗
  token w` and a `_wait` rfl lemma like `srvStopReq_wait`).
- **`run` (step 2).** `isServerRunC` gets a trailing `(LW : IProp GF := rnWalTokL γn (srvRAddr s))` after `DQ`
  (`"Hwtl" ∷ LW`; no other caller changes). `run.spec` adds `∀ K : Bool`, SP `srvStopReqK K s E ρ dd γn.wal.stop`,
  LW `rnWalTokLM K γn (srvRAddr s)`. Proof (`EtcdServer__run.lean`): line ~1214 `rnWalTokL_keep` → `rnWalTokLM_split K`;
  at the stop receive (~1652), before `iunfold srvStopReq at HSP`, `srvStopReqK_split K` on `HSP` and `Hwstop`. Only caller:
  `start` (`EtcdServer__start.lean:667`), with K = false until step 3 (`simp only [srvStopReqK, rnWalTokLM, cond_false]`).
- **`start`/`Start` (step 3).** `srvBuiltRC` and `isServerBuiltC` (`AuthCompRows.lean:215, 302`) take the same `LW`
  (row 241); `start.spec`/`Start.spec` over `K` with `LW := rnWalTokLM K …`; `start` allocates the stop bag (line ~206),
  `srvRunFieldsAt` (~456) and `Hright` (~240) at `srvStopReqK K … γn.wal.stop`. `srvStopRight`/`srvStopRightG`
  (`InvRestart.lean`, sealed) get a trailing `(SR : IProp GF := srvStopReq s E ρ dd)` as the bag predicate;
  `srvStopRight_eq_G`, `srvStopRight_dd` over `SR`. `HardStop.specG`'s proof is generic in the predicate (it only
  sends): generalize it over `SR` (precondition `srvStopRightG … Img SR ∗ SR`); `HardStop.spec` over `K w` with
  `SR := srvStopReqK K s E ρ dd w`. There is no `EtcdServer.Stop` spec; "Stop" in the brief means `HardStop`.
  `srvStop.keep` itself needs no change.
- **`newRaftNode` (step 4)** not checked yet.

## G2-3 (2026-12-02, agent G2-3 of etcd-grove-03)

**START HERE.** G2-2's plan implemented (route (b), keep mode), no axiom, sorry or opaque added.
- Vocabulary: `rnWalTokLM K` with `rnWalTokLM_split` (`InvRaftNode.lean`); `srvStopReqK K s E ρ dd w` with
  `srvStopReqK_split`, `srvStopReqK_wait` (`InvRestart.lean`).
- Step 1 (`f1fd342df5`): `isServerRunC` takes `LW` (default `rnWalTokL`); `run.spec` is `∀ K`, SP `srvStopReqK K … γn.wal.stop`,
  LW `rnWalTokLM K`. Proof: `rnWalTokLM_split K` before `r.start`, `srvStopReqK_split K` at the stop receive.
- Steps 2-3: `srvBuiltRC`/`isServerBuiltC` (and `isServerBuiltC_mid`/`_rn`) take `LW`; `start.spec`/`Start.spec` are `∀ K`
  (pre `isServerBuiltC … N (rnWalTokLM K …)`, post `srvStopRight … dd (srvStopReqK K s E ρ dd γn.wal.stop)`); `start`
  allocates the stop bag at `srvStopReqK K` and calls `run` at `K`. `srvStopRight`/`srvStopRightG` take the bag
  predicate `SR` (default `srvStopReq`); `srvStopRight_dd`, `srvStopRight_eq_G` over `SR`. `HardStop.specG` is over
  `Img SR` (pre `srvStopRightG … Img SR ∗ SR`); `HardStop.spec` unchanged (its instance at `SR := srvStopReq`), so
  no HardStop caller changed. The six `have h' := wp_Start …` callers (`etcdstart/{Start,StartStop,StartMemberAuth}`,
  `auth/startServer`, `auth3/startMember`) and `Results.lean`'s `server_start` use instantiate `K := false` and `simp only [srvStopReqK, rnWalTokLM, cond_false]`.
- Verified: full build `20261202-030545-905929` green; TCB matches the baseline (355 axioms, 0 sorries, 86 opaques); tier check ok.
- Step 4 (`newRaftNode`): no change needed. Its post already gives `token γw.wal.stop` separately; the keep-mode
  built premise is `ServerOnK.lean`'s `srvBuiltGK` (`srvBuiltG_keep` sets the token aside). A keep-mode caller
  of `Start` gets `isServerBuiltC … (rnWalTokLK …)` (= `rnWalTokLM true`) from `srvBuiltGK` and puts the token into
  each `HardStop` request (`srvStopReqK true`, sent through `HardStop.specG`).
- Left: the keep-mode bridge `srvBuiltGK` → `isServerBuiltC … (rnWalTokLM true …)` (an `isServerBuiltC_of_gap` at `LW`,
  through `isServerBuiltM_C`, which is at the default `LW` today), then `NewServer.specG_distK`/P4's use of `Start` at
  `K = true`.

## T1-1 (2026-12-02, agent T1-1 of etcd-grove-03)

**START HERE.** T1 (approved by coordinator-E for Upamanyu, #50 01:23Z) and the keep-mode bridge done; no axiom,
sorry or opaque added. Exact before/after for Upamanyu: packet §3, "T1, as done".
- **T1** (`f731c4ca70`): `walAreaFresh` gains `WalFs.walCrashTok` (at `a.W`); `lib/etcdstart/WalAreas.lean` keeps
  `walBoot0`'s token; `wal.Create.specSrv` (unproved hypothesis) returns it at the new WAL's `h.W`; `wal.bootOk`
  (bootOk's sealed WAL slot) holds it at `h.W`; `wal.bootOk_start`/`_startK` give it out (`NewServer`'s proof drops
  it: `-`). Only three proofs destructure the area/slot (`WalAreas`, `BootFsLaws`, `NewServer`); the other ~20
  users frame `walAreaFresh`/`memberAreasFresh`/`wal.bootRes` whole and needed no change. One owner: a proof of
  `specG_distK` hands the token to `srvWalKeep h`. Not covered: C-I3's `walAreaUnsaved` (`CrashInterim.lean`, parked)
  lacks the token, so `wal.bootResLeft`'s contract needs it there when C-I3 is taken up.
- **Bridge** (`186d85b4ae`): `srvBuilt`, `srvBuiltG`, `isServerBuilt`, `isServerBuiltOn`, `isServerBuiltM` take the
  loop's share `LW` (default `rnWalTokL`), as do `srvBuiltG_false`, `isServerBuiltM_false/_true`,
  `isServerBuilt_of_gap(On/M)`, `isServerBuiltM_C`, `isServerBuiltC_of_gap`. `srvBuiltGK` is now
  `srvBuiltG … (rnWalTokLK …)` (the same predicate; was a copy of the rows). `isServerBuiltC_of_gapK`
  (`ServerOnK.lean`, which now imports `AuthCompRows`): `srvBuiltGK C.isOn … ∗ srvBuildGap … ∗ srvStop.slot … ⊢
  isServerBuiltC … (rnWalTokLM true γn (srvRAddr s))`, what `Start.spec` takes at `K = true`.
- **Next:** `NewServer.specG_distK` re-review (AR-4) with T1 in; then P4's use of `Start` at `K = true` through
  `isServerBuiltC_of_gapK`; the internal exports AR-3 listed (`token νk.tk` from `rnDurK_alloc_fresh`/`newRaftNode`,
  `nodeVacant_arm` instead of `_armD`, `osSpineDur` from `bootOk`).

## TM-1 (2026-12-02, agent TM-1 of etcd-grove-03)

**START HERE.** The branch is on the new `lean` environment (Lean v4.36.0, Perennial `9e7bd1791`): every lake
command takes `--packages=/shared/tmp/manifest-9e7b.json`, `PERENNIAL_DIR=/shared/perennial-9e7bd1791`, and
`.lake/packages` is a real directory of symlinks into `/shared/lake-packages-9e7bd1791` (`/shared/tmp/inf9e7-README.md`).
- `bc73fda493`: T1-1's last slip: `isServerBuiltM_C` takes the new `LW` (with a default value) before `hC`, so its five callers
  (`ModeSpecs.lean:633`, `etcdstart/{Start,StartMemberAuth}.lean`, `etcd/auth3/startMember.lean`,
  `etcd/auth/startServer.lean`) now pass `(hC := …)`; T1-1's notes committed. Full build on the old environment
  green (build 20261202-130541-1346789).
- `c628580cc1`: merge of `lean` `bef11e9fb1`, with no conflicts. `3826c619d5`: `[log.NewModel]` dropped from `crash/ClusterStartC.lean`
  and `crash/MemberCrashBoot.lean` (the class is gone on `lean`). No other renames reached our files. Full build green
  (build 20261202-135006-1497425, 63892 jobs, seeded from `/shared/etcd-grove-inf9e7` at `7b13b4df2b`).
- `etc/tcb-report.py --check`: matches `etc/tcb-baseline.txt` (370 axioms, 0 sorries, 89 opaques), no text diff;
  `etc/tier-check.py --check` ok (204 known violations).
- Next: as T1-1's "Next" (AR-4 re-review of `specG_distK`, then P4).

## CS-1 (2026-12-02, agent CS-1 of etcd-grove-03)

**START HERE.** `notes/etcd-one-spec-plan.md` (postable, for #50) is the plan Upamanyu asked for (via coordinator-E,
08:42Z). It covers one `NewServer` spec and one `Serve` spec in place of the twins `specC_dist`, `specG_distK` and
`Serve_distR`. Notes only: no Lean changed, no build.
- **`NewServer.spec (ds : DataDir) on cmp`:** `ds` is `fresh` or `crash` (the image's witnesses). It has three
  arm-dispatch rows (`dsBoot`, `dsPre`, `dsBuilt`) and one keep row common to both arms in the success post
  (`specG_distK`'s with AR-3's ties and T1's token; the loop at keep-mode `LW`). The variants are instances
  (`specGAtA`/`GAt`/`G` with the stop token recombined; `specR` through `srvDiskImageAt ⊢ srvCrashImageAt`) or are
  deleted (`specRAt`, `specC`, the two proposals). One proof by cases: the two cores (first start, restart) become
  lemmas, and `wp_proofC`'s `sorry` becomes a law gated on the crash arm, so no linked result gains a `sorry`.
- **Dist:** ONE `NewServer` axiom (`NewServer_dist`, restated over the canonical text plus the listed network
  deviations; the `pair` moves to `NewServer.spec`) and ONE `Serve` axiom (`Serve_dist` with `γl` free, its tie gated
  on `Γ.auth = true ∨ lm ≠ .none`, Condition L). Two axioms before and after (four with the twins). Not zero: phase 7
  S5 is needed.
- **Estimate:** 5-7 sessions. Riskiest first: the fresh arm's keeps proved in process (1.5-2.5 sessions). Before the
  answer we can do the drafts, the token-split scratch check and step 1.
- **Finding for the k8s line:** `k8s-crash-scope/2026-12-01` changes `NewServerDist`'s `Haufit` without a
  `dist-axiom-diff-allow.txt` deviation, so the gate's pair check should flag it (not run).

## CS-2 (2026-12-02, agent CS-2 of etcd-grove-03)

**START HERE.** Drafts of the one-spec plan's pre-approval steps: `notes/etcd-one-spec-plan.md` § "CS-2: drafts"
(files, statements, what is proved). Scratch check holds (`DataDir.lean`'s `srvKeepRow_stop`, `srvBuiltGK_unkeep`,
`srvBuiltRK_unkeep`); proved corollaries `NewServer.specCanon_GAtA`, `NewServer.specCanon_C`,
`Serve_dist.specCanon_inst`. Next: factor the two arms into the plan's dispatch rows; the dist crash arm and
`specArmF_dist → specG_dist`; check the k8s guards against `k8s-crash-scope/2026-12-01`; then plan step 1 (the fresh
arm's keeps in process: not started).

## CS-3 (2026-12-02, agent CS-3 of etcd-grove-03)

**START HERE.** `notes/etcd-one-spec-plan.md` § "CS-3". Done: the dist drafts' guard comments verbatim from
`k8s-crash-scope/2026-12-01`; the dist crash arm `NewServer.specArmC_dist`, the dispatch `NewServer.specCanon_dist`,
`specArmF_dist` over the named `srvKeepRow`; proved `NewServer.specCanon_dist_G` (→ `specG_dist`) and
`NewServer.specCanon_dist_C` (→ `specC_dist`); AR-6's S1/S2/S4 in `ServeDistCanonical.lean`. Findings: the in-process
proof needs `authRecordsFit` at auth off (`auth.NewAuthStore.wp_proof`'s premise), so KC-8 folds as a `dev` line.
Not done: factoring the arms (not cheap); plan step 1 (the fresh arm's keeps in process). Next: plan step 1, or
the fold once Upamanyu approves; AR-6 S4 (mixed clusters) for a future review.

## CS-4 (2026-12-02, agent CS-4 of etcd-grove-03): STOPPED (a design step false in Lean)

**START HERE.** Plan step 1 (the fresh arm's keeps in process) surveyed: `notes/etcd-one-spec-plan.md` § "CS-4" (a
table per keep piece: source in today's proof, change needed). No Lean changed.
- Sourceable by internal changes: `srvSnapKeep` (`NewServer.lean:1280` drops `snapDirKeep`), `token νk.tk`
  (`rnDurK_alloc_fresh` drops it), `nodeCrashTok` (`newRaftNode` uses `nodeVacant_armD`), the stop's token
  (`srvBuiltG_keep`), `srvWalKeep` (`walAreaOk`'s persistent `walInv`/`osSharedInv`; `walCrashTok` dropped at
  `NewServer.lean:473`).
- **Not sourceable: `(dd, jd) ∈ h.R`, `h.r ≠ dd`, `osSpineDur jd [member, snap] J`.** `memberAreasFresh`'s two halves
  pick independent file-system instances and roots, `dataAreaFresh` does not say `d` is a root, `bootOk` holds no
  spine, and `specArmF`'s `osSpineDur` is at the section's ambient instances, tied to neither. The adequacy
  (`walAreasFresh_boot`) has the tie (one `R`, `hrjd`). Options (A)/(B)/(C) in the plan; recommended **(B)**, a T1-like
  restatement of `memberAreasFresh` (approved `NewServer_dist`'s `Hwdf` text changes), the keep's spine at `h`'s
  instances, then `bootstrap`'s proof exports the spine into `bootOk` (from the two `TouchDirAll` posts, with
  `crash/MemberCrash.lean`'s `osPathDur_root/_child`, `osSpineDur_snoc` moved down).
- Next after the decision: the internal exports (can start now: no trust change), then (B), then
  `NewServer.wp_proofGAtA` over `specArmF`.

## P4-1 (2026-12-02, agent P4-1 of etcd-grove-03): STOPPED (a design step false in Lean)

**START HERE.** P4 (`member_crash_boot`, `crash/MemberCrashBoot.lean:89`) surveyed against the canonical specs; no
Lean changed (the `sorry` stays). Two gaps, each alone blocks the proof; both are B4 (`notes/etcd-dist-b4.md`).

- **What P4 must deliver.** `Net.CrashBootWpGT etcdCQ … (serverProg d i) (memberPcD c d boot i)`
  (`Net/Statement/DistCrashAdequacy.lean:515`): from `memberPcD L` it must produce, *at boot and separately* (`∗`),
  the WP of `serverProg` and the crash handler `∀ L' V', crashed -∗ osInv -∗ crashRest … -∗ X L L' -∗ ownGoState ∅
  -∗ £ 1 ={⊤}=∗ memberPcD L'`. So the handler owns only persistent things: the keep slot `memberKeepInv … L`
  (`MemberBoot.lean:155`, `inv` of `memberKeepS`), which must hold at **every step** of the run, then `hcrash`.
- **Gap 1: a crash inside `NewServer` (both arms).** `NewServer.specCanon_dist` (`NewServerDistCanonical.lean:471`)
  is a plain triple. Its exclusive precondition (fresh arm: `wal.bootRes`, `raftState … init`, `nodeVacant`, the
  snapshot map, `Hlslot`; crash arm: `srvCrashImageAt`, `bootstrapCrashContract`) is the callee's until it returns,
  and its keep row `srvKeepRow` arrives only in the success post. During the call the slot can hold neither
  `memberGen`'s first/restart case nor `memberKeepR`'s rows, so no `memberKeepS` exists at those steps. B4 option
  (ii) (the error arm returns the areas) covers an error return, not a crash mid-call (packet §5 says so). The
  restart arm has the same gap (the image is consumed by `NewServer`), which the packet's §5 did not list.
- **Gap 2: P4's statement quantifies `KeepF KeepB KeepBc` with nothing tying them to what `NewServer` builds.**
  At `KeepF = KeepB = KeepBc = False`, `memberKeepS ⊢ False`, so `hcrash` and `hstop` (open the slot: `▷ False`,
  timeless) hold trivially, `hboot` does not mention them, and the handler has no source for `memberPcD L'`. So P4
  as stated is not provable; B4 §4 makes the same point ("`KeepB := False` would make the spec claim to produce
  `False`"). The fix is B4 §6's: fix the keeps (T10's `Kb`/`Kbc` as definitions, the first start's keep as
  `srvKeepAt`'s `.first` phases) and restate `memberKeepS`/`memberKeepR(c)` over `srvKeepAt` (`SrvKeep.lean:201`).
- **What would close it (options, for the coordinator):**
  - **(A, recommended) The canonical `NewServer` spec is the crash-aware one.** Its pre adds the slot
    `srvKeepInv γ id dd γd Kb Kbc kr γph L ∗ srvKeepPh γph ½ ph₀` (`SrvKeep.lean:238`, already defined, used by no
    spec), the callee moves the slot's phases atomically (`.first n s e` → `.restart true`), and the plain triple
    `specCanon_dist` becomes its corollary (allocate a slot from the pre's rows and drop it, B4 §3.1's `specG` from
    `specGK`): one spec, no twin. Both arms. This is B4 §3's `specGK`/`specCK` folded into the one-spec plan:
    2.5-4.5k lines (B4 §4), it changes the approved `NewServer_dist`'s text (the dist instance takes the slot), and
    it needs T10's concrete `Kb`/`Kbc` and the crash arm's open `wp_proofC` case. Then P4: boot allocates the slot
    (phase `.first false false false` with `raftState`, vacancy token, `∅` map; or `.restart` from P3's restart
    allocation of `rnDurInvK`), runs `NewServer` (canonical), `Start` at `K = true` (via `isServerBuiltC_of_gapK`),
    `Serve_dist.specCanon` at a fresh `γl` (`lease.lessorSlot_alloc`, option (3)), `holdForever`; `hstop` unused
    under route (c).
  - **(B) P4 over the crash-aware step as a named law now** (a `.law` in a defs module, B4's spec text), proving the
    run's skeleton (lessor allocation, `Start`/`Serve`, `holdForever`, the handler) while (A) is done. It is a
    second `NewServer` statement until (A) lands, so it needs the coordinator's word under the no-twins rule.
  - **(C) Scope the class** (packet §5 (iii)): exclude a crash during `NewServer` at the trace level. Not
    expressible in `CrashBootWpGT`/`Robust` without changing the top-level statement. Not recommended.
- Sorries unchanged (3: `member_crash_boot`, `etcdBootCOff_holds`, `clusterStartDCC`). No axiom, opaque, build or
  Lean change. `.lake/build` seeded from `/shared/etcd-grove-inf9e7`; no build run.

## P4-2 (2026-12-02, agent P4-2 of etcd-grove-03): gap 2 closed in Lean; the law's text below; P4 not proved

**START HERE.** Decision "(A)+(B)" (the user's, via etcd-grove-03): P4 over the crash-aware `NewServer` step as a
named law (B), discharged when the crash-aware canonical spec (A) lands.
- Committed: `crash/MemberKeepSlot.lean` (defs tier, no sorry): P4's keeps tied to the server's slot (gap 2):
  `memberKbOf id KeepB L` / `memberKbcOf id KeepBc L` (`srvKeepAt`'s `Kb`/`Kbc` at a member: `memberRestartFacts`,
  the open record `dbCrashKeep` (open only), T10's `KeepB`/`KeepBc`), `memberKeepFOf C cfg id KeepB KeepBc`
  (the first generation's keep = the slot's `.first n s e` phases: B4 §6.2), and **`memberKeepS_of_srvKeepAt`**:
  `memberClusterFacts C ∗ £ 1 ∗ srvKeepAt C.γ id dd γd Kb Kbc kr ph ⊢ memberKeepS C cfg id (memberKeepFOf …) KeepB
  KeepBc L` for every phase (`.first` → `KeepF`; `.restart true` → `memberKeepR`; `.restart false`, `.stopped` →
  `memberKeepRc`). So the crash obligation opens the slot `srvKeepInv` and feeds `hcrash`. `KeepB`/`KeepBc` stay T10's
  binders, but no longer trivialize P4: the law below fills the slot with them, so at `KeepB = False` the law is
  false (B4 §4's point), not P4 vacuous-true over the crash.
- **The law, `NewServer.crashAware_dist.law` (not yet in Lean: see "Why not in Lean yet").** Binders: the arm's,
  plus `(L : GooseLocalGS GF) (γph : GName) (kr : SrvKeepKey GF)` and the member keeps `Kb Kbc` (P4 instantiates
  them with `memberKbOf`/`memberKbcOf`). Both arms (`ds = .fresh`, `ds = .crash …`), each the canonical arm
  (`NewServer.specArmF_dist on cmp` / `specArmC_dist ρo S σ i A D mb M`, `NewServerDistCanonical.lean`) with:
  - fresh arm, pre: `"Hnboot" ∷ (nodeBoot γ.cl srvClusterN γ.vs ctxs id ∗ ∃ x, nodeVacantA γ.cl id x)` in place of
    `… ∗ raftState γ.cl id RaftState.init ∗ nodeVacant γ.cl id`; `"Hsdir"` (the map `ghostMapAuth γd 1 ∅`) and the
    WAL area's keep part of `"Hwdf"` dropped (they are the slot's `.first false false false` content); added
    `"#Hkeep" ∷ srvKeepInv γ id cfg.DataDir' γd Kb Kbc (srvKeyF ρ) γph L ∗ "Hph" ∷ srvKeepPh γph ½ (.first false false
    false)`, with `kr = srvKeyF ρ`;
  - crash arm, pre: `"Himg"`'s durable rows (raft's records in `rnDurInvK`, `srvWalKeep`, the snapshot directory's
    `snapDirKeep`, the spine, the closed backend file: `srvCrashImageAt`'s exclusive part) dropped, they are the
    slot's `.restart false` content at `kr = srvKeyR ρo νk h γm D`; added `"#Hkeep" ∷ srvKeepInv … γph L ∗ "Hph" ∷
    srvKeepPh γph ½ (.restart false)`;
  - both arms, post: the success arm verbatim with `srvKeepPh γph ½ (.restart true)` added (the slot holds the
    running run's keep: `srvDurKeep`, `srvWalKeep`, `snapDirKeep`, the spine, `Kb k`), and `srvKeepRow`'s pieces
    that are now in the slot dropped from it; the error arm with `∃ ph, srvKeepPh γph ½ ph` (B4 §3.1).
  The callee moves the phase atomically, inside the invariant, at each step that moves a piece: `newRaftNode`
  (`raftState` → `rnDurInvK`: `.first false s e → .first true s e`), `snapDir_init` (map → `snapDirKeep`: `s`), the
  backend's open (C-I1's `dbCrashKeep_new` / bbolt `Open`'s commit point: `e`, or `.restart false → .restart true`),
  and at return `.first true true true → .restart true` (the same content: `srvKeepAt`'s `.restart true` is
  `.first true true true`'s with the witness `k` of the backend's row). So at every step a crash finds
  `srvKeepAt … ph` in the slot, which `memberKeepS_of_srvKeepAt` turns into `memberKeepS`.
- **Why dischargeable (B4's design, §1-§2):** each piece's move is one ghost step at a program step the in-process
  proof already passes through (B4 §1's table, rows 3, 7, 8, and `snapDir_init`); nothing in `NewServer` writes
  the WAL (`Save` is after `Start`, row "after the call"), so before the phase reaches `.restart true` the slot's
  `.first` content is exactly what B4 §2 says survives a crash; the pieces' crash proofs are T2's
  `rnDurK_crash.law`, T5's `walInv_crash`, T6's `snapDir_crash.law`, C-I1. The plain canonical triple is a corollary
  (allocate the slot from the pre's rows, drop it at the end: B4 §3.1's `specG` from `specGK`), so with (A) there is
  one spec. Cost of (A): B4 §4's 2.5-4.5k lines.
- **Why not in Lean yet.** A faithful `.law` copies each arm's pre and post (`specArmF_dist`: ~290 lines,
  `specArmC_dist`: ~120) with the row edits above: the arms are monolithic `abbrev`s in a `NewServer*` file (the t7
  agent's; not editable here), so the law cannot be written as a frame over them. Options: (i) copy the two arms
  into `crash/NewServerKeepLaw.lean` with the edits (~450 lines, a second `NewServer` text until (A): the no-twins
  rule's exception the coordinator granted for (B)); (ii) better: the t7 agent factors each arm as `specArmF_distK
  (Pslot : IProp) (Qslot : IProp)` with `specArmF_dist := specArmF_distK (raftState … ∗ nodeVacant … ∗ map) True`,
  and the law is the `K` form at the slot; one text, no copy. Recommended (ii).
- **P4 not proved.** Its plan once the law exists, unchanged from P4-1 (A): boot allocates the slot
  (`ghost_var_alloc`, `inv_alloc` from `memberGen_boot.law`'s rows at `.first false false false` or `.restart
  false`), runs `NewServer` by the law, `Start` at `K = true` (`isServerBuiltC_of_gapK`), `Serve_dist.specCanon`
  at a fresh `γl` (`lessorSlot_alloc`), `holdForever`; the handler opens `srvKeepInv` with its `£ 1`,
  `memberKeepS_of_srvKeepAt`, `hcrash`. **Two credits short:** `memberGen_crash.law` takes a `£ 1` and
  `memberKeepS` holds another, but `CrashBootWpGT`'s handler has one `£ 1` (spent opening the slot): the boot
  must put two credits in an invariant of its own (timeless, so opening it costs none) from the run's steps'
  credits, or the slot (`srvKeepInv`) carries them. P4's statement then: `KeepF := memberKeepFOf C cfg id KeepB
  KeepBc` (fixed; `γd`, `kr` existential inside), `hstop` dropped (route (c)), `hcrash` at that keep, plus the law as a hypothesis.
- Sorries unchanged (3). No axiom, opaque, trusted text or top-level statement changed.

## CS-5 (2026-12-02, agent CS-5 of etcd-grove-03): token exports done; `wp_proofGAtA`'s keeps next

**START HERE.** `notes/etcd-one-spec-plan.md` § "CS-5".
- Done: `token νk.tk` and raft's `nodeCrashTok` exported at a first start: `rnDurK_alloc_fresh`, `rnBootKeep`
  (`InvNodeStart.lean`) in `bootstrappedRaft.newRaftNode.spec`'s post (`nodeVacant_arm` in its fresh case),
  `NodeStartSpec`'s post; dropped only at `NewServer.lean:543`.
- Item 4: `h.md` derivable (`walMetaIs`); `h.dir = srvWalDirOf dd`, `(h.r, h.jr) ∈ h.R`, `IsUnder h.r h.dir` are not
  (not in `wp_proofGAtA`'s context / not in `wal.bootOk`): they go with decision (B).
- Next: item 3, `NewServer.wp_proofGAtA_keeps` (insertion points and the partial row `srvKeepRowP` in the plan's
  § CS-5), with `wp_proofGAtA` its corollary.

## CS-6 (2026-12-02, agent CS-6 of etcd-grove-03): `wp_proofGAtA_keeps` proved

**START HERE.** `notes/etcd-one-spec-plan.md` § "CS-6".
- Done: `srvKeepRowP` (the partial keep row) with `srvKeepRowP_row` (to `srvKeepRow` given (B)'s facts) in
  `DataDir.lean`; `NewServer.wp_proofGAtA_keeps` (post: `srvBuiltGK` ∗ `srvKeepRowP γ id cfg.DataDir'
  cfg.DedicatedWALDir' γrn`), `wp_proofGAtA` its corollary. No axiom, sorry or opaque; `specGAtA` unchanged.
- Build: leaves 20261202-154623-2303703, full 20261202-155441-2323276 (green); TCB `--check` matches (370 axioms, 0 sorries, 89 opaques).
- Next: decision (B), then the fresh arm of `specCanon` from `_keeps`.


## CS-7 (2026-12-02, agent CS-7 of etcd-grove-03): (B) stopped before any Lean change

**START HERE.** `notes/etcd-one-spec-plan.md` § "CS-7": (B) alone cannot reach `h` (the WAL `wal.Create.specSrv`
returns has no stated tie to the area's roots); the decision needed is (B') (`Create.specSrv` with the area outside the
triple and `h.toWalA = a` in its post). Once decided: implement (B') items 1-4, then CS-7's steps (4)-(5) as briefed
(`srvKeepRowP_row` in `NewServer.wp_proofGAtA_keeps`, then `specCanon .fresh`). Branch unchanged since CS-6 but notes.

## CS-8 (2026-12-02, agent CS-8 of etcd-grove-03): the crash-aware `NewServer` law in Lean, one text

**START HERE.** The canonical arms (in-process and dist) take their keep-dependent rows as parameters (`specArmFK`,
`specArmCK`, `specArmF_distK`, `specArmC_distK`, each `… Pre Ok Err`); today's arms are their instances, the
corollaries proved. `NewServer.crashAware_dist.law ds on cmp` (`Spec/.../examples/etcd/dist/NewServerDistCanonical.lean`)
is the dist arms' slot instance, P4-2's text (binders `L γph kr Kb Kbc`); `srvKeepInv`'s body holds `£ 2` (P4's two
credits). P4 (branch `etcd-crash-p4/2026-12-02`) imports that module and takes the law as a hypothesis. The rows and
the three open items (WAL area tie, the image's split, the stop token in the slot): `notes/etcd-one-spec-plan.md`
§ "CS-8". No axiom, opaque or sorry added.

## CS-9 (2026-12-02, agent CS-9 of etcd-grove-03): CS-8 committed; (B') and (B) in Lean; stopped at the WAL root's membership

- **CS-8 landed on the branch** (three commits: `srvKeepInv`'s credits; the parameterized arms and the law; the notes),
  built over its 35 leaves (build 20261202-184407-2575860).
- **(B') and (B), done** (packet `notes/etcd-restart-axioms-packet.md` §3, "(B') and (B), as done", the three
  before/afters): `walAreaFreshA a dir` (T1's text at a named area; `walAreaFresh := ∃ a, …`, with
  `walAreaFreshA_facts`); `wal.Create.specSrv` quantifies `a` and returns `h.toWalA = a` (old form:
  `wal.Create.specSrv_exists`); `memberAreasFresh` with the data area at `a`'s instances and roots, `(d, jd) ∈ a.R ∧
  d ≠ a.r`; `bootFs.walPart` names `a` and carries that row; `bootstrapNewWAL`'s proof passes `a` to `Create` and
  builds `wal.bootOk`'s new row (`(DataDir, jd) ∈ h.R`, `DataDir ≠ h.r`, `IsUnder h.r h.dir` from `InArea`,
  `DedicatedWALDir = srvWalDirOf DataDir`); `wal.bootOk_startK` gives it out (`NewServer.lean` binds it,
  `Hwgeo`, unused yet); adequacy (`WalAreas.lean`) supplies the new facts.
- **STOPPED (a design step false in Lean):** `(h.r, h.jr) ∈ h.R`, which `srvKeepRow` needs, does not follow from
  `walAreaFreshA` (`osPathS a.R a.r` allows `a.r` below a root). Recommended: add `(a.r, a.jr) ∈ a.R` to (B)'s row
  (adequacy has `hrj`). And the spine row needs `bootFs.dirFresh` (the unproved `bootFsTouchMember`'s post) tied
  to `jd`/`a.R`. Until decided, step (5) (`srvKeepRowP_row` in `NewServer.wp_proofGAtA_keeps`, `specArmF`) is not done.
- **Verified:** full build 20261202-185404-2734868; `etc/tcb-report.py --check` matches the baseline (370 axioms,
  0 sorries, 89 opaques). `wal.Create.specSrv` is a `variable` of the server's `Link.lean` (`h_wal_Create_Srv`),
  not an axiom: the TCB report counts axioms, sorries and opaques only, so it does not list the hypothesis, and
  its change leaves the count the same. WIP at stop: none (`/shared/tmp/t7/cs9-wip.patch` = the committed diff).
- **Next:** on the decision, add the root row (`WalAreaFresh.lean`, `BootParts.lean`'s `walPart`, `WalApi.lean`'s
  `bootOk`, `WalAreas.lean`), then the spine (the `dirFresh` tie), then step (5).

## CS-10 (2026-12-02, agent CS-10 of etcd-grove-03): ties 1 and 2 in Lean; the spine and step 5 not started

- **Tie 1** (approved #50 19:16Z): `(a.r, a.jr) ∈ a.R` in (B)'s row of `memberAreasFresh`, carried by
  `bootFs.walPart` and `wal.bootOk` (pure row gains `(h.r, h.jr) ∈ h.R`; `bootOk_startK` gives it). Adequacy
  `WalAreas.lean` supplies `hrj`. Packet §3, "CS-10 ties", item 1.
- **Tie 2**: `bootFs.memberDir` (post of the unproved `bootFsTouchMember`) at the WAL area's roots: `a` named,
  `(DataDir, jd) ∈ a.R`, `bootFs.dirFreshAt a.R (DataDir/member)` (new: `dirFresh`'s body at named roots).
  `bootFs.memberDir_parts` gives the old form (used by `bootstrap.lean`). Packet §3 item 2 (with the "must be
  discharged by its proof" line).
- **Next: the spine** (designed, not written). Findings:
  1. Fractions: `osPathS … (own 1)` holds each component's claim at `own 1`, so a discarded copy (`osSpineDur`)
     beside it is contradictory. Split the claim `own 1 = ½ + ½` (an `osNames` fractional lemma) and discard
     one half; every consumer downstream takes any fraction (`TouchDirAll.spec`'s parent `own qp`,
     `RemoveMatchFile` `dq`, `bootSnap.snapDir_carve` `q`). So `dirFreshAt`'s path should be at `own ½` (or `∃ q`)
     once the member law's post also gives the parent claim on `member` (discarded half), `h1.cur !! member = dir
     J1`, `h1.next ≤ n`, `osCommitLb n` (the `TouchDirAll` post shape) — a further strengthening of the unproved law
     under the standing rule (record in packet §3).
  2. The snap half is inside `bootstrapSnapshot` (`bootstrapSnapshot.lean:87`, post `h'`, `hJ1`, `h'.next ≤ n`,
     `Hcm`); `bootstrapSnapshot.spec` (a Link variable) must name the member dir's roots/inode
     (`∀ R j1`, pre `dirFreshAt`-with-`j1`) and return `osSpineDur j1 [snap] J` (at `theFs` instances).
  3. A spine variant of `osPathDur_child` (`osSpineDur j0 cs j ∗ osNames j {b} discard h ∗ osCommitLb n ⇒
     osSpineDur j0 (cs++[b]) J`, its middle) beside the three moved lemmas; concatenation from `osSpineDur_cons/nil`.
  4. The tie to `h`: `wal.bootOk` hides `h` (`∃ h`); the spine's `jd` must be the one in `(DataDir, jd) ∈ h.R`.
     Recommended: `bootFs.walExist.law` restated at the named area (its proof adapts), `bootstrapStorage.spec`/
     `bootstrapNewWAL.spec` take the area and the spine (`walPart` + `∃ jd J, ⌜(DataDir, jd) ∈ a.R⌝ ∗ osSpineDur jd
     [member, snap] J`), and `wal.bootOk` gains the spine at `h` (`h.toWalA = a`). Instances: `a.ext` vs `theFs`'s
     `c.S` equal by `HasExt.sem_eq` (as `FsCtx.eq`).
  Then step 5 (`srvKeepRowP_row` in `NewServer.wp_proofGAtA_keeps`), `specArmF`.

## CS-11 (2026-12-02, agent CS-11 of etcd-grove-03): CS-10 verified; the spine not started (context stop)

- **Step 0 done**: full build of `985a7bce9d` green (build 20261202-194122-2934409); `etc/tcb-report.py --check`
  result in the commit message. No Lean changed.
- **Not done**: steps 1-3 (the spine, `srvKeepRowP_row` in `wp_proofGAtA_keeps`, `specArmF`). Stopped at the
  coordinator's context hard stop.
- **Draft** (not in the tree): `/shared/tmp/t7/SrvSpine.lean.draft`, intended to become
  `Proof/go_etcd_io/etcd/server/v3/etcdserver/SrvSpine.lean` (defs tier). It holds `osPathDur_root`,
  `osSpineDur_snoc` and `osPathDur_child` copied verbatim from `MemberCrash.lean:179-250` (delete them there; they
  resolve unqualified inside `memberCrash`), and `osSpineDur_inst`: the spine is the same at any instances of the
  file-system extension (via `HasExt.sem_eq`, as `FsCtx.eq` does), for converting a spine at a WAL handle's
  `h.ext`/`h.semOk`/`h.has` to `srvKeepRow`'s program instances. Not compiled yet.
- **Planned route (the tail; designed while reading, not checked in Lean)**: give `bootFs.walPart` a persistent
  conjunct, the spine at the area (`letI := a.ext; …; ∃ jd J, ⌜(DataDir, jd) ∈ a.R⌝ ∗ osSpineDur jd [member,
  snap] J`). `bootstrapStorage.spec`/`bootstrapNewWAL.spec`'s text then stays the same and only `walPart`'s
  meaning strengthens (record it in packet §3). After that:
  - `BootFsLaws.lean`'s `walExist` proof frames the conjunct;
  - `bootstrapNewWAL.lean:92` passes it into `wal.bootOk_intro` (`subst Hha` aligns the instances);
  - `wal.bootOk`, `_intro` and `_startK` gain it at `h`;
  - `wp_proofGAtA_keeps` converts it with `osSpineDur_inst` and calls `srvKeepRowP_row`. That call still needs
    `h.dir = srvWalDirOf dd`, which `_startK`'s geometry gives.
- **The head** (CS-10 findings 1-3) builds `walPart`'s spine in `bootstrap.lean:183-208`:
  - `memberDir`'s `dirFreshAt` path at `own ½`, with the discarded half of the claim on `member`;
  - the `touchMember` law's post strengthened to match (record it in the packet);
  - `bootstrapSnapshot.spec` (a Link variable) restated to take the member directory's inode and return
    `osSpineDur Jm [snap] J`, its proof (`bootstrapSnapshot.lean:87`) adapted;
  - concatenation with `osSpineDur_cons`.
  The tail cannot land green without the head: `bootstrap.lean` must produce the new `walPart`.

## CS-12 (2026-12-02, agent CS-12 of etcd-grove-03): the spine's head; the tail not started (context stop)

- **Step 1 done** (`6ae1d07674`): `Proof/go_etcd_io/etcd/server/v3/etcdserver/SrvSpine.lean` (defs tier):
  `osPathDur_root`, `osSpineDur_snoc`, `osPathDur_child` moved out of `MemberCrash.lean` (which imports it), plus
  `osSpineDur_inst` (CS-11's draft), `osNames_persist`, `osNames_halves`, `osSpineDur_append` and `osSpineDur_one`
  (a durable one-name spine from half of `TouchDirAll`'s claim, `h.next ≤ n` and `osCommitLb n`).
- **Step 2 (the head) done** (packet §3 ties 3-4): `bootFs.dirFreshAt R d j` names the inode, spine at `own ½`;
  `bootFs.memberDir` adds `backend.onFs (osSpineDur jd [member] jm)` (unproved law's post);
  `bootstrapSnapshot.spec` takes `R jm` and returns `backend.onFs (∃ J, osSpineDur jm [snap] J)`, proved;
  `bootstrap.lean` unfolds `memberDir`, rebuilds `walPart`, and joins the two into `Hspine : backend.onFs (∃ J,
  osSpineDur jd [member, snap] J)` (`bootFs.spine_join`, `BootParts.lean`), then drops it. `bootFs.memberDir_parts`
  and `bootFs.dirFreshAt_dirFresh` are deleted; `bootFs.dirFresh` is now unused (delete it with its doc mentions).
- **Next (the tail, CS-11's route unchanged)**: `bootFs.walPart` gains the spine conjunct at `a`'s instances
  (`letI := a.ext; letI := a.semOk; letI := a.has; ∃ jd J, ⌜(DataDir, jd) ∈ a.R⌝ ∗ osSpineDur jd [member, snap] J`);
  in `bootstrap.lean`, convert `Hspine` (at `backend.theFs`'s instances; case on `backend.theFs GF`, none is `False`)
  with `osSpineDur_inst` when building `Hwp`; `BootFsLaws`'s `walExist` frames it; then `bootstrapNewWAL` →
  `wal.bootOk_intro`, `wal.bootOk`/`_startK` at `h`, and `wp_proofGAtA_keeps` → `srvKeepRowP_row`; then `specArmF`.
  Record walPart's strengthening in the packet (tie 5). Lemma-call tip: in a `backend.theFs` case, destructure
  `⟨Sx, okx, hasx, nex⟩` so the instances are local; normalise `[a] ++ [b]` in a `have` before `iapply`.

## CS-13 (2026-12-02, agent CS-13 of etcd-grove-03): the spine's tail; `specArmF` not started (context stop)

- **Done** (packet §3 tie 5): `osSpineDur` (+ `_nil`/`_cons`/persistence) moved to `OsSpineDur.lean` (below
  `WalApi`); `bootFs.walPart` and `wal.bootOk` (+ `_intro`, `_startK`'s post) carry the spine `member/snap` at the
  area's / WAL's instances; `bootFs.spine_area` (`BootParts`) converts `bootstrap`'s joined spine; `walExist`,
  `bootstrapNewWAL`, `bootstrap` pass it. `wp_proofGAtA_keeps` (no Fs instances in scope) now returns
  `srvKeepRowP γ id DataDir (srvWalDirOf DataDir) γrn ∗ srvKeepGeo DataDir γrn`; `srvKeepRowP_rowG` (`DataDir.lean`,
  over `srvKeepRowP_row` + `osSpineDur_inst`) gives `srvKeepRow` at the program's instances; `srvKeepGeo_eq` helper.
  `bootFs.dirFresh` deleted (docs point at `dirFreshAt`).
- **Next**: prove `NewServer.specArmF on cmp` (needs the Fs instances in scope): from `wp_proofGAtA_keeps`, map
  `specArmF`'s pre to keeps' (reverse of `NewServer.specCanon_GAtA`'s pre mapping, `NewServerCanonical.lean`) and the
  post, turning `Hkeep ∗ Hkgeo` into `srvKeepRow` with `srvKeepRowP_rowG`.

## CS-14 (2026-12-02, agent CS-14 of etcd-grove-03): `specArmF` proved (build 20261202-205944-4055076, TCB 370/0/89); the dist arm not direct

- **Done**: `NewServer.wp_proofArmF : NewServer.specArmF on cmp` (`NewServer.lean`, section `armF` with the file
  extension's instances; the file now imports `NewServerCanonical`; proof tier, unlinked like `wp_proofGAtA`). Same
  callee hypotheses as `wp_proofGAtA`; proof: `wp_proofGAtA_keeps` with `Hrows` split into `Hwdf`, `Hnboot`'s raft
  state and vacancy (rejoined by explicit `isplitl`: `iframe` does not descend into the named triple) and `Hsdir`;
  post: `srvKeepRowP_rowG` turns `Hkeep ∗ Hkgeo` into `srvKeepRow`, the error arm's `Err` is `True`.
- **Not done, not direct**: `specArmF_dist`. The dist text is `NewServer_dist.wp_proof`'s side of the trust boundary
  (an axiom, `etc/tcb-baseline.txt`), its auth guard `on = true → authRecordsFit` is weaker than the in-process
  premise (CS-3: the in-process proof needs it at auth off), and its network names are the post's: proving it would be
  a new axiom or a restatement, a hard stop. Recommended: the dist arm stays the restated axiom text (plan §2).
- **The crash arm `specArmC` (noted, not started)** needs: (1) a keep-mode restart proof, `wp_proofRAt_keeps`
  (CS-6's pattern on `NewServerR.lean`'s `wp_proofRAt`: the loop at `srvBuiltRC .off … rnWalTokLK`, the stop's token
  and the partial keep row in the post), the restart's keep row sourced from the crash image (the WAL area's
  `walCrashTok`, raft's crash token, the snapshot directory's, the durable spine already on disk, so no `srvKeepGeo`
  step from a fresh `bootOk`); (2) `wp_proofC`'s `sorry` closed (`NewServerCrash.lean:90`: the received-snapshot
  window `i < σ.b`, `i < bootLen`, `σ.commit < i`; T10 / D6 §4 T4), then `specArmC` as `wp_proofC` over (1).

## CS-15 (2026-12-02, agent CS-15 of etcd-grove-03): STOPPED before any Lean change (a design step false in Lean)

**START HERE.** Step (1) of CS-14's "Next" (`wp_proofRAt_keeps`, "the keep row from the crash image, no
`srvKeepGeo` step") is false in Lean as stated: two of the keep row's four parts are on no input of the restart.
What `srvKeepRow γ id dd γrn` needs, and where a restart would get it:

| part | fresh start (`wp_proofGAtA_keeps`) | restart today |
|---|---|---|
| `srvSnapKeep` | `snapDir_init` | the crash image's `snapDirKeep` (`srvCrashImageAt_disk`'s `HsK`): OK |
| `token νk.tk` (in `srvDurKeep`) | `rnBootKeep .fresh` | allocated and **dropped** by `rnRestartAllocK_law_holds` (`InvWalCrashSteps.lean:853`, the last `-`); `rnBootKeep .restart = emp` |
| `nodeCrashTok γ.cl id νk.x` | `rnBootKeep .fresh` | split out by `srvCrashImageAt_disk` as `∃ x, nodeCrashTok γ.cl id x`, **not tied** to the armed vacancy's `x` (= `νk.x`) |
| `srvWalKeep h` (`walOpen` + `walCrashTok (W := h.W)`) | `wal.bootOk_startK`'s `Hwct` | `walInv`/`osSharedInv` in `wal.restartOk`'s `walOpen`; **`walCrashTok` nowhere**: not in `srvCrashImageAt` (`walFilesC` has `walUnlockedTok`, not the crash token), not in `bootOkR`'s `wal.restartOk` |
| geometry `(dd,jd) ∈ h.R`, `(h.r,h.jr) ∈ h.R`, `h.r ≠ dd`, `IsUnder h.r h.dir`; spine `osSpineDur jd [member, snap] J` | `wal.bootOk_startK`'s `Hwgeo`/`Hwsp` (`srvKeepGeo`) | **nowhere** on the restart path |

The first two rows are internal (stronger posts / tied pres, no stop): (a) `rnRestartAllocK.law`'s post gains
`token νk.tk` (its proof stops dropping it); (b) `rnBootPre .restart` takes the vacancy with its crash token at the
same `x` and `rnBootKeep .restart = token νk.tk ∗ nodeCrashTok γr.cl id νk.x` (newRaftNode's spec and proof, and
`raftNode_of_RestartNode`); `srvCrashImageAt_disk` returns the tied form. The last two need the WAL area's crash token
and the roots' facts to reach `h` opened inside `bootstrap`: the WAL crash law gives `walCrashTok (W := W')` to the
next generation (`storage/wal/Crash.lean:273`), so it must enter through (i) `srvCrashImageAt` (a row at the files'
`WalA a`: `walCrashTok (W := a.W)`, the geometry at `a.R`, the spine) — `specArmC`'s `Pre`, and `memberGen_crash`
must produce it — and (ii) `bootstrapCrashContract` relaying it to `bootOkR`'s `wal.restartOk` with `h.W = a.W`,
`h.R = a.R`. (ii) changes the interim axiom `bootstrapCrashContract.law` (`CrashInterim.lean:140`; trust base) and
adds rows to `bootOkR` (worker 94365971's area). Both are hard stops for this agent.

**Recommendation** for the coordinator: approve (i)+(ii) as one packet-§3 tie (the code supports it: `Open` on the
crashed area returns the area's names; the roots are the data directory's as at a first start), add (ii) as rows to
`bootOkR`/`wal.restartOk` after 94365971 lands, then (a), (b), and `wp_proofRAt_keeps` (post: `srvBuiltRC .off …
rnWalTokLK` ∗ `srvKeepRowP` ∗ `srvKeepGeo`, as `wp_proofGAtA_keeps`; `specArmC` then via `srvKeepRowP_rowG`). (a) and
(b) can go first without the decision. Step (2) (`wp_proofC`'s `sorry`) not surveyed (context).

## CS-16 (2026-12-02, agent CS-16 of etcd-grove-03): item (1) done; item (2) stopped (design step false in Lean); survey of `wp_proofC`

**START HERE.**
- **(1) done** (no statement outside the server's internals): `rnRestartAllocK.law`'s post gains `token νk.tk`
  (`InvWalCrash.lean`), its proof keeps it (`InvWalCrashSteps.lean`, was the last `-`), `rnBootKeep .restart =
  token νk.tk` (`InvNodeStart.lean`), `bootstrappedRaft.newRaftNode`'s proof frames it. `NodeStartSpecR`'s post
  does not carry it yet (`raftNode_of_RestartNode` drops `Hkeep` with `-`): adding it is a stronger post whose
  callers (`NewServerR.lean`) must thread it up to `wp_proofRAt_keeps`; not done (no consumer yet).
- **(2) stopped**: tying `x` in `rnBootPre .restart` (`∃ x, nodeVacantA x ∗ nodeCrashTok x`) is false for the
  graceful restart: `NodeStartSpecR`'s `Hvac` comes from `NewServerR`'s image `srvDiskImageAt` (`∃ x,
  nodeVacantA γ.cl id x`, no crash token; part of `NewServer.specR`'s statement, `Spec/.../NewServerR.lean:111`),
  and the graceful stop leaves the crash token in the stopped generation's keep, not in the image
  (`raftNode.stop`'s post: `∃ x, nodeVacantA`). The crash path loses the tie in `srvCrashImageAt_disk`, which
  arms the crash image's `nodeVacant` (`nodeVacant_arm`: tied) and then splits it into `srvDiskImageAt`'s
  `∃ x, nodeVacantA x` and a separate `∃ x, nodeCrashTok x`.
  **Proposal** (needs the coordinator: it changes `specR`'s/`specRAt`'s statement): one parameter `ct :
  CrashNames → IProp GF` on the vacancy row: `srvDiskImageAt`'s `∃ x, nodeVacantA x ∗ ct x`, `rnBootPre .restart`
  and `NodeStartSpecR` the same, `rnBootKeep .restart = token νk.tk ∗ ct νk.x` (newRaftNode already has `νk.x = x`
  from `rnRestartAllocK.law`). The graceful caller takes `ct := fun _ => emp`; `srvCrashImageAt_disk` returns the
  tied form at `ct := nodeCrashTok γ.cl id`. Alternative: the graceful stop's image keeps the crash token too
  (moves it out of the keep row; larger).

**Survey of `NewServer.wp_proofC`'s `sorry`** (`NewServerCrash.lean:90`; no proof written). The non-graceful
image is `¬ (i ≤ σ.commit ∧ σ.b ≤ i ∧ bootLen ≤ i)`; the three cases overlap, and each needs the others' tools:

| case | what bootstrap does | what the proof needs |
|---|---|---|
| `i < σ.b` (received-snapshot window) | `bootstrapCrashContract`'s 2nd case: `.snap.db` recovery, post at `(σ, j = σ.b, Ds)` | (a) `snapRowB2`'s 2nd disjunct turned into a graceful image at `j = σ.b`: `srvRLogLb` of `A'` (`|A'| = σ.b - ai0`, from `walSnapCert`'s committed snapshot), `imageRestAt`/`mvccImage` for `Ds`, `confAt` at `j` (`srv_confAt_simple`), `srvCIPair` at `j`; (b) `bootstrapAtR_of_crash_snap`, the contract's 2nd case as `bootstrapAtR` at `(σ.b, A', Ds)` (twin of `bootstrapAtR_of_crash`); (c) `bootLen ≤ σ.b` when `σ.b > i` (a snapshot record is at an applied index ≥ bootLen: a fact to add to `wal.crashImageR`/`walSnapCert`, or this case also lands in the one below). Then `hRAt` applies as in the proved case. Smallest of the three. |
| `i < bootLen` (backend inside the bootstrap batch) | restart branch; the contract asks only `bootLen ≤ σ.commit` | `specRAt`'s restart invariant at a backend whose membership is a prefix of the boot membership: the restart construction (`srvBuiltRestartR`, `imageRestAt ρ.rd.kv γ.boot i …`) assumes the bootstrap batch applied; the apply thread then re-applies the batch's conf changes above `i` (`applyConfChange` adding members not yet in the backend). Needs `specRAt`/`wp_proofRG` generalized (drop `bootLen ≤ i`), not an instance. Large. |
| `σ.commit < i` (backend ahead of the WAL's commit) | restart branch; raft restarts at the WAL's commit, below `|A|` | `NodeStartSpecR`/`rnBootPre`'s `|A₀| ≤ σ.commit` dropped (raft's point is already `min |A₀| σ.commit` in `raftNode_of_RestartNode`; the premise itself stays); `replaySeed_facts`'s `l.length ≤ S.commit` (it reads terms up to `|A₀|`, possibly past `σ.last`); `rnRestartOk`'s `|a0| ≤ commit0` removed from `raftNode.start` (`rnRestartOk_a0_le`, `rnStopImage`/`wal.stopImage`'s commit bound) and from the apply thread (`rnRestartOk_winAbove` is false after a crash: a leader's snapshot in `(σ.last, i]` is installed), replaced by `applyAll`'s keep case (T4 round 4 item 1: `applySnapshot.specKeep` proved, `applyAll`'s keep tail not; `rnApSnap` must carry `rnReplayJob` for the payload). `notes/etcd-dist-d6.md` "T4 round 4" has the steps. Largest. |

Order: `i < σ.b` first (an instance via a contract-case lemma), then `σ.commit < i` (T4 round 4), then `i < bootLen`.

## CS-17 (2026-12-02, agent CS-17 of etcd-grove-03): (A) done; (B) not started (context stop)

**START HERE.**
- **(A) done** (packet §3 tie 6; build 20261202-214442-341758): `srvDiskImageAt … M ct` (vacancy row `∃ x,
  nodeVacantA x ∗ ct x`, `ct` defaults to `fun _ => emp`); `rnBootPre … SV ct`, `rnBootKeep … ct` (`.restart` =
  `token νk.tk ∗ ct νk.x`), `newRaftNode.spec` and `NodeStartSpecR` take `ct`; `NodeStartSpecR`'s post carries
  `token γw.walK.tk ∗ ct γw.walK.x`; `NewServer.specRAt` takes `ct` and its post gains `(∃ x, ct x) ∗` (the four
  return points of `wp_proofRG`: the vacancy's on the early error, `Hdct` after the node starts; the durability token
  is still dropped there, `-` at `NewServerR.lean:632`); `specR_of_RAt` at `ct := emp`; `srvCrashImageAt_disk`
  returns the tied image at `ct := nodeCrashTok γ.cl id`; `wp_proofC`'s proved case gets `specC`'s crash token from
  `specRAt`'s post. `StopShutdown`'s graceful image frames `emp`.
- **(B) not started.** Design (from reading, not tried): `bootOkR`/`wal.restartOk` are shared by the graceful
  contract, so the crash rows (`walCrashTok (W := h.W)`, `(dd,jd) ∈ h.R`, root geometry, `osSpineDur jd [member, snap] J`)
  must not be unconditional rows there (the graceful image has no `walCrashTok`): make them a parameter as in (A)
  (`emp` for `bootstrapRestartContract`), or a separate conjunct of `bootstrapCrashContract`'s case-1 post beside
  `bootOkR`, with `srvFilesCH`'s pre gaining the same rows at the area `a` (`srvCrashImageAt` row, produced by
  `memberGen_crash`, which is in this tree: `crash/MemberCrash.lean`). The law's text changes (trust base; count
  unchanged). Then `wp_proofRAt_keeps` as CS-15's recommendation.

## CS-18 (2026-12-02, agent CS-18 of etcd-grove-03): (B) STOPPED before any Lean change (a design step false in Lean)

**START HERE.** The decided form of (B) (a separate conjunct beside `bootOkR` in case 1 of
`bootstrapCrashContract.law`'s post, the WAL area's `walCrashTok` "at `h.W`", `bootOkR`/`wal.restartOk`
untouched) cannot name `h`: the open WAL `h` is existential inside `wal.restartOk` (`@[no_expose]`,
`WalApi.lean:912`, `∃ h, ⌜h.w = w⌝ ∗ …`) and its location `w = bw.w'` is existential inside `bootOkR`
(`InvRestart.lean:604`, behind `b ↦ bs`, `bs.storage' ↦ sto`, `sto.wal' ↦ bw`, all owned whole). A conjunct
beside it can only quantify its own `∃ a : WalA GF` (or `∃ h`), and nothing ties that to `restartOk`'s `h`:
there is no agreement lemma between a `walCrashTok (W := W)` and `storage.walOpen h 1` (`walCrashTok_excl`
is exclusivity at one `W`), and `WalA.W`/`R`/`r`/`jr`/the instances are plain fields. So `wp_proofRAt_keeps`
could not build `srvKeepRow`'s `srvWalKeep h`/geometry at `h = γrn.wal.h` from it.

The same gap is on the precondition side: the files' area `a` is existential inside `srvFilesCH`
(`InvRestart.lean:135`, `∃ a cid, ⌜a.dir = srvWalDirOf dd⌝ ∗ walFilesC a …`), so a new `srvCrashImageAt` row
"at the files' `WalA a`" beside `∃ Hs, srvFilesCH …` is not tied to the files either.

**Recommendation** (one packet-§3 tie 7, all text with defaults so every existing use is unchanged):
1. `srvCrashRows dd (a : WalA GF)` := `walCrashTok (W := a.W)` (at `a`'s instances) `∗ ⌜∃ jd, (dd,jd) ∈ a.R ∧
   (a.r,a.jr) ∈ a.R ∧ a.r ≠ dd ∧ IsUnder a.r a.dir⌝ ∗` the spine `osSpineDur jd [member, snap] J` (as `srvKeepGeo`).
2. `srvFilesCHA dd id σ Hs D a` (the body of `srvFilesCH` at a named area; `srvFilesCH = ∃ a, srvFilesCHA …`,
   by `rfl`-level unfolding); `srvCrashImageAt`'s files row becomes `∃ Hs a, srvFilesCHA … a ∗ srvCrashRows dd a ∗
   walDanglingValid …` (produced by `memberGen_crash_law_holds` from the WAL crash law, `wal/Crash.lean:273`).
3. `wal.restartOk … (Kw : WalA GF → IProp GF := fun _ => emp)` with `Kw h.toWalA` inside its `∃ h`, and `bootOkR`
   relaying `Kw` (as CS-17's `ct`); `bootstrapRestartContract` untouched (default). `bootstrapCrashContract` case 1:
   `∀ … a`, pre `srvFilesCHA … a ∗ srvCrashRows cfg.DataDir' a` (or kept as `srvFilesCH` plus the rows under one
   `∃ a`), post `bootOkR … (Kw := fun a' => ⌜a' = a⌝ ∗ srvCrashRows cfg.DataDir' a)`. Go: `wal.Open` on the area
   returns a WAL over the area's own names (CS-15). This touches `wal.restartOk`/`bootOkR` (94365971's AR-8 area:
   a defaulted parameter, a mechanical merge) and the law's text (counts unchanged).
Alternative without touching `restartOk`: a conjunct naming the WAL through `b`'s points-to chain as wands; not
recommended (fragile, and its truth needs `walOpen` to determine the handle, which it does not).

(C) `wp_proofRAt_keeps` waits on (B). No Lean changed; TCB not re-run (no change).

## CS-19 (2026-12-02, agent CS-19 of etcd-grove-03): tie 7 step 1 (the definitions, defaulted); the rest mapped (context stop)

**START HERE.** Done (all existing uses unchanged, defaults): `InvRestart.lean`: `srvFilesCHA dd id σ Hs D a`
(`srvFilesCH` at a named area; `srvFilesCH`'s text kept, `srvFilesCH_A : srvFilesCH ⊣⊢ ∃ a, srvFilesCHA … a`
in place of a redefinition, so no destructuring site moved), `srvCrashRows dd a` (CS-18's item 1: `walCrashTok
(W := a.W)` ∗ the geometry ∗ the spine, at `a`'s instances), `bootOkR … (Kw := fun _ => emp)` relayed to
`wal.restartOk … Kw` (`WalApi.lean`: `Kw h.toWalA` last inside its `∃ h`); `wal.restartOk_facts`/`_startK`
generic in `Kw` (`_startK` returns `Kw h.toWalA`; its one user, `InvWalCrashSteps.lean:794`, drops it).
Not started: the law's text, `srvCrashImageAt`'s row, the producer, `wp_proofRAt_keeps`. TCB unchanged (no
trusted text touched yet).

What is left, in order, with what I found (no design step false, two gaps the decision leaves open):
1. **The producer's spine is real work.** `memberGen_crash_law_holds` (`MemberCrash.lean:904`) has the token
   (`memberWal_crash`, line 348, drops `walCrashTok (W := W')` as one of the `-` after `Hu`: return it) and the
   geometry (`hk`'s `hdR hrR hrne hunder`, all about `R r dir`, kept by `{h.toWalA with W := W'}`), but no
   spine at the NEW generation: the old one (`#Hsp`) is at `L`; `snapClaims_new` (line 559) consumes the new
   generation's whole claims on `jd/member` and `jm/snap` (`own 1`, into `osPathS` → `snapDir_split` →
   `snapDirOwn`/`hB1`). Plan: have `snapClaims_new` also return discarded fractions of the two claims (pass
   `snapDir_split` a smaller fraction: it is parametric, `… 1 1`), and build `osSpineDur jd [member, snap] J`
   by `osSpineDur_one` twice (`SrvSpine.lean:137`) with `osCommitLb_zero` (needs `h.next = 0`: the claims are
   `namesOf V'`, whose `ents` are empty when `V'.2 = []`, check `crashRest_treeS'`'s `hV2`) and
   `osSpineDur_append`. Then `crashImage_of` (line 945) and `BackendImage.lean`'s `crashImage_ofR` take
   `srvCrashRows dd {k.h.toWalA with W := W'}` and put the row in.
2. **The area must stay named down to `bootstrap`.** `srvCrashImageAt` → `srvCrashImageAt_disk`
   (`InvRestart.lean` ~line 330) → `srvDiskImageAt` (files row `srvFilesCH`, area hidden) → `NewServerR`'s
   `bootstrapAtR` (`NewServerRAt.lean:47`, unfolded at `NewServerR.lean:319`). The law's case 1 with pre
   `srvFilesCHA … a ∗ srvCrashRows dd a` no longer gives today's `bootstrapAtR` (`bootstrapAtR_of_crash`,
   line 140), which has no rows in its pre. Obvious filling (internal, no stop): `bootstrapAtR` gets
   `(P : WalA GF → IProp GF := fun _ => emp) (Kw : WalA GF → WalA GF → IProp GF := fun _ _ => emp)`, case 1 pre
   `srvFilesCHA … a ∗ P a` (∀ a), post `bootOkR … (Kw := Kw a)`; `_of_restart` at the defaults (via
   `srvFilesCH_A`), `_of_crash` at `P := srvCrashRows dd`, `Kw a := fun a' => ⌜a' = a⌝ ∗ srvCrashRows dd a`;
   `srvCrashImageAt_disk` returns `srvDiskImageAt` with the files row split out at the area (as it splits the
   crash token for tie 6), and `NewServerR`'s proof generic in `P`/`Kw` (it only passes `bootOkR` on).
3. The law (`InvCrashImage.lean:185`, case 1 only): `∀ … (a : WalA GF)`, pre `srvFilesCHA cfg.DataDir' id σ Hs
   D a ∗ srvCrashRows cfg.DataDir' a`, post `bootOkR … (Kw := fun a' => ⌜a' = a⌝ ∗ srvCrashRows cfg.DataDir' a)`;
   then `etc/tcb-report.py --check` (expect text-only), `--check --update`; packet §3 tie 7.
4. `wp_proofRAt_keeps` per CS-15 (keep row's `srvWalKeep h`/geometry/spine from `wal.restartOk_startK`'s `Kw
   h.toWalA` with `h.toWalA = a`; `walOpen` already there).

## CS-20 (2026-12-02, agent CS-20 of etcd-grove-03): tie 7 item (1), the producer; items (2)-(3) not started (context stop)

**START HERE.** Done (item 1): `memberWal_crash` returns `walCrashTok (W := W')`; `snapClaims_new` (now
`[go.BasicIntoValInj]`, premise `hV2 : V.2 = []`, from `crashRest_treeS'`: holds, so `namesOf_next_nil`) returns
the path at `½` (its callers pass `snapDir_split … (1 : Qp).half 1`) and the new generation's spine `osSpineDur jd
[member, snap] J` (other halves of the two claims, `osSpineDur_one` ×2 with `osCommitLb_zero`, `osSpineDur_append`);
`srvCrashImageAt`'s files row is now `∃ Hs a, srvFilesCHA dd id σ Hs D a ∗ srvCrashRows dd a ∗ walDanglingValid …`;
`crashImage_of`/`bkImage.crashImage_ofR` take `srvCrashRows dd {k.h.toWalA with W := W'}`; both crash laws
(`MemberCrash`, `MemberBoot`) build it (token, `⟨hdR, hrR, hrne, hunder⟩`, the spine). `srvCrashImageAt_disk` for now
drops the rows (re-packs `srvFilesCH` by `srvFilesCH_A`): item (2) replaces that. No trusted text touched.

Next, in order:
2. The area to `bootstrap` (CS-19 § item 2): `srvDiskImageAt` needs the files row at a named area with a row
   parameter `P` (as `ct` for tie 6; users: `InvRestart` 8, `NewServerRAt` 3, `InvCrashImage` 3, `NewServerR` 1 (its
   destructuring at line ~283 uses `srvFilesCH_*` lemmas on `Hfiles`: generalize them to `srvFilesCHA` or convert),
   `BootStore`, `StopShutdown`, Spec `NewServerR` 2, `NewServerCrash` 2, `NewServerCanonical` 1); then `bootstrapAtR`'s
   `P`/`Kw` and `srvCrashImageAt_disk` keeping the rows.
3. The law (CS-19 § item 3), packet §3 tie 7, `tcb-report --check`.

## CS-21 (2026-12-02, agent CS-21 of etcd-grove-03): tie 7 items (2)-(3) done; `wp_proofRAt_keeps` next

**START HERE.** Done: (2) `srvDiskImageAt … ct P` (`InvRestart.lean`): the files row is `∃ Hs a, srvFilesCHA dd
id σ Hs D a ∗ P a ∗ walDanglingValid …` (`P` default `emp`; `StopShutdown` builds it with `emp`);
`srvFilesCHA_{dataDir_len,idxLe,commitLe,commitMono}` replace the `srvFilesCH_*` ones (only `NewServerR` used them);
`wal.restartOk_monoK` (`WalApi.lean`), `bootOkR_monoK`; `bootstrapAtR … P Kw` (`NewServerRAt.lean`; case 1 `∀ a`,
pre `srvFilesCHA … a ∗ P a`, post `bootOkR (Kw := Kw a)`; case 2 unchanged); `_of_restart` at the defaults,
`_of_crash` at `P := srvCrashRows cfg.DataDir'`, `Kw a a' := ⌜a' = a⌝ ∗ srvCrashRows … a`; `NewServer.specRAt`
takes `P Kw` (`specR_of_RAt`: `emp`; `wp_proofC`: the crash ones); `srvCrashImageAt_disk` returns the image at
`P := srvCrashRows dd` (stopgap gone). `NewServer.wp_proofRAt` names the area `aw`, passes `Pw aw` to case 1 and
drops the relay `Kw aw` after it (`bootOkR_monoK` to `emp`), converts to `srvFilesCH` in case 2.
(3) `bootstrapCrashContract` case 1 (`InvCrashImage.lean`): `∀ … a`, pre `srvFilesCHA cfg.DataDir' id σ Hs D a ∗
srvCrashRows cfg.DataDir' a`, post `bootOkR … (Kw := fun a' => ⌜a' = a⌝ ∗ srvCrashRows cfg.DataDir' a)`; packet §3
tie 7 (`notes/etcd-restart-axioms-packet.md`).

Verified: full build 20261202-225622-1525813, `tcb-report --check` matches (370/0/89; the law is a definition, no `--update` needed).

Next: `wp_proofRAt_keeps` (CS-19 § item 4, CS-15): instead of dropping `Kw aw` in `wp_proofRAt`'s case 1, carry it
to the keep row (`wal.restartOk_startK` gives `Kw h.toWalA`, so `h.toWalA = aw` and `srvCrashRows dd aw`); case 2
(the `.snap.db` recovery) has no rows, so the keep row there needs its own source or a case split.

## CS-22 (2026-12-02, agent CS-22 of etcd-grove-03): tie 7b done; `wp_proofRAt_keeps` mapped, not started (context)

**START HERE.** Done: Go check (`server/etcdserver/bootstrap.go:77-89`, `:623-690`): with a WAL directory every
restart, `.snap.db` recovery or not, opens the WAL on the same area (`bootstrapWALFromSnapshot` →
`openWALFromSnapshot` → `wal.Open(cfg.WALDir(), …)`); `RecoverSnapshotBackend` only renames the snapshot's file over
`member/snap/db`. So **tie 7b** (decided rule): `bootstrapCrashContract`'s second case `∀ … a`, pre `srvFilesCHA … a ∗
srvCrashRows … a ∗ backend.fileAt …`, post `bootOkR … (Kw := fun a' => ⌜a' = a⌝ ∗ srvCrashRows … a)`
(`InvCrashImage.lean`, docstring with the Go reasoning; packet §3 tie 7b); `bootstrapAtR`'s case 2 at `P`/`Kw`
(`_of_restart` converts to `srvFilesCH`, `_of_crash` passes `a`); `wp_proofRAt` passes `Pw aw` to case 2 and drops
`Kw aw` there as in case 1 (`NewServerR.lean`, both `bootOkR_monoK` calls). Commit 4cd1d37e82.

Verified: full build 20261202-232133-1815694 (green), `tcb-report --check` matches (370/0/89). No WIP: nothing of `_keeps` was written.

**Next: `wp_proofRAt_keeps`** (not started). Sources, all in `wp_proofRG` (`NewServerR.lean`):
- `token γrn.walK.tk`: the node start's post, the `-` before `Hdct` (~l. 643); `nodeCrashTok γrn.walK.x` is `Hdct`
  (`ct γw.walK.x`) once `ct := nodeCrashTok γ.cl id`; `rnDurInvK` is `#Hdur`; the stop token `Hwstop`.
- `Kw aw h.toWalA`: in `bootOkR` (both cases now); `wal.restartOk_startK` (`WalApi.lean:980`) gives it with
  `storage.walOpen h 1` (for `srvWalKeep`'s `walInv`/`osSharedInv`, as `wp_proofGAtA_keeps` gets them from
  `bootOk_startK`'s `walOpen`). At the crash `Kw`: `h.toWalA = aw` and `srvCrashRows dd aw` = `walCrashTok (W := h.W)` +
  geometry + spine, i.e. `srvKeepGeo dd γrn` (`srvKeepGeo_eq`) and `srvWalKeep`'s token.
- `srvSnapKeep`: not in `specRAt`'s pre; the crash image's `snapDirKeep` (`srvCrashImageAt_disk`'s `HsK`), framed by
  `specArmC`'s proof, not by `_keeps`.
Design point to settle first: `specRAt` is generic in `ct P Kw`, the keep row needs the crash instances. Proposed form
(no twin: `wp_proofRAt` its corollary): `_keeps` generic in `ct P Kw`, success post = `specRAt`'s with `srvBuiltR …
∗ srvStop.keep` replaced by the keep-mode built part (a restart `srvBuiltRK` at `rnWalTokLK`, analogue of
`srvBuiltGK`; CS-2's scratch `srvBuiltRK_unkeep` is the conversion back) and the raw keeps `∃ a h, ⌜h = γrn.wal.h⌝ ∗
Kw a h.toWalA ∗ ct γrn.walK.x ∗ token γrn.walK.tk ∗ rnDurInvK … ∗ token γrn.wal.stop(=νk.ν.stop?) ∗ walInv/osSharedInv`;
the error arm keeps `(∃ x, ct x)`. Check `srvStop.keep`'s sealed content (`StopApi.lean:80`) for what the stop
token moves out of.
**`specArmC` from `wp_proofC` over it** (statement only): instantiate `_keeps` at `ct := nodeCrashTok γ.cl id`,
`P := srvCrashRows dd`, `Kw := ⌜·=a⌝ ∗ srvCrashRows dd a` (`bootstrapAtR_of_crash`), frame `srvSnapKeep` from
`srvCrashImageAt_disk`, then `srvKeepRowP` + `srvKeepGeo` → `srvKeepRow` by `srvKeepRowP_rowG`, as `wp_proofArmF`;
`wp_proofC`'s `sorry` cases (CS-16's survey) stay `sorry`.

## CS-23 (2026-12-02, agent CS-23 of etcd-grove-03): `wp_proofRAt_keeps` proved; `specArmC` not started (context)

**START HERE.** Done (CS-22's proposal, decided by etcd-grove-03): `NewServer.wp_proofRAt_keeps` (`NewServerR.lean`,
the former `wp_proofRG` renamed, its conclusion now `NewServer.specRAtK`), generic in `ct P Kw`.
- `NewServer.specRAtK` (`NewServerRAt.lean`): `specRAt` with the error arm `⌜…⌝ ∗ threadTok ∗ (∃ x, ct x)` and the
  success arm's `srvBuiltR` replaced by `srvBuiltRK` plus, after `srvStop.keep`, `∃ a, srvKeepRaw γ id
  (srvWalDirOf cfg.DataDir') ct (Kw a) γrn`. `NewServer.specRAt_of_RAtK` gives `specRAt` (`srvKeepRaw_stop` +
  `srvBuiltRK_unkeep`); `wp_proofRAt` (linked) and `wp_proofR` go through it: no twin.
- `DataDir.lean` (keepP): `srvBuiltRK` (abbrev: `srvBuiltRC .off … (rnWalTokLK γn (srvRAddr s))`), `srvWalArea`
  (`srvWalKeep` less the crash token), `storage_walOpen_area`, `srvWalArea_keep` (area + `walCrashTok` ⊢ `srvWalKeep`),
  `srvKeepRaw γ id wd ct Kw γrn` (`∃ cid, ⌜γrn.node = γ ∧ γrn.id = id ∧ γrn.wal.h.dir = wd ∧ γrn.wal.h.md = walMetaEnc
  id cid⌝ ∗ rnDurInvK γ id γrn.walK γrn.wal.h ∗ token γrn.walK.tk ∗ ct γrn.walK.x ∗ token γrn.walK.ν.stop ∗
  srvWalArea γrn.wal.h ∗ Kw γrn.wal.h.toWalA`), `srvKeepRaw_stop`.
- `wal.restartOk_startRK` (`InvWalCrashSteps.lean`) takes `Kw` (default `emp`) and returns `Kw h.toWalA`.
- In the proof: `bootstrap`'s wrapper keeps `bootOkR … (Kw := Kw aw)` (the two `bootOkR_monoK` drops deleted); the
  loop's share built as `rnWalTokLK` (the stop token `Hwstop` kept); `Hkeep` built before the success `iapply HΦ`.
- Stale doc mentions of `wp_proofRG` left in `AuthSrv.lean:142`, `RestartLeasesOn.lean:3` (not edited: rebuild cone).

Verified: full build 20261202-234342-2064389 (green), `tcb-report --check` matches (370/0/89). No WIP.

**Next: `specArmC`** (as CS-22 states it; `NewServerCrash.lean`, over `wp_proofC`, whose `sorry` cases stay):
`wp_proofC` takes `hRAt : specRAt`; make it take `specRAtK` (or `wp_proofRAt_keeps`'s) and instantiate at `ct :=
nodeCrashTok γ.cl id`, `P := srvCrashRows dd`, `Kw := fun a b => ⌜b = a⌝ ∗ srvCrashRows dd b`. Then from `srvKeepRaw`
at these: `⌜h.toWalA = a⌝` and `srvCrashRows dd h.toWalA` give `walCrashTok (W := h.W)` (with `srvWalArea_keep` →
`srvWalKeep`) and the geometry/spine (`srvKeepGeo`, via `srvKeepGeo_eq`); raft's pieces are `srvDurKeep` (rewrite
`γ`/`id` by the facts); the crash image's `snapDirKeep` (`srvCrashImageAt_disk`'s `HsK`) is `srvSnapKeep`; together
`srvKeepRowP … (srvWalDirOf dd)` and `srvKeepRowP_rowG` → `srvKeepRow`. Check `srvCrashRows`'s exact content first.

## CS-24 (2026-12-02, agent CS-24 of etcd-grove-03): `specArmC` and `specCanon` proved over `wp_proofC`'s `sorry`

**START HERE.** Done (`NewServerCrash.lean`, proof tier, unlinked; it now imports `Spec/.../NewServerCanonical`):
- `srvKeepRaw_crashRow`: `srvKeepRaw γ id (srvWalDirOf dd) (nodeCrashTok γ.cl id) (fun a' => ⌜a' = a⌝ ∗ srvCrashRows dd a) γrn
  ∗ srvSnapKeep γ id dd ⊢ srvKeepRow γ id dd γrn` (`subst` the relay's equation; `srvWalArea_keep` with the relay's
  `walCrashTok`; the relay's geometry/spine as `srvKeepGeo`; `srvKeepRowP_rowG`). `WalH extends WalA`: no instance
  rewriting needed.
- `NewServer.wp_proofArmC (hRAtK : specRAtK) ρo S σ i A D mb M : specArmC …`: the former `wp_proofC` body over
  `specRAtK` at `ct := nodeCrashTok γ.cl id`, `P := srvCrashRows dd`, `Kw := fun a a' => ⌜a' = a⌝ ∗ srvCrashRows dd a`;
  error arm: `specRAtK`'s `∃ x, ct x` + the image's `HsK`; success: `srvBuiltRK` is the arm's `srvBuiltRC .off …
  rnWalTokLK` (abbrev), the keep row from `srvKeepRaw_crashRow`. (`dsimp only` after `iapply HΦ`: the arm's `Ok`/`Err`
  lambdas are not beta-reduced.) **The one `sorry` (the non-graceful image) moved here from `wp_proofC`; no new token.**
- `NewServer.wp_proofC (hRAtK : specRAtK) : specC` is now its corollary via `specCanon_C` (no twin; it gains the Fs
  instance arguments `specCanon_C` has; its hypothesis was `specRAt`, now `specRAtK`; nothing uses it).
- `NewServer.wp_proofCanon ds on cmp (hF : specArmF on cmp) (hRAtK : specRAtK) : specCanon ds on cmp` (`hF` is
  `wp_proofArmF`'s, passed as a Link would: a proof file cannot import `NewServer.lean`). Inherits the `sorry`.

Verified: full build 20261203-000101-2297681 (green), `tcb-report --check` matches (370/0/89). No WIP.

**Next:** retire the `sorry` (T10 / D6 T4: `i < σ.b`, `i < bootLen`, `σ.commit < i`); link `wp_proofCanon`
(`specRAtK` from `wp_proofRAt_keeps`, `specArmF` from `wp_proofArmF`) once wanted; the dist arm `specArmC_dist`.

## CS-25 (2026-12-03, agent CS-25 of etcd-grove-03): the received-snapshot window proved; `σ.commit < i` surveyed

**START HERE.**
- **Done** (`03289ec2ef`): the case `i < σ.b` (with `bootLen ≤ i`) of `NewServer.wp_proofArmC`. CS-16's plan (a graceful
  image at `j = σ.b` over `Ds`, a companion `bootstrapAtR_of_crash_snap`) is **false in Lean** and not needed: the
  image's files row is `srvFilesCHA … D a` (`backend.fileHolds (backendPathOf dd) D`), the disk's backend file, which
  an image over `Ds` would need at `Ds`. Instead: `wal.stopImage` asks only `i ≤ σ.commit` (no `σ.b ≤ i`), the image
  keeps `snapRowB2` in both cases, and `wp_proofRAt_keeps` already proves its second case (`bootstrap`'s `.snap.db`
  recovery, `NewServerR.lean` "the second case"), at the image's own `(σ, i, A, D)`. So `srvCrashImageAt_disk`
  (`NewServerRAt.lean`) now splits on `i ≤ σ.commit ∧ bootLen ≤ i` only (`hb` and the `snapRowB2` elimination
  dropped; its sole user is `wp_proofArmC`); `i < σ.b` gives `i ≤ σ.commit` from `walReadFacts`' `σ.b ≤ σ.commit`.
  `bootstrapAtR_of_crash` unchanged (its case 2 already passes the crash contract's case 2 through).
- **The one `sorry`** (`NewServerCrash.lean`, `wp_proofArmC`'s last bullet) now covers exactly
  `σ.commit < uint.nat i ∨ uint.nat i < γ.cl.bootLen` (stated as `_hcase` before it). The overlap `i < σ.b ∧ i < bootLen`
  is in it (an image at `i` needs `bootLen ≤ i`; CS-16's (c) `bootLen ≤ σ.b` would not help, as the image stays at `i`).
- Verified: full build 20261203-002612-2414168 (green), `tcb-report --check` matches (370/0/89). No WIP.

**Survey, `σ.commit < i` against today's code (no proof).** CS-16's row (and `etcd-dist-d6.md` T4 round 4) is stale:
it assumed the fork's keep guard (`applySnapshot.specKeep`), reverted 2026-11-27 for the boot fix (option D: the fork's
`bootstrappedWAL.catchUpWithBackend`, `bootstrap.go:761`, `Save`s the HardState at `ci`, or `SaveSnapshot(ci)` + `Save`,
when the backend is ahead). The plan of record is `notes/keepguard-optD/t10-t4-impact.md` §§3-4. Today: the term row is
in (`srvCIPair γ.cl i (metaTermOf D)` in image and contracts, keepfix-d); `catchUpWithBackend.spec` covers only
`ci ≤ commit`; `bootstrapCrashContract` case 1 still asks `i ≤ σ.commit` (row 3 F2: it excluded the ahead case). Steps:
1. **Contract** (hard stop, statement + review + Upamanyu; S5's worker owns the texts): a crash-contract case for
   `σ.commit < i` with the post `bootOkR` at `σ' = bootFix σ i t cs` (A: `σ'.commit = i`; B: snapshot record at `i`,
   `σ'.b = σ'.commit = σ'.last = i`), the `raftState S → S'` handoff inside it (impact §3.1: raw `raftState` in the
   pre and the raft boot law, or an `rnDurK` step), its mid-`bootstrap` crash slot reading back `σ` or `σ'`.
2. **raft boot law** (impact §4.1; raft's API, regenerated copies): a vacant node moves `S` to `S'` (A: commit `ci`;
   B: base `(t, ci)`, no entries) given a committed log through `ci` with term `t`.
3. **`catchUpWithBackend.specAhead`** (the ahead branch: `Save`/`SaveSnapshot`/`Sync` on the read handle) and
   `wal.restartOk` producible after those writes (impact §3.7).
4. **`bootstrapAtR`/`specRAtK` split `σ`**: the files and `bootstrap`'s input at `σ` (history `Hs`), the restart at `σ'`
   (`wp_proofRG` uses `wal.stopImage_elim`'s facts before the call and after it: rebind after; impact §3.2). Same
   shape problem as above (files row vs restart witnesses), so a parameter, not an instance.
5. Then `σ.commit < i ∧ bootLen ≤ i` closes as the proved case at `σ'`; `i < bootLen` stays (CS-16's row 2: `specRAtK`
   generalized to drop `bootLen ≤ i`).

## CS-26 (2026-12-03, agent CS-26 of etcd-grove-03): `i < bootLen` surveyed; STOPPED (a soundness finding in the trusted contract; no Lean changed)

**START HERE.**
- **No Lean changed.** The one `sorry` (`NewServerCrash.lean`, `wp_proofArmC`'s last bullet) still covers
  `σ.commit < i ∨ i < bootLen`. Base unchanged: `d4f275cea7` (build 20261203-002612-2414168, TCB 370/0/89).
- **Finding (hard stop, for etcd-grove-03): `bootstrapCrashContract`'s first case is false of Go at `i < bootLen`.**
  T10 (2026-11-25) dropped `bootLen ≤ i` from it, keeping only `bootLen ≤ σ.commit`; its post `bootOkR` still says
  the restarted cluster's in-memory members are `(restModel (W64 0) γ.boot L).mem` (`Hmem`, `InvRestart.lean`
  ~l. 760) and that `Members()` returns all of `ps` (`Hmembers`). `restModel`'s members start from `memBoot γ.boot`
  (`restBoot`, `InvRest.lean:327`: every boot member), whatever `L`. But Go's restart recovers the members from the
  backend's `members` bucket (`bootstrappedCluster.Finalize` → `cl.Recover` → `UnsafeLoad` →
  `MustReadMembersFromBackend`, fork `bootstrap.go:518`, `membership/cluster.go:258`; the bucket is written only by
  `AddMember`/... at apply time, `cluster.go:403`), and the image's own `imageRestAt … i L D` says the bucket holds
  `restBootBk`'s `members ∅` plus the `ccRest` of the first `i` entries: at `i < bootLen` only the first `i` boot
  members. Reachable with the contract's pre met: `i = 0` after the first `Save` (commit `bootLen`) and before the
  backend's first commit (`MemberCrash.lean`'s B3 note says this image exists); also a timer commit inside the
  apply of the bootstrap batch. There Go's `Members()` returns `{}` (or a strict prefix), the contract says `ps`.
  Not yet used by any proof (the proved case has `bootLen ≤ i`), so nothing proved rests on the false part today;
  the `i < bootLen` case cannot honestly be proved from it. (`RaftCluster.Recover.spec` itself is right: its post is
  the buckets' members `mem'`.)
- **Second gap: `σ.commit < bootLen`.** The crash image does not carry `bootLen ≤ σ.commit` (neither
  `wal.crashImageR`, `walReadFacts` nor `StorageHoldsHF`, which bounds `σ.commit` only above; `memberDurOut` the
  same), and an unsaved WAL (crash before the first `Save`, `i = σ.commit = 0`) is in the `i < bootLen ∧ i ≤ σ.commit`
  case. Go then discards the WAL and takes the first-start branch (the fork's `wal/unsaved.go`); both contract cases
  ask `bootLen ≤ σ.commit`, so neither delivers anything there.
- **Third (sub-case `i < σ.b ∧ i < bootLen`):** the contract's `.snap.db` case gives `bootOkR` at `j = σ.b`; that is
  the proved shape only if `bootLen ≤ σ.b` (CS-16's (c), not in the image: `walSnapCert`'s `snapshotValid` would have
  to give it), else the same prefix problem at `j`.

**What the contract would need (exactly; S5's worker owns the texts, statement change + review + Upamanyu):**
1. Case 1 back to `bootLen ≤ i` (as `bootstrapRestartContract`), so its `bootOkR` is true.
2. A new case `σ.b ≤ i ≤ σ.commit ∧ i < bootLen ∧ bootLen ≤ σ.commit` whose post is a `bootOkR` variant with
   `Hmem` at the bucket's members, `restModel`'s members replaced by the members of the image's buckets (the first
   `i` boot entries' nodes, `(restModel …).bk`'s `members` decoded), and `Hmembers` returning those ids (the nodes of the first `i`
   conf changes, sorted by id), not `ps`; and the raft side unchanged
   (`RestartNode` replays entries `i+1..σ.commit`, which re-add the rest).
3. A case (or an image row proved by the crash law) for `σ.commit < bootLen`: Go's first-start branch over the
   discarded WAL, post the fresh arm's `bootOk`-shaped record (which `specRAtK` does not describe: the proof would go
   through the fresh arm `specGAtA`'s construction instead), or `bootLen ≤ σ.commit` added to `wal.crashImageR` if
   T2 can show every crash image is past the first `Save` (it cannot as the WAL is created by `NewServer`'s fresh
   arm before raft's first `Ready`; needs checking against the crash-in-`NewServer` story, B4).

**Then the proof (internal, after the contract):** `specRAtK`/`wp_proofRAt_keeps` generalized to an in-memory
membership `mb ⊆ memBoot` (a parameter of `srvBuiltRestartR` and of the apply thread's `srvRestOwn`/rest invariant,
which today fix `restModel … .mem`): `applyConfChange` on a replayed boot entry then adds a member not yet present
(`AddMember`'s add branch, and rafthttp's `AddPeer` for a new peer, where today the add of an existing member is
a no-op), the transport's peers start as the prefix (NewServer adds peers from `Members()`), and the invariant
rejoins the graceful one at `bootLen`. Estimate: contract text + review 1 session; the generalization 3-5 sessions
(the restart construction, the apply thread's membership invariant, the transport's peer set), well over this
brief's 40k. Recommendation: fix the contract's case 1 now (restore `bootLen ≤ i`: a pure strengthening of the
pre, no proof breaks, since `bootstrapAtR_of_crash` already passes `bootLen ≤ i`), and schedule (2)-(3) with T4.

## T7-M (2026-12-03, agent T7-M of etcd-grove-03): merge of lean STOPPED (design conflict); case 1 already on lean; (2)/(3) drafted

**START HERE.**
- **Branch unchanged in Lean** (still `0296050493` + this notes commit). GitHub lean fetched: `56a0d63b3a` (the newest).
  `git merge` gave 9 conflicted files; 5 resolved mechanically (below), 4 are a **design conflict**, so the merge was
  aborted (hard stop: resolving it needs a law/statement change or reworking lean's freshly proved restart core).
  Partial resolution saved in `/shared/tmp/t7m/resolved/` (resolved files; `*.conflicted` = the 4 unresolved, with markers).
  No build, no TCB run (nothing to build).
- **The conflict.** Lean's S5 (`cdea77dc6b`, `50d9f51915`, `cd49763786`, `9958a19d4a`) *proved* `bootstrapCrashContract`
  (`bootstrap.specCrashContract` by `bootstrap.wp_proofCrashContract`, server Link `wp_bootstrapCrashContract`, over the
  Link hypotheses incl. `h_walReopenSrv : wal.Reopen.specSrv.law` (interim) and `h_tornObl : bootstrapBackend.tornObl`,
  which `a8729b8f78` says is **false of Go**). It split it into `.kept`/`.recover`, took the area `a` as last binder
  (our tie-7 shape) but with `srvFilesRTA … a ∗ (∃ qp, walAreaHeld a qp) ∗ srvTermPos ∗ srvRestartDirs ∗ snapDirInvH ∗
  threadTok`, `M = ∅`, `D ≠ ∅` (case 2), B4, G13, G14, `snapOpensOk`; and **no `srvCrashRows` in the pre, no `Kw` relay
  in the post** (`notes/bootstrap-restart-s5.md` "Brief items" 4: "CS-18 `Kw`: not implemented … stays a local
  addition"). It **deleted `bootstrapAtR_of_crash`**, and `NewServer.wp_proofC`'s proved case now goes through the
  graceful contract `#HbootG` (`bootstrapAtR_of_restart`), a new `specC` premise. Our `wp_proofArmC`/`srvKeepRaw_crashRow`
  (CS-21..25) rest on `bootstrapAtR_of_crash … (srvCrashRows dd) (fun a a' => ⌜a' = a⌝ ∗ srvCrashRows dd a)`: the
  crash keep needs the relay (the opened WAL's area = `a`, to get `walCrashTok (W := h.W)` and the spine back).
- **Options (decision for etcd-grove-03 / S5's owner):** (A) keep our relay: add `srvCrashRows … a` to both cases' pre
  (precondition strengthening) and `(Kw := fun a' => ⌜a' = a⌝ ∗ srvCrashRows cfg.DataDir' a)` to both posts, generalize
  `wal.Reopen.specSrv.law` to `∀ Kw, walReopened a … ∗ <share> ∗ Kw a ⊢ |={⊤}=> wal.restartOk … Kw` (an interim-law
  statement change: adds "the reopened WAL is at `a`", true of `walReopened`), and frame `Kw a` through lean's core
  (`bootstrapRestartBranch.lean`, both cases; `BootRestartCore`). Check first that `srvCrashRows`' `osSpineDur jd
  [member, snap] J` and `srvRestartDirs`' claims can coexist (else the pre is unsatisfiable). Then our producer
  (`srvCrashImageAt`/crash law) must also give lean's new rows (`srvFilesRTA`, `walAreaHeld`, `srvTermPos` via
  `srvTermPos_of_cluster.law`, `srvRestartDirs`, `snapDirInvH`, `threadTok`, `M = ∅`, `D ≠ ∅`, B4, G13): ~1 session
  for the relay + 2-3 for the producer rows. (B) follow lean: the crash arm through `#HbootG`, with the relay added to
  the graceful contract instead (same law change; the graceful producer gives `srvCrashRows` only from a crash image).
- **Resolved mechanically (kept for the redo):** `Spec/…/bootstrapSnapshot.lean` (`∀ cfg (fresh) (R) (jm)`, `if fresh`
  pre `dirFreshAt R … jm`, post `if fresh then onFs (∃ J, osSpineDur jm [snap] J) ∗ …`); its proof (`intro cfg fresh R jm
  Hfits Hlen0`); `bootstrap.lean` (`hSnap cfg true a.R jm (fun _ => Hfits) Hlen`, `⟨#Hss, Hssp, …⟩`);
  `bootstrapRestartBranch.lean` (`hSnap cfg false [] 0 …`, twice); `BootFsLaws.lean` (lean's form at `a.R`);
  `InvRestart.lean` (both sides' new defs kept). STATUS.md / status-history merged clean by the drivers (20522 ≥ 20521).
- **Task 2 (case 1, `bootLen ≤ i`): already on lean**, AR-11 (`γ.cl.bootLen ≤ uint.nat i` in `.kept`'s pure premise,
  same text as recommended; "etcd-grove-03's fix landing on lean, the same text"). On lean the contract is a **proved
  spec** (over Link laws), not an axiom. Nothing to change on the branch; it arrives with the merge. Packet §3 entry added.
- **New finding (for S5's owner; not changed):** `bootClusterImageR.spec` (`Spec/…/bootClusterImageR.lean`, a `?` Link
  law) quantifies over every `i` with no `boot.length ≤ uint.nat i`, and claims the buckets are `clusterImageOk` of
  `(restModel 0 boot L).mem` (all boot members): at `i < bootLen` the buckets hold only the first `i` members (CS-26's
  argument), so the law is false there. Fix: premise `boot.length ≤ uint.nat i` (weakens the law; the core uses it
  only under `.kept`'s AR-11, so the proof keeps).
- **(2) and (3), proposed text against lean's `.kept`** (not implemented): see § "T7-M: (2)/(3)" below.
- Sorries on the branch: unchanged, 1 (`NewServerCrash.lean`, `wp_proofArmC`'s last bullet, `σ.commit < i ∨ i < bootLen`).

### T7-M: (2)/(3)

**(2) `bootstrapCrashContract.prefix`** (a third conjunct of `bootstrapCrashContract`): `.kept`'s text with these changes:
`γ.cl.bootLen ≤ uint.nat i` replaced by `uint.nat i < γ.cl.bootLen`, and the post's `bootOkR … i L D M b` by
`bootOkRP … i L D M b (memBoot (γ.boot.take (uint.nat i)))`, where `bootOkRP` is `bootOkR` with a membership `mb`:

    -- in `bootOkRP` (copy of `bootOkR`, `InvRestart.lean`), the three rows that change:
    ⌜… cv.ID' = id ∧ ps.Nodup ∧ W64 0 ∉ ps ∧ ps = (mb.toList.map Prod.fst).mergeSort (· ≤ ·) ∧ srvBootLogOk γ.vs γ.boot⌝
      -- (dropped: `ps ≠ []`, `cv.ID' ∈ ps`, `γ.vs = ps`: at `i = 0` `Members()` is empty)
    "#Hmembers" ∷ … ⌜ms.map Prod.snd = ps⌝ …                 -- unchanged text, `ps` now the prefix's ids
    "Hmem" ∷ membership.clusterMem bc.cl' mb ∗               -- was `(restModel (W64 0) γ.boot L).mem`

and the case's pre as `.kept`'s. `bootOkR = bootOkRP … ((restModel (W64 0) γ.boot L).mem)` at `bootLen ≤ i` (a lemma).
Classification: **(c) internal obligation** for the contract (it is proved on lean: a new core case), but it rests on
the core's laws, and `bootClusterImageR.spec` would need an `i < bootLen` form (`clusterImageOk … (memBoot (boot.take i))`)
-- a `?` law, so a **(b)-class statement change** of a trusted law (needs a post), unless the R-B1/B6/B7 route
(`recover-proof`) defines `memBucketsOk` first, making it a pure lemma. Also check Go before writing it: whether the
restart path between `Finalize` and raft's replay dereferences `cl.Member(id)` (the local member absent at `i = 0`);
if it does, that is an `issues/` candidate, not a contract case. Consumer side: `specRAtK`/`wp_proofRAt_keeps`
generalized to `mb ⊆ memBoot γ.boot` (CS-26's estimate: 3-5 sessions: the restart construction, the apply thread's
membership invariant `srvRestOwn`, rafthttp's peer set; `AddMember`'s add branch for a replayed boot entry).

**(3) `σ.commit < bootLen`** (unsaved WAL): Go discards it (`wal/unsaved.go`, `bootstrap.go`'s `haveWAL` false after
`Discard`) and runs the first start. Proposed: no contract case; instead the crash image gains `γ.cl.bootLen ≤ σ.commit`
(a conjunct of `wal.crashImageR`'s facts) **if** T2 shows every crash image is past the first `Save`; it is not (a crash
inside the first `NewServer` after `wal.Create`, B4), so the honest form is a separate arm of `specArmC`:

    -- in `srvCrashImageAt_disk`'s split: a third outcome
    ⌜σ.commit < γ.cl.bootLen⌝ ∗ <the fresh-arm resources: bootFs.memberDir … after `wal.Discard`> 

with `NewServer`'s first-start construction (`specGAtA`) at the discarded directory. Classification: **(b)** -- it needs
`wal.Discard`'s / `Unsaved`'s spec on crash files to give back the fresh member directory (`bootFs.dirFreshAt`), a new
Go claim in the WAL laws (`h_walUnsavedFiles` is a `?` law), plus `specGAtA`'s pre at a data directory that is not
fresh (the backend file may exist: `bootstrapBackend` at a first start takes `fileFree`). Estimate 2-4 sessions after
the decision; B4 (packet §5) decides the producer.

## T7-M2 (2026-12-03, agent T7-M2 of etcd-grove-03): lean merged (route B), the relay on S5's contract; build state below

**START HERE.**
- **Merge commit `0e9ad61021`** (lean `56a0d63b3a`; T7-M's 5 resolutions reused). Spine check done first: `srvCrashRows`'
  `osSpineDur jd [member, snap]` (names `member`/`snap`, discarded) and `srvRestartDirs` (`.touch` whole, `osPathS` at
  some `dq`) claim different names; the shared path name `member` is discard + a fraction: compatible. No hard stop.
- **Relay** (packet §3 "T7-M2 relay"): `wal.Reopen.specSrv.law` gets `Kw`; threaded through `bootOkR_of_parts`,
  `bootRestart.okR`, `bootstrap.specRestartBranchAt`/`RecoverAt` (binder after `a`, pre `threadTok ∗ Kw a`), the
  `wp_proof…At` proofs (`HKw` framed into `okR`), `bootstrapCrashContract.kept`/`.recover` and `_of_core`.
- **`bootstrapAtR`** merged: lean's `threadTok`/`R'` plus our `a`/`P`/`Kw`. `bootstrapAtR_of_crash` re-derived over S5's
  contract (hyps B4, G13, AR-10, G14, G7, G5 and the old pair). `NewServer.specArmCK` gains `specC`'s `M = ∅` and G7
  (keeps `#HbootC`); `NewServer.specCanon_C` takes `hCC : bootstrap.specCrashContract` and builds `#HbootC` from `#Hpkg`
  (so `NewServer.wp_proofC hRAtK hCC := specCanon_C hCC (wp_proofArmC …)`; lean's own `wp_proofC` body is replaced).
- **Sorries (new, all WIP, unlinked: `NewServerRAt.lean`/`NewServerCrash.lean`)**: `srvCrashRows_filesRT` (files as
  `walFilesRT`, nothing purged), `srvCrashRows_areaHeld`, `srvCrashRows_termPos` (from `srvTermPos_of_cluster.law`),
  `srvCrashRows_restartDirs`, `srvCrashRows_snapDirInvH`; in `wp_proofArmC`: `hB4`, `hmeta` (derivable:
  `imageRestAt_metaIs` of the image row), `hso` (G5 world premise `specC` lacks), `HpairC` (the image's pair row).
  Old: `wp_proofArmC`'s last bullet (`σ.commit < i ∨ i < bootLen`). G13 derived (`srvRaftLogInv_bootLen_pos`).
- **Step 4 NOT applied** (`bootClusterImageR.spec` premise): the core also uses the law in the `.snap.db` case at
  `j = σ.b`, where `.recover` has no `bootLen ≤ σ.b` (CS-26's third gap): the weakening needs a new `.recover` premise, a
  statement change of the proved contract (decision for etcd-grove-03 / S5's owner). Packet §3 has the text.
- **Build**: targeted remote build (`NewServerCrash`, server `Link`) was started on fk-lean1 at the merge commit; result
  not yet read when this was written (context stop): `/shared/tmp/remote-build.sh --status etcd-crash-t7/2026-12-01`.
  Expect first-try errors in `bootstrapAtR_of_crash` (the relay's `⌜a = a⌝` after `iframe`), `specCanon_C`'s new framing,
  `NewServerR`'s merged hunks. Then: full build, `etc/tcb-report.py --check` (new sorries: `--check --update` once
  intended), `etc/tier-check.py --check`, STATUS.md line. STATUS.md not yet updated by T7-M2.

## T7-M3 (2026-12-03, agent T7-M3 of etcd-grove-03): the merge's build fixed (in part); S6 not on lean

**START HERE.**
- **Commits**: `896abec325` (the first build's errors: `⌜EtcdVerifyOff (GF := GF)⌝` in `NewServerCanonical.lean`
  107/222 and `NewServerRAt.lean` 518, since env80 `EtcdVerifyOff` reads `hG`; the `Kw` relay's beta-redex in
  `bootstrapAtR_of_crash`'s two `iframe`s: `dsimp only; isplitl []; · ipureintro; rfl; iexact Hrows`; `specCanon_C`
  gets `bootstrapRestartContract`'s `Persistent` by a local `haveI`, since its instance is in the proof module
  `NewServerRAt`). `18c44bfc41` (what the second build showed: env80 in the branch's files that the first build
  never reached: `EtcdVerifyOff (GF := GF)` in `NewServerCDist`/`NewServerDistK`/`NewServerDistCanonical`/
  `NewServer.lean` 443; `GooseLocalGS`'s new `env` field (`⟨fl, lc, ev, nh, gs, th, cr⟩`) in `MemberBoot`/`MemberCrash`;
  the S0 stubs `clusterStartDCC`, `member_crash_boot` and `EtcdBootCAt` in lean's env80 form (`HEnv : EtcdVerifyOff`
  dropped, `CrashBootWpGT … env`, `m.2.env`), the same text as lean's `ClusterStartCC`/`MemberCrashBoot`).
- **Build GREEN**: fk-lean1, full build at `18c44bfc41`, timed build `20261203-174024-385111` (66179 jobs, exit 0).
  `etc/tcb-report.py --check`: matches `etc/tcb-baseline.txt` (345 axioms, 0 sorries, 77 opaques; T7-M2's WIP sorries
  are unlinked, so no update). `etc/tier-check.py --check`: ok (204 known violations).
- **Sorries**: T7-M2's WIP ones unchanged (`srvCrashRows_{filesRT,areaHeld,termPos,restartDirs,snapDirInvH}`,
  `wp_proofArmC`'s `hB4`/`hmeta`/`hso`/`HpairC` and its last bullet). No statement changed beyond the S0 stubs' env80
  form above (lean's own text).
- **S6**: not on GitHub's `lean` (`4a3426e97b`: `bootstrapBackend.tornObl` still there, `specRestartBranchAt` takes
  only `Fw`; pin still `a8bbc4845`), so not merged. When it lands, merge: rebase the `Kw` threading onto S6's
  `nt Fw {X} Ph Tk`, and (coordinator, G12b) `bootstrapCrashContract.recover` gets `bootLen ≤ σ.b`: the crash arm's
  `.snap.db`/recover sub-case must supply it, else a named sorry `hRecBoot` (joins the partial-membership work).
  Note: lean has since reworked the crash tree (`ClusterStartCC`, `MemberBootHolds`, `MemberKeepSlot`, ...): expect
  conflicts in `dist/crash/`.
- **Next**: the S6 merge when it is on lean (above); then T7-M2's WIP sorries.

## GC-1 (2026-12-03, agent GC-1 of etcd-grove-03): Go at `i < bootLen`: no bug; what CS-26 (2)'s contract case must say

Read at the etcd pin `18ab647b0` (no test run). Restarting with the backend's consistent index `i < bootLen` (WAL commit ≥ bootLen) cannot panic or `Fatal`, and the replay ends in the crash-free membership. No issues/ file.
- **Right after `Recover`, and when `NewServer` returns:** `members` = `mb` = the first `i` boot ConfChanges' members (the backend's `members` bucket; may be empty or lack the local member), `removed` = ∅, `version` = nil, `downgradeInfo` = nil; the transport's peers = `mb` minus self, no remotes.
- **Raft is NOT unchanged** (correcting CS-26's "raft side unchanged"): `bootstrap.go:107-118` replaces the snapshot's ConfState with `buildConfStateFromV3store(be)` (`:132-153`), the voters of `mb`, at snapshot index 0 or a WAL snapshot index ≤ `i` (a larger one is refused, `:495-503`); `RestartNode` starts with that config, so entries `1..commit` are replayed. `ep.confState` = that ConfState.
- **Replay:** entries ≤ `i`: `shouldApplyV3` false (`server.go:1936-1942`), validation skipped (`cluster.go:306-309`), raft's `ApplyConfChange` skipped (`server.go:2056-2058`), `AddMember` a logged no-op (`cluster.go:416-424`). Entries `i+1..bootLen`: validated against the backend (accepts: not removed, not present, distinct URLs), raft adds the voter, `AddMember` writes the backend and memory together (`cluster.go:402-415`), `transport.AddPeer`.
- **Nil-safe reads of a missing local member:** `Member(id)` nil (`cluster.go:134-138`), `IsLocalMemberLearner` false (`:786-796`), `waitLeader` loops (`v3_server.go:818-831`); `MustDetectDowngrade` panics only for `cv ≠ nil` (`version/downgrade.go:42-55`); `adjustTicks` may fast-forward as for one node (harmless: the campaign gate holds).
- **Atomicity:** `ci = k` and member `k` move under the batch tx lock (`LockInsideApply`, hook set at `server.go:415`), so the backend's members are exactly those of its `ci`.
So the `mb ⊆ memBoot` generalization must also cover raft's restart config (voters of `mb`) and the replay of the boot entries through raft's `ApplyConfChange`, not only the server's membership and transport.

## P4-3 (2026-12-02, agent P4-3 of etcd-grove-03): P4 restated over the law; STOPPED (a design step false in Lean)

**START HERE.**
- **Merged** `etcd-crash-t7/2026-12-01` (`086dea33cf`: CS-5..CS-9) at `b6ef2a5e02`; one conflict (this note's START
  HERE line and the P4-1/P4-2 vs CS-5..CS-9 sections: both kept). Crash targets built (20261202-191559-2775219).
- **Law refactor (Forms decided; flag for review):** `NewServer.crashAware_dist.law ds on cmp KbL KbcL` takes the
  backend keeps as parameters (`Kb := KbL L`), no longer `∀ Kb Kbc`. As CS-8 wrote it, the law quantified the keeps
  universally, but the callee must put `Kb k` into the slot (`.first … true`, `.restart true`), so at `Kb = False` it
  is false (P4-2's own remark): a hypothesis `∀ Kb` would have made P4 vacuous. No other user.
- **P4 restated** (`crash/MemberCrashBoot.lean`, still `sorry`): binders `KeepB KeepBc`; `KeepF` fixed to
  `memberKeepFOf C cfg id KeepB KeepBc`; `hstop` dropped (route (c)); `hcrash` at that keep; `hNS : ∀ L ds on cmp,
  NewServer.crashAware_dist.law (hG := ⟨G, atCtx L⟩) ds on cmp (memberKbOf id KeepB) (memberKbcOf id KeepBc)`;
  `hServe : ∀ L, Serve_dist.specCanon (hG := ⟨G, atCtx L⟩)` (a draft, asserted nowhere); one more instance binder
  `[etcdstart.Assumptions]` (`Serve_dist.specCanon`'s), and `etcdNetExts_hasReflect` as a local instance.
- **STOPPED: the crash handler cannot open `srvKeepInv`.** `CrashBootWpGT`'s handler ends at `={⊤}=∗ P L'`, so an
  invariant it opens must be closed. `srvKeepInv`'s body (`£ 2 ∗ ∃ ph, srvKeepPh γph ½ ph ∗ srvKeepAt … ph`) has no
  crashed side. The handler takes the content (exclusive: `raftState`, crash tokens, `walCrashTok`, `Kb k`) for
  `memberKeepS_of_srvKeepAt`/`hcrash` and then has nothing to close it with. `memberKeepInv` has the same defect.
  kvraft's pattern (`UdpBootDefs.lean:80`, `TopBoot.lean`) is `body ∨ (crashed ∗ token tk)`: the handler, which owns
  `tk` exclusively (given at boot, beside the WP), closes on the crashed side, and code steps refute that side with
  `notCrashed`. Options:
  1. (recommended) `srvKeepInv … γph γt L` with body `(£ 2 ∗ ∃ ph, …) ∨ (crashed (L) ∗ token γt)`; the boot allocates
     `γt` and gives `token γt` to the handler. The law's text changes only in `srvKeepInv`'s arguments. The (A)
     callee opens the slot with `notCrashed` (as `walInv_open`). `srvKeepInv` has no other user.
  2. Cancelable invariant (`cinv`) with the handler holding the whole token: code steps then need a share as well, so
     the run and the handler would have to split it. Worse.
- **Other gaps in the proof plan** (found while surveying; none decided):
  (a) fresh boot: `wal.bootRes` → `wal.bootResK cfg ∗ ∃ h, ⌜h.dir = …⌝ ∗ srvWalKeep h`. Feasible: `walAreaOk` is
  persistent and holds `walInv`/`osSharedInv`, so take `h := {toWalA := a, …}` with any `w γ md γh`. A law is needed
  because `wal.bootRes` is sealed: `wal.bootRes_iff` plus a split lemma. Also `nodeVacant` → `nodeVacantA ∗
  nodeCrashTok` (a raft API law, sealed). And `memberNamesShare` (`Hlslot`), which `memberFirst` lacks (P3's open note).
  (b) restart boot: `srvCrashImage` → `srvCrashImageRest ∗` the `.restart false` content needs raft's `rnDurInvK`
  allocated at boot from `raftState S`/`nodeVacant` and `snapRowB2` → `srvSnapKeepK` (CS-8 open item (b)).
  (c) the run after `NewServer`: a crash-aware copy of `MainLogger.wp_proof`'s body (799 lines), where the slot's
  phase half rides along and `Start` runs at `K = true`; `MainDeployment`/`MainDeploymentLogger` above it.
- Sorries unchanged in count (3: P4, A, `clusterStartDCC`). No axiom or opaque added. `clusterStartDCC` not attempted.
- Built: 20261202-194029-2933638 (green). WIP: none beyond the commit.

## P4-4 (2026-12-02, agent P4-4 of etcd-grove-03): option 1, the fresh boot's slot; STOPPED at the restart slot

**START HERE.**
- **Option 1 (decided by etcd-grove-03), done** (`6e83ede317`): `srvKeepInv γ id dd γd Kb Kbc kr γph γt L` has body
  `srvKeepBody … ∨ (crashed (hC := L.goose_crashGS) ∗ token γt)` (`SrvKeep.lean`), with `srvKeepInv_eq`,
  `srvKeepInv_alloc` (content + `£ 2` → slot, half phase, `token γt`), `srvKeepInv_crash` (token + `crashed` →
  `£ 2 ∗ ▷ content`, closed on the crashed side), `srvKeepInv_acc` (a code step: `notCrashed` refutes the crashed
  side). The law binds `γt` beside `γph` (`∀ L γph γt kr`); no other text changed. The crash handler's step:
  `memberKeepS_of_srvKeepInv` (`crash/MemberKeepSlot.lean`): handler's `£ 1` + slot + `crashed` + token →
  `£ 1 ∗ memberKeepS …` (the handler's credit strips the later, one slot credit pays `memberKeepS`, the other is
  left for `hcrash`'s `£ 1`). Credits balance: `CrashBootWpGT`'s handler gets `£ 1`.
- **Fresh boot** (`crash/MemberSlotAlloc.lean`, new, no sorry): `wal_bootRes_splitK` (`wal.bootRes cfg ⊢
  wal.bootResK cfg ∗ ∃ h, ⌜h.dir = srvWalDirOf dd⌝ ∗ srvWalKeep h`: `h` over the fresh area, other names arbitrary;
  `.first` constrains only `h.dir`, the callee re-picks `h` when it moves the phase); `srvKeepFirst_alloc`
  (`£ 2 ∗ wal.bootRes ∗ raftState init ∗ nodeVacant ∗ ghostMapAuth γd 1 ∅` → the law's fresh rows `wal.bootResK`,
  `∃ x, nodeVacantA`, the slot at `.first false false false` + half phase + `token γt`). `nodeVacant` →
  `nodeVacantA ∗ nodeCrashTok` is the existing `nodeVacant_arm` (`InvNodeRule`, importable): no API change. No
  t7 file edited.
- **`memberNamesShare`**: not needed at auth off: `γl` is a `∀` binder of `specArmF_distK` (`NewServerDistK.lean:97`),
  so the boot allocates it fresh (`lease.lessorSlot_alloc`), and `Hγa` is `True` at `on = false`. (Not checked: that
  no other row at lease mode `.none` ties `γl` to the cluster's `DistView.ls`.)
- **STOPPED (a design step false in Lean): the restart slot.** The law's crash arm takes the slot at `.restart false`
  with key `srvKeyR ρo νk h γm D`, whose content holds `srvDurKeep k.γ id νk h`, i.e. `rnDurInvK γ id νk h` with
  `⌜νk.ν.h = h⌝` and `rnDurBodyK`'s `walHistH h Hs true` (`walDiskAtI h.dir h.γ.inc`, the history's authority
  `h.γh`) and `walSyncedLb h.dir h.γ.inc`. `h : WalH` is the *open* WAL (`h.w` the handle, `h.γ` the shared
  handle's names), which `NewServer` creates (`wal.Open` in `bootstrap`); the key fixes `k.h = h` before the call,
  and raft's laws need `νk.ν.h` = the storage's WAL. So the boot cannot allocate `rnDurInvK` before `NewServer`
  (`walFilesC` does give `walDiskAtI a.dir i d` at the files' incarnation, but not the handle). Options:
  1. (recommended) restart phases like the first's: `.restart (n o : Bool)`, `n = false` holding `raftState S ∗
     ∃ x, nodeCrashTok` (+ the WAL area's keep) and the key's `νk`/`h` constrained only from `n = true`
     (`srvKeyR … : ph = .restart true _ → k.νk = νk ∧ k.h = h`); the callee moves `n` after `newRaftNode`.
     `memberKeepS`/`memberKeepRc` (P6's keep) then need a "raft not yet moved" case, as `.first false` has.
  2. Drop `νk`/`h` from `srvKeyR` (the slot's `∃ k` free in them): smaller, but P6's restart keep ties `h` to the
     image (check what `memberKeepRc` needs).
  Also open in the restart split: `srvWalKeep h` out of `walFilesC` (sealed, `WalRecsCrash.lean`; a law needed),
  the snapshot keep is direct (the image's `snapDirKeep` row is `srvSnapKeepK` at `k.γd = γd`, `k.γm = γm`).
- (3) (the run after `NewServer`, generalizing `MainLogger.wp_proof`) not started.
- Sorries unchanged (3: P4, A, `clusterStartDCC`). No axiom or opaque. Built: 20261202-195106-3050844 (green: `MemberCrashBoot`, `MemberSlotAlloc` and their cones).

## P4-5 (2026-12-02, agent P4-5 of etcd-grove-03): the restart's two-step phase; restart slot alloc

**START HERE.**
- **Phase shape (decided by etcd-grove-03, taken with two forced changes)**: `SrvKeepPh.restart (node open : Bool)`
  (`SrvKeep.lean`). `.restart false o`: `raftState γ.cl id Sr ∗ ∃ x, nodeCrashTok γ.cl id x`, the snapshot keep, the
  spine, `Kb`/`Kbc`; `.restart true o`: as before (`srvDurKeep ∗ srvWalKeep`, ...). `Sr` (the image's raft state) is
  a new parameter of `srvKeepAt`/`srvKeepBody`/`srvKeepInv` and their lemmas (the key cannot carry it: `SrvKN` has no
  raft state; the law passes `RaftState.init` in the fresh arm, the image's `S` in the crash arm).
  Forced change 1: **`srvKeyR ρo γm D`** (νk/h dropped, not only made phase-indexed): binders the boot picks before
  `NewServer` cannot be the WAL `NewServer` opens, so a key constraining them at `.restart true _` would be
  unsatisfiable by the callee; nothing downstream needs `k.h = h` (P6's keep is `∃ k`).
  Forced change 2: **no WAL area keep at `.restart false _`**: `walFilesC` (the image's WAL files) holds no `walInv`,
  `walCrashTok` or `osSharedInv` (T7/P6 drop the new area's `walInv_crash` outputs; the restarted area is
  `bootstrap`'s), so `srvWalKeep` cannot come out of the image; it moves into the slot with raft's (`if n`).
- **The law** (`NewServerDistCanonical.lean`): crash arm `∃ γm γd, ⌜kr = srvKeyR ρo γm D ∧ …⌝ ∗ srvCrashImageRest … ∗
  srvKeepInv … γd S … ∗ srvKeepPh … (.restart false false)`; both posts at `.restart true true`.
- **P6's "raft not yet moved" case**: folded into `KeepF`: `memberKeepFOf` is the slot at any `SrvKeepPh.preRaft`
  phase (`.first _ _ _`, `.restart false _`), and B4 (`memberFirstCrash.law`, `MemberCrash.lean`) is generalized
  (weaker hypothesis): it also takes the issue record's crash rest and concludes `memberFirst ∨ memberRestart`.
  T7 `memberGen_crash_law_holds` and P6 `memberGenS_crash_law_holds` re-checked (T7's proof: `Hic` passed, the
  disjunction given whole). `memberKeepS_of_srvKeepAt`/`_of_srvKeepInv` take `Sr`; `.restart false _` goes to `KeepF`.
- **Restart slot**: `srvKeepRestart_alloc` (`MemberSlotAlloc.lean`): `£ 2 ∗ raftState γ.cl id S ∗ nodeCrashTok ∗
  srvSnapKeepK k dd ∗ osSpineDur ∗ Kbc k` at caller-given `srvKNOk`/key facts → slot at `.restart false false`.
- **Open for P4's restart boot** (not started): where the boot gets, from `memberRestart`'s image, `Kbc k`
  (`memberRestartFacts ∗ KeepBc L k`: T10's closed keep, abstract: needs a law from the image, or the law's crash
  arm should not ask for it before `NewServer`), the spine `osSpineDur … k.J`, `srvKNOk`'s geometry and `k.h`'s
  WalA (the image has neither; `srvKNOk` names `k.h`). Recommendation: also make `.restart false _` hold the backend
  keep and spine only from `node = true` (as the WAL keep), leaving `raftState`, the crash token and the snapshot
  keep: what the image gives directly; B4' then carries the rest. And B4's restart case needs the image's files
  back after a crash before `newRaftNode`: `NewServer`'s restart must keep them crash-recoverable (t7's side).
- (3) P4's body: not started. Sorries unchanged (3: P4, A, `clusterStartDCC`); no axiom/opaque. Built: 20261202-195939-3215366 (green: `MemberCrashBoot`, `MemberSlotAlloc` and their cones).

## P4-6 (2026-12-02, agent P4-6 of etcd-grove-03): the decision applied; the image split; STOPPED at P4's run

**START HERE.**
- **(1) Decision applied** (etcd-grove-03: backend keep and spine only from `node = true`), `SrvKeep.lean`:
  `srvKeepAt`'s `.restart true o` is as before (`srvKNOk`, `srvDurKeep ∗ srvWalKeep`, snapshot keep, spine,
  `Kb`/`Kbc`); `.restart false o` holds only what the image gives: `∃ ρo γm γd' Dn, ⌜γ.snapLoc id = some γd' ∧
  srvKeyAt kr (.restart false o) ρo γm Dn⌝ ∗ raftState γ.cl id Sr ∗ (∃ x, nodeCrashTok γ.cl id x) ∗ snapDirKeep
  (snapDirOf dd) γd' (srvImageM γ.authOn γ) (…γm…)`. **Forced form (decided myself):** no `∃ k : SrvKN` witness at
  `.restart false _`: `SrvKN` contains a `WalH` (a `WalA` with `FsStepSat` proofs), which the restart boot cannot
  inhabit; the key is instead stated of every witness with the image's names (`srvKeyAt kr ph ρo γm Dn := ∀ k,
  k.ρo = ρo → k.γm = γm → k.Dn = Dn → kr ph k`; `srvKeyR_at` gives it for `srvKeyR`). `memberKeepS_of_srvKeepAt`,
  T7 (`memberGen_crash_law_holds`), P6 and B4 re-checked unchanged (`.restart false _` still goes to `KeepF`).
- **(2) Restart slot** (`MemberSlotAlloc.lean`): `srvCrashImage_splitK`: `srvCrashImageAt γ ρo id dd S …` ⊢ |={E}=>
  `∃ γm γd' x, ⌜snapLoc⌝ ∗ srvCrashImageRest … γm ∗ nodeVacantA γ.cl id x ∗ raftState γ.cl id S ∗ nodeCrashTok … x ∗
  snapDirKeep … γd' … γm` (`nodeVacant_arm`); `srvKeepRestart_alloc` takes exactly those (`£ 2`, `hsl`, `srvKeyAt`).
  The boot then picks `kr := srvKeyR ρo γm D` (`srvKeyR_at`). **Law gap fixed (decided myself, obvious filling):**
  the law's crash arm had no vacancy for the restarted node (`srvCrashImageRest` drops the image's `nodeVacant`, the
  slot holds only its crash token): it now takes `(∃ x, nodeVacantA γ.cl id x)`, as the fresh arm does (weaker law).
- **(3) P4's body: STOPPED (scope below).** The run after `NewServer` needs a crash-aware generalization of
  `server/MainLogger.lean`'s `MainLogger.wp_proof` (799 lines): its spec takes the first generation's share
  (`memberShareD`, `memberAreasFresh`), calls `NewServer.specG_dist` and `Serve_dist.spec`, and its after-`NewServer`
  part (lines ~380-799: `memberBuiltL_split`, `wp_Start_builtL`, `Listen`, peer handler, `ReadyNotify`, `Serve_dist`,
  `holdForever`) is over `specG_dist`'s post `memberBuiltL`. P4's generations run the same `serverProg d i`, so each
  needs `MainLogger`'s body with: pre = `memberGen`'s two arms (first share, or `memberRestart`'s image) plus the slot
  names (`γph γt kr`, `KbL/KbcL`); `NewServer` by `hNS` (`specArmF_distK`/`specArmC_distK`; slot by
  `srvKeepFirst_alloc`/`srvKeepRestart_alloc` after `wal_bootRes_splitK`/`srvCrashImage_splitK`); `Start` at
  `K = true` (`isServerBuiltC_of_gapK`); `Serve_dist.specCanon` at a fresh `γl` (`lessorSlot_alloc`).
  **Proposed shape (no twin):** factor `MainLogger.wp_proof` into (a) the config/share prelude, (b) one
  generalized spec `MainLogger.specC` whose `NewServer` step is the law's arm (the existing `MainLogger.spec` its
  corollary at the fresh arm: `specG_dist` gives the law's fresh arm with the slot in the triple, as
  `specArmF_dist` already is the same text), and (c) the after-`NewServer` run as a lemma over the built rows the
  arms' posts share (`srvErM … ∗ isServerBuiltC`-form). Needs a spec decision (a new top spec of `MainLogger` that
  replaces the current one): **hard stop "a twin spec" if done as a copy**; recommend (b)+(c) with the current
  spec re-derived, reviewed before Lean.
- Sorries unchanged (3: P4, A, `clusterStartDCC`); no axiom/opaque. Commits `363cb68be1`, `e32085d572`. Built:
  20261202-200545-3469597 (green: `MemberCrashBoot`, `MemberSlotAlloc`, `MemberKeepSlot`, `MemberCrash` and cones).

## P4-7 (2026-12-02, agent P4-7 of etcd-grove-03): STOPPED before any Lean change (a design step false in Lean)

**START HERE.**
- **The finding.** Decision (b)'s corollary does not hold: `MainLogger.spec`'s proof calls `NewServer` by
  `specG_dist` (non-keep: post `srvBuiltG`, `Start` at `K = false` through `memberBuiltL`/`isServerBuilt_offC`), and
  its user `AdequacyMember.lean` (l. 137) supplies `specG_dist` from the `NewServer_dist` axiom. `MainLogger.specC`'s
  fresh arm must be the law's fresh arm (`specArmF_distK`, keep mode, post `srvBuiltGK`, `Start` at `K = true`): P4's
  first generation needs its keeps (`srvKeepFirst_alloc`). The only bridge goes the other way
  (`NewServer.specCanon_dist_G`: fresh arm ⊢ `specG_dist`, dropping the keeps); no axiom or proof asserts the fresh
  arm (`NewServerDistCanonical.lean`'s header: "a definition only"). So re-deriving `MainLogger.spec` from
  `specC` would give `MainLogger.wp_proof` a premise its users cannot discharge: a trust-base change (assert the
  canonical arm) or an unprovable link.
- **What is possible without it (recommended):** item (1) alone, generic in `K`: a defs module beside
  `etcdstart/Start.lean` with `memberBuiltLK K s ρ E₀ lg γn id N served m γl` (`memberBuiltL`'s rows with
  `isServerBuilt … ∗ srvStop.keep` replaced by `∃ Er at₀ x₀, isServerBuiltC .off s γA ci TM E ρ ρ.rd Er γrn b
  (W64 0) at₀ (W64 0) x₀ N (rnWalTokLM K γrn (srvRAddr s))` and `E.authMode = .off`), its split (copy of
  `memberBuiltL_split`, `MemberSplit.lean` l. 353, which never opens the built row) and `wp_Start_builtLK`
  (`wp_Start_builtL`'s proof from `isServerBuiltC_mid` on; `Start.spec` at `K`, whose post differs only in the
  stop right's `srvStopReqK K`, which `memberUpL` drops). Then the after-`NewServer` run (`MainLogger.lean`
  l. ~380-470, auth off) as one lemma over `memberBuiltLK K … false` (its WP stated by the caller's context:
  simplest as a `MainLogger` spec generic in the `NewServer` step, below). `MainLogger.spec` uses it at `K = false`
  (`isServerBuilt_offC` + `srvStop.slot_intro`, as now), P4's run at `K = true` (`isServerBuiltC_of_gapK` + slot).
- **Needs a decision (etcd-grove-03):** with (b)'s corollary out, either (i) `MainLogger.specC` as a second spec of
  `MainLogger` sharing the run lemma (a twin by the rule, until (A) proves the canonical arm and
  `AdequacyMember` moves to `specC`, retiring `MainLogger.spec`); or (ii) one spec `MainLogger.specC` whose
  `NewServer` step is a hypothesis over an abstract row family reaching `memberBuiltLK K` (instances: `specG_dist`
  at `K = false` for today's spec, the law's arms at `K = true` for P4), `MainLogger.spec` its corollary; or (iii)
  assert the canonical fresh arm (trust base: user). Recommend (ii) if its hypothesis stays readable, else (i)
  with the retirement recorded.
- Nothing changed in Lean; sorries unchanged (3: P4, A, `clusterStartDCC`); no build needed.

## P4-8 (2026-12-02, agent P4-8 of etcd-grove-03): item (1) in Lean; STOPPED (a design step false in Lean)

**START HERE.**
- **Done** (`dist/server/MemberBuiltK.lean`, a defs module, imported by nothing yet; built): `memberBuiltLK K s ρ E₀ lg
  γn id N served m γl` (`memberBuiltL`'s rows, the built row `∃ Er at₀ c₀ x₀, isServerBuiltC .off … (W64 0) at₀ c₀ x₀ N
  (rnWalTokLM K γrn (srvRAddr s))`, `E.authMode = .off`, no stop keep, no `γk`); `memberBuiltL_K` (`memberBuiltL ={⊤}=∗
  memberBuiltLK false`, by `isServerBuilt_offC` + `srvStop.slot_intro`: the K = false entry); `memberBuiltLK_split`;
  `memberUpLK K` (`memberUpL`'s rows, the stop right `∃ dd w, srvStopRight … dd (srvStopReqK K s E ρ dd w)`) with
  `memberUpLK_false : memberUpLK false ⊢ memberUpL` and `memberUpLK_req`; `wp_Start_builtLK` (`Start.spec` at `K`,
  `memberBuiltLK K` to `memberUpLK K`).
- **The finding.** P4-7's "the post differs only in the stop right's `srvStopReqK K`, which `memberUpL` drops" is false:
  `memberUpL` keeps `∃ dd, srvStopRight … dd` at the default request `srvStopReq` (`MemberLessor.lean:91`), and at
  `K = true` `Start`'s bag carries `srvStopReq ∗ token γrn.wal.stop` (the token is in the keep, `rnWalTokLM_split`).
  `srvStopRight` is sealed and a bag's message predicate cannot be weakened, so nothing gives `memberUpL` at `K = true`,
  and P4's `hServe` (`Serve_dist.specCanon`, auth-off row `memberUpL … γl`) cannot be applied after a keep-mode `Start`.
- **Needs a decision (etcd-grove-03):** recommended: `Serve_dist.specCanon`'s auth-off row takes `memberUpLK K` (∀ K, or
  at `K = true`): it is a definition asserted by nothing, used only by P4 (its hypothesis; (A)'s obligation), so no trust
  change; move `memberUpLK` beside `memberUpL` in `MemberLessor.lean` so the spec need not import `server/`.
  `Serve_dist.spec` (axiom) stays on `memberUpL` = `memberUpLK false` (`MainLogger.spec`'s run unchanged). Then items
  (2)-(4) as briefed, the generic run's `Serve` step at `K` (by `Serve_dist.spec` + `memberUpLK_false` at false, by
  `specCanon` at true).
- Nothing else changed; sorries unchanged (3: P4, A, `clusterStartDCC`); TCB unchanged (no axiom/opaque/sorry touched).

## P4-9 (2026-12-02, agent P4-9 of etcd-grove-03): item (1) done; stopped at the context limit

**START HERE.**
- **Done (the decision):** `Serve_dist.specCanon` takes a binder `K : Bool` and its auth-off row is
  `etcdstart.memberUpLK K … Γ.kv.lm γl`. `memberUpLK`, `memberUpLK_false`, `memberUpLK_req` moved from
  `dist/server/MemberBuiltK.lean` to `dist/MemberLessor.lean` (namespace `etcdstart`, beside `memberUpL`), plus the
  converse `memberUpL_K : memberUpL ⊢ memberUpLK false`. `Serve_dist.specCanon_inst` re-proved at `K := false` (by
  `memberUpL_K`). Recorded in `notes/etcd-one-spec-plan.md` (the packet describes no `specCanon` row). The axiom
  `Serve_dist.spec` is unchanged.
- **Next, item (2), prepared but not applied:** `/shared/tmp/p4/p49-wip.patch` (the full file:
  `/shared/tmp/p4/MainLogger.new`) moves `MainLogger.wp_proof`'s auth-off run onto the K lemmas at `K = false`
  (`memberBuiltL_K`, `memberBuiltLK_split false`, `wp_Start_builtLK false`, `memberUpLK_req false`, `Serve_dist.spec`
  through `memberUpLK_false`; imports `MemberBuiltK`). Not checked yet. Then lift l. ~380-466 into
  `MainLogger.specC` (generic `K`, with the `NewServer` step a hypothesis that reaches `memberBuiltLK K`), and
  `MainLogger.spec` its instance at `K = false`; then P4's body at `K = true` (`hServe` at `K = true`).
- Sorries unchanged (3: P4, A, `clusterStartDCC`); no axiom, opaque or sorry touched.

## P4-10 (2026-12-02, agent P4-10 of etcd-grove-03): item (1) done; stopped before item (2) at the context limit

**START HERE.**
- **Done (`d75132b1b6`):** P4-9's patch applied: `MainLogger.wp_proof`'s auth-off run goes through the K lemmas at
  `K = false` (`memberBuiltL_K`, `memberBuiltLK_split false`, `wp_Start_builtLK false`, `memberUpLK_req false`,
  `Serve_dist.spec` through `memberUpLK_false`); `MainLogger.lean` imports `MemberBuiltK`. Checked with
  `etc/lean-check.py --split --fast` (0 errors; `LAKE_OPTS=--packages=/shared/tmp/manifest-9e7b.json`, the script
  takes no `--packages`). Not rebuilt with Lake (no importer's statement changed).
- **Next, item (2), the concrete shape** (no Lean yet): `MainLogger.specC (K : Bool) (γl : GName)`, a triple of the
  call `MainLogger cv lg`, auth off (`d.cfg.auth = false`), pre `isPkgInit ∗ zapLoggerOk lg ∗ threadTok ∗
  configRepr cv d i ∗ P` (`P` abstract) and the persistent rows the run reads (`httpAddrAt … idm m.peer` (`Hown`),
  `etcdAddrAt m.client c.view idm` (`Hat`)), with two step hypotheses:
  (a) **NewServer step**: `∀ cluster M pu cu fgp, ⌜serverConfig's pure post (Hsc)⌝ → {{ P ∗ serverConfig's
  persistent rows (Hclm Hsls Hpu Hcu Hfg Hfgc Hflc) ∗ noProxyEnv }} NewServer #(memberCfg (configOf d m cl) lg
  cluster pu cu fgpI) {{ (srv, err), err ≠ nil ∨ ∃ ρ γn E₀ τ, ⌜γn facts (HγnN, Hγndir), kvCongr ρ.rd.kv c.view.kv⌝ ∗
  memberBuiltLK K srv ρ E₀ lg γn idm (2^48-1) true lm γl }}` (thread token in both arms);
  (b) **Serve step**: the `etcdstart.Serve` triple from `memberUpLK K … c.view.kv.lm γl` (K = false:
  `Serve_dist.spec` + `memberUpLK_false` at `γl = c.ls idm`; K = true: `hServe`, `specCanon` at `K = true`, guard by
  `lmOf d = .none`). Its proof: `wp_start`, `proxyEnvSet`/`inCluster`/`serverConfig` (copy of l. 195-216), (a),
  then l. 386-470 with `false` replaced by `K` (the `Hmc..Hmw`/`Hoff` rows stay inside (a)'s K = false discharge).
  `MainLogger.spec`: case `d.cfg.auth`; off: build `P` (l. 177-255's ghost part) and discharge (a) by `wpNS` +
  l. 263-384 (to `memberBuiltLK false`), (b) as above; on: today's proof. Where it lives: a Spec def beside
  `MainLogger.spec` is a second spec of `MainLogger` (decision (ii) says one spec `specC`, `spec` its corollary;
  it is a corollary only of its auth-off half): confirm with etcd-grove-03 before writing, or state it as a proof-tier
  lemma `MainLogger.wp_runC` in `MainLogger.lean` (no spec change). Then P4 at `K = true` as briefed.
- Sorries unchanged (3: P4, A, `clusterStartDCC`); no axiom, opaque or sorry touched; TCB not rerun (no change).

## P4-11 (2026-12-02, agent P4-11 of etcd-grove-03): item (1) done; P4's body not started (context limit)

**START HERE.**
- **Done (`ab5be8b4d1`, `babec4bd3a`), all in `dist/server/MainLogger.lean` (proof tier; no spec changed, no twin):**
  - `MainLogger.nsStepC K γl cv lg pl γ d idm lm Γ : IProp` (the `NewServer` step, a wand: from `serverConfig`'s post,
    `noProxyEnv` and `threadTok`, `WP NewServer #cfg` with post `(⌜err ≠ nil⌝ ∗ threadTok) ∨ (⌜err = nil⌝ ∗ threadTok ∗
    ∃ ρ E₀ γn, ⌜γn.N = srvNet γ ∧ γn.dir = dirD d ∧ kvCongr ρ.rd.kv Γ.kv⌝ ∗ memberBuiltLK K srv ρ E₀ lg γn idm
    (2^48-1) false lm γl)`); the caller's start resources are what the wand captures (no abstract `P`).
  - `MainLogger.serveStepC K γl lg m idm lm Γ : Prop` (the `Serve` step: `etcdstart.Serve s m.client` from
    `memberUpLK K s ρ E₀ lg γn idm lm γl`, `kvCongr ρ.rd.kv Γ.kv`, `etcdAddrAt m.client Γ idm`).
  - `MainLogger.wp_runC` (callee specs, `Hrb48`, `K γl cv lg d i m γ idm lm Γ`, `Hwf Hm Hdir`, `hServe :
    serveStepC …`): the triple of `MainLogger cv lg` from `isPkgInit ∗ zapLoggerOk lg ∗ threadTok ∗ configRepr cv d i ∗
    httpAddrAt γ idm m.peer ∗ etcdAddrAt m.client Γ idm ∗ nsStepC …`.
  - `MainLogger.wp_proof` starts with `wp_start_folded`; auth off: the ghost part, then `wp_runC` at `K = false`,
    `γl = c.ls idm`, `γ = { c.γ with reg := c.reg idm }`, `Γ = c.view` (`hServe` from `Serve_dist.spec` via
    `memberUpLK_false`; the step from `NewServer_dist` under `iapply wp_fupd`, ending in `memberBuiltL_K`); auth on:
    today's proof after the call step.
  - Checked: `etc/lean-check.py --fast --split -a` (0 errors); Lake build of `MainLogger` and its importer leaves
    (build 20261202-205014-3988881).
- **Next, item (2), P4 at `K = true`** (`crash/MemberCrashBoot.lean:129`). First move `nsStepC`/`serveStepC`/`wp_runC`
  out of `MainLogger.lean` (proof tier) into a defs module `dist/server/MainLoggerRun.lean` (same imports as
  `MainLogger.lean`; `MainLogger.lean` imports it): `MemberCrashBoot` is defs tier (`etc/tier-check.py --tier`) and
  may not import a proof module. Then as briefed: slot by arm (`srvKeepFirst_alloc`/`srvKeepRestart_alloc`/
  `srvCrashImage_splitK`), `γl` fresh (`lessorSlot_alloc`), discharge `nsStepC true γl …` from `hNS`'s arms
  (`isServerBuiltC_of_gapK`), `serveStepC true γl …` from `hServe` (`specCanon` at `K = true`, tie vacuous at auth off
  and `lmOf d = .none`), crash handler `memberKeepS_of_srvKeepInv` + `hcrash`. Then `clusterStartDCC`.
- Sorries unchanged (3: P4, A, `clusterStartDCC`); no axiom/opaque added.

## P4-12 (2026-12-02, agent P4-12 of etcd-grove-03): MainLogger's run in a defs module, the deployment runs generic; P4 not started

**START HERE.**
- **Done:** `b4b17093c6`: `MainLogger.nsStepC`/`serveStepC`/`wp_runC` moved verbatim to the defs module
  `dist/server/MainLoggerRun.lean` (`MainLogger.lean` imports it). `c292f93725`: new defs module
  `dist/server/MainDeploymentRun.lean`: `MainDeploymentLogger.wp_runR` (`R` abstract, in the pre as
  `⌜d.WellFormed⌝ -∗ R`; the call `hML : ∀ cv, d.WellFormed → {{ isPkgInit ∗ zapLoggerOk lg ∗ threadTok ∗
  configRepr cv d i ∗ R }} MainLogger cv lg {{ True }}`) and `MainDeployment.wp_runR` (the call `hMDL : ∀ lg, …`);
  `MainDeploymentLogger.wp_proof`/`MainDeployment.wp_proof` are now their instances (start with `wp_start_folded`).
  Why: `serverProg d i` reaches `MainLogger` through `MainDeployment`/`MainDeploymentLogger`, whose specs and
  proofs were fixed to `MainLogger.spec` (pre `memberShareD`), unusable at a generation's resources.
- **Decision for etcd-grove-03 (blocks P4):** P4's run needs the callees' proved specs (`server.wp_initialize'`,
  `zap.NewNop`, `WellFormed`, `ConfigOf`, `proxyEnvSet`, `inCluster`, `serverConfig`, `EtcdServer.wp_Start`,
  `net.Listen`, `NewPeerHandler_dist`, `PeerServe_dist`, `ReadyNotify`, `holdForever`: what `member_boot_dist` in
  `AdequacyMember.lean`, a linking module, plugs in), all in proof modules; `MemberCrashBoot` is defs tier (cone 0).
  Recommended: list `MemberCrashBoot` in `etc/tier-linking.txt` (it composes linked results, as `AdequacyMember`);
  alternative: those specs as hypotheses of `member_crash_boot`, discharged by A's linking module.
- **Next (P4 at `K = true`):** after the decision, P4's skeleton as `member_boot_dist`'s (intro the generation,
  `regKeys_alloc`, `wp_initialize'`, `wp_deploymentLit`), then `MainDeployment.wp_runR` → `MainDeploymentLogger.
  wp_runR` → `hML` by `MainLogger.wp_runC true γl` (Hrb48 from `etcdSteps`), with `R` the generation's resources
  after the slot allocation by arm (`srvKeepFirst_alloc` / `srvKeepRestart_alloc` + `srvCrashImage_splitK`, from
  `hboot`'s two arms), `γl` from `lessorSlot_alloc`; `nsStepC` from `hNS` (`isServerBuiltC_of_gapK`), `serveStepC`
  from `hServe` (`specCanon`, tie vacuous: auth off, `lmOf d = .none`); crash handler `memberKeepS_of_srvKeepInv`
  + `hcrash`. Then `clusterStartDCC`.
- Sorries unchanged (3: P4, A, `clusterStartDCC`); no axiom/opaque added.
- Checked: full build 20261202-211353-4132783; `etc/tcb-report.py --check` matches (370/0/89); `etc/tier-check.py --check` ok. No WIP patch (nothing uncommitted).

## P4-13 (2026-12-02, agent P4-13 of etcd-grove-03): tier listing done; STOPPED before P4's body (a design step false in Lean)

**START HERE.**
- **Done:** `MemberCrashBoot` listed in `etc/tier-linking.txt` (decided by etcd-grove-03; `etc/tier-check.py --check`
  ok, the module linking with cone 0). No Lean changed.
- **Stopped (design step false in Lean): the slot cannot exist when the crash handler is built.**
  `Net.CrashBootWpGT` (`Net/Statement/DistCrashAdequacy.lean:515`) asks `P L ⊢ threadTok ={⊤}=∗ WP e ∗ (∀ L', crashed
  -∗ … ={⊤}=∗ P L')`: the crash handler is produced at time 0, before any program step. P4-12's plan allocates the
  slot (`srvKeepFirst_alloc`/`srvKeepRestart_alloc`) from `hboot`'s arms and hands its token `γt` to the handler. But
  (a) `hboot` (`memberGen_boot.law`) needs `bootMarshal C.ps C.ctxs C.bl`, which only `bootMarshal_of_spec` gives,
  from `isPkgInit proto`: available only after `server.initialize'` has run (as `MainLogger.lean:149-151`);
  (b) the allocs need `£ 2`, and `CrashBootWpGT` gives no credit before the WP. So the slot is allocated inside the
  WP (in `nsStepC`'s proof, at `NewServer`), and a crash before that point (package init, `MainDeployment`,
  `serverConfig`, ...) finds only `memberGen` of `L`. No keep covers it: `memberKeepS` (hence `hcrash`) has no
  pre-boot case (`KeepF` is `memberKeepFOf`: the slot at a `.preRaft` phase; `memberKeep` = `KeepF ∨ memberKeepR`).
- **Proposed fix (needs etcd-grove-03: it changes P4's `hcrash` and P6's keep):** a generation-level slot allocated at
  time 0, `inv N (memberGen C cfg id ∗ ownGoState-free rest ∨ booted γt)`, with a token the handler holds: unbooted
  → the handler needs a crash law from the untouched `memberGen` of `L` to that of `L'` (new: memberFirst's fresh
  area and memberRestart's image survive a crash with nothing written; B4-like); booted → `memberKeepS_of_srvKeepInv`
  + `hcrash` as planned. In the WP, after `initialize'` (`bootMarshal`) and a step's `£ 2`, open it, `hboot`, alloc the
  slot, close at `booted γt`. Equivalently: `memberKeepS` gains a disjunct `memberGen C cfg id` (at `L`, with `£ 1`)
  and P6's `memberGenS_crash_law_holds` its case. Alternative: `hboot` without `bootMarshal` does not suffice (the
  credits, (b)).
- Sorries unchanged (3: P4, A, `clusterStartDCC`); no axiom/opaque. Build: not rerun (only `etc/tier-linking.txt`
  changed, no Lean file); TCB unchanged (no Lean change since P4-12's 20261202-211353-4132783).

## P4-14 (2026-12-02, agent P4-14 of etcd-grove-03): STOPPED before Lean (item (c)'s crash law needs what does not exist)

**START HERE.**
- **Done:** nothing in Lean (items (a), (b), (d) not started: they depend on (c), which decides `hcrash`'s keep).
- **Stopped (a design step false in Lean today): the crash law from the untouched `memberGen` of `L` to that of `L'`
  cannot be proved with the existing lemmas.** `memberGen` = `clusterFacts ∗ (memberFirst ∨ memberRestart)`
  (`crash/MemberGen.lean:99`); the two arms hold per-generation file-system ownership with no invariant or crash token:
  - first: `memberFirst`'s `wal.bootRes cfg` = `memberAreasFresh cfg.DataDir'` (`storage/WalAreaFresh.lean:101`):
    `osInv`, `osSharedInv`, `osPathS … (own 1)`, `osCallPerm … 1`, `osNames jd (.except []) (own 1) h` with `h` empty,
    all at `L`'s `gooseOsGS`, plus `walAreaFreshA`. No lemma takes a plain names claim of an empty directory across
    a crash (P6's tree steps `crashRest_treeWf'`/`crashRest_treeS'`/`osPathDur_lookup` need `osSharedInv` and a
    durable path, and give the new tree's `osShared` whole, not a fresh area carved out of it as `WalAreasInit` does
    from start resources);
  - restart: `memberRestart`'s `srvCrashImage` (`InvCrashImage.lean:114`): `srvFilesCH` = `walFilesC` (its crash
    lemma `walFilesC_crash`, `WalRecsCrash.lean:175`, needs `walCrashWal`, i.e. the area's `walInv` with its crash
    token, which the image does not hold: P4-5's "forced change 2") and `backend.fileHolds` (only the durable
    `fileHoldsMDur(C)_crash` exist), plus `snapDirKeep` (has its token: fine) and `memberRestartFacts` (persistent).
  Both are exactly what B4 (`memberFirstCrash.law`, `MemberCrash.lean:810`) states for the slot's `.preRaft` phases:
  a named hypothesis of T7/P6, proved nowhere ("Needs T3 and T8's boot"). The pre-boot crash is B4's case with the
  slot not yet allocated; proving it here is proving B4's core.
- **Recommendation (for etcd-grove-03):** (1) fold the pre-boot case into `KeepF`: `memberKeepFOf … L` gains the
  disjunct `memberGen (hG := ⟨G, atCtx L⟩) C cfg id` (untouched), so `memberKeepS`, `hcrash` and P6 are unchanged in
  shape and B4's instance at `memberKeepFOf` carries the new case (the same conclusion `memberFirst ∨ memberRestart`
  from `memberGen`'s own arms; its first arm is B4's first-start case before any write); `memberKeepS_of_srvKeepAt`
  would then need one more `ileft`/`iright` per case (not done). Or (2) a separate named law `memberGenCrash.law` (untouched `memberGen`
  of `L` ⊢ that of `L'`, B4's hypotheses) as a new hypothesis of P6 beside `hB4`, and the disjunct in `memberKeepS`
  as decided. (1) is smaller (no new law); (2) keeps B4's text. Either way the generation slot of (a) holds
  `memberGen ∨ booted γt` and the handler's unbooted arm gives `memberKeepS` by the new disjunct (with the slot's
  `£ 1`; the handler's `£ 1` strips the later of `inv`).
- Sorries unchanged (3: P4, A, `clusterStartDCC`); no axiom/opaque. Build not rerun (no Lean change since P4-12's
  20261202-211353-4132783); TCB unchanged.

## P4-15 (2026-12-02, agent P4-15 of etcd-grove-03): STOPPED (option 1 is short of later credits)

**START HERE.**
- **Done:** nothing committed in Lean. Tried option 1 (decided by etcd-grove-03): `memberKeepFOf … L` with the
  disjunct `etcd_dist.memberGen C cfg id` (at `atCtx L`) and one more `ileft` in `memberKeepS_of_srvKeepAt`'s two
  `KeepF` cases: compiles (`MemberKeepSlot.lean`, 0 errors). Reverted; the variant below is
  `/shared/tmp/p4/p415-wip.patch` (`▷ memberGen`, checked).
- **Stopped (a design step false in Lean): the pre-boot crash needs two credits, the handler has one, and none
  exists before the first step.** At a crash before any program step the handler holds `P L` (`memberPcD`: no
  credit; nothing allocated at time 0 can hold one) and `CrashBootWpGT`'s single `£ 1` (`DistCrashAdequacy.lean:
  525`). `hcrash` (`memberGen_crash.law`) consumes a `£ 1`, and every arm of `memberKeepS` demands another:
  `memberKeep` = `memberClusterFacts ∗ £ 1 ∗ (KeepF L ∨ …)` (`MemberCrash.lean:798`), the stopped arm `… ∗ £ 1 ∗ …`.
  So with the new disjunct inside `KeepF` (inside `memberKeep`) the unbooted case needs 2 credits (plus one more to
  strip the generation slot's later if its content is `memberGen`), whatever the slot.
- **Proposed fix (needs etcd-grove-03: changes `memberKeepS`'s shape and P6's case split):**
  (i) `memberKeepFOf`'s new disjunct is `▷ memberGen (atCtx L)` (the patch); (ii) `memberKeepS … L` gains a third,
  bare disjunct `KeepF L` (no cluster facts, no `£`); P6's (`memberGenS_crash_law_holds`) new case is B4 directly,
  with the law's `£ 1` (B4 strips the `▷` with its own credit: B4's text unchanged). Then: (a) generation slot at
  time 0, `inv Ng (memberGen ∨ (£ 1 ∗ ∃ γd Sr kr γph γt, srvKeepInv … γph γt L ∗ token γt) ∨ token γh)`, the
  handler holding `token γh` (and `memberClusterFacts`, persistent, copied out of `memberGen` before the alloc);
  (d) handler: open with `token γh`; unbooted: `▷ memberGen` is the new `KeepF` arm (`later_or` splits the `▷`),
  `hcrash` with the handler's `£ 1`; booted: `▷(£ 1 ∗ …)` gives `£ 1` (timeless) to strip the rest,
  `memberKeepS_of_srvKeepInv` with the handler's `£ 1`, its returned `£ 1` to `hcrash`; (b) unchanged (open after
  `initialize'` and a step's credits, `hboot`, slot alloc, close at the booted arm with `£ 1`).
  Alternative: `CrashBootWpGT` giving the handler `£ 2` (a Net statement: worse).
- Sorries unchanged (3: P4, A, `clusterStartDCC`); no axiom/opaque. Build not rerun (no Lean change since P4-12's
  20261202-211353-4132783); TCB unchanged.

## P4-16 (2026-12-02, agent P4-16 of etcd-grove-03): pre-boot crash fixed; P4's slot and crash handler proved

**START HERE.**
- **Done (`91c00f308c`, `49dc260f11`):** P4-15's fix as decided. `memberKeepFOf`'s disjunct `▷ memberGen (atCtx L)`
  (`MemberKeepSlot.lean`); `memberKeepS` (`MemberBoot.lean`) gains a third arm `memberClusterFacts C ∗ KeepF L`
  (form decided: the cluster's facts kept, no `£`; without them P6 cannot rebuild `memberGen`, whose first row they
  are; the handler has them, persistent); P6's new case is B4 at the law's `£ 1` (B4, T7 unchanged; P6 re-checked).
  New defs: `memberGenN`, `memberGenSlot C cfg id KeepB KeepBc γh L` (`inv memberGenN (memberGen ∨ (£ 1 ∗ ∃ γd Sr
  kr γph γt, srvKeepInv … γph γt L ∗ token γt) ∨ token γh)`), `memberKeepS_of_genSlot` (proved: with the handler's
  `£ 1`, `token γh`, the cluster's facts and `crashed`, gives `£ 1 ∗ memberKeepS`).
- **P4 (`member_crash_boot`):** proved except the run: intro the generation (`subst lc`), the cluster's facts
  copied out of `memberGen`, `token_alloc` (`γh`), `inv_alloc` of the generation slot at `memberGen`; the crash
  handler is closed (`memberKeepS_of_genSlot`, then `hcrash` at `⟨fl', lctx, …⟩`: `osInv`, `gooseOsGS` and
  `etcdIdCrashRest` do not depend on the Go context field, rewritten by `rfl`).
- **The one `sorry` left (P4's):** `WP serverProg d i {{ v, ⌜v = #()⌝ }}` at `⟨G, ⟨fl, lctx, nh, gs, th, cr⟩⟩`
  from `threadTok`, `ownGoState ∅`, and persistent `memberDistFacts c d i`, `clusterFacts …` and the generation slot
  (the `inv memberGenN …` above, at `γh`). Plan: P4-12's (skeleton as `member_boot_dist`; `MainDeployment.wp_runR`
  → `MainDeploymentLogger.wp_runR` → `MainLogger.wp_runC true γl`), with § "P4-15" (b): at the `NewServer` step
  (`nsStepC`), open the slot (its `memberGen` arm), `hboot`, allocate the keep slot, close at the booted arm with
  `£ 1` and `token γt`.
- Sorries 3 (P4, A, `clusterStartDCC`), unchanged in count; no axiom/opaque. Build/TCB: see below.
- Checked: full build 20261202-213833-231331 (0 errors); `etc/tcb-report.py --check` matches. Stopped at the context
  limit (coordinator's order); no WIP beyond these notes.

## P4-17 (2026-12-02, agent P4-17 of etcd-grove-03): P4's run proved up to `MainLogger`'s call

**START HERE.**
- **Done:** P4's run (`member_crash_boot`, `MemberCrashBoot.lean`) as `member_boot_dist`'s prefix: registration
  rights (`regKeys_alloc`, `server_regQsOk`), `server.wp_initialize'` from `ownGoState ∅`, `wp_deploymentLit`, then
  `etcd_dist.server.MainDeployment.wp_runR` (`R := ⌜d.WellFormed⌝ -∗ Rg`) → `MainDeploymentLogger.wp_runR`
  (`wp_WellFormed`, `ConfigOf.wp_proof`). New imports: `server.AdequacyMember` (for the proved callee specs),
  `server.MainDeploymentRun` (both allowed: `MemberCrashBoot` is linking).
- **The one `sorry` left (P4's), narrowed to `hML`:** `∀ lg cv, d.WellFormed → {{ isPkgInit server ∗ zapLoggerOk lg
  ∗ threadTok ∗ configRepr cv d i ∗ Rg }} MainLogger cv lg {{ RET #(); True }}`, where `Rg := memberDistFacts c d i ∗
  memberClusterFacts (memberClD c d boot) ∗ memberGenSlot (memberClD c d boot) (memberCfgD d i) (memberIdD d i) KeepB
  KeepBc γh L` (all persistent; `isPkgInit proto` etc. by `iPkgInit`; the bounds are the Lean hypotheses `h1`-`h3`).
- **Next (inside `hML`):** `wp_start`; `lease.lessorSlot_alloc` (fresh `γl`); `iapply MainLogger.wp_runC … true γl
  cv lg d i m {c.γ with reg := c.reg idm} idm lm (c.view false) Hd hm Hdir hServe` with the callees as
  `member_boot_dist` plugs them (`proxyEnvSet.wp_proof os.Getenv.wp_proofEnv`, `inCluster.wp_proof`, `serverConfig.
  wp_proof …`, `EtcdServer.wp_Start`, `net.Listen.wp_proofProto …`, `NewPeerHandler_dist.wp_proof`,
  `PeerServe_dist.wp_proof`, `ReadyNotify.wp_proof`, `holdForever.wp_proof time.Sleep.wp_proof`); `Hdir`,
  `httpAddrAt` (`peerFactAt` from `memberDistFacts`' `peerAddrFactsAt`) as `MainLogger.lean:120-170`; `hServe` from
  `hServe L` (`specCanon` at `K = true`, tie vacuous at auth off and `lm = .none`); then `nsStepC` (P4-15 (b): open
  the slot with a step's `£ 2`, `bootMarshal_of_spec`, `hboot`, `srvKeepFirst_alloc`/`srvKeepRestart_alloc` +
  `srvCrashImage_splitK`, `hNS`, close at the booted arm with `£ 1 ∗ token γt`; `isServerBuiltC_of_gapK`). Then
  `clusterStartDCC`.
- Sorries 3 (P4, A, `clusterStartDCC`), unchanged; no axiom/opaque. Checked: full build 20261202-215239-480235 (0 errors); `etc/tcb-report.py --check` matches (370/0/89); `etc/tier-check.py --check` ok. Stopped at the context limit (coordinator), nothing uncommitted.

## P4-18 (2026-12-02, agent P4-18 of etcd-grove-03): `hML` reduced to the `NewServer` step `nsStepC`

**START HERE.**
- **Done (item (1), commit `b3c8da1266`):** inside `hML` (`MemberCrashBoot.lean`): the bounds (`ReceiptBoundLe 2^48`,
  `ThreadBoundLe 2^28`, `srvLevels` from `h2`/`h3`), `Hdir` (`ids_getD`, `dirD_self`), `wp_start_folded`, a fresh
  lessor name and slot (`lessorSlot_allocH`, a copy of `lease.lessorSlot_alloc` stated before `section crash`: inside
  it the local instance `GooseGlobalGS.gooseInvGS` makes `lessorSlot_alloc`'s update "not a modality" for `imod`, and
  so does an `inv_alloc` whose body names lease predicates), `httpAddrAt c.γ` (`peerFactAt c.γ c.γ rfl`), the `Serve`
  step `serveStepC true γl … .none (c.view false)` from `hServe L` (tie vacuous: auth off, `c.γk.lm = .none`), then
  `MainLogger.wp_runC … true γl cv lg d i m c.γ (memberIdD d i) .none (c.view false)` with the proved callees.
  The raft names are `c.γ` (the cluster's, registry name unset): `srvNet { γ with reg := r } = srvNet γ` holds by `rfl`
  (checked), so the boot's `{C.γ with reg := r}` gives `γn.N = srvNet c.γ`.
- **Statement change (decide, etcd-grove-03):** `member_crash_boot` gained `(Hcok : memberClOk (memberClD c d boot))`.
  `hboot` (`memberGen_boot.law`) takes `memberClOk C` and no hypothesis or resource of P4 gave it (`memberGen`,
  `memberClusterFacts`, `memberDistFacts` carry no pure row); the serve step needs its `c.γk.lm = .none`.
  `clusterStartDCC`'s proof chooses `c` (from `clusterStartDC`'s `ClusterOk`, whose rows are `memberBoot_of_slice`'s
  hypotheses), so it should discharge it; if not, `memberClOk` moves into `memberGen` instead.
- **P4's one `sorry` (the narrowest goal):** `HNS : MainLogger.nsStepC true γl cv lg (d.members.map peerOf) c.γ d
  (memberIdD d i) .none (c.view false)` from `ghostMapAuth γl ½ ∅`, `lessorSlot γl`, `memberClusterFacts (memberClD c d
  boot)`, `memberGenSlot … γh L` and the persistent context (`Hpkg`, `Hzlg`, `Hcfg`, `Hpaf`, `Hat`, `Hown`; Lean:
  `hboot`, `hNS`, `Hcok`, `Hcls`, `Hbf`, `Henv`, bounds).
- **Next (item (2), P4-15 (b)):** in that goal: `iintro` the step's pre (`MainLogger.lean`'s nsStep proof after
  `iapply (MainLogger.wp_runC …)` is the `K = false` template); open `memberGenSlot` (after a program step, for `£ 2`;
  check first how the run excludes the slot's other two arms: the run holds no token of its own, and `token γh`'s arm
  is the handler's; if nothing excludes them, the slot needs a run-side token, a design step for etcd-grove-03); `hboot` with
  `bootMarshal_of_spec MarshalBootConfChange.wp_proof` and `Hcok`; per arm `srvKeepFirst_alloc` / `srvKeepRestart_alloc`
  + `srvCrashImage_splitK`; `hNS L ds false false` at `memberKbOf`/`memberKbcOf`; close at the booted arm with `£ 1 ∗
  token γt`; the post via `isServerBuiltC_of_gapK`. Then item (3) `clusterStartDCC`.
- Sorries 3 (P4, A, `clusterStartDCC`); no axiom/opaque. Checked: full build 20261202-221939-965409 (exit 0); `etc/tcb-report.py --check` matches (370/0/89); `etc/tier-check.py --check` ok.

## P4-19 (2026-12-02, agent P4-19 of etcd-grove-03): slot's crashed side done; STOPPED (a design step false in Lean)

**START HERE.**
- **Done (decided by etcd-grove-03):** `memberGenSlot`'s third arm is `crashed L ∗ token γh` (`MemberKeepSlot.lean`),
  as `srvKeepInv`'s crashed side; `memberKeepS_of_genSlot` closes the slot there with the handler's `crashed`
  (`Hcr`); P4's allocation (`MemberCrashBoot.lean`) at the same text. A run step at `L` refutes the arm with
  `notCrashed` (`wp_ncfupd`/`wp_notCrashed_acc`, as `srvKeepInv_acc`). Full build 20261202-223404-1070253 (exit 0).
- **Stopped: P4-15 (b)'s step "open the generation slot, run `hboot`, allocate the keep slot, close" is false in
  Lean: masks.** `hboot : memberGen_boot.law` is an update at `⊤` (`MemberBoot.lean:76`, `={⊤}=∗`), and the
  slot is an `inv memberGenN`: with it open the mask is `⊤ \ ↑memberGenN`, where an update at `⊤` cannot run.
  Closing the slot between taking `memberGen` and allocating the keep slot is no way out: a crash in between finds
  neither `memberGen` nor the keep slot. (Its building blocks are at `⊤` too: `memberBoot_of_slice`,
  `AllocN.lean:378`; `memberRestartFacts_alloc`, `Restart.lean:228`.)
- **Second gap (P4-18's open point, confirmed):** the run holds nothing exclusive against the booted arm, so its
  opening cannot exclude it. Fix (an internal form, prepared): the booted arm also holds a run token `token γb`
  allocated with `γh` and given to the run; `memberKeepS_of_genSlot` drops it.
  `/shared/tmp/p4/p419-gamma-b.patch` (diff against `38161bec8f`, both changes; checked with `lean-check`, not built).
- **Proposed fix (needs etcd-grove-03: changes the hypothesis `hboot`'s text):** `memberGen_boot.law`'s update at
  a mask `E` with `↑memberGenN ⊆ ⊤ \ E` (simplest: `={⊤ \ ↑memberGenN}=∗`, `memberGenN` moved into
  `MemberBoot.lean`); P3 then proves it at that mask (its blocks only allocate, to be checked: generalize
  `memberBoot_of_slice`/`memberRestartFacts_alloc` to any `E`). Credits: the run needs `£ 4` at the opening
  (`£ 1` strips `▷ memberGen`, `£ 2` for `srvKeepFirst_alloc`/`srvKeepRestart_alloc`, `£ 1` into the booted arm):
  four `wp_pure_lc` steps after `server.wp_initialize'` (where `Hpkg` gives `bootMarshal` via `bootMarshal_of_spec`).
  Then `Rg` (a `let` in P4's proof) carries the law's per-arm rows (`kr`, `γph` half, `srvKeepInv`, `memberBoot`/
  `memberRestartBoot` rest) to `nsStepC` instead of the generation slot.
- P4's one `sorry` unchanged (`HNS : nsStepC true γl … c.γ d (memberIdD d i) .none (c.view false)`); sorries 3 (P4,
  A, `clusterStartDCC`); no axiom/opaque; TCB 370/0/89.

## P4-20 (2026-12-02, agent P4-20 of etcd-grove-03): the boot law's mask and the run token; P4-15 (b) not started

**START HERE.**
- **Done (decided by etcd-grove-03), commit `b165007033`:** `memberGen_boot.law` updates at `⊤ \ ↑memberGenN`
  (`MemberBoot.lean`; `memberGenN` moved there from `MemberKeepSlot.lean`). **Not at any mask** (the brief's first
  choice is false): the restart block `memberRestartFacts_alloc` opens the identifier cluster's invariant
  (`idKeyFact_pfxOk`, `idIncarnation_alloc` need `↑idClusterN ⊆ E`). Blocks generalized with optional arguments
  (callers unchanged): `memberBoot_of_slice … (E := ⊤)` (it only allocates), `memberRestartFacts_alloc … (E := ⊤)
  (HE : ↑idClusterN ⊆ E := by simp)`. P3's proof of the law: **none exists** (no file or branch proves
  `memberGen_boot.law`), so nothing to re-check; P3 proves it at `E := ⊤ \ ↑memberGenN` (`HE` by `solve_ndisj`).
- The run token (P4-19's patch, rebased): `memberGenSlot … γh γb L`'s booted arm is `£ 1 ∗ token γb ∗ …`;
  `member_crash_boot` allocates `γb` after `γh`, `Rg` carries `token γb` to `HNS`; `memberKeepS_of_genSlot` drops it.
- **Not started: P4-15 (b)** (context). Findings for it:
  - the four credits: `wp_apply server.wp_initialize'` already takes the `;;` step, and the goal is
    `WP (deploymentLit d) {{ … MainDeployment … }}`. Proposed: `wp_deploymentLit_lc` in `DeploymentLit.lean`
    (`∀ v, deploymentRepr v d -∗ £ 4 -∗ Φ #v`), its last `wp_pures` (the struct's build) preceded by `wp_pure_lc`
    steps (count to check), and `wp_deploymentLit` its corollary (no twin). The opening then sits in the literal's
    continuation, before `MainDeployment.wp_runR`.
  - the crashed arm (`crashed ∗ token γh`) is refuted only at a WP (`notCrashed`, `wp_notCrashed_acc`, as
    `srvKeepInv_acc`): open the slot inside a `wp_ncfupd`-style step there; the booted arm by `token_exclusive γb`.
  - per arm after `hboot`: first start `memberBoot`'s `raftState init`, `nodeVacant`, `ghostMapAuth γd` and
    `wal.bootRes` into `srvKeepFirst_alloc` (`£ 2`); restart `srvCrashImage` → `srvCrashImage_splitK` →
    `srvKeepRestart_alloc` (needs a `kr` with `srvKeyAt kr (.restart false false) ρo γm Dn`: where it comes from is
    open). Close at the booted arm with `£ 1 ∗ token γb`; `Rg` then carries the rows instead of the slot.
- P4's one `sorry` unchanged (`HNS : nsStepC true γl … c.γ d (memberIdD d i) .none (c.view false)`); sorries 3;
  no axiom/opaque. Full build 20261202-224710-1365271 (exit 0), TCB `--check` unchanged (370/0/89). No WIP beyond the commits (`/shared/tmp/p4/p420-wip.patch` empty).

## P4-21 (2026-12-02, agent P4-21 of etcd-grove-03): the slot opened and `hboot` run; the per-arm allocation not started

**START HERE.**
- **Survey (the restart key):** derivable, no new ghost choice. The booted arm's `kr` is existential
  (`memberGenSlot`), so the restart arm picks `kr := srvKeyR ρo γm D` (ρo from `hboot`'s restart arm, `γm` from
  `srvCrashImage_splitK`, `D` the image's backend data of `srvCrashImageAt`), and `hkr := srvKeyR_at ρo γm D _`.
  `memberGen_boot.law` unchanged.
- **Done, commit `d2d738beb7`:** `wp_deploymentLit_lc` (`DeploymentLit.lean`: `∀ v, deploymentRepr v d -∗ £ 4 -∗ Φ #v`;
  one credit at the step after `Workloads`, three before the struct's build), `wp_deploymentLit` its corollary.
  P4 (`MemberCrashBoot.lean`): the credits ride in `Rg` (`… ∗ token γb ∗ £ 4`). **Form decided (reordering inside
  the stage):** the slot is opened at `NewServer`'s step inside `HNS` (not in the literal's continuation):
  `wp_notCrashed_acc`, `iinv`, booted arm by `token_exclusive γb`, crashed arm by `notCrashed_crashed`, the
  unbooted arm's later by `lc_fupd_elim_later` (£ 1), then `hboot` at `⊤ \ ↑memberGenN`. So `Rg` needs no per-arm
  rows: everything stays inside one update before `NewServer`. `bootMarshal` from proto's `isPkgInit` via
  `bootMarshal_of_spec`: **`member_crash_boot` takes a new hypothesis `wp_MarshalBoot : ∀ L,
  proto.MarshalBootConfChange.spec`** (no caller yet; the linking module passes the existing axiom
  `proto.MarshalBootConfChange.wp_proof`).
- **P4's one `sorry`** (`MemberCrashBoot.lean`, `-- P4's remaining goal (P4-21)`): context `Hb` (hboot's disjunction:
  first start `∃ ρ E₀ Φs r, ⌜kvCongr⌝ ∗ memberBoot {C.γ with reg := r} … ∗ wal.bootRes cfg`, or restart `∃ ρo ρ E₀ Φs γ',
  ⌜…⌝ ∗ memberRestartBoot γ' ρ E₀ Φs id ∗ srvCrashImage γ' ρo id dd`), `Hlc3 : £ 3`, `Hclose` (the slot's closing),
  `Hnc`, `Htkb`, `Hlh Hls` (lessor), `Hpre` (nsStepC's pre), `HΦ'`; goal `|={⊤ \ ↑memberGenN, ⊤}=> notCrashed ∗
  WP (NewServer #cfg) {{ Φ' }}`. Next: per arm, alloc the keep slot (£ 2: `srvKeepFirst_alloc` after destructuring
  `memberBoot` as `MainLogger.lean`'s K=false step does; restart: unfold `srvCrashImage` → `srvCrashImage_splitK` →
  `srvKeepRestart_alloc` with the key above), `Hclose` with `£ 1 ∗ token γb ∗ ∃ γd Sr kr γph γt, srvKeepInv … ∗ token γt`,
  `imodintro`, `iframe Hnc`, then `hNS` (`NewServer.crashAware_dist.law`) at the arm, post via `isServerBuiltC_of_gapK`.
  To keep ONE sorry while doing the arms, end each arm in the same `iassert`ed disjunction or prove both arms.
- Goal dump: `/shared/tmp/p4/p421-goal.txt`. Sorries 3 (unchanged count); no axiom/opaque. Full build 20261202-230628-1628263 (exit 0), TCB `--check` unchanged (370/0/89). No WIP beyond the commits.

## P4-22 (2026-12-02, agent P4-22 of etcd-grove-03): STOPPED: the booted arm's keep slot is at the wrong raft names

**START HERE.**
- **The finding (a design step false in Lean):** `memberGenSlot`'s booted arm (and the `inv_alloc` in
  `member_crash_boot`) holds `srvKeepInv (memberClD c d boot).γ …`, at the cluster's raft names `C.γ`. Both arms of
  `hboot` give the member's names with a fresh registry: `memberBoot { C.γ with reg := r }`, `memberRestartBoot γ'`
  with `γ' = { C.γ with reg := r }`, and `NewServer.crashAware_dist.law` fills the slot at that `γ` (its `.first true`
  / `.restart true` content is `srvDurKeep γ …`, under `letI := srvStor γ`, which reads `γ.reg`). So the keep slot
  allocated for `hNS` is not the one `Hclose` asks for, and `srvKeepAt { γ with reg := r } … = srvKeepAt γ …` is not
  provable (`rfl` times out; the `srvDurKeep` arms differ). `srvKNOk` already quantifies the registry (`∃ r, k.γ = { γ
  with reg := r }`); the slot's own `γ` does not.
- **Proposed (for etcd-grove-03):** the booted arm quantifies the registry: `£ 1 ∗ token γb ∗ ∃ r γd Sr kr γph γt,
  srvKeepInv { C.γ with reg := r } …` in `memberGenSlot` and in the `inv_alloc`; re-prove `memberKeepS_of_genSlot`
  (check that `memberKeepS`'s keep takes the slot at any `{ C.γ with reg := r }`; if it is fixed at `C.γ`, the
  change reaches `memberGen_crash.law`'s keep and is a statement change).
- **WIP** `/shared/tmp/p4/p422-wip.patch` (not committed): imports `MemberSlotAlloc`; the first-start arm destructures
  `memberBoot` (pattern as `MainLogger.lean`'s, `Hnboot` split `⟨Hnb, Hrs, Hv⟩`), splits `£ 3` to `£ 2 ∗ £ 1`, runs
  `srvKeepFirst_alloc (memberCfgD d i) { C.γ with reg := r } … (srvKeyF ρ) (⊤ \ ↑memberGenN)` (checks), then
  `Hclose`, failing only at the slot's `γ`. Its `srvKeepAt_reg`/`srvKeepInv_reg` lemmas are the unprovable step:
  drop them. Note for the next step: `section`s here need `[lctx : GoLocalContext]` only where no `HeapGS` binder
  supplies the context (else `go.Semantics` fails to synthesize).
- **Still ahead after the fix:** `hNS` at the arm needs the nsStepC cfg's `DataDir'` to be `(memberCfgD d i).DataDir'`
  and all of `MainLogger.lean`'s K=false premises (lines 233-330) from `memberClOk`; post via `isServerBuiltC_of_gapK`.
- Sorries unchanged (3; P4's at `-- P4's remaining goal (P4-21)`); no axiom/opaque; no Lean committed, so the build
  20261202-230628-1628263 and TCB `--check` (370/0/89) of `9c879eaf70` stand.

## P4-23 (2026-12-02, agent P4-23 of etcd-grove-03): the keeps quantify the generation's registry; first start not closed

**START HERE.**
- **Done (decided by etcd-grove-03: every generation boots with a fresh registry):** in `MemberKeepSlot.lean`,
  `memberKeepFOf`'s first disjunct is `∃ r γd Sr kr ph, ⌜ph.preRaft⌝ ∗ srvKeepAt { C.γ with reg := r } …`;
  `memberGenSlot`'s booted arm is `£ 1 ∗ token γb ∗ ∃ r γd Sr kr γph γt, srvKeepInv { C.γ with reg := r } … ∗ token γt`
  (and the `inv_alloc` in `member_crash_boot` alike); `memberKeepS_of_srvKeepAt`/`_of_srvKeepInv` take `r`;
  `memberKeepS_of_genSlot` re-proved. `memberKeepR`/`memberKeepRc` needed no change (their `srvKNOk C.γ` already
  quantifies the registry); new internal lemma `srvKNOk_reg` (`srvKNOk { γ with reg := r } → srvKNOk γ`, by
  projection reduction).
- **Law texts: none changed.** B4 (`memberFirstCrash.law`), `memberGen_crash.law`, P6 are generic in the keep; only
  the definition `memberKeepFOf` (an argument of P4's hypothesis `hcrash`) changed. No trust-base text touched.
- **Next:** apply `/shared/tmp/p4/p423-wip.patch` by hand (P4-22's first-start allocation, closing `Hclose` with
  `iexists r, γd, RaftState.init, srvKeyF ρ, γph, γt`; its hunk line numbers are stale). Then `hNS` at the first-start
  arm: the nsStepC cfg's `DataDir'` = `(memberCfgD d i).DataDir'`, and `MainLogger.lean`'s K=false premises (lines
  233-330) from `memberClOk`, with `hNS … .fresh` (`specArmF_distK`) in place of `wp_NewServer_dist`; post via
  `isServerBuiltC_of_gapK`. Then the restart arm.
- **P4's remaining goal** (the one `sorry`, at `-- P4's remaining goal (P4-21)` in `member_crash_boot`): inside the
  opened generation slot (unbooted arm, later stripped, `hboot` run, mask `⊤ \ memberGenN`), from `Hb` (P3's boot,
  either arm), `Hlc3 : £ 3`, `Htkb`, `Hnc`, `Hclose`, the lessor half/slot: `WP NewServer(cfg) {{ Φ' }}` under
  `nsStepC true γl cv lg …`'s pre `Hpre` and continuation `HΦ'`.
- Build 20261202-232712-1914655 (target MemberCrashBoot) green; TCB `--check` matches (370/0/89); sorries 3 as before; no axiom/opaque.

## P4-24 (2026-12-02, agent P4-24 of etcd-grove-03): the boot's arms split, the first start's slot allocated; `hNS` not applied

**START HERE.**
- **Done** (`1842f6b12e`): in `member_crash_boot`, P4's goal split on `Hb`'s two arms. First start: P4-22's
  allocation applied (`srvKeepFirst_alloc` at `{ (memberClD c d boot).γ with reg := r }`, key `srvKeyF ρ`, mask
  `⊤ \ memberGenN`), `Hclose` closed at the booted arm (`iexists r, γd, RaftState.init, srvKeyF ρ, γph, γt`: no
  `srvKeepInv_of_reg` needed since P4-23), `imodintro`, `Hnc` framed. Import `MemberSlotAlloc` (defs tier) added.
- **Two `sorry`s in `member_crash_boot`** (each arm's goal stated in a comment beside it; the theorem's sorry count
  is unchanged, one declaration):
  1. first start (`-- P4's remaining goal (P4-24), first start`): `WP NewServer(cfg) {{ Φ' }}` from `Hpre`, `HΦ'`,
     `memberBoot`'s rows (`Hnb Hsrl Hidc … Hreg`, `γd`, `Hsloc`), `Hwbk : wal.bootResK (memberCfgD d i)`, `Hva`,
     `#Hkinv` (at `(memberCfgD d i).DataDir'`), `Hph`, the lessor `Hlh Hls`, `Hcf'`, `#Hpaf #Hown #Hat`, `#Hcfg`;
  2. restart: the goal as in P4-23's "P4's remaining goal", from `Hb`'s restart arm.
- **Next (first start), a gap found:** `specArmF_distK`'s pre needs `#Hboot : bootstrapContract cfg U γ id ctxs N
  dir`. `MainLogger.wp_proof` gets it from `bootPremiseDist_of_specDist wp_bootstrap_dist (2^48-1) ps`
  (`BootDist.lean:126`, needs `ThreadBoundLe 2^29`, `ReceiptBoundLe 2^60`); `member_crash_boot` has no
  `bootstrap.specDist` hypothesis. Proposal (a decide-yourself extra premise per common-rules, member_crash_boot has
  no caller yet): add `(wp_bootstrap_dist : ∀ L, ∀ [MemStorReg _], bootstrap.specDist (hG := ⟨G, atCtx L⟩))`.
  The other pure premises: `storage.diskOk` = `Henv.disk`, `apply.backendUnderQuota` = `Henv.underQuota`,
  `openMmapOk` = `storage.openMmapOk_of_quota_zero _ rfl`, auth fit vacuous (`on = false`), `#Hcci` by
  `context.isClosedchanInit_of_init`, `#Hpeers` as `MainLogger.lean:165` from `Hpaf`. Then: `Pre` from
  `⌜srvKeyF ρ = srvKeyF ρ⌝`, `Hwbk` (needs `wal.bootResK` transported: `memberCfg … .DataDir' =
  memberDirCfg … .DataDir'` from `configRepr` (`cv = configOf d m _`, `memberDataDir` literal) and
  `srvWalDirOf_lit`), `Hva`, `Hkinv` rewritten at that `DataDir'`, `Hph`; `Ok`/`Err` dropped; the post as
  `MainLogger.lean:338-400` but `isServerBuiltC_of_gapK .off … rfl` with `srvStop.slot_intro … Hkeep` in place of
  `isServerBuilt_of_gap`, into `memberBuiltLK true`; `srvNet { c.γ with reg := r } = srvNet c.γ` by `rfl` (check).
- Build 20261202-233841-1994299 (target MemberCrashBoot, its only leaf) green; TCB `--check` 370/0/89 unchanged.

## P4-25 (2026-12-02, agent P4-25 of etcd-grove-03): the boot hypotheses and the first start's `#Hbp`; `hNS` not applied

**START HERE.**
- **Done**: `member_crash_boot` takes (1) `wp_bootstrap_dist : ∀ L, ∀ [MemStorReg _], bootstrap.specDist (hG :=
  ⟨G, atCtx L⟩)` (decided by etcd-grove-03) and (2) **new, decided here, flag for etcd-grove-03**: `Hγb : c.γ.boot =
  LogEntry.toEntries boot 0 ∧ c.γ.rule = srvRule (W64 0) c.γ.boot`. P4-24's premise list missed these: `memberClOk`
  has `γ.vs = ps` but not the bootstrap log nor the rule, and `bootPremiseDist`'s fact `⟨…, Hurls, hvs, hrule, hboot⟩`
  and `specArmF_distK`'s `γ.rule = srvRule …`, `γ.boot.length ≤ 2^60` need them. The caller (the crash cluster
  start) has them from the start's `ClusterOk` (as `MainLogger` reads `hrule hboot` off `memberShareD`'s `Hcok`).
  Alternative if refused: add both to `memberClOk` (but it is `hboot`'s premise too).
- First-start arm: `#Hbp` (`bootPremiseDist … (distPs d) (LogEntry.toEntries boot 0) (distCtxs d) (dirD d) …` at
  `MemStorReg ⟨r⟩`, `BootGoD.of_wf Hd`), checked by `--goal` before the arm's `sorry`.
- **Next (first start)**, all sources now in scope: `iapply Hbp` for `#Hboot` with `⟨⟨rfl,…⟩, Hurls, hvs, Hγb.2,
  Hγb.1⟩` (`MainLogger.lean:310`); the compactor premise by `v3compactor.bootCfg_off` (`(cmpOf d).1 = false`
  forces `sint.Z retention = 0`, `cmpOf`); `HnL Hpf Hcf Hdok Hbc` as `MainLogger.lean:107-142` from `Hd`; `Hbl` from
  `Hγb.1` and `Hbf.boot`; the rest per P4-24's list. Then the post (P4-24's plan).
- Restart arm: unchanged (P4-23's route).
- Build 20261202-234921-2183219 (leaf MemberCrashBoot) green; TCB `--check` 370/0/89 unchanged. WIP patch (same as the commit) `/shared/tmp/p4/p425-wip.patch`.

## P4-26..P4-29 (2026-12-03, summary)

P4-26 wrote the first start's arm in full (precondition block, post via `isServerBuiltC_of_gapK` /
`srvStop.slot_intro` into `memberBuiltLK true`); it never finished elaborating. P4-27/P4-29 bisected: arguments of
`wpNS` elaborate in 1.4 s once the cfg is given explicitly; `wp_apply (wpNS …)` alone (goals `sorry`) runs out of
memory / >10 min in either cfg form. The full arm as P4-26 left it: `/shared/tmp/p4/p429-full-arm.lean`.

## P4-30 (2026-12-03, agent P4-30 of etcd-grove-03): `wp_apply` replaced; the cost is in the precondition's `isPkgInit`

**START HERE** (nothing committed but this note; the Lean file is `b267a785b4` + `/shared/tmp/p4/p430-wip.patch`).
- **Fixed**: `have wpNS2 := wpNS <cfg> … HwbN`, `generalize hcfgv : <cfg> = cfgv at wpNS2 ⊢`, then
  `iapply wpNS2 $$ [Htok Hnb … Hlh Hls]` (not `wp_apply`): with both goals `sorry` the file checks fresh in 81 s.
  (`generalize` alone does not save `wp_apply`: still >8 min. `wp_apply` also runs `wp_intro_simp` on the post and
  retries `wp_apply_raw` up to 4 times on failure.) After it: the precondition goal, and `▷ ∀ srv err, Q -∗ Φ' …`
  (`iintro !> %srv %err Hres`); `subst hcfgv` in a goal is cheap (checked) where a field must reduce.
- **Bisected the precondition** (each `-a`, 40G cap; files `/shared/tmp/p4/p430-*.lean`):
  `isplitr; all_goals sorry` fine (77 s fresh); `isplitr; · sorry; isplitl [Htok]; · iexact Htok; sorry` fine;
  **`· iexact Pesrv` (and `· iPkgInit`) on the first conjunct `"#Hpkg" ∷ isPkgInit pkg_id…etcdserver` does not
  finish (>170 s)**. So P4-26's bare `iframe #` was slow for the same reason: the law's `isPkgInit` (under
  `hG := ⟨G, atCtx L⟩`, the law's instances) against `Pesrv` (line 309, the ambient `letI hG := ⟨G, ⟨fl, lctx, …⟩⟩`)
  — presumably their `IsPkgInit` instances differ syntactically and the unifier unfolds the package-init predicates.
- **Next**: compare the two `isPkgInit` terms with `pp.explicit` (a small `have` with each type) and make them
  syntactically equal: state `Pesrv` under the law's instance (`ihave #Pesrv : isPkgInit (hG := ⟨G, atCtx L⟩) …`
  or by `iPkgInit` inside a goal of that instance), or `rw` the instance in `wpNS` to the ambient one before the
  `have`. Then the explicit framing block in the patch (no `iframe`; one `isplitr`/`isplitl` per conjunct, `subst
  hcfgv` inside it: move it into the `iExactEq …; rfl` leaves if `isplitr` gets slow after it) and the post (P4-26's,
  after `subst hcfgv; iintro !> %srv %err Hres`; the post's `iexact`s against ambient hyps may hit the same instance
  issue). Restart arm: still its one `sorry`.

## P4-31 (2026-12-03, agent P4-31 of etcd-grove-03): the first start's arm proved

**START HERE.** The first-start arm of `member_crash_boot` (`MemberCrashBoot.lean`) is proved. The restart arm keeps
its one `sorry` (the comment beside it gives the plan: `srvCrashImage_splitK`, `srvKeepRestart_alloc` at `srvKeyR ρo γm D`,
`Hclose` at the booted arm, `hNS … .crash`, `isServerBuiltC_of_gapK`).
- **The fix**: the laws are stated under `hG := ⟨G, atCtx L⟩`, and the proof's ambient instance is
  `letI hG := ⟨G, ⟨fl, lctx, nh, gs, th, cr⟩⟩`. `atCtx ⟨fl, lctx, …⟩` equals it only after unfolding
  (`{ L with goose_go_local_context := lctx }`), and unifying `isPkgInit` across the two forms did not finish. The
  proof now restates each law once, as a Lean `have` at `(hG := hG)`, checked by definitional unfolding (fast):
  `hNSa : NewServer.crashAware_dist.law (hG := hG) .fresh false false …` (`:= hNS ⟨…⟩ .fresh false false`), and
  `wpBD : ∀ [MemStorReg etcdDistGF], bootstrap.specDist (hG := hG)` (`:= wp_bootstrap_dist ⟨…⟩`; the binder stays,
  since `bootPremiseDist_of_specDist` takes the `∀ [MemStorReg]` form: fixing the instance to `⟨r⟩` gave a mismatch
  that timed out). Afterwards `iexact Pesrv`, the hand-framed precondition block and P4-26's post
  (`/shared/tmp/p4/p429-full-arm.lean` 471-545, unchanged) check as written.
- The restart arm's `hNS … .crash` and `hServe`/`wp_MarshalBoot` (`atCtx` form) should get the same treatment
  wherever an ambient fact meets them.
- Checked: `etc/lean-check.py -a` with 0 errors; leaf build 20261203-025722-3759012 (exit 0); `etc/tcb-report.py --check`
  in the commit message. The sorries are P4's restart arm and A (`etcdBootCOff_holds`), as before; no axiom, opaque or
  premise added.

## P4-32 (2026-12-03, agent P4-32 of etcd-grove-03): STOPPED before Lean: the restart arm lacks two sources

**START HERE.** No Lean changed. The restart arm's `sorry` (`MemberCrashBoot.lean`, the second arm of `icases Hb`)
cannot be closed from what the arm has, for two reasons found while checking its plan against the statements:
1. **`HbootC` has no source.** `NewServer.specArmC_distK`'s precondition takes `#HbootC ∷ bootstrapCrashContract cfg U
   γ id N dir` (`NewServerDistCanonical.lean:400`). Nothing in P4's context gives it: `wp_bootstrap_dist`
   (`bootstrap.specDist`) is the first start only (`wal.bootRes cfg`, post `bootOk`); `bootstrapCrashContract.law`
   (`CrashInterim.lean:140`) is a statement, not an axiom ("false of the pinned code": its header), and not a P4
   hypothesis; `memberRestartBoot`, `srvCrashImage(At)` and `memberClOk` do not carry it; no module under
   `Proof/github_com/` mentions it. (The first arm got `bootstrapContract` from `wp_bootstrap_dist` via
   `bootPremiseDist_of_specDist`; there is no crash analogue.)
2. **The lessor name `γl` cannot be met.** `hML` allocates `γl` (`lessorSlot_allocH`) before `nsStepC true γl …`, whose
   success post is `memberBuiltLK true … γl`, which asks `mvcc.api.mvccLeases E.γ = γl`. The fresh arm takes `γl`
   and gives that tie (`NewServerDistCanonical.lean:297`); `specArmC_distK` takes no `γl` and its post gives only
   `γn.N = srvNet γ ∧ γn.dir = dir ∧ envAgree E E₀ ∧ E.authOn = false ∧ (A', D') …`; `envAgree` does not mention
   `E.γ`, and `E₀` (from `hboot`'s restart arm) is unrelated to `γl`.
- Everything else in the plan has a source (checked by reading the statements): `srvCrashImage_splitK` →
  `srvKeepRestart_alloc` (`£ 2` from `Hlc3`, key `srvKeyR ρo γm D` by `srvKeyR_at`) → `Hclose` at the booted arm
  (`£ 1 ∗ token γb`, `token γt`); `specArmC_distK`'s pure premises from `memberRestartBoot`'s first row, `restartNames`,
  `Hγb.2`, the first arm's deployment facts; `Pre` from the split; the post: `isServerBuiltC .off … (rnWalTokLM true …)`
  is `srvBuiltRC … (rnWalTokLK …) ∗ srvStop.slot` (`AuthCompRows.lean:304`; check `rnWalTokLM true` unfolds to
  `rnWalTokLK`) with `srvStop.slot_intro` on the post's `srvStop.keep`; `srvLeaseRd` by `srvLeaseRd_of_srvInvAt`;
  `x₀ := restartKV ρ.rd.kv A'`, `c₀ := 0`, `at₀` the post's.
- **Proposals (for etcd-grove-03):** (1) a source for the crash contract: a P4 hypothesis at the trust boundary's
  statement (`bootstrapCrashContract.law`, or a dist crash spec of `bootstrap` from which it follows, as
  `bootPremiseDist_of_specDist` for the first start), passed by the linking module; it is false of today's pin, so
  this is a decision about the trust base, not a form. (2) `γl` existential in `nsStepC`'s success post (and
  `serveStepC`/`MainLogger.wp_runC` at that `γl`), with the lessor slot allocated inside the fresh arm only; the
  restart's `γl := mvccLeases E.γ`. Both change internal statements (`nsStepC`, `member_crash_boot`'s hypotheses).
- `clusterStartDCC` (task's optional item) not started.

## P4-33 (2026-12-03, agent P4-33 of etcd-grove-03): both decisions applied; the restart arm opened

**START HERE.** The restart arm of `member_crash_boot` (`MemberCrashBoot.lean`, after `iframe Hnc` in the second arm
of `icases Hb`) keeps its one `sorry`, now only `WP NewServer(cfg) {{ Φ' }}` by `hNS … .crash`.
- **(2), committed `f93b1d8da7`**: `MainLogger.nsStepC K Pl …` (a predicate `Pl : GName → Prop` in place of `γl`;
  success post `∃ ρ E₀ γn γl, ⌜… ∧ Pl γl⌝ ∗ memberBuiltLK K … γl`); `wp_runC` takes `hServe : ∀ γl, Pl γl →
  serveStepC K γl …`. `MainLogger.wp_proof` at `Pl = (· = c.ls idm)`; P4 at `fun _ => True`, `lessorSlot_allocH`
  inside the first start's arm only. (Form decided: a predicate rather than a bare existential, since the K=false
  `Serve_dist` needs `γl = c.ls idm`.)
- **(1)**: hypothesis `hCrashC : ∀ L, ∀ [MemStorReg etcdDistGF], bootstrapCrashContract.law (hG := ⟨G, atCtx L⟩)`
  (the `MemStorReg` binder as `wp_bootstrap_dist`'s: the law's section has one); `MemberCrashBoot` now imports
  `CrashInterim` (it was imported by nothing). Restated in the arm as `hCC` at `hG`.
- **Restart arm, done**: `icases Hb` → `ρo ρ E₀ Φs`, `γ' = { c.γ with reg := r }` (`rfl`), `Hrno : restartNames ρo ρ`,
  `Hkc`, `Hrb : memberRestartBoot`; `srvCrashImage` unfolded to `S σ ix A D mb M`; `srvCrashImage_splitK` → `γm γd' x`,
  `Hsl`, `Hrest`, `Hva`; `srvKeepRestart_alloc … (srvKeyR ρo γm D) … Hsl (srvKeyR_at …)` → `#Hkinv Hph Htkt`; `Hclose`
  at the booted arm; `iframe Hnc`.
- **Left (the `sorry`)**: as the first arm (lines ~395-610): `hNSa := hNS ⟨…⟩ (.crash ρo S σ ix A D mb M) false false`
  restated at `hG`, applied to `γph γt (srvKeyR ρo γm D)`, `rfl rfl`, explicit cfg, `generalize`, `iapply`; `Pre` =
  `γm γd'`, `Hrest`, `Hva`, `Hkinv`, `Hph`; `#HbootC` from `hCC` with `letI : MemStorReg := ⟨r⟩` and the deployment's
  pure facts (`Hγb`, `Hcok`, as `bootPremiseDist`'s); the pure premises from `Hrb`'s first row; post per P4-32's plan
  (`isServerBuiltC .off … (rnWalTokLM true …)`, `srvStop.slot_intro`, `srvLeaseRd_of_srvInvAt`,
  `x₀ := restartKV ρ.rd.kv A'`, `c₀ := 0`), `iexists …, mvcc.api.mvccLeases E.γ` with `trivial`.
- Checked: `etc/lean-check.py -a` 0 errors; leaf build in the commit message. Sorries: P4's restart arm and A, as
  before; no axiom, opaque or premise added beyond the decided `hCrashC`.

## P4-34 (2026-12-03, agent P4-34 of etcd-grove-03): P4's `sorry` closed

**START HERE.** `member_crash_boot` (`MemberCrashBoot.lean`) has no `sorry`: the file's only one left is A's S0 stub
(`etcdBootCOff_holds`, task A). Docstrings updated. Nothing added to the trust base; no hypothesis added to P4.
- **Restart arm** (after `hCC`): `memberRestartBoot` unpacked (`hraft … hslg`, `Hnsn : ¬ clusterNoSnap`), the first
  arm's deployment facts and configuration steps repeated (the shared ones are inside the first arm, so copied, not
  factored), `hNSa := hNS ⟨…⟩ (.crash ρo S σ ix A D mb Mi) false false` at `hG`, `wpNS := hNSa ⟨…⟩ γph γt
  (srvKeyR ρo γm D) rfl rfl`, explicit cfg, `generalize`, `iapply wpNS2`. The image's map is now `Mi` (it shadowed
  the cluster map `M`, which `bootCfgRO`'s `U` needs).
- `#HbootC` from `hCC` at `MemStorReg := ⟨r⟩`, `ps := distPs d` (`γ.vs = ps` by `Hcok`), its pure premises from a new
  pure lemma `crashLawFacts_dist` (same file: `distPs d` non-empty, nodup, no `0`, the member's id in it, the
  bootstrap log's `srvBootLogOk`, and each peer's `memBoot` entry's peer URLs `dirD d f`, from `BootGoD`'s lemmas
  at `distURLs d`, `memMap_lookup`, `find?_id`), `γ.boot` by `Hγb.1`.
- Post: error arm as is; success: `isServerBuiltC .off … (rnWalTokLM true …)` = the post's `srvBuiltRC … rnWalTokLK`
  (`Bool.cond_true`) `∗ srvStop.slot` (`srvStop.slot_intro` on `srvStop.keep`), `Er := srvEr … (restartKV ρ.rd.kv
  A') …`, `c₀ := 0`, `x₀ := restartKV ρ.rd.kv A'`, `srvLeaseRd` by `srvLeaseRd_of_srvInvAt` (mode `.none`), lessor
  witness `mvcc.api.mvccLeases E.γ` (tie `rfl`, `Pl` = `True`).
- Checked: `etc/lean-check.py -a` 0 errors; full build `20261203-033033-4047496` green (0 errors); `etc/tcb-report.py --check` matches (370/0/89).

**What `clusterStartDCC` (`ClusterStartC.lean`, `sorry`, no hypotheses) needs to discharge P4's hypotheses** (no
proof attempted; read off the statements):
- `Hcok : memberClOk (memberClD c d boot)` and `Hγb : c.γ.boot = toEntries boot 0 ∧ c.γ.rule = srvRule 0 c.γ.boot`:
  pure facts of the start's names `c`; its post's `⌜…⌝` has only `log0`, `lm`, `cmp`, `cret`, `NamesInj`, so they
  must come from `clusterStartDC`'s proof/post (`memberShareD`'s `ClusterOk`: ids names, `c0`, `ch0`, `γ.vs =
  distPs d`, `kvPfxOk`, `¬ clusterNoSnap`, boot log and rule); check `clusterStartDC`'s post exports them, else
  widen it (internal statement).
- `KeepB KeepBc`: T10's backend keeps, chosen by `clusterStartDCC`; they must be those at which `hNS` (A's crash-aware
  `NewServer` proof) and `hcrash` are proved.
- `hboot` (P3 `memberGen_boot.law`), `hcrash` (P6 `memberGenS_crash_law_holds` at `etcdCQ`), `hNS`
  (`NewServer.crashAware_dist.law`, task A: still a stub), `hServe` (`Serve_dist.specCanon`), `wp_MarshalBoot`,
  `wp_bootstrap_dist` (`bootstrap.wp_proof_dist`): linked results, so `clusterStartDCC` (not a linking module) must
  take them as hypotheses in P4's form, passed by its linking module (or move to the linking tier).
- `hCrashC` (`bootstrapCrashContract.law`, C-I2): no proof (false of today's pin, retired by S5); it can only be a
  hypothesis of `clusterStartDCC`, passed on by its linking module as `NewServer.specC`'s callers do: a trust-base
  decision for etcd-grove-03 when `clusterStartDCC`'s statement gains it.

## P4-35 (2026-12-03, agent P4-35 of etcd-grove-03): `clusterStartDCC` proved

**START HERE.** `clusterStartDCC` has no `sorry`; it moved, with its proof, from `ClusterStartC.lean` (now only the
definitions `memberDistFacts` … `memberPcD`) to the new module `crash/ClusterStartCC.lean`, listed in
`etc/tier-linking.txt` (it applies P4 `member_crash_boot`, whose linking module `MemberCrashBoot` imports
`ClusterStartC` for `memberPcD`: so neither listing `ClusterStartC` (a cycle) nor a `.law` of P4 in a module below
`MemberCrashBoot` (P4's statement names `MemberCrashBoot`'s `memberFirst_of_share.law` neighbours and the crash
laws) was possible with less change). Nothing uses it yet; nothing added to the trust base.
- **Statement (internal, forms decided):** P4's hypotheses quantified over the start's names `c` and the member
  `i` where they mention them: `hboot : ∀ c i L`, `hcrash : ∀ c i`, `hNS : ∀ i L ds on cmp`; `hServe`,
  `wp_MarshalBoot`, `wp_bootstrap_dist`, `hCrashC` (C-I2, docstring: S5 retires it) as in P4; **plus `hFirst : ∀ c i,
  memberFirst_of_share.law c d boot i`** (P3's law, not in the brief's list but needed for the post's per-member
  first generation; not proved anywhere: P3); `KeepB KeepBc` binders (no instance exists: P4 and P6 take them as
  binders too); `[etcdstart_sem]` instance added (P4's).
- **`clusterStartDC`'s post not widened:** `Hcok`/`Hγb` come from member 0's share's `ClusterOk` (new lemmas
  `memberShareD_ok`, `memberShares_ok`, the share kept), with `c.γk.cmp = false` from the post's pure part.
- Proof: `clusterStartDC` at `.none`, `(cmpOf d)` (`cmpOf_bootCfg`, `cmpOf_auth`), `simp only [ha, hcmp, …] at`;
  the pure `∀ i m` by `member_crash_boot`; the big sep by `bigSepL_mono` and `hFirst`.
- **What A needs** (`etcdBootCOff_holds`, its linking module): pass the nine hypotheses: `hboot` (P3, not proved),
  `hcrash` (P6 `memberGenS_crash_law_holds` at `etcdCQ`, over its own named hypotheses), `hNS` (A's crash-aware
  `NewServer`), `hServe`, `wp_MarshalBoot`, `wp_bootstrap_dist` (linked), `hCrashC` (C-I2), `hFirst` (P3), and choose
  `KeepB`/`KeepBc` (T10).
- Checked: leaf build `20261203-034101-4107766`, full build `20261203-034153-4108151` green (0 errors);
  `etc/tcb-report.py --check` matches (370/0/89); `etc/tier-check.py --check` ok. No WIP left.

## P3-1 (2026-12-03, agent P3-1 of etcd-grove-03): `memberFirst_of_share.law` proved; `memberGen_boot.law` blocked

**START HERE.**
- **Proved, commit below:** `memberFirst_of_share_law_holds` (new module `crash/MemberFirstShare.lean`, listed in
  `etc/tier-linking.txt`: the law lives in the linking module `MemberCrashBoot`): `{d} (Hd : d.WellFormed)
  (Hauth : d.cfg.auth = false) (Hrb : receiptBound etcdDistGF ≤ etcdSteps) (c boot i) : memberFirst_of_share.law c d
  boot i`. A passes `hFirst := fun c i => memberFirst_of_share_law_holds Hd Hcls.1 Hrb c boot i` in
  `clusterStartDCC` (not tried at the call; same section instances as `MemberCrashBoot`). Pieces: the share's
  `clusterFactsOf c d.cfg.auth` (auth off: `memberGen`'s `clusterFacts`; **auth on is not provable**, `kvInvOn`
  vs `kvInv`, hence `Hauth`), `memberSliceOf` as `memberFirst`'s slice, `wal.bootRes_intro` of
  `memberAreasFresh` from `walAreas_upd` (new: `wp_walAreas`'s body as an update, over `fsStartResG`), the address
  facts as `memberDistFacts`; `memberNamesShare` dropped. Forms decided: the hypotheses `Hd`, `Hauth`, `Hrb` on the
  `_holds` theorem (the law unchanged).
- **Survey of `memberGen_boot.law` (`MemberBoot.lean`): both arms blocked by a missing pure row of `memberGen`
  (definition changes: STOPPED, not made).**
  - First start: `memberBoot_of_slice` (`AllocN.lean`) fits exactly (mask: its `E`; `memberClOk` gives every
    names hypothesis; `lm = .none`, `runCfg_none`; `cmp = false`; `Φs` chosen with `Φs pfx = srvFloorFacts
    γs.slog`; `γm` any; `kvCongr` from its post) **except `Hx : x = γs.slog`**: `memberFirst` quantifies `x` and
    `γs` apart. `memberBoot_of` uses it (the key fact at `x` against the floor facts of `γs.slog`). Proposed:
    `memberFirst` gains `⌜x = γs.slog⌝`; producers: `memberFirst_of_share` (holds: `xsOf d.ids c.idx pfx =
    (c.idx id).slog` by `AllocN.lean:174`, needs `id ∈ d.ids` and the prefixes' nodup, as `MainLogger.lean:143`;
    `Hd` gives both), and `MemberCrash.lean:820` (passes `memberFirst` through). Estimate after the change:
    ~40 lines for the arm, ~10 to amend `memberFirst_of_share_law_holds`.
  - Restart: `memberRestartFacts_alloc` (`Restart.lean`) gives the new names with `restartNames ρo ρ`, so
    `kvCongr ρ.rd.kv C.γk` needs `kvCongr ρo.rd.kv C.γk`, which neither `memberRestart` nor `memberRestartFacts`
    carries (the law's own note). Proposed: `memberRestart` gains `⌜kvCongr ρo.rd.kv C.γk⌝`; T7's crash law must
    then give it from `memberKeepR`'s names (`k.ρo`), whose keep must record it at the first boot. Estimate after
    the change: ~60 lines for the arm, plus the crash law's side (P6/T7, unsized).
- Checked: full build `20261203-035251-4168466` green; `etc/tcb-report.py --check` (370/0/89); `etc/tier-check.py
  --check` ok. No WIP.

## P3-2 (2026-12-03, agent P3-2 of etcd-grove-03): `memberGen_boot.law` proved

**START HERE.**
- **Proved:** `memberGen_boot_law_holds (C cfg id) : memberGen_boot.law C cfg id` (new linking module
  `crash/MemberBootHolds.lean`, listed in `etc/tier-linking.txt`: it uses mvcc's linked
  `mvccApi_names_nonempty_law_holds`), no hypotheses. P4's `hboot` is `fun L => memberGen_boot_law_holds (hG := ⟨G,
  atCtx L⟩) _ _ _` (not wired into `clusterStartDCC` yet: next). First start: `memberBoot_of_slice` at the law's mask,
  `Φs := fun _ => srvFloorFacts γs.slog`, `.none`/`runCfg_none`, `cmp = false`. Restart: `memberRestartFacts_alloc` at
  the law's mask (`idClusterN_sub_bootMask`), `kvCongr ρ.rd.kv C.γk` by `kvCongr_trans` (new, `MemberGen.lean`).
- **Definition changes (decided by etcd-grove-03, items (1), (2)):**
  - `memberFirst` gains `⌜x = γs.slog⌝`; `memberFirst_of_share_law_holds` gives it by `xsOf_at` (the id in `d.ids`,
    `idPfxsOf_ok` from `Hd.idsLow`). B4's text (`MemberCrash.lean:820`) unchanged (it names `memberFirst`).
  - `memberRestart`'s pure row is `⌜(∃ r, γ' = { C.γ with reg := r }) ∧ kvCongr ρo.rd.kv C.γk⌝`.
  - Its source: `memberKeepR` and `memberKeepRc`'s pure row is `⌜srvKNOk … k ∧ kvCongr k.ρo.rd.kv C.γk⌝`; the two
    crash-law proofs that build `memberRestart` (`MemberCrash.lean` ~1150, `MemberBoot.lean` ~385, both with `ρ' :=
    { ρo with rd := { ρo.rd with raft := … } }`) pass it on.
  - The keep records it through the slot's key: new `memberKrOk γk kr := ∀ ph k, kr ph k → kvCongr k.ρo.rd.kv γk`
    (`MemberKeepSlot.lean`, with `memberKrOk_keyF`/`memberKrOk_keyR`); `memberGenSlot`'s booted arm gains
    `⌜memberKrOk C.γk kr⌝`; `memberKeepS_of_srvKeepAt`/`_of_srvKeepInv` take `hkr : memberKrOk C.γk kr`. P4
    (`MemberCrashBoot.lean`: the slot's `inv_alloc` body and its two booted-arm closings) supplies it from P3's
    `kvCongr` (first start: `srvKeyF ρ`; restart: `srvKeyR ρo γm D` with `kvCongr_trans Hrno.2.1 Hkc`).
  - **Law texts:** none changed. `memberGen_crash.law` and B4 (`memberFirstCrash.law`) name `memberRestart`, so their
    restart case now owes `kvCongr ρo.rd.kv C.γk` too: `memberGen_crash.law` gets it from the keeps (above); B4's
    restart-before-`newRaftNode` case (`memberKeepFOf` at `.restart false _`) has no `memberRestartFacts` in the keep
    either (already so before P3-2), so its prover must find both in the same place (unproved, B4's open question).
- No `sorry`, axiom or opaque added. Checked: full build `20261203-040708-106619` green; `etc/tcb-report.py --check`
  (370/0/89); `etc/tier-check.py --check` ok. Next: wire `hboot` into `clusterStartDCC` (ClusterStartCC.lean).

## A-1 (2026-12-03, agent A-1 of etcd-grove-03): A (`etcdBootCOff_holds`) proved over the open laws

**START HERE.**
- **What A claims.** `EtcdBootCAt P`'s body (`MemberCrashBoot.lean`: `EtcdBootC`, `BootSkel.lean:147`, at the
  deployments of a class) for the first class `P d := d.cfg.auth = false ∧ lmOf d = .none ∧ (cmpOf d).1 = false`: from
  every address unset, `Pc`/`Ps` with each member's `Net.CrashBootWpGT` from `Pc i`, each stable machine's
  `DistBootWpSLT` from `Ps j`, each member's first generation's `Pc i L` and the stable machines' `Ps j`. Internal: the
  S0 stub had no hypotheses and no user (`etcd_safe_of_boot` takes all of `EtcdBootC`; `etcd_safe` is not stated over A).
- **Done:** the stub left `MemberCrashBoot.lean`; new linking module `crash/EtcdBootCOff.lean` (listed in
  `etc/tier-linking.txt`) proves `etcdBootCOff_holds` at `EtcdBootCAt`'s binders made explicit (instances, `d`, `Hd`,
  the class, `σs σc σn`, `BootPremises`, FIPS; then `∀ [G]`, the receipt bound), at binder keeps `KeepB`/`KeepBc` (T10
  has no definitions: `MemberCrash.lean:748`, `MemberBoot.lean:131` take them abstract), over four hypotheses, each
  quantified over the registry `π` (allocated in the proof) and `boot` (from `BootPremises`) where it mentions them:
  | `clusterStartDCC` hyp. | source in A |
  |---|---|
  | `hboot` | proved: `memberGen_boot_law_holds` (P3-2) |
  | `hFirst` | proved: `memberFirst_of_share_law_holds Hd ha hb` (P3-1) |
  | `wp_MarshalBoot` | existing axiom `proto.MarshalBootConfChange.wp_proof` (in the TCB already) |
  | `wp_bootstrap_dist` | existing axiom `bootstrap.wp_proof_dist` (in the TCB already) |
  | `hcrash` | **hypothesis** (P6's `memberGenS_crash_law_holds` gives it at `etcdCQ` from W1 `hQ`, B4, B1, `hB1n`, `hBc`; `hA1` is `etcdCQ` itself) |
  | `hNS` | **hypothesis** `NewServer.crashAware_dist.law` (law now, crash-aware later: the user's decision) |
  | `hServe` | **hypothesis** `Serve_dist.specCanon`: NOT linked (the brief said so): a DRAFT definition, no axiom or proof asserts it (`ServeDistCanonical.lean` header; `Serve_dist.wp_proof` is of `Serve_dist.spec`) |
  | `hCrashC` | **hypothesis** C-I2 `bootstrapCrashContract.law` (S5 retires it) |
  The stable machines: `etcd_start` split (`Start.lean`, statement unchanged) into `clusterStartDC` and the new
  `etcd_start_stable` (the orchestrators' and client machines' shares from `clusterStartDC`'s facts at `lmOf d`, any
  members' part), which A applies after `clusterStartDCC`; then `orchBoot`/`nodeBoot` (at the non-crash interp, as
  `etcdBootCBad_holds` does).
- **Not done (next):** `EtcdBootCAt P` itself needs the four laws at concrete keeps: T10's `Kb`/`Kbc` definitions,
  then P6's hypotheses, `hNS` (A's crash-aware `NewServer`), `hServe` (a proof or a decision for `specCanon`), S5 for
  `hCrashC`. Gap 2 (§ P4-34/35: binder keeps let `False` keeps satisfy `hcrash` trivially) stays until T10 fixes them.
- No `sorry`, axiom or opaque added. Checked: full build `20261203-041940-255502` green; `etc/tier-check.py --check` ok; `etc/tcb-report.py --check` (370/0/89).

## K-2 (2026-12-03, agent K-2 of etcd-grove-03): the open record out of the keep slot; the concrete keeps defined

**START HERE.**
- **(a) done** (`60d40b0901`; decided by etcd-grove-03, K-1's proposal): `memberKbOf` and `memberKeepR` no longer
  own `dbCrashKeep k.γb k.i0 k.Dl k.Dn` (it clashed with the running backend's `cmtInvK`). `memberKeepRc` is gone:
  the stopped keep is `memberKeepR` at `KeepBc`, through the new `memberKeepRK C cfg id KB L` (cluster facts, `£ 1`,
  `memberKeepR … (KB L)`), which `memberKeepS`'s middle disjunct now is. The restart script is one lemma,
  `memberKeepR_crash_law_holds` (`MemberBoot.lean`: any `KB` with `bkImage.memberBackend.law cfg id KB`);
  `memberGen_crash_law_holds` (moved from `MemberCrash.lean`) takes `hB : memberBackend.law cfg id KeepB` in place of
  `hB1`/`hB1n`, and `memberGenS_crash_law_holds` (P6) takes `hB` and `hBc`. Retired (no user left):
  `memberImage.law` (its B2/B3 bounds were false in some runs: K-1 §4.1's vacuity is gone from P6),
  `memberDbNamed.law`, `memberImageB`, `memberImageBoot`, `memberImageRows`, `crashImage_of`. A
  (`etcdBootCOff_holds`) unchanged: `hcrash` is its hypothesis. **No law text changed**: `NewServer.crashAware_dist.law`
  takes `Kb`/`Kbc` as parameters, so its keep rows were not reached. Full build `20261203-043403-315762`, TCB
  370/0/89, tier ok.
- **(b) done** (next commit): new defs module `crash/BackendKeep.lean` (namespace `bkImage`; in `crash/`, not `es/`:
  `bkPayload` is `crash/BackendImage.lean`'s and nothing in `es/` names the keeps yet; `hNS`'s spec module can import a
  defs module): `srvKB k Dl Dn` (`bkPayload` ∗ `∃ c, monoNatAuthOwn k.γm 1 c`), `srvDbName k` (`∃ h, osNames k.J
  (.only ["db"]) 1 h ∗ nameCrash h k.J "db" (durNamed k.i0)`: the claim is included, as `fileAtCrashF` holds it,
  since `nameCrash_crash` needs it), `KeepBc L k := fileHoldsMDur k.i0 k.Dn ∗ srvKB k k.Dn k.Dn ∗ srvDbName k`, and
  `KeepB L k` at the statement level: `∃ γ P W Pk γt, ⌜γ.db = k.γb⌝ ∗ inv cmtN (cmtBodyK γ P W Pk k.i0 (srvKB k) ∨
  (crashed ∗ token γt)) ∗ token γt ∗ srvDbName k` (the `cmtInvKc` shape inlined; the backend's own `cmtInvK` untouched).
  Not used yet (A and P6 still at binders, as briefed). Build `20261203-043937-335803`.
- **Forms decided**: `srvDbName` holds the `osNames` claim (K-1's sketch had only the promise); `srvKB`'s counter has no
  bound yet (K-1's `bkFloor` row is undefined: `snapRowB2` allows `c = σ.b + 1 > i + 1` in the received-snapshot
  window, so the bound belongs with `hBc`'s design, in the payload or in the snapshot directory's invariant).
- **Finding for the next step (design, not Lean-false yet)**: the backend's `BMode.crash i0 KB` requires `kbStepK KB`
  (`KB Dl Dn ⊢ |==> KB (if S = Dn then Dl else Dn) S` for EVERY `S`), which `srvKB` cannot satisfy (`□ bkImgAny S`
  for an arbitrary `S`). So `hNS` cannot open the backend in crash mode at `srvKB` until `BMode` takes T10's
  `kbStep.law KB CV` (with the batch lock's view `CV S`) instead of `kbStepK`: a backend change to add to the
  `cmtInvKc` plan.
- **Plan for `cmtInvKc`** (sized from K-1: 300-800 lines, backend-internal): (1) in `bk/InvBackend.lean` define
  `cmtInvKc γ P W Pk i0 KB γt L := inv cmtN (cmtBodyK … ∨ crashed ∗ token γt)` and make `BMode.crash` carry `γt`
  (or a generation) and `kbStep.law`-with-`CV`; (2) every opener of `cmtInvK` (`grep -n cmtInvK bk/`) refutes the new
  side with `notCrashed` of its generation (check each spec has it in scope; the risk K-1 named); (3) `KeepB` then
  uses `cmtInvKc` by name. Then: `hBc` at `KeepBc` (~200-300), the open case of `memberBackend.law` at `KeepB`
  (~300-400), and restate A/P6 at the concrete keeps.

## K-3 (2026-12-03, agent K-3 of etcd-grove-03): STOPPED before Lean: `hBc` at `KeepBc` lacks two sources

**START HERE.** No Lean changed. `hBc` is `bkImage.memberBackend.law cfg id KeepBc` (`crash/BackendImage.lean`, P6's
hypothesis). Its first phase is provable at `KeepBc` (`srvDbName`'s `nameCrash` by `nameCrash_crash` for the `db`
entry and `[i0]`; `fileHoldsMDur_crash` for the file). Its second phase is not: its post `memberImageRowsR k dd σ i
A D m` holds `snapRowB2 k.γ dd σ i k.γd c` at the `σ` the law is given (`∀ S σ l, memberDurOut … S σ l -∗ …`), with `i`
fixed by `D` (`bkImg`'s `imageRestAt`: the stored index; `D = k.Dn`, the only data `KeepBc` has) and `c` the counter
`srvKB` holds. Two rows of `snapRowB2` have no source in `KeepBc ∗ crashed ∗ crashRest ∗ memberDurOut ∗` the shares:

1. **`σ.b ≤ i` case: `c ≤ i + 1`.** `srvKB`'s counter is unbounded (K-2's open point). Fixable internally: add to
   `srvKB k Dl Dn` the row `c ≤ idx Dl + 1 ∧ c ≤ idx Dn + 1` (the stored index of each data). True in the code: the
   counter (`Rm j = monoNatLbOwn γm (j+1)`) moves only in the apply thread (the fork's raft loop does not
   `Release`): in `snapshot()` at `appliedi`, after `s.KV().Commit()` returned (`server.go:2133-2155`; so after
   `kbSync`: `Dl = Dn` at index `≥ appliedi`), and in the install (the rename onto `db`, `c = j+1`, then
   `Release` at `server.go:1114`), whose backend reopens at `j` (the keep must follow the install: K-2's design). Its cost is backend-side: `kbStep.law` must keep it (index monotone at a
   commit: from `CV S`), and the apply thread's counter step must open the backend's crash invariant (where `srvKB`
   now lives) instead of owning `monoNatAuthOwn` itself (the stop proof, `StopShutdown.lean:765-790`, has
   `cm ≤ ai + 1` from the apply thread's `srvSnapOwn`, not from the backend).
2. **`i < σ.b` case: `snapSaved k.γd σ.b`.** Nothing gives it, and no row of `KeepBc` can (it cannot name the `σ`
   the law is handed later). `memberDurOut` carries `walSnapDur νk.sd σ`, but the keep's `νk.sd` is `fun _ => True`
   (`bootstrappedRaft__newRaftNode.lean:77`) and nothing ties `sd` to `k.γd`; `walSnapCert` gives only
   `snapshotValid`. The WAL's crash knows more (`walHistCertsK`'s `walRecvSaved`, `walDanglingValid` with `snapLoc`;
   the stop proves the same row from `walBaseIn`), but `memberDur_crash`/`rnDurK_crash_law_holds` do not pass it into
   `memberDurOut`. And the WAL alone cannot give `σ.b ≤ i` for the apply thread's own snapshots (`σ.b = appliedi`):
   that needs a backend-durable-index floor (`bkFloor`, K-1's undefined row: a mono authority in `srvKB` on the
   committed data's index, its lower bound carried by the snapshot's WAL record).

**The run** (real, and safe: the law is true of it, but not provable from its inputs): member stopped with its
backend closed at index `i` (`KeepBc`, `.restart true false`/`.stopped`) after raft saved a received snapshot `j > i`
(`.snap.db` saved, then the WAL's snapshot record) but before the apply thread installed it; then a crash. The law
gets `σ.b = j > i`; `snapRowB2` needs `snapSaved k.γd j`, true in the run, in none of the law's hypotheses. (And for
the first row: the same stop after the apply thread's own snapshot at `appliedi = i`, released below `i`: `c ≤ i + 1`
true, but not in `srvKB`.)

**Proposal (statement-level, for etcd-grove-03):** (a) `srvKB` gains the counter bound of item 1 (internal, with the
backend changes listed); (b) `memberDurOut` gains `walBaseInK : □ (⌜σ.b ≤ fl⌝ ∨ snapSavedAt (γn.snapLoc id)
σ.base.index')` against a backend floor `fl` given by a persistent lower bound `bkFloorLb k fl` that `KeepBc`/`KeepB`'s
`srvKB` bounds from above (`fl ≤ idx Dn`): the WAL's own snapshot records take `bkFloorLb appliedi` (after the
commit), received ones `snapSavedAt`, as `walRecvSaved` already does. Alternative to (b): give the law's second phase
`walDanglingValid`-style `snapSavedAt` for `σ.base` from `memberDur_crash` and the floor separately. Either changes
`memberDurOut` (P6 and T2's `rnDurK_crash_law_holds`) or the law's text: not decided here. `hBc`'s proof after that is
K-1's estimate (~200-300 lines); the open case at `KeepB` needs the same two rows.


## K-4 (2026-12-03, agent K-4 of etcd-grove-03): `srvKB`'s two bounds defined; STOPPED before `hBc` (the law lacks the new generation's FS invariants)

**START HERE.** One commit (`crash/BackendKeep.lean` only; nothing imports it yet, so no law, statement or trust
base moved; build `20261203-045449-357699`, TCB check below).
- **(a) done**: `srvKB k Dl Dn` holds the counter bound `c ≤ idx Dl + 1 ∧ c ≤ idx Dn + 1`, `idx D = uint.nat
  (metaIdxOf D)` (new: the stored `consistent_index`, read as `metaTermOf` reads the term; `metaIdxOf_encMeta`:
  `imageRestAt`'s first row gives `metaIdxOf D = i`).
- **(b) done, in a different form (Forms decided)**: not a row in `memberDurOut`. The WAL's crash proof has nothing
  on the apply thread's own snapshot records (`walRecvSaved`/`walDanglingValid` cover only records above the commit,
  i.e. received ones), so a `memberDurOut` row would need a source the WAL does not have. The WAL already has the hook:
  `WalNamesK.sd`, which `memberDurOut` carries as `walSnapDur νk.sd σ` (with `walReadFacts`: `σ.snap = none ∧ σ.b = 0`,
  or `σ.b` the snapshot's index). So `srvKB` also holds the floor: `∃ γf f, ⌜k.νk.sd = srvSnapSd k.γd γf⌝ ∗
  monoNatAuthOwn γf 1 f ∗ ⌜f ≤ idx Dl ∧ f ≤ idx Dn⌝`, with `srvSnapSd γd γf j := snapSaved γd j ∨ monoNatLbOwn γf j`.
  In `hBc`: `σ.b ≤ fl ≤ f ≤ i`, or `snapSaved γd σ.b` (then `c ≤ i + 1 ≤ σ.b`: `snapRowB2`'s right side at `c ≤ σ.b`,
  no `.snap.db` file needed). `memberDurOut`, `memberDur_crash`, `rnDurK_crash_law_holds` unchanged.
- **The stop** (before `hBc`; no Lean written for it): `memberBackend.law`'s second phase must give
  `backend.fileHolds (backendPathOf dd) D` at `L'`, and `fileHoldsF` needs `osInv ∗ osSharedInv R` at `L'`; the
  law's inputs at `L'` are only `osPathS`, `osCallPerm`, `osNames`. Its first phase's `nameCrash_crash` needs
  `osSharedInv R` at `L` (`KeepBc` can hold it: add it to `srvDbName`, as `fileAtCrashF` holds it — internal).
  Fix for `L'`: add `osInv ∗ osSharedInv k.h.R` at `L'` to the second phase's inputs (a text change to our own law
  `memberBackend.law`, P6's hypothesis; its user `memberKeepR_crash_law_holds` must have them at the new generation —
  check `MemberBoot.lean:227`'s `osSharedInv_rootsOk` neighbourhood). Needs etcd-grove-03's go (law text).
- **`hBc`'s proof after that** (~200 lines): phase 1: `nameCrash_crash` on `srvDbName` (`durNamed`: entry `file i0`),
  `fileHoldsMDur_crash` (`[] → [i0]`, `Named` from the entry); phase 2: `fileHolds` from `fileHoldsMDur` at `L'` +
  the inputs (the `db` claim at `namesOf V' k.J`, `h.cur !! db = file i0` from the entry), `bkImg` from `□ bkImgAny
  k.Dn` (`i = metaIdxOf k.Dn` by `metaIdxOf_encMeta`), `snapRowB2` as in (b), the counter's authority from `srvKB`.
- **Producers' obligations (sized plan; the backend side, not attempted)**: (1) `νk.sd := srvSnapSd γd γf` at
  `bootstrappedRaft__newRaftNode.lean:77` (and the `Hsd` rows, `InvRaftNode.lean:1816,2523`, `NodeStart.lean:142,
  802,924`), `γf` allocated with the backend's keep (~60 lines); (2) the received-snapshot site
  (`raftNode__start.lean:660`) discharges `sd` by its `Hss` (left disjunct; ~10); (3) the own-snapshot site
  (`EtcdServer__snapshot.lean:437`) needs `monoNatLbOwn γf ai` after `s.KV().Commit()`: `kbSync.law` raises the floor
  to `idx Dn` (its comment already says so) and the commit's post returns the lower bound — the backend's crash
  invariant (`cmtInvKc`, K-2's plan) must hold `srvKB` and hand out the lb (~150-300); (4) the counter bound:
  `kbStep.law` keeps `c ≤ idx + 1` (index monotone at a commit, from `CV S`) and the apply thread's counter step
  (`Release`, install) opens the backend's invariant for the authority instead of `srvSnapOwn` owning it, with
  `StopShutdown.lean:765-790` re-derived (~200-400).

## K-5 (2026-12-03, agent K-5 of etcd-grove-03): `hBc` proved (`memberBackend_law_KeepBc`)

**START HERE.** Two commits. `memberBackend.law` at the closed keep is proved, no `sorry`, no axiom:
`bkImage.memberBackend_law_KeepBc cfg id : memberBackend.law cfg id KeepBc` (`crash/BackendKeep.lean`, defs tier;
nothing imports the module yet, so P6's `hBc` is not yet passed: wiring it is the restatement of A at the
concrete keeps, K-2's plan).
- **Law text change (decided by etcd-grove-03, item (1); our own law, P6's hypothesis)**: the second phase of
  `memberBackend.law` (`crash/BackendImage.lean`) takes, after the `db` claim, `osInv (L := atCtx L') -∗
  osSharedInv (L := atCtx L') k.h.R -∗ ⌜PathFits (config.backendPathOf cfg.DataDir')⌝`. **Forms decided** (beyond
  the decision): the pure fit premise, since `fileHoldsF` needs `PathFits` of the backend's path and nothing in
  the law or `KeepBc` gave it; the user `memberKeepR_crash_law_holds` (`MemberBoot.lean`) discharges all three
  (`Hosi`, `Hsh1`, and the new `bkImage.pathFits_backendPathOf_of_snapDB hfit` from `srvKNOk`'s last fact).
- **`srvDbName` (item (2), internal)**: gains `osSharedInv k.h.R` (at the keep's generation, for `nameCrash_crash`)
  and, **Forms decided**, `⌜∃ c, theFs GF = some c⌝` (`srvKNOk`'s fact: the new generation's `fileHolds` is at
  `theFs`'s instances; without it `onFs` may be `False`). Producers have both from `srvKNOk` and the keep's
  `srvWalKeep` (its `osSharedInv h.R`).
- **The proof** (~110 lines), K-4's outline: phase 1 `nameCrash_crash` + `fileHoldsMDur_crash`; phase 2 the
  image from `□ bkImgAny k.Dn` (moved to `L'` by `.rfl`/`mvccImage_gen`), `metaIdxOf k.Dn = i`, `snapRowB2` from
  `walReadFacts`' snapshot disjunct and `walSnapDur` at `srvSnapSd` (floor lb: `monoNatLbOwn_valid`; saved:
  case on `σ.b ≤ i`), `fileHolds` from the claim and `fileHoldsMDur_holds`.
- Builds: (1)+(2) `20261203-050433-416244` (commit `fde619af8d`), (3) `20261203-051131-439863`; TCB `--check` 370/0/89 unchanged after each.
- **Next**: the producers' obligations (K-4's list: `νk.sd := srvSnapSd`, the floor's lb at the own-snapshot
  site, the counter bound at `kbStep`/the apply thread), and the open keep's law `hB` (`KeepB`, through
  `cmtInvKc`); then A at the concrete keeps, passing `memberBackend_law_KeepBc`.

## K-6 (2026-12-03, agent K-6 of etcd-grove-03): STOPPED after the survey: `cmtInvKc`'s openers fire inside bbolt's atomic updates

**START HERE.** No Lean changed (survey only; the brief's estimate gate and the "design step false in Lean" stop).
- **The openers of `cmtInvK`** (`bk/` = `Proof/go_etcd_io/etcd/server/v3/storage/backend/`), by where they open
  `cmtN`:
  - **inside an atomic update that bbolt fires** (no `notCrashed` there: the accessor is a plain
    `|={⊤ \ ns, ∅}=>`, run by bbolt's proof; `wp_notCrashed_acc`/`wp_ncfupd` give the token only around the
    backend's own WP step, and Perennial has no NC atomic update): `CommitK.cmtK_commitAU` and `cmtK_stopAU`
    (bbolt's `Tx.Commit`, from `batchTx__commit.lean:320,335`), `backend__Snapshot.lean:179` (bbolt's `DB.Begin`),
    `backend__Close.lean:101` (`kvGlue_DB__CloseK`, bbolt's `DB.Close.specC`). **4 of the 6 openers: the crashed side
    `crashed ∗ token γt` cannot be refuted there**, and the crash law's mask (`memberBackend.law`: `={⊤}=∗`) makes the
    handler close `cmtN`, so a crashed side is needed. The plan's step (2) ("every opener refutes with `notCrashed`")
    is false in Lean for these four as the specs stand.
  - **ghost updates at the backend's WP level** (`|={⊤}=>`, applied by `imod` between steps): `CommitK.cmtK_arm_noop`
    (`batchTx__commit.lean:369`) and `RegSnap.reg_registerK` (via `reg_registerM`, `backend__Snapshot.lean:334`):
    convertible to `|NC={⊤}=>` with `wp_ncfupd` at the call site (~30-60 lines each with callers).
  - allocation, no refutation: `NewAlloc.cmt_alloc_crash` (`newBackend.lean:553`).
- **`BMode.crash`**: constructed only at `newBackend.lean:546` (`New`'s crash arm, from the spec's universally bound
  `md`) and `NewAlloc.lean:565`; no caller builds it at a concrete `KB` yet (`hNS` will). `kbStepK` is consumed only by
  `cmtK_commitAU`/`cmtK_stopAU` (`imod (hKB Dl D S)`, `CommitK.lean:112,256`); `kvGlue_OpenC`, `cmt_alloc_crash` pass it
  through. **Nothing proves `kbStep.law` today**, and no `CV` (the batch lock's view) is defined anywhere. At the commit
  point the backend has only `fkRd γ P (S, …)` (persistent; both commit kinds) and the client's frame `F`; the lock's
  client resource `W` is lent to `batchTxBuffered.commit` only for a non-stop commit (`if stop then emp else … W`) and
  is not in `batchTx.commit`'s pre at all. So the change is a design: define `CV γ P W Pk S` in the backend's
  vocabulary (`W ∗ fkRd …`?) and say what a stopping commit (no `W`) gives, then thread it to the commit point
  (`batchTx.commit`'s spec and its callers) and carry the law as a pure premise of `cmtInvM`'s crash arm quantified
  over `γ` (it mentions `γ P W Pk`, which `BMode` does not have). Not started.
- **Ways out (for etcd-grove-03)**: (a) **an NC form of bbolt's atomic updates**, local to this repository's bbolt
  specs (they are proved here): `Tx.Commit`, `DB.Begin`, `DB.Close.specC` take `notCrashed -∗ AU <{…}> … <{ …, COMM
  notCrashed ∗ Q }>` (bbolt applies the wand where it fires the update, under `wp_notCrashed_acc`). Feasible for
  `Tx.Commit` in crash mode: under `FsNoErr` the update fires early, `Commit/Step.lean`'s `cpFired_intro`, a `|={⊤}=>`
  step right after `metalock.Lock()` (`Commit/Fire.lean`'s `au_commit_fire`); the `¬FsNoErr` branch fires on the
  page's landing at mask `⊤ \ c.N` and must be checked; `DB.Begin`'s and `DB.Close`'s fire points not checked. bbolt
  must never abort an update it opened (the token is spent). ~300-600 lines in bbolt (specs `Spec/go_etcd_io/bbolt/
  {Tx__Commit,DB__Begin,DB__Close,Api}.lean` and their proof chains) + ~150 in the backend glue. A Perennial NC atomic
  update would be the general fix (`notes/perennial-changes.md`), not needed for (a). (b) Re-design so the record is
  not in an invariant that a callee's update opens: no candidate found (the commit point must take bbolt's half from
  `dbCrashKeep` inside the update).
- **Revised estimate** (if (a) is chosen): bbolt NC updates 300-600; backend openers + `cmtInvKc` + `BMode` carrying
  `γt` 150-250; `CV`/`kbStep.law` design + threading 200-400; `KeepB` by name ~30. Well over one agent.
- **Pieces** (each one agent): K-7 decide (a) and `CV`'s definition and the stop-commit case (design note, no Lean);
  K-8 bbolt `Tx.Commit` NC form (spec + `Commit/Step`/`Fire` + `Tx.Commit_err` chain), K-9 `DB.Begin`, `DB.Close.specC`
  NC forms; K-10 backend: `cmtInvKc` in `InvBackend.lean` (`BMode.crash` with `γt`), the 6 openers (4 via the NC
  updates, 2 via `wp_ncfupd`), `KeepB` naming `cmtInvKc`; K-11 `kbStep.law` with `CV` in `BMode` and the commit's
  spec threading.

## K-7 (2026-12-03, agent K-7 of etcd-grove-03): design note: NC forms of bbolt's three updates, `CV`, the split

**START HERE.** Notes only, no Lean. Decided by etcd-grove-03 (K-6's way out (a)): bbolt's `Tx.Commit`, `DB.Begin`,
`DB.Close.specC` take the client's update as `notCrashed -∗ AU <{…}> … <{ …, COMM notCrashed ∗ Q }>`; the general fix
is a Perennial proposal (`notes/perennial-changes.md`, "An atomic update that may use `notCrashed`"). Paths: `B/` =
`Proof/go_etcd_io/bbolt/`, `bk/` = `Proof/go_etcd_io/etcd/server/v3/storage/backend/`.

**1. The fire points.** Every one is reached from a WP-level `imod` before a step of a non-value expression, so
`wp_ncfupd _ _ rfl` (Perennial `GooseLang/NotCrashed.lean:164`; the token lives in the state interpretation in
every mode, plain included) supplies `notCrashed` there; the change is to make the continuation an `|NC={⊤}=>` and
thread the token down to the lemma that opens the update. No path opens an update and aborts: every opener is
`aupd_aacc` followed at once by the commit half.
- `Tx.Commit`, plain mode, `FsNoErr`: `B/Commit/Step.lean:93` `cpFired_intro` (`|={⊤}=>`, calls
  `B/Commit/Fire.lean:35` `au_commit_fire`, which opens and commits in one block, no abort branch), run from
  `Step.lean:330` inside `Hstep` (`:323`), which the commit step's second update returns; that update is applied at
  `B/Tx__writeMeta.lean:236` (`imod Hk1`, after `wp_take_receipt`, before `wp_apply hId`): WP level. OK.
- `Tx.Commit`, crash mode: `Step.lean:145` `cp_fire_crash`, inside the crash invariant's opening at `⊤ \ ↑c.N`
  (`bMeta_commit`'s `U`, `B/Inv/BFileCommit.lean:178`, called at `Step.lean:336-343`), again inside `Hstep`, so
  again under `Tx__writeMeta.lean:236`. The token is taken at the WP level before `imod Hk1` and passed into
  `Hstep`'s closure (it is a resource, not a mask matter: `⊤ \ c.N` is fine). OK.
- `Tx.Commit`, the `¬FsNoErr` branch: only in plain mode (crash mode records `FsNoErr`: `bMode_some`'s `hcm.2.2`,
  `Step.lean:319-322`); it fires at the landing, `cpFired_land` (`Step.lean:~115`), run from the landing
  continuation `imod Hk` at `Tx__writeMeta.lean:287` (whole write) and `:380` (`j` either): WP level, after
  `WriteAt` returned. OK. The `j = 0` path (`Step.lean:~355`) gives the carrier `A` back **unopened**: the client's
  wand is returned unapplied, so `Tx.Commit`'s error post returns `notCrashed -∗ AU` as it came. OK.
- `DB.Begin` (read, `w = false`): `B/DB__beginTx.lean:199` `imod au_read_fire` (`B/Txn/Begin.lean:55`: open, agree,
  commit; no abort), after `meta_return`, before the next `wp_apply` (`:256`): WP level. The error returns before it
  (`:125-160`, unlock and return) give the update back unopened. OK. (`DB.Begin_err` passes it through.)
- `DB.Close.specC`: `B/DB__Close.lean:667` converts the update into `closeCommit` (`:158`, a `|={⊤, closeMask}=>`
  accessor) at entry; it is opened at `:554` inside `ihave HQ : (|={⊤}=> Q)` (`:552`) and committed in the same block
  (`bfile_out_dur`, `closeOut`). `closeCommit` gets the token as an argument (`notCrashed -∗ |={⊤,closeMask}=> …
  ={closeMask,⊤}=∗ notCrashed ∗ Q`) and `HQ` becomes `|NC={⊤}=> Q`, run by `wp_ncfupd` where `HQ` is `imod`ed (check
  in K-9 that this is before a step; if it is in the last postcondition, `wp_ncfupd_post`, `NotCrashed.lean:249`).
  The `¬ FsNoErr` outcome returns before `:552` and drops the update unopened (post `⌜¬ FsNoErr⌝`). OK.
- **No fire point lacks the token; no alternative needed.** The backend's four openers (`CommitK.cmtK_commitAU`,
  `cmtK_stopAU`, `bk/backend__Snapshot.lean:179`, `bk/backend__Close.lean:101`) then receive `notCrashed` as the
  wand's argument, refute `crashed ∗ token γt` with it, and return it in `COMM`.

**2. One spec each, strengthened, not twins.** A spec taking only the NC form does not have the old as a corollary:
the error posts return `notCrashed -∗ AU`, from which a caller cannot recover a plain `AU` (it would have to spend the
token, which an `|NC=>` must give back), and a frame-generic form (`R -∗ AU … COMM R ∗ Q`, `∀ R`) is unprovable
(bbolt cannot produce an arbitrary `R`). So: a flag `nc : Bool` in each spec, with bbolt's vocabulary
`ncAU nc A := if nc then notCrashed -∗ A⁺ else A` (`A⁺` the same update with `COMM notCrashed ∗ Q`), in the pre and
in the error posts. The old statement is the `nc = false` instance (`if_neg`, definitional): every plain caller
(bbolt's own `DB.Update`/`View`, the backend's plain arms) instantiates `false` and changes nothing else; the
backend's crash arms use `true`. bbolt's proofs take the token uniformly at the fire points and `cases nc` only
inside the fire lemmas (`au_commit_fire`, `au_read_fire`, `closeCommit_au` gain `notCrashed ∗ ncAU nc …` and give
`notCrashed` back). **Hard stop to flag:** `Tx.wp_Commit`, `DB.wp_Begin`, `DB.wp_CloseC` are exported
(`B/Results.lean:29-36`): their statements change (stronger; the old is an instance). Before the edit, a ledger
entry in `notes/specs-only/ledger.md` (CLAUDE.md "The spec plan and convergence"); `SpecPlan/Spec/go_etcd_io/
bbolt/` has no crash token and can stay (its specs are the `false` instance).

**3. `CV γ P W Pk S`, the batch lock's view.** Define `CV γ P W Pk S := obsIn γ P W Pk S` (`bk/InvBackend.lean:1702`:
`W ∗ Pk ∗ viewAtD γ P (sData P S) X ∗ dlsOwn γ X ∗ hkOwn γ (hkData P S) ∗ rbOwn γ (rbData P S) ∗ fkdOwn γ (fkVals S)`),
which is exactly the list `kbStep.law`'s docstring gives (`…/dist/crash/BackendImage.lean:92-103`), and is what a
non-stop commit's frame already yields (`armStep_of_obsIn`'s `hF : F ⊢ |==> obsIn γ P W Pk S`,
`bk/RegLemmas.lean:161`; `regs_arm`, `:78`).
- **Non-stop commit:** `CV S` comes from `F`. `batchTx.commit`'s `armStep` premise (`Spec/…/backend/
  batchTx__commit.lean:30`, abstract in `F`) does not expose it; replace it in crash mode by `armStepK KB`
  (`∀ Dc Dl Dn, F ∗ ▷ cmtRegs Dc ∗ cntLb n ∗ KB Dl Dn ⊢ |={cmtMask}=> F ∗ ▷ cmtRegs S ∗ cntLb (n+1) ∗ KB (if S = Dn
  then Dl else Dn) S`), proved where `armStep_of_obsIn` is used today (9 sites in `bk/`) from `regs_arm` plus
  `kbStep.law KB (obsIn γ P W Pk)`. **Risk (check first in K-11):** `regs_arm` gives `F` back whole after using
  `obsIn`; `kbStep.law` needs `CV S` *alongside* `KB` and returns it, so the construction needs `F ⊢ |==> obsIn S ∗
  (obsIn S ==∗ F)` (true if `F` is `obsIn`-based, as the callers' `F`s are; to confirm).
- **Stopping commit** (no `W` today: `batchTxBuffered__commit.lean:43` `if stop then emp else … W`; `batchTx.commit`'s
  stop arm takes only `stopPay γ`, `:37`): in crash mode it still commits the pending writes (`S ≠ Dn` possible), so
  `KB` must move and needs `CV S`. The holder has `W`: `CommitAndStop` takes the lock and hands `W ∗ Pk` out after
  the stop (`bDBOutM`, `bk/InvBackend.lean:1968`; `batchTxBuffered__CommitAndStop.lean:36-39`). So lend `W` at the
  stop too (`if stop then W else …`, returned in the stop post where `bDBOutM` takes it), and build `obsIn S` from it,
  `Pk` (already lent) and `batchLockedW`'s shares at `st.S`. When `S = Dn` no `CV` is needed (the `if` keeps `KB`).
- **Where the law lives:** `KB` is fixed in `BMode.crash` before `γ` exists (`New` allocates `γ`;
  `bk/newBackend.lean:546`), but `CV` mentions `γ P W Pk`. Put `hKB : ∀ γ, kbStep.law KB (obsIn γ P W Pk)` in
  `BMode.crash` with `P W Pk` as `BMode` parameters (they are `New`'s spec inputs), replacing `kbStepK`
  (`InvBackend.lean:1912`). T10 must prove it for every `γ`: the server's image of `S` has to come from `W` and
  `viewAtD γ …` for an arbitrary `γ`, which is the second thing K-11 checks first.

**4. The split** (one agent each; estimates in Lean lines, new or changed).
- **K-8** `Tx.Commit` NC (~250-400): ledger entry; `Spec/go_etcd_io/bbolt/{Tx__Commit,Api}.lean` (`ncAU`, flag `nc`);
  `B/Commit/{Fire,Step}.lean` (token into `au_commit_fire`, `cpFired_intro`/`_land`, `cp_fire_crash`, `Hstep`),
  `B/Tx__writeMeta.lean` (`commitStep`'s two updates `|NC=>`; `wp_ncfupd` at `:236`, `:287`, `:380`),
  `B/Tx__Commit_err.lean`, `B/Tx__Commit.lean`, `commitAU`'s users (`Inv/State.lean:284`, `Commit/TailMeta.lean:149`),
  the plain callers at `nc = false` (`bk/batchTx__commit.lean`, `bk/CrashLaws.lean`). Build bbolt + backend.
- **K-9** `DB.Begin` and `DB.Close.specC` NC (~150-250): `Spec/go_etcd_io/bbolt/{DB__Begin,DB__Close}.lean`;
  `B/Txn/Begin.lean` (`au_read_fire`), `B/DB__beginTx.lean:199`, `B/DB__Begin{,_err}.lean`; `B/DB__Close.lean`
  (`closeCommit`, `closeCommit_au`, `HQ` at `:552`), `B/Inv/{AuMask,BFileCrash}.lean`, `B/Open/Commit.lean`;
  callers at `false` (`bk/backend__Snapshot.lean`, `bk/FileDur.lean`).
- **K-10** backend `cmtInvKc` (~200-300): `bk/InvBackend.lean` (`BMode.crash` with `γt`; `cmtInvKc`), the four NC
  openers (`bk/CommitK.lean`, `bk/backend__Snapshot.lean:179`, `bk/backend__Close.lean:101`) at `nc = true`, the two
  ghost openers via `wp_ncfupd` (`bk/batchTx__commit.lean:369`, `bk/backend__Snapshot.lean:334`), `NewAlloc`'s
  allocation, `KeepB` naming `cmtInvKc` (`…/dist/crash/BackendKeep.lean`).
- **K-11** `CV` and `kbStep.law` (~250-450): first the two risks of §3 (a half-day probe; stop if either fails);
  then `BMode.crash`'s `hKB` over `obsIn`, `armStepK` in `Spec/…/backend/batchTx__commit.lean` and its 9 producers,
  the stop's `W` through `batchTxBuffered.{commit,unsafeCommit,CommitAndStop}`, and T10's proof of
  `kbStep.law srvKB (obsIn …)` (`…/dist/crash/BackendImage.lean`, `BackendKeep.lean`).
- Order: K-8 and K-9 in parallel (both bbolt, disjoint files except `Api.lean`); K-11's probe can run beside them;
  K-10 after K-8/K-9; K-11's threading after K-10. Total ~850-1400 lines.

## K-8 (2026-12-03, agent K-8 of etcd-grove-03): STOPPED before Lean: a ninth opener, the page pool's lease (`au_excl_bq`)

**START HERE.** No Lean edited, no ledger entry yet (the spec change it records is unchanged; add it with the edit).
K-7 §1's "no path opens an update and aborts" is **false**: `Tx.Commit_err` lends its carrier `P` to `spill` and
`commitFreelist` as the page pool's lease, `poolR B.bq N P := P ∗ □ (∀ q, P ∗ ghostVar B.bq q () ={⊤ \ ↑N}=∗ False)`
(`B/Inv/Bolt.lean:69`), built by `poolR_of_au` (`B/Commit/PoolR.lean:52`, used at `B/Tx__Commit_err.lean:478` from
`hPK`, `:243`) from `au_excl_bq` (`PoolR.lean:24`), which **opens the update** (`aupd_aacc`) and refutes a second
share of `B.bq`, never committing. With `nc = true` the carrier gives only `notCrashed -∗ AU`, and a plain
`={⊤ \ ↑N}=∗ False` has no token: `poolR_of_au` is unprovable for `nc = true`.

**Where the exclusion is used** (all in `Open`'s page-pool protocol, `B/Open/PoolNew.lean`): stored in a borrow's
slot (`dpSlot0`, `:97-101`), applied by `dp_borrow` (`:162`, `:212`: a lender against `Open`'s whole token, state 1),
`dp_collect` (`:293`, `:321`) inside `dp_lock` (`:361`). Callers: `dp_borrow` at `B/Open.lean:1057` and `:1749` (the
pool's `New` closure, WP level after `wp_auto`, before a load: `wp_ncfupd` fits); `dp_lock` via `open_lock`
(`Open.lean:204`), whose post is an atomic-step accessor `|={⊤,⊤ \ ↑(dpN N)}=> ▷ |={…,⊤}=> …` around `open_step`
(would need `wp_atomic_nc`, Perennial `NotCrashed.lean:172`, at `open_step`'s users).

**Options** (recommendation: (a)).
- (a) `poolR`'s exclusion an NC update, `□ (∀ q, P ∗ ghostVar γ q () -∗ |NC={⊤ \ ↑N}=> False)`: `poolR_of_au` takes
  `P ⊢ ncAU nc (…) Q` (`cases nc`; `false` via `ncfupd_of_fupd`); `dpSlot0`, `dp_borrow`, `dp_collect`, `dp_lock` take
  `notCrashed` and give it back; `open_lock`'s accessor becomes `|NC={⊤, ⊤ \ ↑(dpN N)}=>` and `open_step`'s site uses
  `wp_atomic_nc`; the two `dp_borrow` sites `wp_ncfupd`. `poolR`'s other users (`Spill/*`, `Mmap/*`, `Tx__allocate`,
  `Bucket__spill` specs) only pass it along: unchanged. Estimate +60-120 lines in `Inv/Bolt`, `Commit/PoolR`,
  `Open/PoolNew`, `Open.lean` (all internal; `Open.spec` unchanged), on top of K-7's ~250-400.
- (b) Lend a different lease for `nc = true`: none found; the writer holds no resource exclusive with a share of
  `B.bq` but the update itself.

**The rest of K-7's K-8 design checked in Lean text, sound:** fire points `cpFired_intro`/`cpFired_land`/
`cp_fire_crash` (`B/Commit/Step.lean:93/115/145`), run from `Hstep` and the landing inside `commitStep`
(`B/Tx__writeMeta.lean:71`) whose two inner `={⊤}=∗` become `|NC={⊤}=>`; at `Tx__writeMeta.lean:236/287/380`
`iapply wp_ncfupd _ _ rfl; iintro Hnc; imod Hk… $$ … Hnc with ⟨Hnc, …⟩; imodintro; iframe Hnc`. Planned forms:
`ncAU (nc) (A : IProp GF → IProp GF) (Q) := match nc with | true => notCrashed -∗ A (notCrashed ∗ Q) | false => A Q`
(abbrev, in `Spec/go_etcd_io/bbolt/Api.lean`; `Step.commitAU K N' Db Dn` is already the function `A`); `nc` the first
explicit binder of `Tx.Commit.spec` and `Tx.Commit_err.spec` (callers `h false tx …`: `bk/batchTx__commit.lean:133,
196, 321`, `B/Tx__Commit.lean`; `Open.lean:370/2045`'s `hCommit` is unused there); `au_commit_fire_nc` beside
`au_commit_fire` (`cases nc`; `true` instantiates `Q := notCrashed ∗ Q`); `cp_fire_crash`'s `X := notCrashed ∗ cpFired …`
in `bMeta_commit`; `Commit_err.lean:996`'s `hA` from `hP` by `cases nc` (both arms the existing rewrite).

## K-8b (2026-12-03, agent K-8b of etcd-grove-03): (a) done; the `Tx.Commit` `nc` change not started

**START HERE.** NOT COMMITTED: (a) is in the patch `/shared/tmp/p4/k-8b-wip.patch` (apply on `d94001b4cd`). `Inv/Bolt`,
`Commit/PoolR`, `Open/PoolNew` check green (`lean-check -a`); `Open.lean` has one error: the `open_step` macro fails at
`Open.lean:1834` ("tacticOpen_step has not been implemented", i.e. a tactic inside it fails: likely the
`iapply (wp_step_ncfupd (E2 := ⊤ \ ↑(dpN N)) _ _ _ rfl CoPset.subseteq_top) $$ [$Hlk]` line; debug it by inlining the
macro's steps at 1834 and `--goal`). The patch: `poolR`'s exclusion is `□ (∀ q, P ∗ ghostVar γ q () -∗ |NC={⊤ \ ↑N}=> False)`
(`B/Inv/Bolt.lean`); `dpSlot0`, `dp_borrow` (post `|NC={⊤}=>`), `dp_collect` (`|NC={⊤ \ ↑(dpN N)}=>`), `dp_lock`
(`|={⊤, ⊤ \ ↑(dpN N)}=> ▷ |NC={⊤ \ ↑(dpN N), ⊤}=>`) in `B/Open/PoolNew.lean`; `open_lock`'s accessor the same; the
two `dp_borrow` sites in `B/Open.lean` take the token by `wp_ncfupd`. `poolR_of_au` still takes `P ⊢ AU …` (the
`nc = false` form, via `ncfupd_of_fupd`); its `nc` split comes with `ncAU`. `Open.spec` unchanged.

**Form decided (differs from the plan):** `wp_atomic_nc` does not fit `open_step`: its step is the first step of a
`GoInstruction (GoLoad …)` application, not atomic, and `wp_atomic_nc` gives the token only before the step, while
`dp_collect` needs it after (the leases are under the invariant's later). Later credits cannot strip that later
either (bbolt is generic in `hlc`). So `PoolNew.lean` proves **`wp_step_ncfupd`**: `wp_step_fupd` whose closing update
is `|NC={E2,E1}=>` (the state interpretation after the step owns `notCrashed`; proof by unfolding `wp.pre` once, as
`wp_atomic_nc`'s). A general Perennial fact: recorded in `notes/perennial-changes.md` (belongs beside
`wp_atomic_nc` in `NotCrashed.lean`); `open_step` applies it in place of `wp_step_fupd`.

**Next (K-8's plan, unchanged):** ledger entry in `notes/specs-only/ledger.md` first (2026-12-03, `Tx.Commit.spec`,
`nc` flag, approved by etcd-grove-03); `ncAU` abbrev in `Spec/go_etcd_io/bbolt/Api.lean`; `nc` the first explicit
binder of `Tx.Commit.spec`/`Tx.Commit_err.spec` (the error post's returned AU becomes `ncAU nc` too); `poolR_of_au`
takes `P ⊢ ncAU nc …` (`cases nc`; `true`: `iintro`, `Hnc` from the refutation's token); `commitStep`'s inner updates
`|NC={⊤}=>` with `wp_ncfupd` at `Tx__writeMeta.lean:236,287,380`; callers `bk/batchTx__commit.lean:133,196,321`,
`B/Tx__Commit.lean` pass `false`.

## K-8c (2026-12-03, agent K-8c of etcd-grove-03): (a) fixed; `nc` started (ledger entry only)

**START HERE.** (a): `Open.lean`'s `open_step` failure was `wp_step_ncfupd`'s premise shape: stated as
`A ∗ WP ⊢ WP`, `iapply … $$ [$Hlk]` handed the whole context to the first premise. Now curried
(`A ⊢ WP … -∗ WP …`, `B/Open/PoolNew.lean`) and the macro passes `$$ Hlk` as before. `Inv/Bolt`, `Commit/PoolR`,
`Open/PoolNew`, `Open` check green (`lean-check -a`); the bbolt leaves build is in `/shared/tmp/p4/k8c-build1.log`.
NOT COMMITTED: that build passed (build 20261203-063806-899877, the 4 bbolt leaves) and tier-check is ok, but
`etc/tcb-report.py --check` needs a full build (refused: `Spec.go_etcd_io.bbolt.ApiIno`'s importers out of date);
everything is in `/shared/tmp/p4/k-8c-wip.patch` (apply on `d94001b4cd`). First step: full build, TCB `--check`
(370/0/89), commit (a).
(2): the ledger entry is in `notes/specs-only/ledger.md` (2026-12-03). The spec edits (`ncAU` in
`Spec/go_etcd_io/bbolt/Api.lean`, `nc` binder and both AUs of `Tx.Commit.spec`) are drafted in
`/shared/tmp/p4/k8c-step2.patch`, NOT applied (taken out so the (a) build did not see them).
**Next:** apply `k8c-step2.patch`; then K-8b's "Next" list unchanged: `Tx.Commit_err.spec`'s `hP` to
`P ⊢ ncAU nc (commitAU-shape) Q`; `poolR_of_au` `cases nc`; `au_commit_fire_nc` (`B/Commit/Fire.lean`);
`cpFired_intro`/`cpFired_land`/`cp_fire_crash` (`B/Commit/Step.lean:93/120/145`, their `hA` and `Step.lean:224`,
`TailMeta.lean:149`) take `notCrashed` and give it back; `commitStep`'s two inner `={⊤}=∗` to `|NC={⊤}=>`, with
`wp_ncfupd` at `Tx__writeMeta.lean:236/287/380`; `Commit_err.lean:996`'s `hA` by `cases nc`; callers pass `false`
(`bk/batchTx__commit.lean:133,196,321`, `B/Tx__Commit.lean`, `Open.lean`'s internal `Commit`).

## K-8d (2026-12-03, agent K-8d of etcd-grove-03): (a) committed; `Tx.Commit`'s `nc` done

**START HERE.** (a) committed (`05f7af1f53`, full build 20261203-064204-904896, TCB 370/0/89).
The `nc` strengthening (approved: the exported `Tx.wp_Commit` takes the stronger statement) is in:
- `Spec/go_etcd_io/bbolt/Api.lean`: `ncAU nc A Q` (`false`: `A Q`; `true`: `notCrashed -∗ A (notCrashed ∗ Q)`);
  `Tx.Commit.spec` takes `nc : Bool` (first binder after the instances), its update and its error
  branch's returned update are `ncAU nc (fun Q' => AU … COMM Q') Q` (ledger 2026-12-03).
- `Tx.Commit_err.spec` (internal): `nc` binder, `hP : P ⊢ ncAU nc (…) Q`.
- `Commit/Fire.lean`: `au_commit_fire_nc` (the fire as `|NC={E}=>`); `Commit/PoolR.lean`: `poolR_of_au nc`
  (`cases nc`, the `true` side opens with the NC update's `notCrashed`).
- `Commit/Step.lean`: `ncAU_commitAU` (unfolding helper); `cpFired_intro`, `cpFired_land` now `|NC={⊤}=>`;
  `cp_fire_crash` takes `notCrashed` and returns it in `bMeta_commit`'s `X`; `commitStep_commit`,
  `cm_meta_step` (`TailMeta`) take `{nc}` and `hA : A ⊢ ncAU nc (commitAU …) Q`.
- `Tx__writeMeta.lean`: `commitStep`'s two inner updates are `|NC={⊤}=>`; `wp_ncfupd` at its three
  eliminations (the commit point, the two landings).
- Callers: `Tx__Commit.lean` passes `nc`; the backend (`batchTx__commit.lean`, 4 sites) passes `false`
  (`bbolt.ncAU` added to its `try simp only` there). `Open`'s `hCommit` is unused (type changed only).
Verified: full build 20261203-072232-1155746, TCB `--check` 370/0/89, tier ok.
Forms decided: `nc` implicit (`{nc}`) on the internal lemmas, inferred from `hA`.
**Next (K-9, per K-7's split):** the backend's crash-mode commit passes `nc = true` with the update
from `cmtInvKc` (`cmtK_commitAU` to an NC form); then `DB.Begin`, `DB.Close.specC` the same way.
`SpecPlan/Spec/go_etcd_io/bbolt/Tx__Commit.lean` has no `nc` yet (convergence: ledger entry's
proposed change).

## K-9 (2026-12-03, agent K-9 of etcd-grove-03): `DB.Begin` and `DB.Close.specC` take `nc`

**START HERE.** The `nc` strengthening of K-7's split item K-9 (approved: the exported `DB.wp_Begin`,
`DB.wp_CloseC` take the stronger statements; ledger 2026-12-03, two entries):
- `Spec/go_etcd_io/bbolt/Api.lean`: `ncAUd nc A Q` (`ncAU` for a family `Q : α → IProp`; `true`:
  `notCrashed -∗ A (fun a => notCrashed ∗ Q a)`). `DB.Begin.spec`, and the internal `DB.Begin_err.spec`,
  `DB.beginTx.spec`, take `nc : Bool` (first binder after the instances); the read update, and the
  error post's returned one, are `ncAUd nc (fun Q' => AU … COMM Q' D) Q`.
- `Txn/Begin.lean`: `au_read_fire_nc` (`|NC={⊤}=>`); `DB__beginTx.lean`: `wp_ncfupd` at the fire point
  (after `meta_return`, before the next step). The error returns give the update back unopened.
- `DB.Close.specC`: `nc : Bool`, update `ncAU nc (fun Q' => AU … COMM Q') Q`. `DB__Close.lean`:
  `closeCommit0` (the old commit point), `closeCommit := notCrashed -∗ closeCommit0 (notCrashed ∗ Q)`;
  `closeCommit_plain` frames the token; `closeCommit_au nc` (`cases nc`); `HQ : |NC={⊤}=> Q`, run by
  `wp_ncfupd` before `Mutex.Unlock` (a step, confirmed: no `wp_ncfupd_post` needed).
- Callers pass `false`: the backend's `unsafeBegin` (2), `Snapshot` (2, `bbolt.ncAUd` in the `simp only`),
  `Close` (1).
- SpecPlan: `SpecPlan/Spec/go_etcd_io/bbolt/Api.lean` gets `ncAU`/`ncAUd`; `commitAU nc` (both nested
  updates through `ncAUd`); `Tx.Commit.spec`, `Tx.commitFreelist.spec`, `DB.Begin.spec` take `nc`;
  `Open`, `DB.Update` pass `false`; `boltState_commit_au.spec` `∀ nc`. SpecPlan's `DB.Close` has no update.
  `etc/specs-build.sh --dir SpecPlan/Spec/go_etcd_io/bbolt` OK (149 modules).
Verified: full build 20261203-081349-1543926, TCB `--check` 370/0/89, tier ok.
Forms decided: `ncAUd` (a second abbrev, vocabulary, not a spec); `closeCommit0` split; SpecPlan's
`commitAU`'s inner commit through a triple `(synced, failed, brk)` (the `false` instance is the old one up to beta).
**Next (per K-7's split):** the backend's crash arms pass `nc = true` (`cmtK_commitAU`, `cmtK_stopAU`,
Snapshot's and Close's openers of `cmtInvK`), refuting `crashed` with the token they now receive.

## K-10 (2026-12-03, agent K-10 of etcd-grove-03): the backend's crash mode runs with `cmtInvKc`; `KeepB` names it

**START HERE.** K-7's split item K-10, done (`bk/` = `Proof/go_etcd_io/etcd/server/v3/storage/backend/`):
- `bk/InvBackend.lean`: `BMode.crash i0 KB γt hlc_eq hKBt hKB` (new field `γt`, the crashed side's token name, chosen
  by whoever builds the mode: the caller of `New`); `cmtInvKc γ P W Pk i0 KB γt := inv cmtN (cmtBodyK … ∨ (crashed ∗
  token γt))` replaces `cmtInvK` (removed); `cmtInvM`'s crash arm is it. `New.spec`'s crash post (`newPostKM`,
  `InvNew.lean`) and `storage`'s (`InvOpen.lean`) state `cmtInvKc … γt`.
- The four openers inside bbolt's updates take the token as the update's argument and return it in `COMM`
  (`notCrashed_or_crashed` right after `iinv`): `CommitK.cmtK_commitAU`/`cmtK_stopAU` (`⊢ notCrashed -∗ AU … COMM
  notCrashed ∗ …`), fed to `Tx.Commit` at `nc = true` (`batchTx__commit.lean`'s crash arm); Snapshot's
  `snapGlue_DBBeginK` (`DB.Begin`, `nc = true`); Close's `kvGlue_DB__CloseK` (`DB.Close.specC`, `nc = true`).
- The two ghost openers are `|NC={⊤}=>`: `cmtK_arm_noop`/`cmt_arm_noopM` (plain arm `ncfupd_of_fupd`), run by
  `wp_ncfupd _ _ rfl` in `batchTx.commit.wp_proof`; `reg_registerK`/`reg_registerM`, run by `wp_ncfupd` in
  `Snapshot.wp_proof`. `NewAlloc.cmt_alloc_crash` (takes `γt`) allocates `cmtInvKc` on the content side.
- `crash/BackendKeep.lean`: `KeepB L k := ∃ γ P W Pk γt, ⌜γ.db = k.γb⌝ ∗ cmtInvKc γ P W Pk k.i0 (srvKB k) γt ∗ token
  γt ∗ srvDbName k` (the same proposition as before, by name).
- Plain mode unchanged (`cmtInv`, bbolt at `nc = false`). No spec of an exported result changed in meaning.
Verified: leaf build 20261203-084802-1681190 (backend + storage); full build 20261203-084851-1681988, TCB `--check` 370/0/89, tier ok.
Forms decided: `γt` a field of `BMode.crash` (not allocated by `New`: the keep must name it before `New` runs, and
`New` closes the invariant on its content side, needing no token); `cmtInvK` removed rather than kept unused.
**Next:** K-11 (`CV`/`kbStep.law`, K-7 §3: probe its two risks first). Whoever builds `BMode.crash` at `srvKB`
(`hNS`) allocates `token γt` and keeps it in `KeepB`.

## K-11 (2026-12-03, agent K-11 of etcd-grove-03): STOPPED after the probe: both risks fail as stated

**START HERE.** Probe only, no Lean changed. `bk/` = `Proof/go_etcd_io/etcd/server/v3/storage/backend/`.
**Producers of `armStep`: 2, not 9** (consumers 4: `batchTx__commit.lean:121,266,320,369` via `CommitK`'s two):
`batchTxBuffered__unsafeCommit.lean:243-260`, one `cases win` with the ordinary commit (`armStep_of_obsIn` over
`obsIn_of_lock`) and the `Unlock` window's commit (`RegWindow.armStep_win`). The proof is mode-generic, so both run
in crash mode, and a window commit writes the buffered data (`S ≠ Dn` possible: `KB` must move).

**(a) "using `F` twice": holds for the ordinary commit, FAILS for the window commit.**
- Ordinary: `F = W ∗ rtCm ∗ cacheInv ∗ Pk ∗ viewQ ¼ (vData…) Lb ∗ thinV ∗ trkSide ∗ fkHalf`. `obsIn_of_lock` is
  lossy (drops a component of `trkSide`/`fkHalf`, hides `Lb` and `X` under `obsIn`'s `∃`), but `F ⊢ obsIn S ∗
  (obsIn S -∗ F)` should be provable with the dropped parts kept aside: the returned `obsIn`'s `ghostVar γ.view ¼ L''`
  agrees with `rtCm`'s readers' quarter, which also fixes `Lb` (frac agreement), and `X` by `dlVd`. Not built (~60
  lines; check `rbSide_rbOwn` is invertible).
- Window: `W` exists only as the `Unlock` caller's wand `bView γ 1 L' -∗ W ∗ Qw`, the clients' half being deposited
  in `cacheInv` at the window's view `vd0 ≠ L'`. `obsIn_win` builds `obsIn` by `view_upd3` (three fractions to `L'`)
  and applying that wand, a *hypothetical* update (`RegWindow.lean` header): its effects are dropped because
  `regs_arm`'s conclusion is pure (`entry_arm` → `obsWand_apply_later`: `⌜obsAt⌝`). After it the clients' half is
  consumed by the wand and the deposit moved, so no `obsIn S ==∗ F` exists. `kbStep.law` returns `KB …` (non-pure):
  the hypothetical trick cannot carry it, and `srvKB`'s needs at `S` (`□ bkImgAny S`: `srvRLogLb`, `confAt`,
  `confRowW`, persistent but not pure; the counter/floor bounds against `metaIdxOf S`) are not pure either.

**(b) "every `γ`": FAILS.** The server opens its backend with `W := fun _ => mvcc.api.mvccW gx` (constant in `γ`;
`etcdserver/bootstrapBackend.lean:247`, `mvccW gx = lateW gx`, a late registration made by the store over the real
`γB`) and `Pk := fun γB => batchLockInv (γ0.withPh (futPhys π0 γB)) (metaTMR cl (futPhys π0 γB) γB P)`. For an
arbitrary `γ`, `Pk γ ∗ obsIn γ … S` gives only the meta rows (`metaTMR`'s `hkOwn γ (hkData P S')` agrees with
`obsIn`'s: stored index, term, `srvCIPair`); the `Key` bucket's `mvccImage` of `kvModel … A`, `srvRLogLb`, `confAt`,
`confRowW`, `imageRestAt` would have to come from `W`, which says nothing about `γ`'s view. So `∀ γ, kbStep.law srvKB
(obsIn γ P (W γ) (Pk γ))` is false-in-Lean as designed (no agreement between `γ` and the store's `γB`). Even at the
real `γB` it needs a law that does not exist: mvcc's `mvccImage_commit.law` (proposed, sealed API; `lateW`'s content
↔ the lock's view's `Key` bucket) and the apply side's link of mvcc's state to the committed prefix `A`.

**Proposed alternative (for etcd-grove-03).**
1. *The law as a resource made at `γ`'s allocation*, not a meta-level `∀ γ`: `BMode.crash` carries `KB` and `New`'s crash
   pre extends the fresh-names update (`Spec/…/backend/New.lean:53`, `∀ γ, hkOwn ∗ bFresh ={⊤}=∗ W γ ∗ Pk γ ∗ K γ`)
   with `∗ □ kbStepI γ` (an Iris form of `kbStep.law KB (CV γ)`), kept in `cmtInvKc`. The server proves it where it
   knows `γ = γB`, after the store's registration exists (or with `W γ` changed to name `γ`).
2. *A persistent certificate instead of `CV`*: `kbStep.law KB IC := ∀ Dl Dn S, ⊢ KB Dl Dn -∗ □ IC S ==∗ KB (if S = Dn
   then Dl else Dn) S` with `IC S` persistent (the server's `bkImgAny S` plus the meta index). The ordinary commit gets
   `□ IC S` from `F` (by (a)'s exact split, or by a client law `obsIn γ … S ==∗ obsIn γ … S ∗ □ IC S`); the window
   commit cannot, so the `Unlock` caller deposits `□ IC (sData P L')` when it opens the window (it holds `W` and the
   clients' half at `L'` for real then), carried in `rtCm`'s window state to the commit point. Cost: `Unlock`'s
   crash-mode pre and `cacheInv`'s window (the window protocol changes; today it is untouched by design).
   Recommended: 1 + 2 together (2 removes the window obstacle, 1 the `∀ γ` one); both need mvcc's image law for T10.
Hard stop reached: a design step false in Lean (K-7 §3's `∀ γ` law over `obsIn`, and `armStepK` at the window).

## K-12 (2026-12-03, agent K-12 of etcd-grove-03): STOPPED before Lean: the decided form changes `OpenBackend`'s axiom

**START HERE.** No Lean changed. `bk/` = `Proof/go_etcd_io/etcd/server/v3/storage/backend/`.
**Finding (trust base).** `storage.OpenBackend.wp_proof` (`Proof/…/storage/OpenBackend.lean:71`) is an axiom generic in the
backend's mode (`notes/axiom-review/openbackend-crash.md`): pre `newFileM … md ∗ openPre … W Pk K` (`InvOpen.lean:113`,
the fresh-names update `∀ γ, hkOwn ∗ bFresh ={⊤}=∗ W γ ∗ Pk γ ∗ K γ`, mode-free), post `newOutM`'s `cmtInvKc`. Its
argument is "`New`'s proved post passed through the goroutine". If `New.spec`'s update yields `□ kbStepI γ` (decision 1)
and `cmtInvKc` keeps it, the axiom, text unchanged, gives `cmtInvKc` holding a step law the caller never supplied:
**unsound** in crash mode (a persistent bogus `KB` update inside the invariant). Dropping `hKB` from `BMode` alone has the
same effect. So decision 1 needs the axiom's pre to carry the law too, a trust-base change: hard stop.
**Two forms (recommendation: A for the step law, B only for the `obsIn → IC` law).**
- A. The step law in `newFileM`'s crash case (`InvNew.lean:197`, `… ∗ KB D D ∗ kbStepI KB IC`), with `IC : Data → IProp GF`
  a field of `BMode.crash` (so `Unlock`'s crash pre can name `□ IC (sData P L')`). γ-free: the law with an explicit
  certificate needs no γ (K-11 (b) failed because `obsIn γ` carried the image; `IC` carries it now). The axiom's text is
  unchanged, its meaning changes soundly (its caller supplies the law; review note to extend). Plain callers untouched.
- B. The ordinary commit's `□ IC S` from `F` needs a γ-dependent client law (`obsIn γ P (W γ) (Pk γ) S ==∗ obsIn … ∗ □ IC S`,
  false for every γ as K-11 (b)), so it must come from the fresh-names update: `New.spec`'s and `openPre`'s update gain
  `∗ kbIcM md γ` (plain: `emp`); `openPre` takes `md`: **the axiom's text changes** (and every `openPre` user:
  `bootstrapBackend.lean:246`, `OpenSnapshotBackend.lean:121`, `OpenBackendPlain`, `openPre_keep`). Plus K-11's unbuilt
  exact split `F ⊢ obsIn S ∗ (obsIn S -∗ F)` (`RegLemmas.lean:126`; `rbSide_rbOwn` drops `rbSide`'s other parts: not
  invertible as is, needs a keep-variant).
**Sites for (1) (sized):** `InvBackend.lean:1913-1951` (`kbStepK`, `BMode`, `cmtBodyK`/`cmtInvKc`), `InvNew.lean:197-209`,
`InvOpen.lean:145`, `NewAlloc.lean:563` (`cmt_alloc_crash`), `newBackend.lean:397,542-553` (`kvGlue_OpenC` takes `hKB`),
`CommitK.lean:43,114,195,263` (the two consumers), `batchTx__commit.lean:303,360`, `backend__Close.lean:235`,
`RegSnap.lean:199`, `backend__Snapshot.lean:276`. No server site builds `BMode.crash` (nothing to pass up).
Asks for etcd-grove-03: approve A (axiom meaning, text unchanged) for (1) and the step law of (2); decide B (axiom text) or
another source of the ordinary commit's `IC` (e.g. the batch lock's free state carrying `□ IC` deposited at every `Unlock`).

## M-1 (2026-12-03, agent M-1 of etcd-grove-03): lean merged, NOT built, NOT committed (context stop)

START HERE. The worktree `/shared/etcd-grove-p4` has a merge IN PROGRESS: `git merge FETCH_HEAD` of lean `850f988ebb`
into `etcd-crash-p4/2026-12-02` @ `3567ead496`. Every conflict is resolved and staged (`git diff --name-only
--diff-filter=U` empty); nothing is committed. The same state as a patch against lean: `/shared/tmp/p4/m-1-wip.patch`
(`git diff --cached MERGE_HEAD`). Env: `.lake/package-overrides.json` = manifest-3d7a; `.lake/packages` the real dir
of symlinks (unchanged). `.lake/build` NOT seeded (`/shared` had 61 GB free, under the brief's 120 GB): the full build
starts from the old 9e7b-pin build.

Conflicts and resolutions:
- `storage/OpenBackend.lean`: lean's proof (`storage.OpenBackend.wp_proof` a theorem) taken whole; its crash post is
  `openOutM` (InvOpen), which merged cleanly with our `cmtInvKc … γt`.
- `storage/backend/InvNew.lean` `newOutM`: lean's plain case (`⌜noFsync = false⌝ -∗ dbOpts γ.db`, and its new
  `noFsync` argument) plus our crash case (`.crash i0 KB γt _ _ _ => cmtInvKc … γt ∗ Qc`); docstrings merged.
- `etcdserver/BootFsLaws.lean`: our `a.R` (area record) plus lean's `hTn` moved out of the call into
  `ileft; ipureintro; exact hTn`.
- `etcdserver/CrashInterim.lean`: lean's header line (the law is gone).
- `dist/server/MainLogger.lean`: our side (the run through `MainLogger.wp_runC`) plus lean's three edits re-applied:
  `wp_proxyEnvSet $$ [$Ptl]` (`isPkgInit internal.testlog`), `bootCfgOk_of … rfl rfl`,
  `openMmapOk_of_quota_zero _ rfl rfl`. The same three applied in our-only files `server/MainLoggerRun.lean`
  (proxyEnvSet) and `crash/MemberCrashBoot.lean` (bootCfgOk_of, openMmapOk, twice each).
- `notes/status-history.md`: lean's text whole plus our 36 new lines appended (the driver had reordered lean's lines).
  `notes/STATUS.md`: the driver kept OUR ten entries and dropped lean's twelve from the line. To fix: write the
  M-1 entry to `/shared/tmp/p4/m1-entry.txt` and run `python3 /shared/tmp/p4/status-fix.py` (M-1 + lean's 9 newest
  on the line, the rest to history's end), then check `wc -l` of history ≥ lean's.

Hypothesis change (policy): `bootstrapCrashContract.law` deleted on lean, so `hCrashC` in `member_crash_boot`,
`clusterStartDCC` and `etcdBootCOff_holds` is now `∀ L, ∀ [MemStorReg], bootstrap.specCrashContract (dist instance)`
(the linking module can pass the server Link's `wp_bootstrapCrashContract`). Its use in `MemberCrashBoot` builds
`hCCi` before `iapply wpNS2` (after `generalize hcfgv`): the new premises `γ.vs = bootGo.ps U token`, `id = bootGo.id
cfg U`, `idRaftOk` come from `Hbgo.go` (`BootGoD`, as the first start's `bootPremiseDist_of_specDist`) at the URLs
`Hurls`, `[ReceiptBoundLe _ (2^60)]` by `haveI`, `isPkgInit` from `Pesrv`. UNCHECKED: no Lean has elaborated it.
No S5 crash-contract row was needed beyond these: our proofs use the contract only through `#HbootC`.

Remaining, in order: `etc/goose.py --check`, `etc/gen-init.py --check` (started, stopped unfinished: no result);
full build `/shared/tmp/build-slot.sh etc/timed-build.py --packages=/shared/tmp/manifest-3d7a.json`; fix the first
errors (likely in `MemberCrashBoot`'s `hCCi`, and anything using `newOutM`'s new argument or `BMode.crash`'s `γt` in
lean's new files: a grep found none); `etc/tcb-report.py --check` (expect lean's baseline); `etc/tier-check.py --check`;
STATUS fix as above; commit the merge.

## M-2 (2026-12-03, agent M-2 of etcd-grove-03): merge built twice, NOT green, NOT committed (context stop)

START HERE. Same merge in progress (lean `850f988ebb` into `3567ead496`; finish at 850f988ebb even though lean
has moved on). Full state vs lean: `/shared/tmp/p4/m-2-wip.patch` (`git diff MERGE_HEAD`, staged + unstaged).
`etc/goose.py --check` and `etc/gen-init.py --check` pass (326 files). Builds 20261203-093157-1833624 and
20261203-101013-2022319 (logs `/shared/tmp/p4/m2-build.log`, `m2-build2.log`); all but the modules below build.

Fixes (unstaged; mechanical consequences of lean's Perennial pin 3d7ac3016, the process environment):
- `EtcdVerifyOff` now needs `(GF := GF)` where nothing fixes it (lean writes `⌜EtcdVerifyOff (GF := GF)⌝`):
  our spec texts in `NewServerCDist`, `NewServerDistCanonical` (2), `NewServerDistK`, `NewServerCanonical` (2),
  `NewServer.lean`'s `wp_proofGAtA_keeps` statement; and `MemberCrashBoot.lean:162`'s binder `(HEnv : EtcdVerifyOff
  (GF := etcdDistGF))` (UNCHECKED: applied after build 2).
- `GooseLocalGS` has a 7th field `goose_env` (third): every `⟨fl, lc, nh, gs, th, cr⟩` in `crash/MemberBoot`,
  `MemberCrashBoot`, `MemberFirstShare` became `⟨fl, lc, ev, nh, gs, th, cr⟩` (primed tuples `ev'`; a mixed
  tuple takes the env of its heap's generation: `⟨fl, lc', ev, nh, …⟩`). `MemberBoot` now builds.

Remaining errors (build 2), in order:
1. `MemberCrashBoot.lean:162` (`HeapGS ?m` for `HEnv`): the fix above, unchecked; the errors at 195/196 and 1072
   (`Pc i` type mismatch) are likely its cascade. Recheck, then the `hCCi` block (M-1's, never elaborated yet).
2. `Spec/.../etcdserver/NewServerCanonical.lean:357` (`NewServer.specCanon_C`): `iapply h'` fails against lean's
   `NewServer.specC` (its 32 premise intros / its precondition changed on lean: compare `specArmC` with lean's
   `NewServerCrash.lean` `specC`, e.g. its `⌜EtcdVerifyOff (GF := GF)⌝` and any new rows, and re-copy).
Then: `etc/tcb-report.py --check` (lean's baseline exactly), `etc/tier-check.py --check`, M-1/M-2 entry in
`/shared/tmp/p4/m1-entry.txt` + `python3 /shared/tmp/p4/status-fix.py` (history `wc -l` ≥ 20503, MERGE_HEAD's),
commit the merge.

## M-3 (2026-12-03, agent M-3 of etcd-grove-03): the merge finished

START HERE. The merge of lean `850f988ebb` into `etcd-crash-p4/2026-12-02` @ `3567ead496` is committed (M-1's
resolutions, M-2's fixes, the fixes below). Fixes, all consequences of lean's Perennial pin (the process environment)
or of S5:
- `crash/MemberCrashBoot.lean`: `member_crash_boot` takes `(env : GoString → GoString)` with `HEnv : env
  go!"ETCD_VERIFY" = go!""` and `Hbl : env go!"GRPC_BINARY_LOG_FILTER" = go!""` in place of `HEnv : EtcdVerifyOff`
  (which needs a heap); its conclusion is `Net.CrashBootWpGT … (serverProg d i) env (memberPcD …)`; the proof gets
  `EtcdVerifyOff` from the generation's `goose_env = env` (`etcdVerifyOff_of_env`, as `server/AdequacyMember`),
  `server.wp_initialize'` takes `Hbl`, `os.Getenv.wp_proofEnv` (retired on lean) is `os.Getenv.wp_linked`. M-1's
  `hCCi` block elaborated with no change.
- `crash/ClusterStartCC.lean`: `clusterStartDCC` drops `HEnv`; its members' boot WPs hold at every `env` with the
  two variables unset. `crash/EtcdBootCOff.lean`: the statement's `CrashBootWpGT` takes `m.2.env` (lean's
  `BootSkel` form); `BootPremises`' eighth part (`GRPC_BINARY_LOG_FILTER`) destructured; the members' envs from it.
- `Spec/.../etcdserver/NewServerCanonical.lean`: the draft `NewServer.specArmCK` re-copied from lean's
  `NewServer.specC` (S5: the eleven pure premises from `M = ∅` to the peer URLs, `#HbootG` in place of
  `#HbootC`); keep rows unchanged; `specCanon_C` intros 43 premises. The dist copies (`specArmC_distK`,
  `specC_dist`) are ours and still take `#HbootC` (unchanged).

NOT COMMITTED (context stop, coordinator's order): build 20261203-102040-2083578 green but for one module,
`crash/EtcdBootCOff.lean` (log `/shared/tmp/p4/m3-build.log`). State vs lean: `/shared/tmp/p4/m-3-wip.patch`
(`git diff MERGE_HEAD`); STATUS entry ready in `/shared/tmp/p4/m1-entry.txt` (add M-3's EtcdBootCOff fix if any).
Remaining, all in `EtcdBootCOff.lean`:
1. line 99: `proto.MarshalBootConfChange.wp_proof` now takes six callee specs: pass lean's linked
   `_root_.Perennial.EtcdGrove.proto.wp_MarshalBootConfChange` (as `server/AdequacyMember.lean:144`), `(hG := ⟨G, atCtx L⟩)`.
2. lines 147, 160: `orchBoot d Hfips j σ ρ` / `nodeBoot d Hfips n σ ρ` take `hbl : σ.env go!"GRPC_BINARY_LOG_FILTER" = go!""`
   before `ρ` (as `TopLevelRobustness.lean:136/148`): from `Hbinlog σ` with membership of `σ ∈ σs ++ σc ++ σn`
   (σ from `hσ : σc[j]? = some σ` / `σn[n]? = some σ`, `List.mem_of_getElem?`).
Then: full build, `etc/tcb-report.py --check`, `etc/tier-check.py --check`, `python3 /shared/tmp/p4/status-fix.py`,
`wc -l notes/status-history.md` ≥ 20503 and only additions vs MERGE_HEAD, `git add -A` (not build files), commit.

## M-4 (2026-12-03, agent M-4 of etcd-grove-03): the merge committed

START HERE. M-3's two remaining fixes in `crash/EtcdBootCOff.lean`: `clusterStartDCC`'s MarshalBootConfChange
callee is lean's linked `_root_.Perennial.EtcdGrove.proto.wp_MarshalBootConfChange (hG := ⟨G, atCtx L⟩)` (its
`wp_proof` now takes six callee specs); `orchBoot`/`nodeBoot` take `hbl` before `ρ`, from `Hbinlog` with
`σ ∈ σs ++ σc ++ σn` (`List.mem_of_getElem? hσ`). No statement or trust-base change. The merge is committed
(build 20261203-102248-2133064 green; `tcb-report --check` matches lean's baseline, 351 axioms, 0 sorries, 82 opaques; tier check ok); STATUS entry from `/shared/tmp/p4/m1-entry.txt`.

## K-13 (2026-12-03, agent K-13 of etcd-grove-03): STOPPED before Lean: nothing ties the producer's `IC` to the commit's

**START HERE.** No Lean changed. `bk/` = `Proof/go_etcd_io/etcd/server/v3/storage/backend/`.
**Finding (design step false in Lean).** The decided A+B puts `IC` in `BMode.crash` and has the *producers* supply
`□ IC S` (`armStepK` at `batchTxBuffered__unsafeCommit.lean:243-260`, `Unlock`'s crash pre naming `□ IC (sData P L')`).
But every backend spec sees the mode only through `isBackend`'s `∃ md, cmtInvM … md ∗ bModeTag γ md.tagOf`
(`InvBackend.lean:2011`), and two openings of it agree only on the tag `Option Ino` (`bModeTag_agree`: a discrete
`dghostVar`), never on `KB` or `IC`. Today that is harmless: `KB`/`hKB` are used only inside the commit invariant the
consumer opened. With `IC`: the producer opens its own `md` (`isBackend_cmtInvE`, line 241), `batchTx.commit` opens
another (`kvGlue_Tx__Commit_kvM`), and the `Unlock` caller (the server) holds a third (`newOutM`'s `cmtInvKc … KB γt`);
`□ IC₁ S` cannot be turned into `□ IC₂ S`. Also: the `Unlock` window caller does not hold `W` at `L'` for real (its
pre is `bView γ 1 vd ∗ (bView γ 1 (relog P vd st) -∗ W ∗ Q)`), so its `□ IC (sData P (relog P vd st))` is a server
obligation (fine, but it must name *the* backend's `IC`).
**What does work mode-internally:** the ordinary commit, if `batchTx.commit.spec` binds `md` and takes `cmtInvM … md`
(the producer passes the `md` it opened; an internal-spec premise), and `cmtInvKc` keeps B's client law
`□ (obsIn γ P W Pk S ==∗ obsIn … ∗ □ IC S)` persistently beside the `inv` (outside it: no later): the producer applies
it to K-11's split. Only the window path (and any spec whose caller must name `IC`) needs agreement.
**Options for etcd-grove-03.**
- (i) Agreement by a saved predicate: the tag's value gains a name `gic` with `savedPred gic IC` (crash mode); the
  window state in `rtCm` holds `∃ IC', savedPred gic IC' ∗ □ IC' (sData P L')` (mode-free); a WP step (the producer's,
  before calling `commit` with its `md`) strips the `▷` of `savedPred_agree`. Cost: the tag's allocation
  (`NewAlloc.lean`), `Unlock`'s crash pre (`savedPred gic IC` + the certificate), `rtCm`, the commit spec's `md`.
  Recommended.
- (ii) `isBackend` indexed by the mode (retire the `∃ md`): an API change of every backend spec (large).
- (iii) Step law taking `▷ □ IC S` (kbStepI's text changes; the server's law then strips it): avoids nothing on the
  producer side (the agreement is still needed), so no.

## K-14 (2026-12-03, agent K-14 of etcd-grove-03): no Lean; the three items are one change (context stop)

**START HERE.** No Lean changed. `bk/` = `Proof/go_etcd_io/etcd/server/v3/storage/backend/`.
**Finding (order, not design).** A, the ordinary route and the window path under (i) cannot be built as separate green
commits: the single crash-mode consumer of the step law is `cmtK_commitAU` (`bk/CommitK.lean:114`, and `cmtK_stopAU`'s
twin at `:263`, both `imod (hKB Dl D S)`), reached from `kvGlue_Tx__Commit_kvM`'s crash case (`bk/batchTx__commit.lean:303-345`)
for *both* producers: `batchTxBuffered__unsafeCommit.lean:243-260` builds `hA` for the ordinary commit
(`armStep_of_obsIn`) and for a window (`armStep_win`) and calls the same `batchTx.commit`. Once `hKB : kbStepK KB` becomes
`kbStepI KB IC` (needs `□ IC S`), the consumer needs a certificate on both paths, so A builds only with both routes.
Reordering (mine to decide): do the three as one Lean change, then build, TCB, commit once. Design step not refuted.
**Concrete forms (decided-design filling, for the next agent):**
- `bk/InvBackend.lean`: `kbStepI KB IC := iprop(□ ∀ Dl Dn S, KB Dl Dn -∗ □ IC S ==∗ KB (if S = Dn then Dl else Dn) S)`;
  `BMode.crash i0 KB IC gic γt hlc_eq hKBt` (drop `hKB`, `kbStepK`); `cmtInvKc … IC γt := □ kbStepI KB IC ∗
  □ (∀ S, obsIn γ P W Pk S ==∗ obsIn … S ∗ □ IC S) ∗ savedPredOwn gic DFrac.discard IC ∗ inv cmtN …` (laws outside the
  `inv`: no later); keep `cmtInvKc_persistent`.
- (i)'s agreement: the tag's value already carries a name, `dghostVar gt DFrac.discard (t, gk)` (`bModeTag`, `:1769`;
  `recTok`; `bk/NewAlloc.lean:674-676` allocates it): widen to `(t, gk, gic)` (`gic` = `none`-mode dummy in plain), and
  allocate `savedPredOwn gic DFrac.discard IC` there (Perennial `Ghost/SavedProp.lean`: `saved_pred_alloc*`; `RegSnap.lean`
  already uses `savedPredOwn` over `Data`). `bModeTag_agree` then yields `gic = gic'` too.
- Consumer: `cmtK_commitAU`/`cmtK_stopAU` take `□ IC S` (stop: `IC` of the stopping data, or the stop step keeps `KB`? check
  `:263`, it steps `KB` too). `kvGlue_Tx__Commit_kvM` gets the certificate from a mode input `cmtCert md F S`:
  plain `True`; crash: `(F ⊢ obsIn S ∗ (obsIn S -∗ F))` as a Lean premise (ordinary: apply the client law in
  `cmtInvKc`, K-11's exact split, a keep-variant of `rbSide_rbOwn`, `RegLemmas.lean:126`) or `□ IC S` (window).
- `batchTx.commit.spec` binds `md`, takes `cmtInvM … md ∗ bModeTag γ md.tagOf` from the producer (who opened `isBackend`).
- Window: `rtCm` gains `∃ gic IC', (tag naming gic) ∗ savedPredOwn gic DFrac.discard IC' ∗ □ IC' (sData P L')`;
  `Unlock`'s crash pre takes `savedPredOwn gic … IC ∗ □ IC (sData P L')` (the server holds `md` from `newOutM`); the
  producer strips `savedPred_agree`'s `▷` with a program step of its own before `commit`.
- Fresh-names update (ordinary route's client law): `openPre … md` and `New.spec`'s update gain `∗ kbIcM md γ` (plain
  `emp`); 19 `openPre` files (`grep -rlw openPre`), `OpenBackend.lean` (theorem) passes it through.
- Sizes: `cmtInvKc` 10 files, `newFileM` 8, `newOutM` 7, `kbStepK` 4, `armStep` 6, `obsIn` 4.
**Next:** one agent with a fresh context does the whole change (InvBackend, NewAlloc, CommitK, batchTx__commit, RegLemmas,
RegWindow, unsafeCommit, Unlock, InvNew/InvOpen/openPre users, BackendKeep/MemberCrash), then build + TCB (351/0/82).

## K-15 (2026-12-03, agent K-15 of etcd-grove-03): half done, NOT built, NOT committed (context stop)

**START HERE.** Lean WIP is uncommitted in the worktree and saved as `/shared/tmp/p4/k-15-wip.patch` (`git apply` it on
19a470fb9a if the worktree was reset). `bk/` = `Proof/go_etcd_io/etcd/server/v3/storage/backend/`. Each file below passes
`etc/lean-check.py --fast -a`; nothing downstream of them was checked; no full build.
**Done (K-14's forms):** `bk/InvBackend.lean`: tag value `(t, gk, gic)` (`bModeTag`, `recTok`), `bModeGic γ gic` +
`bModeGic_agree` + `bModeGic_savedPred_agree` (gives `▷ (IC S ≡ IC' S)`), `kbStepI KB IC` (def, persistent), `kbIcLaw γ P W
Pk IC` (`□ ∀ S, obsIn S ==∗ obsIn S ∗ □ IC S`), `BMode.crash i0 KB IC gic γt hlc_eq hKBt` (no `hKB`; `kbStepK` gone),
`cmtInvKc … i0 KB IC gic γt := kbStepI ∗ kbIcLaw ∗ bModeGic γ gic ∗ savedPredOwn gic □ IC ∗ inv cmtN …`, `certK γ P W Pk F
S IC := ⌜F ⊢ obsIn S ∗ (obsIn S -∗ F)⌝ ∨ □ IC S` with `certK_get` (law ∗ cert ∗ F ==∗ F ∗ □ IC S), `cmtCert … md` (plain
`True`, crash `certK`), `kbIcM P W Pk md γ` (plain `emp`, crash `kbIcLaw`). `bk/CommitK.lean`: `cmtK_commitAU`/`cmtK_stopAU`
take `certK … F S IC` (stop also takes and returns `F`), step `KB` by `kbStepI` after `certK_get`. `bk/batchTx__commit.lean`
+ its Spec: `batchTx.commit.spec` binds `md`, pre `cmtInvM … md ∗ bModeTag γ md.tagOf ∗ … (if stop then stopPay ∗ F else F ∗
cntLb) ∗ cmtCert … F st.S md`, stop post `… ∗ F`. `backend__Close`, `RegSnap`, `backend__Snapshot`: the new arity.
`InvNew.newFileM` crash: `… ∗ KB D D ∗ kbStepI KB IC ∗ savedPredOwn gic □ IC` (the caller allocates `gic`, as it chooses
`γt`); `newOutM`, `InvOpen.openOutM`: new arity.
**Remaining, in order:** (1) fresh-names update gains `∗ kbIcM P W Pk md γ`: `Spec/…/backend/New.lean:53`,
`Spec/…/backend/newBackend.lean:65`, `bk/newBackend.lean:184` (`wp_core`), `bk/NewAlloc.lean:618` (`backend_initG`),
`bk/NewPlain.lean:38`, `bk/AuthSplitDraft.lean:135`, `Spec/…/mvccfull/runner__openBackend.lean:40`, `InvOpen.openPre` (+`md`
param; 19 users: `grep -rlw openPre Proof Spec`). (2) `NewAlloc.backend_initG`: allocate the tag at `(md.tagOf, gkt, gicOr)`
(`gicOr` = the mode's `gic`, `gkt` in plain; add a `BMode.gicOr`), get `bModeGic γ gic`; `hmk` gets `kbIcM … md γ ∗
bModeGic γ (gicOr)` beside `cmtFresh`; `bModeTag` intro gets `%gic`. `cmt_alloc_crash` takes `IC gic`, the two persistent
pieces (via `Cs`), and the law. (3) `bk/newBackend.lean`: `kvGlue_OpenC` drops `hKB`, carries `kbStepI ∗ savedPredOwn`
through to `Cs` (pre `KB D D ∗ Z`, post `∃ gh, recInv ∗ ghostVar gh ∗ Z`); crash branch pattern `crash i0 KB IC gic γt hh
hKBt`. (4) Producer `bk/batchTxBuffered__unsafeCommit.lean:241-262` (and its stop branch): open `md` once (already at :241,
keep `#Hcmt`), pass `Hcmt Htag` and `cmtCert … md` to `hBC`. Ordinary: prove the exact split for its `F` (K-11 (a): ~60
lines; the returned `obsIn`'s `ghostVar γ.view ¼`, `rbOwn`'s `F'` and `dlsOwn`'s `X` need agreement with `rtCm`/`rbSide`'s
auth/`dlVd`: add a keep-variant of `TrackedLemmas.rbSide_rbOwn`). Window: `ReadSide.rtCm`'s window state gains `∃ gic IC',
bModeGic γ gic ∗ savedPredOwn gic □ IC' ∗ □ IC' (sData P L')` (only when `win`), `Unlock`'s crash pre supplies it, the
producer strips `bModeGic_savedPred_agree`'s `▷` with a program step before `commit`. Stop: same split as ordinary, over
the stop's frame. Plain: `cmtCert` is `True`. (5) `OpenBackend.lean` (theorem) and the `openPre` callers; `BackendKeep`/
`MemberCrash` mention `cmtInvKc` in text and at `BackendKeep.lean:112` (`cmtInvKc γ P W Pk k.i0 (srvKB k) γt`: gains `IC gic`;
a `srvIC` is needed there or it is existential). Then full build, TCB (351/0/82), tier, commit.
**Forms decided (K-15):** `bModeGic` instead of widening `bModeTag`'s index; `certK` mode-free with `cmtCert` its crash case;
the stop commit takes and returns `F` (it steps `KB` too, so it needs a certificate); `gic` chosen by the caller and its
saved predicate passed in `newFileM` (like `γt`), not allocated in `NewAlloc` (the mode, hence `gic`, is fixed before).
**Pitfall:** `imod Hl $$ %S Ho` on a boxed `□ ∀ …` (after `iunfold`) fails with "not a modality": `icases Hl with #Hl`, then
`ihave Hu := Hl $$ %S Ho; imod Hu`.

## K-16 (2026-12-03, agent K-16 of etcd-grove-03): steps 1-3 done; STOPPED at step 4: the exact split is false in Lean

**START HERE.** Lean WIP NOT committed; the whole diff against 19a470fb9a is `/shared/tmp/p4/k-16-wip.patch` (K-15's
included). `bk/` = `Proof/go_etcd_io/etcd/server/v3/storage/backend/`. No full build.
**Done (each `lean-check --fast -a`, 0 errors):** (1) the fresh-names update yields `∗ kbIcM P W Pk md γ` (`New`,
`backend.newBackend` specs; `bk/newBackend.lean` `wp_core`; `bk/NewAlloc.lean` `backend_initG`); `storage.openPre … K md`
(`InvOpen`; `openPre_keep` at `.plain`; new `storage.freshK_plain`: a mode-free update gives the plain one); `md` passed by
`storage.newBackend`/`OpenBackend` specs, `.plain` by `OpenSnapshotBackend`/`RecoverSnapshotBackend` specs and
`OpenBackendPlain`; `NewPlain`, `storage/newBackend`, `storage/OpenBackend`, `OpenBackendPlain` checked;
`bootstrapBackend`/`SnapApplyWalk` use `freshK_plain` (`SnapApplyWalk` checked; `bootstrapBackend.lean:581` given `.plain` after its check failed there, NOT rechecked). (2) `BMode.gicOr`
(`InvBackend`); `backend_initG` allocates the tag at `(md.tagOf, gkt, md.gicOr gkt)`, makes `bModeGic γ (md.gicOr gkt)`;
`hmk : ∀ γ g, γ.db = γd → Cs ∗ cmtFresh ∗ kbIcM P W Pk md γ ∗ bModeGic γ (md.gicOr g) ⊢ |={⊤}=> cmtInvM …`;
`cmt_alloc_crash … IC gic γt hKBt gh` takes `(kbStepI ∗ savedPredOwn gic □ IC) ∗ kbIcLaw ∗ bModeGic`. (3)
`kvGlue_OpenC` has no `hKB`, takes a frame `Z` (pre `KB D D ∗ Z`, post `((∃ gh, recInv ∗ ghostVar gh 1 ()) ∗ Z)`);
`newBackend.wp_proof`'s crash branch passes `Z := kbStepI KB IC ∗ savedPredOwn gic □ IC` into `Cs`.
**Not done:** step 4 (producer `bk/batchTxBuffered__unsafeCommit.lean`: does not compile against the new
`batchTx.commit.spec`), step 5's `BackendKeep.lean:112` (`cmtInvKc` gains `IC gic`), full build, TCB, tier.
**The stop (design step false in Lean).** `certK`'s left disjunct needs, for the ordinary commit's frame
`F = W ∗ rtCm ∗ cacheInv ∗ Pk ∗ viewQ ¼ (vData P (C,R)) Lb ∗ thinV ∗ trkSide γ P st' ∗ fkHalf γ P st'`,
`F ⊢ obsIn γ P W Pk st'.S ∗ (obsIn γ P W Pk st'.S -∗ F)`. The wand must rebuild `fkHalf`'s `dlsOwn γ (dlR P st'.dl)`
(half of `γ.dls`) from `obsIn`'s `∃ X, viewAtD γ P (sData P S) X ∗ dlsOwn γ X`; `viewAtD`'s `dlVd P vd L X` fixes
only X's *domain*, and the other half of `γ.dls` is the client's (`fkOwn`), not in `F`. An `obsIn` with another X of the
same domain is a valid counter-model. (The view's `L` is pinnable through `rtCm`'s quarter, the flags through
`rbSide`'s authority; X is not.) So no producer can use `kbIcLaw := □ ∀ S, obsIn S ==∗ obsIn S ∗ □ IC S`: the law may
hand back other witnesses, whatever `F` is chosen (the batch lock needs `dlsOwn` at `dlR P st'.dl` after the commit).
**Options for etcd-grove-03 (recommendation A).** A. `kbIcLaw := □ ∀ S, obsIn S -∗ □ IC S` (no update) and `certK`'s left
disjunct `⌜F ⊢ obsIn S⌝`: `certK_get` by `F ⊢ F ∧ □ IC S ⊢ F ∗ □ IC S`; the producer uses `obsIn_of_lock` (lossy, as
today); no split. Cost: the client must get its certificate from `obsIn S` without an update (persistent pieces of
`W γ`/`Pk γ` and agreements). B. A witness-preserving law over `obsIn` with `X` (and `L`) as parameters, the split at the
frame's own witnesses; more text, the client's law stronger to state. Window path (step 4) unchanged by either.

## K-17 (2026-12-03, agent K-17 of etcd-grove-03): option A applied, producer done but the window certificate; STOPPED (design)

**START HERE.** Lean WIP NOT committed (one `sorry`, so no build/commit); the whole diff against 19a470fb9a (K-15 + K-16 +
K-17) is `/shared/tmp/p4/k-17-wip.patch`. `bk/` = `Proof/go_etcd_io/etcd/server/v3/storage/backend/`. K-15/K-16 in brief:
tag value `(t, gk, gic)`, `bModeGic`, `kbStepI KB IC`, `BMode.crash i0 KB IC gic γt hlc_eq hKBt`, `cmtInvKc … IC gic γt`,
`certK`/`cmtCert`/`kbIcM`, the commit points take `certK`, `batchTx.commit.spec` binds `md` and takes `cmtInvM ∗
bModeTag ∗ cmtCert`, the fresh-names update gives `kbIcM`, `BMode.gicOr`, `kvGlue_OpenC` frame `Z`, `freshK_plain`.
**Done (each `lean-check --fast -a`, 0 errors):** (1) option A (decided by etcd-grove-03): `kbIcLaw := □ ∀ S, obsIn S -∗
□ IC S`; `certK`'s left disjunct `⌜F ⊢ obsIn S⌝`; `certK_get` by `persistent_entails_left` (`InvBackend`); `CommitK`,
`batchTx__commit` unchanged and green. (2) `bootstrapBackend` (K-16's `.plain` at :581) and `newBackend` green. (3) Producer
`bk/batchTxBuffered__unsafeCommit.lean`: the mode `md`, the frame `F` (one `obtain ⟨F, hFdef⟩`), `hFo : win = false → F ⊢
obsIn st'.S` (`obsIn_of_lock`, lossy), `hA` and `Hcert : cmtCert … F st'.S md` built once before `cases stop`, both
commits call `hBC … F md hA`. The stop now lends `W`: `unsafeCommit.spec`/`batchTxBuffered.commit.spec` pre's last item
`(if win then wand else W)` (was `if stop then emp else …`), post at a stop gives it back; `CommitAndStop` passes `HWv` and
takes it back (green); `commit`, `Commit`, `run`, `Unlock` green. (4) `BackendKeep.KeepB`: `∃ … (IC) (gic γt)` (no server
certificate yet), green. **Remaining sorry:** `unsafeCommit.lean` `Hcert`, crash mode with `win = true`.
**The stop (design, not refuted).** The window's certificate cannot come from the commit point: `armStep_win` reaches
`obsIn` only through `obsIn_win`'s *hypothetical* `view_upd3` (`F ⊢ |==> obsIn`), and `□ IC S` is not plain, so it cannot
leave a hypothetical update. K-14's "Unlock's crash pre (the server holds `md`)" is not where the window is: `Unlock`'s
window disjunct (`∃ vd, sbKept ∗ bView 1 vd ∗ Pk ∗ (bView 1 (relog vd st) -∗ W ∗ Q)`) is used by mvcc's `BackendBridge.
bt_unlock`/`bt_unlockD` (mvcc's generic batch interface, every mvcc writer; plus `UnlockBare`, `LessorApplyReal`), which
knows no mode. (K-14's `□ IC' (sData P L')` is also ill-typed: `IC : Data → IProp`; the hook may change `st'.S` in hidden
buckets, only `sData P st'.S = sData P st.S` holds, so the window certificate must be `□ ∀ S', ⌜sData P S' = sData P st.S⌝ →
IC S'`.) Options: **W1** `Unlock`'s window disjunct and `unsafeCommit`/`commit` (`if win`) take `winCert γ P st.S :=
bModeTag γ none ∨ ∃ gic IC, bModeGic γ gic ∗ savedPredOwn gic □ IC ∗ □ ∀ S', ⌜sData P S' = sData P st.S⌝ → IC S'`, the
producer strips `bModeGic_savedPred_agree`'s `▷` with a program step; cost: mvcc's batch interface gains the mode
(statement changes in mvcc). **W2** widen the client law to the window's inputs: `kbIcLaw := □ ∀ S, (obsIn S ∨ obsInW S) -∗
□ IC S` with `obsInW` the window frame's pieces (the wand `bView 1 L' -∗ W ∗ Qw` instead of `W`), `certK` left `⌜F ⊢ obsIn S ∨
obsInW S⌝`: backend-internal, no propagation now (nothing instantiates the crash mode with an `IC` yet), but the future
server must certify a window commit without `W`. Recommendation: W2 if the server's `IC` follows from `Pk` and persistent
facts, else W1.

## K-18 (2026-12-03, agent K-18 of etcd-grove-03): option W2 applied, the window certificate proved; K-15..K-18 committed

**START HERE.** The backend's step-law change (K-15..K-18) is complete and committed, no `sorry`. `bk/` =
`Proof/go_etcd_io/etcd/server/v3/storage/backend/`. In brief:
- **K-15/K-16** (tag value `(t, gk, gic)`): `bModeGic`, `kbStepI KB IC` (the step law takes an explicit certificate
  `□ IC S`), `BMode.crash i0 KB IC gic γt hlc_eq hKBt`, `cmtInvKc … IC gic γt`; `certK`/`cmtCert`/`kbIcM`; the commit
  points take `certK`; `batchTx.commit.spec` binds `md` and takes `cmtInvM ∗ bModeTag ∗ cmtCert`; the opener's
  fresh-names update gives `kbIcM` (the client law); `BMode.gicOr`, `kvGlue_OpenC`'s frame `Z`, `freshK_plain`.
- **K-17** (option A): `certK_get` derives `□ IC S` from the law and a frame `F` that entails the inputs, keeping `F`
  (`persistent_entails_left`); the producer builds `F`, `hA` and `Hcert` once before `cases stop`; a stop lends `W`
  (`unsafeCommit.spec`/`batchTxBuffered.commit.spec`'s last pre item `if win then wand else W`, given back at a stop);
  `BackendKeep.KeepB` carries `∃ IC gic γt`.
- **K-18** (option W2, decided by etcd-grove-03): `InvBackend.obsInW γ P W Pk S`, the window's inputs at `S` (`obsIn_win`'s
  inputs with the clients' half as the deposit in `cacheInv` behind `γ.cur`'s window half: `∃ st Qw k La Lb L', ⌜st.S = S
  ∧ dlsOk P st L'⌝ ∗ (bView γ 1 L' -∗ W ∗ Qw) ∗ ghostVar γ.cur ½ (k, true) ∗ cacheInv γ ∗ Pk ∗ two view quarters ∗ thinV ∗
  trkSide ∗ fkHalf`); `kbIcLaw := □ ∀ S, (obsIn S ∨ obsInW S) -∗ □ IC S`; `certK`'s left `⌜F ⊢ obsIn S ∨ obsInW S⌝`. The
  producer's window case: `hFw : win = true → F ⊢ obsInW st'.S` (from `F`'s pieces, `rtCm`'s `γ.cur` half). The commit
  point's `S` is exactly `st'.S`, so no `sData`-closure over `S'` was needed. No caller outside the backend changed.
- **Next:** the server's `IC` and its proof of `kbIcLaw` (it must certify a window commit from `obsInW`: `Pk` and
  persistent facts, without `W`, as the K-17 recommendation required for W2); nothing instantiates the crash mode
  with an `IC` yet.

## K-19 (2026-12-03, agent K-19 of etcd-grove-03): STOPPED after the survey: `cmtBodyK`'s closed side has no file, so `hB` is unprovable at `KeepB`

**START HERE.** No Lean changed (the brief's stop: "law false at `KeepB` for some run"). `bk/` =
`Proof/go_etcd_io/etcd/server/v3/storage/backend/`, `cr/` = `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/crash/`.
- **The plan for `memberBackend_law_KeepB`** (all lemmas exist, for two of the body's three sides): phase 1:
  `nameCrash_crash` on `srvDbName` at `⊤` (entry `V'.now.entry k.J db = file k.i0`, so `bbolt.DbNamed V'.now k.i0`
  with `j := k.J`); open `cmtInvKc`'s `inv cmtN`; the crashed side `crashed ∗ token γt` is refuted by `KeepB`'s
  `token γt`; take the record `dbCrashKeep γ.db k.i0 Dl Dc` and `srvKB k Dl Dc` from the body; close the invariant on
  its crashed side (`crashed` and the token); then, at `⊤` again (so no `γ.db.ns = dbNs path` fact is needed for the
  mask: `KeepB` does not carry it), `backend.dbCrash` (`bk/CrashLaws.lean`; `hQ` is the law's `BoltCrashDb` premise,
  `Dx = []`) gives `D' = Dl ∨ D' = Dc`, `bbolt.fileHoldsMDurC k.i0 D'` already at `L'`, and the crash rest at `[k.i0]`.
  Phase 2 as `memberBackend_law_KeepBc` with `D'` for `k.Dn` and without `fileHoldsMDur_crash`: `fileHoldsMDurC_dur`
  then `fileHoldsMDur_holds` (`Spec/go_etcd_io/bbolt/ApiCrash.lean`); the image from `bkPayload`'s `□ bkImgAny`
  of `Dl` or `Dc` (both held); `srvKB`'s counter and floor bounds hold at both data, so `snapRowB2` goes through
  unchanged. ~150 lines.
- **The gap**: `cmtBodyK` (`bk/InvBackend.lean:1991`) has a third side, `bStopped γ ∗ recTok γ ∗ ∃ Dl Dn, KB Dl Dn`:
  after the crash-mode `Close` took the record (`kvGlue_DB__CloseK`, `bk/backend__Close.lean:70`), the file
  `fileHoldsMDurC i0 C` goes to the closer (`bClosedM γ.db (some i0) C`, `bk/InvStop.lean:170`; the server's
  shutdown consumes it, `etcdserver/StopShutdown.lean:726`), not into the invariant. `KeepB` holds nothing that
  refutes this side (only the persistent `cmtInvKc`, `token γt`, `srvDbName`), and with the record gone nothing
  gives a file at `L'` (the crash rest yields an inode only through a crash promise or record). A run reaches it:
  a crash after the shutdown's `Close` and before the keep slot leaves `.restart true true`/`.first … true`. (Also,
  the third side's payload `∃ Dl Dn, KB Dl Dn` is not tied to `C`, which the move to `KeepBc`'s `srvKB k Dn Dn` will
  need.)
- **Ways out (for etcd-grove-03)**: (a) `Close`'s update leaves the file in the invariant: the third side becomes
  `bStopped γ ∗ recTok γ ∗ ∃ Dl Dn, fileHoldsMDurC i0 Dn ∗ KB Dl Dn` (or the `KB Dn Dn` it needs) and
  `bClosedM`'s crash arm gives the closer only `boltIno`; then `hB`'s third case is `fileHoldsMDurC_crash`
  (`bk/CrashLaws.lean`) + phase 2, and the shutdown/`KeepBc` path takes the file back out of the invariant with
  `token γt` (who holds it then: the slot, which is moving to the closed keep anyway). Changes `backend.Close`'s
  crash post (internal spec; users `StopShutdown`, `runner__shut`, `recoverSnapshot`'s old backend). (b) `Close`
  takes `token γt` and puts it into the third side (refuted by the keep's token): the slot must hand the token to
  the closer at the shutdown's `Close`, and the closer then owns the file under the closed keep. (c) restrict
  `KeepB` (e.g. a fraction of a ghost "open" flag that the third side excludes) — the same coupling as (b).
  Recommendation: (a), since the crash handler, not the closer, is where the file is needed after a crash in the
  window, and the slot's move to `KeepBc` can take it from the invariant.

## K-20 (2026-12-03, agent K-20 of etcd-grove-03): option (a) applied, the backend built; `hB` written, NOT green, NOT committed (context stop)

**START HERE.** All Lean is in `/shared/tmp/p4/k-20-wip.patch` (`git apply` on `b07bd65493`); nothing of it is
committed (the coordinator's rule: commit only a green state). `bk/` = `Proof/go_etcd_io/etcd/server/v3/storage/backend/`,
`cr/` = `Proof/github_com/mit_pdos/etcd_grove/examples/etcd/dist/crash/`.
- **(a), done, built** (build 20261203-115444-2443611 of `bk/backend__Close`, `RegSnap`, `backend__Snapshot`,
  `CommitK`, `NewAlloc`: green; no other module yet): `bk/CrashLaws.lean` `dbFileDurC i0 D := onFs (fileHoldsMDurC i0 D)`;
  `cmtBodyK`'s third side `recTok γ ∗ ∃ Dl Dn, dbFileDurC i0 Dn ∗ KB Dl Dn`; `bClosedM γ (some i0) _ := onFs (boltIno γ i0)`
  (plain arm unchanged); `kvGlue_DB__CloseK` runs bbolt's `Close.specC` with `Q := True` and its commit puts the file
  (`Dn = C`) with the token and payload into the invariant. `StopShutdown.lean:726` and `runner__shut` are plain mode
  (they `bPath_join` a `bClosed`), so unaffected; `Cleanup`/`recoverSnapshot` pass `bClosedM` through: confirm in the full build.
- **`hB`, written, 5 errors** (`cr/BackendKeep.lean`, `systemd-run … etc/lean-check.py -a`): `KeepB` gains `£ 1` (the
  invariant's content, bbolt's record, is not timeless, and the law has no credit: `memberKeepR_crash_law_holds` uses both
  of its own; the future producer of `KeepB` supplies it — **form decided by K-20, report it**); new `srvKB_at` (payload
  at either datum), `memberBackend_phase2` (KeepBc's second phase, at any `D`; `memberBackend_law_KeepBc` now calls it),
  `memberBackend_law_KeepB` (phase 1 as K-19's plan: `nameCrash_crash`, open `cmtInvKc` with the credit, token refutes
  crashed, close on crashed, then `backend.dbCrash` or `fileHoldsMDurC_crash`, `fileHoldsMDurC_dur`, phase 2).
  Errors, first first: (1) `srvKB_at`'s four `omega`s (lines 101-106) fail: inspect the goal (`--goal 101`) after
  `rcases hD with rfl | rfl` (substitution direction / the `iexists` witness); (2) line 165: the `letI … ⊢ …` statement of
  `memberBackend_phase2` does not parse (`expected ';' or line break` at `:= by`): give `srvKB` its instance otherwise
  (e.g. `@srvKB … ⟨G, etcd_dist.atCtx L⟩ k D D`, or a section `letI` via a local `abbrev`); (3), (4) the two
  `iapply memberBackend_phase2` follow from (2). Nothing past them is checked yet.
- **Not done:** the slot's move `KeepB → KeepBc` taking the file out with `token γt` (KeepB/KeepBc are still binders of
  theorem A, so no Lean site exists yet; it will also need to refute the two record sides of `cmtBodyK`, e.g. by
  `recTok`'s holder); full build, TCB `--check`, tier check, commit, STATUS entry.

## K-21 (2026-12-03, agent K-21 of etcd-grove-03): `hB` green, K-20 + K-21 committed

**START HERE.** `memberBackend_law_KeepB` (`cr/BackendKeep.lean`) is proved, no `sorry`; K-20's Lean (option (a)
in `bk/`, `KeepB`'s `£ 1`, `srvKB_at`, `memberBackend_phase2`) and K-21's fixes are committed together.
- **Form decided by etcd-grove-03:** `KeepB` carries `£ 1` (K-20's form; the future producer of `KeepB` supplies it).
- **Fixes:** `srvKB_at`: the floor's pure side is `k.νk.sd = srvSnapSd k.γd γf ∧ …` (the equation is pure, inside
  the `⌜⌝`), so `exact ⟨hsd, by omega⟩` (the counter's side was already fine); `memberBackend_phase2`'s statement:
  no top-level `letI … ⊢`, the instance given locally to the one term that needs it,
  `(letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩; srvKB k D D)` (everything else names `hG`/`L`
  explicitly); the two `iapply memberBackend_phase2` then check, and the rest of `hB` checked without change.
- **Verified:** `etc/lean-check.py -a` of `BackendKeep.lean` 0 errors; full build 20261203-120411-2475303 green
  (65735 jobs; `Cleanup`, `recoverSnapshot`, `StopShutdown` build), `etc/tcb-report.py --check` (351/0/82),
  `etc/tier-check.py --check`.
- **Not done (no Lean site yet):** the slot's move `KeepB → KeepBc` taking the file out with `token γt` (also
  refuting `cmtBodyK`'s two record sides, e.g. by `recTok`'s holder): needs the site where theorem A's binders
  `KeepB`/`KeepBc` are produced.

## A-2 (2026-12-03, agent A-2 of etcd-grove-03): A restated at the concrete keeps

**START HERE.** `etcdBootCOff_holds` (`cr/EtcdBootCOff.lean`) no longer quantifies `KeepB`/`KeepBc`: it is stated at
`bkImage.KeepB (G := G)`/`bkImage.KeepBc (G := G)` (`cr/BackendKeep.lean`, newly imported), and its `hcrash` is gone:
the proof builds it as a `have` from P6 (`memberGenS_crash_law_holds … etcdCQ hQ (fun _ _ h => h) (hB4 boot c i)
(memberBackend_law_KeepB _ _) (memberBackend_law_KeepBc _ _)`). No `sorry`; no top-level statement or Link touched
(A has no importer; `etc/tier-linking.txt` lists it).
**A's hypotheses now:**
| hyp. | statement | status |
|---|---|---|
| `hQ` | `∀ st st', etcdCQ st st' → WalFs.W1 walCodec st st'` | **false today** (P6's W1). `etcdCQ` is `BoltCrashDb` alone; take `st'` whose durable tree names no `db` (`BoltCrashDb` vacuous) and a `.wal` file with an accepted frame not as of one moment of `st`'s candidates: W1 fails. Becomes the projection once W1 joins `etcdCQ` as a conjunct (`FsExts.lean` header; branch `etcd-safe-crash-w1/2026-11-27`). **Until then A is vacuous.** |
| `hB4` | `memberFirstCrash.law` at `memberKeepFOf … KeepB KeepBc`, `etcdCQ` (∀ `π boot c i`) | named law of ours, unproved (B4). Not `False`-like on its face: the pre-raft keep, at `.first … true` holding `KeepB`, must give `memberFirst ∨ memberRestart` (needs `memberFirst` to admit the backend's leftover `db`: T3's leftovers; unchecked) |
| `hNS` | `NewServer.crashAware_dist.law ds on cmp (memberKbOf id KeepB) (memberKbcOf id KeepBc)` (∀ `π i L ds on cmp`) | named law, unproved (the user's "law now"). Its producer owes `KeepB`'s `£ 1` (a credit a WP step yields: satisfiable) and `cmtInvKc` of the backend it opens in crash mode |
| `hServe` | `Serve_dist.specCanon` | draft definition, unproved, nothing asserts it (as A-1) |
| `hCrashC` | `bootstrap.specCrashContract` | proved on lean (S5), passable at linking (`wp_bootstrapCrashContract`) |
Discharged inside A: `hA1` (`etcdCQ` is `BoltCrashDb`), `hB`/`hBc` (proved), P3's two laws, `wp_MarshalBootConfChange` (linked), `bootstrap.wp_proof_dist` (existing axiom).
Gap 2 (§ P4-34/35, binder keeps let `False` keeps satisfy `hcrash`) is closed: the keeps are fixed. Open as K-21 said: the slot's move `KeepB → KeepBc` (the stop path's producer of `KeepBc`) has no Lean site yet.
**Verified:** `etc/lean-check.py -a` 0 errors; full build 20261203-123014-2640064 green (65735 jobs); `etc/tcb-report.py --check` (351/0/82); `etc/tier-check.py --check`.
**Next:** W1 into `etcdCQ` (makes `hQ` provable, A non-vacuous); B4; `hNS` at the concrete keeps (needs the backend's crash-mode open producing `cmtInvKc`); `hServe`.

## W1Q-1 (2026-12-03, agent W1Q-1 of etcd-grove-03): W1 into `etcdCQ`; A's `hQ` a projection (NOT for landing yet)

**START HERE.** The user's decision (2026-12-03): "Add W1 to etcdCQ", on the condition that the exact before/after
trusted text is shown to him **before it lands**: `/shared/tmp/coord-03/w1-etcdcq-text.md`. Committed on this
branch, not queued.
- `etcdCQ st st' := bbolt.BoltCrashDb st st' ∧ WalFs.W1 walCodec st st'` (`lib/etcdstart/FsExts.lean`; docstring:
  both conjuncts, the guard widened to "write no `.wal` file but through etcd's WAL encoder"). New `w1_durCrash`
  (the last-sync crash `Tests.durCrash` satisfies W1, any codec); `etcdCQ_exists` gives both conjuncts there.
- A (`crash/EtcdBootCOff.lean`): hypothesis `hQ` dropped; P6 gets `(fun _ _ h => h.2)` (W1) and `(fun _ _ h => h.1)`
  (bbolt's `hA1`). A is no longer vacuous through `hQ`; its open hypotheses: `hB4`, `hNS`, `hServe` (+ `hCrashC`,
  proved on lean).
- Semantics example `examples/osfs/semantics/premise_w1_one_moment.go` (+ `doc.go` row): the 2026-12-03 decision;
  review `notes/axiom-review/w1-etcdfssem.md` § "2026-12-03". Docstrings updated: `NetExtsCrash`, `BootSkel`,
  `MemberBoot`, `BackendImage`, `CrashLaws`.
- **Not applied (asks Frans):** `etcd_robust.spec`'s docstring (`Spec/.../etcd/dist/TopLevelRobustness.lean`
  l. 60-61) still says crashes are "unrestricted" (stale since C★); proposed text in the text file. Statement text
  unchanged everywhere.
**Verified:** `etc/lean-check.py -a` on both edited Lean files, 0 errors; full build 20261203-130347-2697906 green
(65735 jobs); `etc/tcb-report.py --check` (see the commit); `etc/tier-check.py --check`.
**Next:** Frans's approval of the text → queue with the branch; then B4, `hNS`, `hServe`.

## L-1 (2026-12-03, agent L-1 of etcd-grove-03): lean `abe9f7d187` merged (Perennial `a8bbc4845`)

START HERE. lean `abe9f7d187` (Perennial pin `a8bbc4845`, a fast-forward of `3d7ac3016`: `fmt` %X/%0NX,
`strings.Builder.writeSpec`) merged into the branch at `3319ed83df`. Env: `/shared/tmp/infa8bb-README.md`
(`--packages=/shared/tmp/manifest-a8bb.json`, `PERENNIAL_DIR=/shared/perennial-a8bbc4845`). No conflicts but the
STATUS/history drivers (history rebuilt as lean's text whole plus our lines: a diff against lean only adds lines).
No Lean fix needed. The approved trusted change (`etcdCQ`'s W1 in `FsExts.lean`, `premise_w1_one_moment.go`/`doc.go`,
`etcd_robust.spec`'s docstring) is byte-identical to `3319ed83df`. Verified: `etc/goose.py --check`,
`etc/gen-init.py --check`, every `etc/gen-link.py` mode and the btree link equal; full build 20261203-131501-2759898
green (66017 jobs); `etc/tcb-report.py --check`, `etc/tier-check.py --check`; `etc/gates.sh` (see the commit /
the queue summary `/shared/tmp/coord-03/p4-queue-summary.md`). Next: queue the branch; then B4, `hNS`, `hServe`.

## L-2 (2026-12-03, agent L-2 of etcd-grove-03): gates down to 2 failures, both baseline counts (committed with L-3)

START HERE. The edits are uncommitted in the worktree (the coordinator said to commit only on all-green gates); a copy
of the diff is `/shared/tmp/p4l2/l2-uncommitted.patch`. Gates log `/shared/tmp/p4l2/gates.log`: axiom-tok and its
selftest ok, api ok, every other check ok; **bounds and mode FAIL, only on their counts**.
- axiom-tok (`etc/axiom-tok-allow.txt`, a section at the end): 13 axioms (the 12 + capped `NewServer_dist`) get
  `7:Qw:IPropGF` and `bootstrap.wp_proofRestart` also `7:Φ:GoString×GoString→IPropGF`. I checked the binder is neutral:
  `∃ Qw` sits inside `obsInW` with the `Unlock` caller's wand `bView γ 1 L' -∗ W ∗ Qw`, which is its only use.
  `obsInW` occurs only in `kbIcLaw`'s premise and in `certK`'s pure entailment, and the law gives back only `□ IC S`.
  `Φ` is `dlIs`'s (`dlReg`'s saved predicate), reached again through `obsInW` > `thinV`.
- api (`etc/api/mvcc.txt`): `ApiResults` is marked `exempt` (a linking file), not `importable`. As importable it failed,
  because it publicly imports the internal `Api/*` modules. MemberBootHolds now gets a warning only.
- bounds (`etc/bounds-allow.txt`): allow lines for the draft copies NewServerCanonical, NewServerCDist,
  NewServerDistK, NewServerDistCanonical and MemberBuiltK. One row is left (etcdserver stock 34 > 33),
  `Proof/.../etcdserver/NewServer.lean:487`: `NewServer.wp_proofGAtA_keeps`'s post restates `specGAtA`'s httpProcSlots stock.
  A `decl=` allow for that theorem would also hide two of lean's baselined rows, which moved into it with the proof body.
- mode (`etc/mode-allow.txt`): the 9 literals are classified `unmoved` (draft copies of `specC`'s row). The mode
  check still counts classified rows against the baseline, so it needs +9 (dist 0→6, etcdserver 274→277). Lean's
  precedent for specC is 6a8d74e095/60eb1a172b: classified, then the baseline raised with a reason.
- Needs deciding (etcd-grove-03): raise the baselines (bounds +1, mode +9) with reasons, or change the drafts.
  Then commit the patch.

## L-3 (2026-12-03, agent L-3 of etcd-grove-03): baselines raised, all gates pass, L-2 + L-3 committed

START HERE. Decided by etcd-grove-03: L-2's `exempt` form for mvcc's `ApiResults` (`etc/api/mvcc.txt`) stands; the two
ratchets are raised with their reasons inline, as lean's 6a8d74e095 did:
- `etc/bounds-baseline.txt`: `stock go_etcd_io/etcd/server/v3/etcdserver` 33 -> 34, `NewServer.lean:487`
  (`NewServer.wp_proofGAtA_keeps`'s post restating `specGAtA`'s HTTP-server stock; CS-6, the etcd one-spec plan's drafts).
- `etc/mode-baseline.txt`: `lit-mode .../examples/etcd/dist` 0 -> 6 (`specC_dist`, `specArmC_distK`, 3 each) and
  `lit-mode .../etcdserver` 274 -> 277 (`specArmCK`): draft copies of `NewServer.specC`'s auth-off row, `unmoved` in
  `etc/mode-allow.txt`; they go when the drafts replace specC.
`etc/gates.sh` (manifest-a8bb, PERENNIAL a8bbc4845): all passed (log `/shared/tmp/p4l3/gates.log`; TCB matches the
baseline, 345 axioms, 0 sorries, 77 opaques). `examples/go.sum` drift reverted. Not pushed, not landed.

## T7-M4 (2026-12-03, agent T7-M4 of etcd-grove-03): GitHub lean merged, NOT built (context stop)

**START HERE.**
- **Base**: merge commit `cc62534960` of GitHub lean `4fc2033157` (≥ `08f319bcc8`; Perennial `8ca9f0245`) into the branch
  (`273d6d58c2`). `ar10-rows` was not on lean: not merged. **Not built, not lean-checked** (WIP until a build is green).
- **Build next**: seed `wt-lean-8ca9` was still building (`/shared/tmp/remote-build.sh --status lean-8ca9`); the old
  fk-lean1 worktree `~/grove/wt-etcd-crash-t7-2026-12-01` is already removed. When the seed is green:
  `/shared/tmp/remote-build.sh --pin 8ca9 etcd-crash-t7/2026-12-01`; then `etc/tcb-report.py --check`, `etc/tier-check.py
  --check` there (TCB should equal lean's baseline: the WIP sorries are unlinked).
- **Resolutions**: `dist/crash/{ClusterStartC,MemberBoot,MemberCrash,MemberCrashBoot}`: lean's (P4) text, then the
  branch's later changes re-applied: CS-12 step 1 (the durable-path lemmas out of `MemberCrash` into `SrvSpine`) and
  CS-20 (in `memberKeepR_crash_law_holds`, `MemberBoot.lean`: `Hct'` from `memberWal_crash`, `snapClaims_new … hV2 …`
  giving `Hspn`, `snapDir_split` at `(1 : Qp).half`, the `srvCrashRows` block after `Hwf`); `BackendImage`'s
  `crashImage_ofR` auto-merged with CS-20's rows. `NewServerCanonical.lean`: ours (T7-M2's `specArmCK` with
  `#HbootC`, `specCanon_C hCC`); `specC` is lean's word for word. Spec/Proof `bootstrapRestartBranch`: S6's `nt Fw Ph Tk`
  form with the `Kw` binder after `a`, pre `… ∗ threadTok ∗ Kw a`, post `bootOkR … (Kw := Kw) ∗ memStorCells M`;
  `kept_of_core`/`recover_of_core`: S6's tuples plus `%Kw`. `NewServerRAt` (image lemma: lean's `HMc` plus ours `Hct`),
  `StopShutdown` (lean's `HMc` plus CS-17's vacancy), `NewServerCrash` (`srvCrashImageAt_disk … HM0`). Notes: both sides.
- **S6's premises in `bootstrapAtR_of_crash`**: new hyps `hBootLenEq` (G12c; derived in `wp_proofArmC` from the new
  `srvRaftLogInv_bootLen_eq`, `InvRaftNode.lean`, srvClusterOk's J8b) and `hbl : bootLen ≤ i` (`srvCrashImageAt_disk`'s
  graceful case now also returns `⌜γ.cl.bootLen ≤ uint.nat i⌝`), giving G12b `bootLen ≤ σ.b` in case 2 (so no `hRecBoot`
  sorry needed); `snapOpensOk` from `hso` in both cases.
- **Sorries (all WIP, unlinked)**: `NewServerRAt.lean`: `srvCrashRows_filesRT`, `_areaHeld`, `_termPos`, `_restartDirs`,
  `_snapDirInvH` (restated to S6's case-1 handle: `∃ γd γm c, ⌜snapLoc ∧ c ≤ i+1⌝ ∗ snapDirInvH … srvImageM … ∗
  monoNatAuthOwn γm 1 c`), `_snapDirInvHR` (new, S6's case-2 handle with `snapSaved γd j` and the `c ≤ σ.b ∨ c = σ.b+1 ∗
  fileAt` disjunct); each needs the crash image's rows split off (the image's snapshot row / `snapRowB2` for the
  handles). `NewServerCrash.lean` `wp_proofArmC`: `hB4`, `hmeta`, `hso`, `HpairC`, and the last bullet (`σ.commit < i ∨
  i < bootLen`, GC-1). No statement changed beyond the WIP lemmas, `bootstrapAtR_of_crash`'s hyps and
  `srvCrashImageAt_disk`'s extra pure conjunct (both branch-local, unlinked).
- **Likely first build errors**: the reapplied CS-20 hunks against P4's text (`MemberBoot` ~242-375), the
  `bootstrapAtR_of_crash` tuples (field order of S6's kept/recover), `srvRaftLogInv_bootLen_eq`'s icases arity.

## T7-M5 (2026-12-04, agent T7-M5 of etcd-grove-03): the merge built green

**START HERE.**
- **Base**: branch `etcd-crash-t7/2026-12-01` = T7-M4's merge `cc62534960` of GitHub lean `4fc2033157` (Perennial
  `8ca9f0245`) plus `4198c4a727` (the one build fix). Seed: fk-lean1's `wt-lean-8ca9` (build green, 23:13Z).
- **Build**: full build green on fk-lean1 (`remote-build.sh --pin 8ca9`), build ID `20261204-002135-881967` (66999 jobs;
  the first attempt, `20261203-233116-733691`, failed only in `MemberSlotAlloc`). T7-M4's guessed errors (MemberBoot's
  CS-20 hunks, S6's tuples, `srvRaftLogInv_bootLen_eq`'s arity) did not occur.
- **The fix** (`dist/crash/MemberSlotAlloc.lean`, a lean P4 file the branch had not seen): `wal_bootRes_splitK`'s
  pure tuple shifted by CS-10's `(a.r, a.jr) ∈ a.R` conjunct of `memberAreasFresh`; `srvCrashImage_splitK`: the image's
  files row is CS-20's (`∃ Hs a, srvFilesCHA … a ∗ srvCrashRows dd a ∗ walDanglingValid …`) while the law's
  `srvCrashImageRest` (lean's text, `NewServerDistCanonical.lean`) has `∃ Hs, srvFilesCH … ∗ walDanglingValid …`: the
  split now **drops `srvCrashRows`** (`srvFilesCH_A`). No law text changed.
- **Open point (a law text change, not decided)**: the crash-aware law `NewServer.crashAware_dist.law` (unproved, `hNS`)
  needs `srvCrashRows` in its crash arm's pre once it is proved over `specArmCK`/S6's relay (`Kw`): `srvCrashImageRest`'s
  files row should become CS-20's (adds pre resources only, no Go claim). Coordinator's call.
- **Checks** (fk-lean1, under the lock): `etc/tcb-report.py --check`: matches `etc/tcb-baseline.txt` (340 axioms,
  0 sorries, 75 opaques); `etc/tier-check.py --check`: ok (204 known violations).
- **Sorries (all WIP, unlinked; unchanged from T7-M4)**: `NewServerRAt.lean`: `srvCrashRows_filesRT`, `_areaHeld`,
  `_termPos`, `_restartDirs`, `_snapDirInvH`, `_snapDirInvHR`; `NewServerCrash.lean` `wp_proofArmC`: B4 (`hB4`, l. 125),
  G14 (`hmeta`, l. 127), G5 (`hso`, l. 129), the pair row (`HpairC`, l. 131), the last case (`σ.commit < i ∨ i <
  bootLen`, GC-1, l. 161). No sorry added.
- **Next**: discharge the `srvCrashRows_*` sorries from the crash image's rows (snapshot row / `snapRowB2` for the
  handles); the arm's B4/G14/G5/pair-row facts; decide the `srvCrashImageRest` point above.


## T7-S1 (2026-12-04, agent T7-S1 of etcd-grove-03): tie 7c applied; `srvCrashRows_termPos` closed; the other five mapped

**START HERE.**
- **Base**: branch `etcd-crash-t7/2026-12-01` @ T7-M5's `5520aa4ae2` plus `f1c40d0dab` (tie 7c), `1df58328f8` (termPos), this
  handoff. Lean not merged. Targeted builds green on fk-lean1 (EtcdBootCOff after tie 7c; NewServerCrash after termPos);
  full build and checks: see the last bullet.
- **Tie 7c (coordinator's decision, applied)**: `srvCrashImageRest`'s files row is CS-20's (`∃ Hs a, srvFilesCHA … a ∗
  srvCrashRows dd a ∗ walDanglingValid …`); `srvCrashImage_splitK` passes the image's row through (T7-M5's drop gone).
  Packet §3 "Tie 7c" has the exact before/after.
- **Closed**: `srvCrashRows_termPos` (deleted): `bootstrapAtR_of_crash` takes `srvTermPos γ.cl` as a persistent premise;
  `wp_proofArmC` gets it from `srvRaftLogInv_termPos srvTermPos_of_cluster_holds` (no new law, both defs-tier).
- **Remaining `srvCrashRows_*` sorries (`NewServerRAt.lean`), source and plan, riskiest first:**
  - `_snapDirInvH`, `_snapDirInvHR`: **HARD STOP (a design step false in Lean).** The handle is there (persistent, in
    `srvDiskImageAt`'s snapshot row), but S6's contract (`bootstrapCrashContract.kept`/`.recover`) also takes the removal
    counter's authority `monoNatAuthOwn γm 1 c` and does not give it back (`notes/bootstrap-restart-s6.md` l. 122: "the
    counter is not given back"), while `wp_proofRAt` keeps the image's counter through `bootstrap` and hands it to the
    server (`NewServerR.lean` l. 343, 1987: the running server's `snapRmM γt`). One exclusive resource, two consumers.
    Fix options (for the coordinator / S6's owner): (a) the contract's success post returns the counter at the restart's
    index (`∃ c', monoNatAuthOwn γm 1 c' ∗ ⌜c' ≤ i' + 1⌝`, case 2 at `j`): a change of S6's proved contract and core (the
    torn revival raises it by `snapRmM_take`); then `bootstrapAtR`'s case 1/2 take the counter in `P` and return it.
    (b) the contract takes only a fraction / a lower bound if its proof needs no authority (to check in S6's core).
  - `_filesRT` (`d.cut = 0` of `walFilesC`'s witness): the crash sets `cut := k ≤ min d.pur _` (`walDiskAt_crash_keepS`,
    `wal/CrashS.lean`), so `d.pur = 0` of the running WAL suffices; nothing records it. Plan: `d.pur = 0` in `walHistH`'s
    facts (`WalRecsH.lean`; true: nothing purges while `MaxWALFiles = 0`, `srvMonitorsOff`), kept by every `walHistH`
    update, then `walFilesC_crash`/`walHistH_crash` return `walFilesRT`'s form (or `walFilesC` gains `d.cut = 0`).
    Internal (proofs and defs), multi-module; large.
  - `_areaHeld` (`walAreaHeld a qp`: `walAreaOk`, `osPathS a.R a.r qp a.jr`, `walAreaRes a.jr`, the root's call permission
    ½): `walInv_crash` returns `walStart`, the boot files and the new `walCrashTok`; `memberWal_crash` drops all but the
    token. The crash boot `walBootCrash` (`wal/BootCrash.lean`, used by nobody yet) gives `walAreaOk ∗ walAreaRes` from
    them plus every directory's names claim, which `crashRest_treeS'`'s `Hall` holds but `snapClaims_new` consumes (it
    needs only `jd`'s and `jm`'s); the root's path share and call permission from `osCallPerms_two`'s split of `Hperms`.
    Plan: `memberWal_crash` keeps `walStart`/boot files; both crash laws (`memberGen_crash_law_holds`, `MemberCrash.lean`;
    `memberKeepR_crash_law_holds`, `MemberBoot.lean`) run `walBootCrash` on the claims left after `snapClaims_new`; the
    share goes in a new image row beside `srvCrashRows` (not inside it: `Kw` relays `srvCrashRows` back, and the contract
    consumes the share), i.e. `P a := srvCrashRows dd a ∗ srvCrashArea dd a` in `srvCrashImageAt`, `srvCrashImageRest`
    (tie 7c's standing approval covers it) and `srvCrashImageAt_disk`. Large.
  - `_restartDirs` (`bootFs.restartDir` of `dd` and `dd/member`): needs each directory's path share and call permission
    (more of `osCallPerms_two`'s split), and its `.touch` names claim (`osNames J (.only [.touch]) 1`), which
    `snapClaims_new` drops with the rest of `jd`'s/`jm`'s claims (`osNames_split_only`, keep `.touch` instead of `-`);
    a `.touch` file left by a crash needs its `trFile i False` taken from `crashRest` (as `walInv_crash`'s `bootFiles`).
    Same row as `_areaHeld` (`srvCrashArea`). Medium-large.
- `wp_proofArmC`'s other sorries (B4, G14, G5, the pair row, the last case) unchanged (§ T7-M5).
- **Verified**: full build green on fk-lean1, build `20261204-003815-885786` (66999 jobs, at `329ac5524e`); `etc/tcb-report.py
  --check` matches the baseline (340 axioms, 0 sorries, 75 opaques = lean's); `etc/tier-check.py --check` ok (204 known).

## T7-M6 (2026-12-04, agent T7-M6 of etcd-grove-03): GitHub lean `2fb0af0870` merged, build RED (context stop)

**START HERE.**
- **Base**: branch `etcd-crash-t7/2026-12-01` @ merge `e83c674bf6` of GitHub lean `2fb0af0870` (Perennial `8ca9f0245`,
  unchanged) into T7-S1's `93ef6d1b8b`, plus this handoff. B4's branch not merged.
- **Build**: fk-lean1 `remote-build.sh --pin 8ca9`, build `20261204-045051-1083038`, **exit 1**, 5 errors, no OOM:
  - `Spec/net/http/NotFound.lean:25:4`: `http.notFoundBody` already declared (lean-side files, no T7 edit: a duplicate
    between two lean branches, or a stale module; check lean's own build first);
  - `Proof/.../etcdserver/PeerHandlerDefs.lean:111:4`: `show` failed (lean-side, likely follows from the above);
  - `Spec/.../etcdserver/bootstrapRestartBranch.lean:444:4`, `:526:4`: `iframe` cannot frame `(fun x => iprop(emp)) a`
    (my `ihave HKw` for the graceful `_of_core`s, `Kw := emp`: beta-reduce first, e.g. `simp only []`/`dsimp only` on the
    goal or state `HKw : emp` and drop it with `iemp`);
  - `Proof/.../etcdserver/NewServerRAt.lean:366:9`: failed to synthesize instance (in `srvCrashImageAt_disk`'s new
    block calling `srvCrashRows_filesRT`/..., or `bootstrapAtR_of_crash`; the image section lacks `[MemStorReg GF]`?).
  Not built past these: everything importing NewServerRAt (NewServerCrash, NewServerR, dist/crash/*) unchecked.
- **Resolutions** (see the commit message of `e83c674bf6`): `srvDiskImageAt` files row = lean's (`srvFilesRTA`, the area's
  share, `srvRestartDirs` row) with our `P a` after `srvFilesRTA` and our vacancy `ct`; `bootstrapAtR` = lean's AR-10 form
  plus `P a` (pre) and `Kw a` (post's `bootOkR`); crash contract = lean's with our `Kw` relay (binders `… a γd γm c Kw`, pre
  `… threadTok ∗ Kw a`); restart cores (Spec `bootstrapRestartBranch`) take lean's `Rk` and our `Kw`; `wal.restartOk` /
  `bootOk_startK` / `restartOk_startK(RK)` carry lean's share then our spine/`Kw`; `bootstrapSnapshot`: CS-12's half spine +
  lean's dirs (quarter fractions); `srvFilesCH_*` lemmas back to lean's names. `bootstrapAtR_of_crash` rewritten: only
  `hM` (`bootstrapAtR` now carries B4/G13/G12c/G14/G5/pair/`srvTermPos`, proved by `specRAtK`'s proof as lean's
  `wp_proofRG`). `srvCrashImageAt_disk` keeps its statement (no premises; lean's three premises discharged inside by
  our `srvCrashRows_*`). Lean's labelled sorry in `wp_proofC` not taken (ours is `specCanon_C` of `wp_proofArmC`).
- **Sorries (all WIP, unlinked)**: `NewServerRAt.lean`: `srvCrashRows_filesRT`, `_areaHeld`, `_restartDirs`;
  `NewServerCrash.lean` `wp_proofArmC`: the last case (`σ.commit < i ∨ i < bootLen`, GC-1). **Gone**: `_snapDirInvH`,
  `_snapDirInvHR` (T7-S1's hard stop dissolved: lean's contract gives the counter back), and `wp_proofArmC`'s B4, G14, G5,
  pair row. `_filesRT` is not cheap from `ar10-cut`: it gives `d.cut = 0` of the running WAL, but the crash sets
  `cut := k ≤ min d.pur _`, so `d.pur = 0` is still needed (T7-S1's plan).
- **`hNS` fresh arm**: does not follow from theorem `NewServer_dist.wp_proof` (it gives `specG_dist`, no keep rows; the
  arm `specArmF_distK` needs `srvKeepRow`): would need a keep-carrying `specG_distK` from `wp_proofGAtA_keeps`. Coordinator's call.
- TCB/tier checks not run (build red).
