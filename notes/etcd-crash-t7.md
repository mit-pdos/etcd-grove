# etcd_safe D6 T7 and the crash cluster start (branch `etcd-crash-t7/2026-12-01`)

Agent MG-1 of etcd-grove-03, from coordinator-E's assignment (#50, 2026-12-01 23:12Z): port the member-generation
modules of `row3-reader/2026-11-28` (`8c61990f29`) onto `lean` (`dc0999fbb2`), then state the crash cluster start
(interface first, no new axiom). Design: `notes/etcd-dist-d6.md` (T7, "Crash interim axioms"), the restart design
§4 quoted in `MemberCrashBoot.lean`'s header; k8s's need: `notes/k8s-crash-scope.md` on `k8s-crash-scope/2026-12-01`,
"Interface check" (option (a): etcd_safe states `clusterStartDCC`).

## START HERE (handoff)

**Current: § "T7-M3" at the end (build fixes; S6 not merged), then § "T7-M2" (the lean merge done, route (B); builds: see there), then § "T7-M" (the lean merge STOPPED on a design conflict; options there), then § "CS-26". Older: § "CS-9" ((B') in Lean; STOPPED on `(h.r, h.jr) ∈ h.R`), § "CS-8" (the crash-aware law in Lean), § "CS-7" (STOPPED: (B) needs (B')), § "CS-1" (the one-spec plan), § "TM-1" (state), § "T1-1" (the work and what is next).** (The bullets below are MG-1's, superseded.)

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
