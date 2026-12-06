# The WAL's layer-1 handle room: how far `wal.Reopen.specSrv.law` is from a theorem (scope probe, 2026-12-06)

Scope probe WHR-1 (etcd-grove-03), read only, no Lean changed. Branch `wal-hdl-room/2026-12-06` off `lean`
`6bab3b55d2`; the lent rows read on `b4r-wire/2026-12-06` (`52e22dfe9b`).

## (1) What the "room" is, and the exact missing step

- `wal.Reopen.specSrv.law` (`Proof/go_etcd_io/etcd/server/v3/etcdserver/WalReopenLaw.lean`): `walReopened a … ∗
  (the area's path share and `walAreaRes`) ⊢ |={⊤}=> wal.restartOk cfg id cid w σ Hs`. `walReopened`
  (`OpenWalDefs.lean:381`) holds the reopened WAL as `walOpenWFI walSrvP walSrvMr w a.dir i` (a quiescent handle,
  **no size bound**), plus the disk, name, synced and length marks, the area's `walAreaOk` and half call permission, and
  the files' facts. `wal.restartOk` (`WalApi.lean`) needs `storage.walOpen h 1`, i.e. `walOpenWS h.Sio … h.γ 1`.
- `walOpenWS` is made only by `walOpenWS_alloc` (`storage/wal/HandleShared.lean:280`), which takes
  `walHdl Sio P Mr w dir i := (⌜¬ walCov Sio⌝ ∗ walOpenWFI …) ∨ walOpenWFR … walFreshRoom i`.
- **`walHdl` is not a ghost resource**: it is the handle plus a pure bound. `walOpenWFR … k` (`HandleRoom.lean`,
  sealed) is `walOpenWF` with `o0 + |out| + |pend| + k ≤ maxBytes`; `walFreshRoom := maxBytes - 2^43`. Every server
  WAL handle has `cov : walCov h.Sio` (`WalH`, `storage/WalRecs.lean:146`), so the first arm is refuted and the server
  needs the room arm: the reopened tail's stream must end at or below `2^43` bytes.
- **The missing step**: `walOpenWFI → walOpenWFR … walFreshRoom` for the reopened tail. Nothing gives it (not
  `ReadAll.spec`, not `RecordSnapshotDrop.spec`), and **it is unprovable in today's model**: the reopened tail is
  unbounded (`notes/wal-units/noioerr.md`, "Decision (2026-12-04)", "Why no bound holds": a crash between
  `SaveSnapshot`'s sync and its size check/`cut` leaves a durable snapshot record past `SegmentSizeBytes`, the
  restart's `RecordSnapshotDrop` appends to it, repeat; `Robust` quantifies over all step bounds). Everything else
  `wal.restartOk` needs is in `walReopened` (history `walRestartHist Hs` from `d'.H`, synced mark, metadata, purge
  right, `walRead Hs = some σ` from `walFilesFactsC`, the area's share): assembly only.

## (2) Existing invariants, or a new protocol?

Neither a ghost protocol nor a size invariant. The design was settled on 2026-12-05 (`notes/wal-units/stuck.md`,
"Retired", Upamanyu's choice (a), #50 7436803699): `EFBIG` at `maxBytes` is excluded by the environment assumption
`etcdEnvAssumption`'s `NoFileMax allIo` (`etcdstart/FsExts.lean`; on `lean`, in the 13 statements), so **the WAL room
laws retire** rather than being proved. What is not done is the proof side of that decision:
`etcdstart/EnvTransfer.lean` and `GooseLang/Ext/Fs/Stall.lean` say it plainly: "No proof is over [the stall
semantics] yet: the WAL's, which would drop the `EFBIG` case, need the program logic to admit the stall."

So the route to a theorem is:
1. **Fs program logic over `fsSemStall`** (`GooseLang/Ext/Fs`, proof device, untrusted). `FsSemOk.step_sub`
   (`SemOk.lean:22`) says every step is an `FsStep`; the stall (a `StallOp`'s second step stepping to itself) is not.
   Generalize it to `FsStep ∨ FsStallStep` (`step_ex` already holds), handle the stall arm in the lifting lemmas
   that use `step_sub` (8 files under `GooseLang/Ext/Fs`; impossible for non-`StallOp`s, a Löb loop for
   `pwrite`/`ftruncate`/`fallocate`), and state the payoff rule: under `NoIoErr` + `NoFileMax`, a `pwrite` that
   starts at or past `maxBytes` has WP of anything (it only stalls), and one crossing it lands a short prefix.
   `FsStepSat` (the `WalA.sat`/`satL` fields) must also admit the stall step.
2. **Switch the etcd deployments' proofs to the stall semantics**: `etcdFsExtsStall` in place of
   `etcdFsExtsSemantics`, closing with `etcdFsExts_robust_stall` (already proved in `EnvTransfer.lean`); about 45
   files name `etcdFsSem`/`etcdFsSemOk`, mostly instance plumbing.
3. **Drop the room from the WAL's writers**: the tail writer's error-free `pwrite` brick (`TailWriterWNE.lean`,
   now "at an offset below `maxBytes`") without the offset premise; the `os.File.Write` loop on a short write (it
   retries at `maxBytes`, which stalls: check the os model's loop); then remove the `hroom`/`walOpenWFR` premises
   and bookkeeping from `encodeTailNoErr`, `saveEntryNoErr`, `encodeStateNoErr`, `cut`, `syncNoErr`/`syncCut`,
   `Save`, `SaveSnapshot`, `Close`, `CalleeCov`; `walHdl`'s covered arm becomes `walOpenWFI` (`HandleRoom.lean`
   retires). About 15 files, with Spec statement changes (ledger entry first, `notes/specs-only/ledger.md`).
4. **Prove the law**: `wal.Reopen.specSrv.law_holds` in `WalApi`'s package (unseal `wal.restartOk` there):
   `walReopened`'s handle → `walHdl` → `walOpenWS_alloc` (fancy update, as the law states), the other conjuncts
   from `walReopened`'s marks and facts, and `walAreaHeld h.toWalA qp` from the lent area pieces.
5. **The lent form** (on `b4r-wire`): `Wt ⟨.files true, o⟩ ∗ srvFilesLent … ⇛ ∃ h, wal.restartOkL … h … ∗ tie h ∗
   Wt ⟨.handle, o⟩`, by `srvWalRow_filesHandle` (W12) then `srvHdl_shoot` (`srvHdlPending B.γhw ⊢ |==> srvHdlShot
   B.γhw h`, a plain one-shot ghost variable, already allocated with the rows) inside `openWALFromSnapshot`'s commit,
   and `walOpenWS_alloc` for the `storage.walOpen h 1` of `restartOkL`. The one-shot needs nothing new; the only
   new obligation is that the invariant allocation (`inv_alloc walShN E`) runs inside the lent opening's mask,
   which it can (any `E`). Step 4's assembly is reused; the graceful law is `wal.restartOkL_bundle` of it.

The alternatives were all ruled out on #50: a room law from the files (false, above), a third `walHdl` arm with no
room (`walCov ∗ walOpenWFI`, the writer may hit `EFBIG`), and the stuck handle (`wal-stuck`, two blockers:
`Fdatasync` on a stuck tail breaks `TailBound`; the apply goroutine's `SaveSnapshot` error `Panic`s,
`nonissues/etcd-apply-snapshot-wal-error-panics.md`).

## (3) Users of `h_walReopenSrv`

- `etc/link-lean-first-server.txt:1242` declares `?(h_walReopenSrv : wal.Reopen.specSrv.law …)` and passes
  `=h_walReopenSrv` to the four `etcdserver_bootstrap+Restart{Branch,Recover}{,T}` entries (lines 1255-1268).
- `Proof/.../etcdserver/Link.lean:4490` (generated): the section variable, `include`d with the other `?`
  hypotheses, so every Link theorem of that section takes it (17 mentions): the `bootstrap.wp_proofRestart{Branch,
  Recover}{,T}`, `wp_proofCrashContract`, `wp_proofRestartContract` chains, and through the `include` the
  `wp_bootstrapRaft…`/`wp_bootstrapStorage`/`wp_bootstrapBackend`/... wrappers.
- Proof users taking it as `hReo`: `bootstrapRestartBranch.lean` (six theorems, lines 186, 671, 1157, 1201, 1245,
  1289) and `BootRestartCore.lean:159`.
- On `b4r-wire`: the lent form replaces it for the crash-restart contract (`bootstrapCrashContractK`).

When it is a theorem: the list's `?` line goes, the four entries pass `=wal.Reopen.specSrv.law_holds` (a
law-holds callee, as `ClientCallLaws`), `etc/gen-link.py --server` drops the variable from 17 places; the proof files
are unchanged (they keep the hypothesis). No TCB change: the law is a Link hypothesis, not an axiom, and `bootstrap`'s
restart is not linked to a top-level result (the top-level theorems go through `axiom bootstrap.wp_proof_dist`, B4).
It is one of the hypotheses that axiom's replacement by a proof needs; `wal.Create.specSrv`'s room item (STATUS,
"Hypotheses left") disappears by the same step 3.

## (4) Estimate (~150k-token agent sessions)

| step | what | sessions |
|---|---|---|
| 1 | `FsSemOk` with the stall arm, lifting lemmas, the no-`EFBIG` `pwrite` rule, `FsStepSat` | 1-1.5 |
| 2 | etcd deployments onto `etcdFsExtsStall` / `etcdFsExts_robust_stall` | 0.5 |
| 3 | WAL writers without room (ledger, Spec changes, ~15 proofs, `walHdl`) | 1.5-2.5 |
| 4 | `wal.Reopen.specSrv.law_holds`, Link list | 0.5 |
| 5 | the lent form on `b4r-wire` (after its contract switch) | 0.5-1 |

Total **4-6 sessions**; steps 1-3 are sequential and are the critical path; 4 needs 3; 5 needs 4's assembly and
`b4r-wire`'s `bootstrapCrashContractK` switch. Step 4 alone, without 1-3, cannot be done in the current model.

## (5) Risks

- **Statement changes, no trust change.** Step 3 changes the WAL's Spec files (room premises dropped: weaker
  premises, the same posts) and `walHdl`; ledger entries first. The trust base is unchanged: `NoFileMax` is already
  in the statements; the stall semantics and `EnvTransfer` are untrusted proof devices. No axiom is touched;
  `axiom bootstrap.wp_proof_dist` stays until the restart path is linked.
- **The stall in the program logic** is the novel part: a self-loop step must be admitted by the lifting lemmas (Löb
  on the WP of the same expression) and by `FsStepSat`, without weakening any other fs rule. If `FsSemOk`'s consumers
  are more than the 8 files, step 1 grows.
- **The os `Write` loop on a crossing write**: the room-free rule needs the short write followed by a retry at
  `maxBytes` (which stalls). If the os model returns `io.ErrShortWrite` instead, a covered writer gets an error with
  bytes landed, and the error arms come back (check before step 3).
- **WalTester** (`¬ walCov`) and other `fsExt` clients over `fs_semantics` keep the room-free `¬ walCov` arm; they
  must not be switched to the stall semantics (their statements have no `NoFileMax`).
- **Interaction with `b4r-wire`**: the lent form should be written after the contract switch it waits for
  (`notes/STATUS.md` on that branch: "the switch waits for `bootstrapCrashContractK`'s proof").
- **No existing owner**: no note or session row claims the stall program logic or the room retirement
  (`stuck.md` retired the unit; step 5 of its plan was the law, now superseded by this route).
