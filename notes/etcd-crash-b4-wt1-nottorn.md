# WT-1: `walAreaBlankA`'s never-torn wand (B4 S15 gap 3). Scoping only, 2026-12-04

Read at etcd-crash-b4/2026-12-04 7641ce0402; Go at fork d60ae05 (/shared/tmp/b4go/etcd).

## Facts
- `walTornI dir i := (dir,i) ↪[γtz]□ ()` (wal/Ghost.lean:919). Authority `walTornAuth Tc` (Ghost:932), in `walInv`
  through `walTornRes T M tt` (wal/Inv.lean:1149): `∀ dir ∈ Tc, tt dir`, with `tt = tornIn C Mr s Ls` (Inv:1093:
  the layout is `TailTorn` (nothing appended this generation, and the reader meets a Type-0 record after the history's
  frames in `lay.old`) and `TornHandle`).
- Only inserter: `walTornRes_insert` (Inv:1209, premises `T !! dir = none`, `tt dir`), called once (Inv:2020) from
  `ValidSnapshotEntries`' pin (VsePin.lean:63), which gives `⌜¬TailTorn⌝ ∨ walTornI`. So an insert needs evidence of a
  real torn tail at that moment; a durable Create-only WAL with a zero tail cannot give it (`tailZeros_not_tailTorn`).
- But the invariant records only soundness of inserts (`Tc ⇒ tornIn`), nothing about the future: no ghost says "this
  incarnation will never be `tornIn`". **Nothing anywhere produces `□ (walTornI … -∗ False)`**: grep finds only consumers
  (`walFilesR`, `walFilesRK`, `walAreaBlankA`; restart contracts take it as a premise, `srvFilesRA`, InvRestart:171).
  No `wal.Create.specSrv` or deployment-start lemma supplies it either: route (1) is a new ghost fact, not a reuse.

## Route (1): WAL ghost "clean incarnation" (true, costly)
Design: a second persistent map in `walTornAuth` (`walCleanI dir i`), disjoint from `Tm`; invariant conjunct "every
clean current incarnation is `¬tornIn`"; `walTornRes_insert` then refutes `(dir,i)` clean; `walCleanI ∗ walTornI ⊢ False`
gives the wand. Minting: at the crash boot (`walBootCrash`/`walInv_crash`, fresh `γtz` with `walTornAuth ∅`), for a dir
whose boot image tail is zeros past Create's frames.
Work: (a) Ghost.lean: map, disjointness, mint, bump (~100 l); (b) Inv.lean: the conjunct and its preservation at all 27
`walTornRes_change`/`walLentRes_*` sites in ~22 WAL files: each step touching `dir` must show `¬tornIn'` (needs a
"z0 fixed, stream only grows, `old` unchanged until written" argument: no such lemma today; `tornIn_lay`/`tornIn_off`
are the forward direction only); (c) crash: the boot layout's `TailZeros` for a WAL with no write past its durable
frames, which `walNoSaveF`/`memberFirst_walCrash`'s left arm ("any crash image of a blank one") does not carry, so the
keep-slot row also needs strengthening (gap 2 again). Estimate 2-4 sessions, 500-1000 lines, mostly in Inv.lean /
HandleShared.lean / Ghost.lean: **direct conflict with Upamanyu's stuck-handle unit**. Class: internal (no trusted text).

## Route (2): relax `walAreaBlankA` to `walFilesRT` (FALSE of Go)
Go on a torn blank WAL: `Unsaved` (unsaved.go) meets the Type-0 record, `default` arm, error; `bootstrap.go:89-91`
keeps the WAL, `haveWAL` stays true: restart branch. `recoverSnapshot` (bootstrap.go:502) calls
`ValidSnapshotEntries`, which has no `default` arm (wal.go:1084-1114) and reads past the Type-0 record (the CRC covers
`Data`, not `Type`), filtering snapshots by the LAST state's commit. Then `RecoverSnapshotBackend` (storage/backend.go:113)
opens `<idx>.snap.db` when idx > the backend's index, and `bootstrap.go:535` `Logger.Panic`s on its error.
**Attack (meets `walFilesRT … walFresh []` + `dataAreaLeft … true`):** a WAL client runs `Create`;
`Save(HardState{Commit:1}, nil)` (A) and `Save(HardState{Commit:5}, nil)` (B), neither synced (`raft.MustSync` false:
no entries, same term/vote; wal.go:1513); `SaveSnapshot({Index:5})` (S), crash inside its fsync with A's Type byte lost
and B, S persisted (W1's mid-sector tear). Durable history `[]`, nothing purged, torn. Next start: `Unsaved` errors
on A, WAL kept; VSE returns [(0,0),(5,0)] (5 ≤ B's commit); backend index 0 (`db` absent or `init`'s image);
`member/snap` holds only `.touch`/`db` (`namesIn`), so no `0000000000000005.snap.db`: **Panic**. Not reachable from
etcd's own first `NewServer` (no `Save` runs there), but the axiom quantifies over the definition, and the definition
would admit it. A narrower "torn by a first `Save` only (entry/state records after the tear, no snapshot)" is not
expressible: `walDiskAtI`/`WalDur` expose no tail bytes. Also, even without the panic, a torn blank WAL leaves
`bootOk`'s first-start form (trusted note §4 attack 1): the restart path ends in `openWALFromSnapshot`'s `Fatal`
(exit, safe) only when VSE's newest pair is ≤ the backend's index.

Before/after considered (OpenWalDefs/BootLeft.lean:136):
  before: `∃ (id cid : w64), walFilesR a id cid walFresh []`
  after:  `∃ (id cid : w64), walFilesRT a id cid walFresh []`   -- REJECTED: counterexample above.

## Recommendation
**Keep the trusted text (do not take route 2).** Route (1) is the only sound one but is large and collides with the
WAL stuck-handle unit; schedule it after that unit lands, as a WAL-tree stage ("clean incarnation" ghost, class
internal, no trusted or statement change), and until then leave gap 3 as an explicit hypothesis of F0 (e.g. a
`walNotTornBoot.law : walCrashWal W W' ∗ … ⊢ □ (walTornI (W := W') dir 0 -∗ False)` for a Create-only WAL), so B4 can
continue the rest of F0. Cheapest possible shortcut to check first: whether the WAL proof can expose, at the crash
boot, the boot layout's `old`/`z0` for a closed WAL (then the conjunct is "clean ⇒ old zeros past z0 ∧ (nothing
appended ∨ registered)", fewer step obligations). No Go finding; nothing for issues/.
