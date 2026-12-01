# etcd_safe D6 T7 and the crash cluster start (branch `etcd-crash-t7/2026-12-01`)

Agent MG-1 of etcd-grove-03, from coordinator-E's assignment (#50, 2026-12-01 23:12Z): port the member-generation
modules of `row3-reader/2026-11-28` (`8c61990f29`) onto `lean` (`dc0999fbb2`), then state the crash cluster start
(interface first, no new axiom). Design: `notes/etcd-dist-d6.md` (T7, "Crash interim axioms"), the restart design
§4 quoted in `MemberCrashBoot.lean`'s header; k8s's need: `notes/k8s-crash-scope.md` on `k8s-crash-scope/2026-12-01`,
"Interface check" (option (a): etcd_safe states `clusterStartDCC`).

## START HERE (handoff)

- Done: `crash/MemberGen.lean` ported unchanged; `crash/ClusterStartC.lean` new: `memberPcD` and its pieces (moved
  from `MemberCrashBoot.lean`, verbatim) and the statement `clusterStartDCC` (one `sorry`). Both check.
- **Hard stop (new axiom):** `MemberCrash.lean`'s keep (`memberKeepR`) and assembly (`memberGen_crash_law_holds`)
  rest on C-I1 (`backend/CrashInterim.lean`: 6 axioms `dbCrashKeep_new/_take/_putSame/_putStep/_close`,
  `dbCrash`, 2 opaques), which is **not on `lean`**. `MemberBoot`, `BackendImage`, `MemberCrashBoot` import
  `MemberCrash`, so all four wait on the decision below. Options in "The C-I1 decision".
- Next once decided: port MemberCrash (its C-I1-free part first: durable paths, stop, T2+T5 durability, snapshot
  slots and geometry, restart image: lines 1-708 and 847-949 of the old file), then the other three; then prove
  `clusterStartDCC` from `clusterStartDC` + P3 + P4.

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
