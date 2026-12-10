# NewServer caller checklist (M5 exit: one canonical spec)

Refreshed 2026-12-10 by etcd-grove-d4's nsspec lead (#92 7587199321 item 4) against `lean` at `6d8dab1e6d`, read-only.
First version: H7 helper f2n7, 2026-12-09, at `2fca7d3a12` (its per-form analysis is kept below, updated).

Target (`notes/etcd-robust-plan.md` §4 M5): `NewServer.spec` over the components is the only spec, and `specCaseComp`
is its case form; every caller uses it; today's other forms (`spec`/`specCase`, `specG`, `specGAt`, `specGAtA`,
`specR`, `specRAt`, `specC`, `specG_dist`) are deleted or kept only as derived corollaries; no new form in between;
`specCaseComp` retired into that spec (F-C1 (ii)).

Method: a comment- and string-stripping scan of every `.lean` file outside `SpecPlan/`, `old/` and the other
projects' parts (`/shared/tmp/etcd-grove-d4/nsspec/scan.py`), for the forms, their `wp_proof*` theorems and links,
`NewServer.arm.law`, `specCaseComp`, `CompCustody.ofSrv`, `specCase_iff_specCaseComp`, `newServer[RF]_of_specCaseComp`.
Tiers by `etc/tier-check.py --tier`.

## The gates (nothing below is edited before they land)

Every file on this list is touched by at least one of two branches in flight; edits wait for them.

- **`lease-promise-ghost/2026-12-10` (lease-timing; priority, coordinator-E #92 7587225026).** Threads
  `ρ.rd.kv.lt.D/.mt` (`lease.minTTLCfg`) through `specG`/`specGAt`/`specGAtA`/`specR`/`specC`, `MemberDir.cfgOk`,
  `MemberDirLaws`, `NewServerAlloc(On)`, etcdstart's `Alloc*`/`Defs`/`Restart`/`newServerMode`/`StartMemberAuth`, auth,
  auth3, dist's `NewServerDist`/`MainLogger`, and the crash/robust files naming `arm.law`. **It touches 23 of the 30
  files naming a form** (all but `NewServerArm`, `NewServerOneLinked`, etcdstart `Link`, `AdequacyMember`, and the
  three S0-only files `RestartComp`, `CompPKLinked`, `CompThmALinked`), and all seven `Alloc*`/`NewServerAlloc*`.
- **S0 (`robust-s0/2026-12-10`, `robust-s0-f9a/2026-12-10`; proving-2).** Changes the canonical text itself:
  `srvDirRun κ ds …` (a first start's slot posts `.first true true true`, `srvRunPh`), so `specCase`'s post and
  `CompCustody.run` take `ds`; `compSWAlloc.law`'s shape, `CompRN`'s names (`γds`, `γrl`), `srvK` at `CompRN`. Files:
  Spec `NewServer`, `MemberDir`, `NewServerOneProof`, `NewServerRAt`, `RestartComp`, `RestartGlue`, `CompPKLinked`,
  `CompThmALinked`.

## Counts

30 Lean files outside `SpecPlan/` name a form in code (25 at `2fca7d3a12`), plus the Link list `etc/link-lean-first-common.txt`.
New since: `SlotNewServerC`/`SlotNewServerF` (`arm.law` at `.gen`), `RestartGlue` (`specCaseComp` hypotheses and the
two glues), `CompPKLinked`/`CompThmALinked` (`specCaseComp (compK …)` at `.crashed`/`.fresh` as `CompPKLaws.hSC`/`hSCF`).
`specC` still has no user. `NewServer.spec` itself still has no user in the main tree.

| form | defined in (lean `6d8dab1e6d`) | uses in code (besides the definer) |
|---|---|---|
| `specGAtA` | Spec NewServer:508 | Proof NewServer (`wp_proofGAtA` :3074, `_keeps` :214), NewServerOneProof (`hF` :299, :381), NewServerOneLinked :45, Results :2037, dist/NewServerDist :37, AdequacyMember :144, etcdstart newServerMode :318/:356, etcdstart Link :152 |
| `specGAt` | Spec NewServer:407 | Proof NewServer :3246/:3392, Results :1989, etcdstart newServerMode :183/:218, etcdstart Link :244 |
| `specG` | Spec NewServer:154 | Proof NewServer :3430/:3576, Results :1936/:1983, auth/startServer :43, auth3/startMember :50, etcdstart StartMemberAuth :42, etcdstart newServerMode :53/:88, etcdstart Link :140 |
| `specRAt` | Proof NewServerRAt:371 (defs) | NewServerR (`wp_proofRAt` :3182, `wp_proofRG` :137/:3318), NewServerOneProof (`hR` :126, :382), NewServerOneLinked :45, Results :2100 |
| `specR` | Spec NewServerR:61 | NewServerRAt (`specR_of_RAt` :494), NewServerR (`wp_proofR` :3329/:3465), Results :2095, etcdstart newServerMode :466/:504, etcdstart Link :164 |
| `specG_dist` | Spec dist/NewServerDist:61 | dist/NewServerDist (proof :36), dist/server/MainLogger (hypothesis :83, applied :549), AdequacyMember (:144) |
| `specC` | Spec NewServerCrash:52 | **none** (the file is imported by MemberSlotAlloc, NewServerRAt, InvCrashImage) |
| `specCase` / `arm.law` | Spec NewServer:612 / NewServerArm:47 | NewServerOneProof, NewServerOneLinked, EtcdBootCOff :91/:98, ClusterStartCC :134/:139, MemberCrashBoot :194/:199/:523/:925, SlotRealize :696…:803, SlotNewServerC :58/:190, SlotNewServerF :58/:202, BootOnlyRobust :562/:569, RestartComp :361 |
| `specCaseComp` | RestartComp:318 | RestartComp (`specCase_iff_specCaseComp` :360), RestartGlue (:87, :417, :780, :783; `newServerR_of_specCaseComp` :72, `newServerF_of_specCaseComp` :402), CompPKLinked :107/:110, CompThmALinked :78/:81 |
| `NewServer.spec` | Spec NewServer:646 | none (`NewServer.wp_proof`, NewServerOneProof :381, proves it from `hF`/`hR`/`hU`) |

## Checklist

One box per file. **Class**: *S0* (waits for S0's shapes), *LPG* (waits for lease-promise-ghost), *E* (needs a
ruling on #84 first, questions Q1-Q3 below), *M5-crux* (moves with theorem A's custody, proving-2's), *free* (no
gate but the two branches). Every row but four (`NewServerArm`, `NewServerOneLinked`, etcdstart `Link`, `AdequacyMember`, which only follow the others) is LPG or S0 today.

### Server's own

- [ ] Spec `etcdserver/NewServer.lean`: defines `specG`, `specGAt`, `specGAtA`, `specCase`, `spec`. LPG, S0, E (Q1, Q2).
- [ ] Spec `etcdserver/NewServerR.lean`: defines `specR`. LPG. Movable: corollary of `specCase .solo (.stopped w)`
  (step 2).
- [ ] Spec `etcdserver/NewServerCrash.lean`: defines `specC`, no user. LPG. **Delete** (step 1; drop its import in
  MemberSlotAlloc, NewServerRAt, InvCrashImage).
- [ ] Proof `etcdserver/NewServer.lean`: core `wp_proofGAtA`; `wp_proofGAt`, `wp_proofG` derived. LPG. E (Q2).
- [ ] Proof `etcdserver/NewServerRAt.lean` (defs): defines `specRAt`, `specR_of_RAt`. LPG, S0. E (Q2).
- [ ] Proof `etcdserver/NewServerR.lean` (linking): core `wp_proofRAt`/`wp_proofRG`; `wp_proofR`. LPG. E (Q2).
- [ ] Proof `etcdserver/NewServerArm.lean` (defs): `arm.law := specCase`. M5-crux.
- [ ] Proof `etcdserver/NewServerOneProof.lean` (proof): `NewServer.wp_proof` from `hF`/`hR`/`hU`. LPG, S0.
- [ ] Proof `etcdserver/NewServerOneLinked.lean` (linking): `wp_NewServerOne`, `wp_NewServerSoloFresh`,
  `wp_NewServerSoloStopped`. The links the callers switch to.
- [ ] Proof `etcdserver/Results.lean`: exports G/GAt/GAtA/R/RAt. LPG. Shrinks as each form goes.

### dist, first start (no crash)

- [ ] Spec `dist/NewServerDist.lean`: defines `specG_dist`. LPG. **Delete** once MainLogger moves (step 3).
- [ ] Proof `dist/NewServerDist.lean`: `NewServer_dist.wp_proof` from GAtA. LPG. Delete with it.
- [ ] Proof `dist/server/MainLogger.lean` (proof): hypothesis `wp_NewServer_dist`. LPG. **Movable without a spec
  change:** take `specCase .solo (.fresh ctxs)`; its post goes into `memberBuiltLK false` (`MemberBuiltK.lean`:
  `isServerBuiltC` at `at₀` existential, which `srvBuiltS` is, `Start`'s form), as `SlotNewServerF.slotNS_fresh`
  already does from `specCase (.gen …) (.fresh _)`. MainLogger today goes `memberBuiltL` → `memberBuiltL_K` →
  `memberBuiltLK false`, so nothing downstream needs `srvBuiltG`. `specG_dist`'s `on` is vestigial (every server
  auth on since no-mode N3 m5a).
- [ ] Proof `dist/server/AdequacyMember.lean` (linking): passes `NewServer_dist.wp_proof wp_NewServerGAtA`; becomes
  `wp_NewServerSoloFresh`.

### dist, crash/robust (the case form at `.gen`, and the component custody)

- [ ] `dist/crash/EtcdBootCOff.lean`: theorem A's statement names `arm.law` at `(.gen …, .fresh)`/`(.gen …,
  .crashed)`. M5-crux (statement change: E then Upamanyu).
- [ ] `dist/crash/ClusterStartCC.lean`: `clusterStartDCC`'s `hNSF`/`hNSC`, the same two cases. M5-crux.
- [ ] `dist/crash/MemberCrashBoot.lean`: applies `arm.law`. M5-crux.
- [ ] `dist/crash/robust/SlotRealize.lean`, `SlotNewServerC.lean`, `SlotNewServerF.lean`: `I_slot`'s law (4) over
  `arm.law` at `.gen`. M5-crux (retire with `.gen`, or keep as the prototype's record).
- [ ] `dist/bootonly/BootOnlyRobust.lean`: `arm.law` at `.gen`. M5-crux.
- [ ] `dist/crash/robust/RestartComp.lean`: `CompCustody`, `specCaseComp`, `ofSrv`, `specCase_iff_specCaseComp`. S0,
  E (Q1).
- [ ] `dist/crash/robust/RestartGlue.lean`: the glues over `specCaseComp (compK …)`. S0, M5-crux.
- [ ] `dist/crash/robust/CompPKLinked.lean`, `CompThmALinked.lean`: `CompPKLaws.hSC`/`hSCF`. S0, M5-crux (their
  discharge is `NewServer.wp_proof` at the component case).

### auth

- [ ] `auth/startServer.lean`, `auth3/startMember.lean` (proof): hypothesis `specG`. LPG, E (Q3).

### etcdstart (and through it restartN, leaseN, putgetN, txnlinfaultsN, the k8s starts, cluster3, restart, lease*, watch)

- [ ] Proof `etcdstart/newServerMode.lean` (proof): `specG` (`spec`), `specGAt` (`specAt`), `specGAtA` (`specF`),
  `specR` (`specRestart`). LPG. `specRestart` movable now (step 2); the three first-start ones E (Q3).
- [ ] Proof `etcdstart/StartMemberAuth.lean` (proof): `specG`. LPG, E (Q3).
- [ ] Proof `etcdstart/Link.lean`: `wp_NewServerG/GAt/GAtA/R`. Follows the two above.
- [ ] `etc/link-lean-first-common.txt` :10, :29, :38, :45 (`etcdserver_NewServer+G/+GAt/+GAtA/+R: @`) and :24, :30,
  :39, :46 (`etcdstart_newServerMode*` over them). Follows.
- [ ] etcdstart's `Alloc.lean`, `Alloc3.lean`, `Alloc3On.lean`, `AllocN.lean`, `AllocNOn.lean` (and the server's
  `NewServerAlloc`, `NewServerAllocOn`): name no form; they allocate `memberBoot` (`NewServerAlloc`'s vocabulary),
  which `newServerMode`'s proof turns into the canonical pre's bundles through `MemberDirLaws`' intro laws
  (`envOk_intro`, `cfgOk_intro`, `kvMember_intro`, `srvReqIds_intro`, `lease.lessorFresh_intro`, `auth.namesFresh_*`,
  `rafthttp.memberNet_intro`, `snap.dirFresh_intro`). **"Uses it" = their output meets the canonical pre through
  those laws, checked when `newServerMode` moves**; no edit of their own expected. LPG (all seven).

### other

- [ ] `SpecPlan/Spec/go_etcd_io/etcd/server/v3/etcdserver/NewServer.lean`: the spec plan's own `NewServer.spec`.
  Check agreement (convergence rule) once the canonical text is settled.

## Can each form become a corollary of the canonical spec?

(f2n7's analysis at `2fca7d3a12`, re-checked at `6d8dab1e6d`.)

- **`specC`: delete.** No user, no proof; its content is `specCase .solo (.crashed _)` (a gated arm).
- **`specR`: yes.** Its pre is `specCase .solo (.stopped w)`'s through the intro laws (`srvMemberDir .solo (.stopped
  w)` is `srvDiskImageAt` with `restartNames`/`¬clusterNoSnap`; `bootContract _ (.stopped _)` is
  `bootstrapRestartContract ∗ retention = 0`); its post is `srvBuiltS` (`srvBuiltR_S`, `.rfl` after `startKV_restart`)
  and `srvLeaseRun (.stopped _)`, `srvModeOk (.stopped)` its `au = false ∧ lm ≠ revocable`.
- **`specG_dist`: deletable without a spec change** (MainLogger's route above).
- **`specG`, `specGAt`, `specGAtA` (etcdstart, auth): not as stated.** Their post is the first start's
  `srvBuiltG … at₀ = 0 ∗ srvBuildGap` and `lease.srvInv`; `specCase .solo (.fresh _)` gives `srvBuiltS` (`at₀`
  existential, `isServerBuiltC`'s form) and `srvLeaseRun` (`srvInvAt`). The conversions go one way (`srvBuiltG_S`,
  `isServerBuiltM_RC`, `lease.srvInv_srvInvAt`). etcdstart's `memberBuilt`/`memberBuiltL` (`Defs.lean:407`,
  `MemberLessor.lean:222`) hold `isServerBuiltM` at `at₀ = 0`, and 8 Spec files' posts name them (etcdstart
  `newServerMode`, `newServer`, `BuildServer`, `NewMember`; restart and restartN `build`/`newMember`). Q3.
- **`specRAt`, `specGAtA` as the core lemmas:** `specCase`'s solo cases are proved from them (`wp_proof_fresh`,
  `wp_proof_stopped`); `specRAt`'s pre (`bootstrapAtR` only) is weaker than `specCase`'s contract, so it is strictly
  stronger and cannot be derived. Q2.
- **`specCase` / `arm.law`:** the case form; theorem A's and `clusterStartDCC`'s statements name it at `.gen`. Retires
  into the component custody with M5's crux.
- **`specCaseComp`: not a corollary as it stands.** `NewServer.spec := ∀ K ds, specCaseComp K ds` would be false
  (`CompCustody` is a structure of arbitrary rows). Q1.

## Questions for E (#84)

- **Q1 (the canonical text).** How `NewServer.spec` quantifies over the component custody. Proposal: a constructor
  `SrvCustody.comp` carrying `compK`'s parameters (`DataN`, `CompRN`, `rows`, `Bt`, `BtF`, `SW`, `SW'`), with
  `srvMemberDir`/`bootContract`/`srvDirRun`/`srvDirErr`/`keeps` at `.comp` being `compK`'s rows. Then
  `NewServer.spec := ∀ κ ds, specCase κ ds` keeps its text, `specCaseComp (compK …) ds` is `specCase (.comp …) ds`
  (`Iff.rfl`), `specCaseComp` and `ofSrv` go, and `.gen` goes once theorem A is off it. Exact text after S0 lands.
- **Q2 (core lemmas).** May `specGAtA`/`specRAt` stay as the proof's internal lemmas (unexported, named as lemmas
  of `NewServerOneProof`'s cone, not `.spec` forms, out of `Results` and the Link list), or must their proofs be
  restated as the proofs of `specCase`'s two solo cases?
- **Q3 (first-start callers: etcdstart, auth).** (a) Strengthen the canonical `.fresh` post (at `.fresh`:
  `srvBuiltG ∗ srvBuildGap` at `at₀ = 0` and `lease.srvInv`, which imply today's rows), so `specG`/`specGAt`/`specGAtA`
  are corollaries and no etcdstart spec changes; this adds to the component case's `.fresh` proof (M5 crux, `hSCF`).
  Or (b) keep the post and move etcdstart's `memberBuilt`/`memberBuiltL` to `isServerBuiltC` (as dist's
  `memberBuiltLK`), restating 8 etcdstart/restart/restartN Spec posts and their `Start` consumers.

## Migration order

0. Wait for lease-promise-ghost and S0 to land; merge `lean`.
1. Delete `specC` (free after the gates).
2. `specR` as a corollary of `specCase .solo (.stopped w)`; `newServerMode.specRestart`'s proof and the Link list
   take `wp_NewServerSoloStopped`; `specR` deleted or kept as the derived corollary.
3. dist: MainLogger takes `specCase .solo (.fresh _)` into `memberBuiltLK false`; AdequacyMember links
   `wp_NewServerSoloFresh`; `specG_dist` and `NewServer_dist.wp_proof` deleted.
4. Q2's answer: GAtA/RAt made internal (Results, Link list).
5. Q3's answer: etcdstart (`newServerMode` ×3, `StartMemberAuth`), auth, auth3; then `specG`/`specGAt`/`specGAtA`
   deleted or corollaries. Alloc* checked through `newServerMode`.
6. Q1's answer, after S0: `SrvCustody.comp`, `specCaseComp` retired, RestartGlue/CompPK/CompThmA over `specCase
   (.comp …)`.
7. M5 crux (proving-2): theorem A off `.gen`; EtcdBootCOff, ClusterStartCC, MemberCrashBoot, SlotRealize,
   SlotNewServerC/F, BootOnlyRobust; `.gen` and `arm.law` retire.
