# Two-sided `leaseTTLsGeReq`: sizing (coordinator-E item 6(c))

Tree: `/shared/etcd-grove-ba0` (branch `rq-ttl2/2026-12-09`, head `7d248a11dd` = lean `3cacfd5ce8` + KVTableTTL).
Read-only. Fingerprint reachability was computed from `.lake/tcb.json` (head `7d248a11dd`): the `dh` graph
(the deep-fingerprint nodes) walked from each axiom.

All paths below are relative to `Proof/go_etcd_io/etcd/server/v3/etcdserver/` unless they start with `Spec/`,
`Proof/` or `.lake/`.

## 0. Corrections to the brief

- **`minLeaseTTL ≤ maxLeaseTTL` is not a `lessorCfg` premise on this tree.** `lease.lessorCfg`
  (`Proof/go_etcd_io/etcd/server/v3/lease/InvLessor.lean:1382-1388`) holds `lF "minLeaseTTL" lp ↦□ mt` and
  bounds nothing. No worktree under `/shared/etcd-grove-*` has such a conjunct either. If it lives on a
  lease-timing branch, that branch has not landed and I did not find it.
- **Today `minLeaseTTL` is an arbitrary int64.** See `NewServer.lean:755` and `NewServerR.lean:869`:
  `wp_ArbitraryInt as %minTTLsecs` stands for `int64(math.Ceil(minTTL.Seconds()))`. This is Go
  `server.go:341,346`, where `minTTL := time.Duration((3*cfg.ElectionTicks)/2) * heartbeat` wraps.
- **Go stores records exactly as the brief says.** `initAndRecover` (`lessor.go:808-834`) raises
  `lpb.TTL` in memory only. It never writes the bucket back (only `ForceCommit`). So a bucket record's TTL is always
  `grantTTL mt_X req`, where `X` is the member whose `Grant` wrote it. A snapshot carries those records unchanged.

## 1. Producers (who establishes `f`)

| # | Site | What it gives `f` | Upper bound there? From what |
|---|---|---|---|
| P1 | **Grant step.** `InvRest.lean:1439-1442` (`srvRest_applyG`, `hb`); `RestOn.lean:478-481` (mode-on twin); via `AppliedTable.lean:158-209` (`dispatchTable_ttls`, `dispatchTableA_ttls`) and `apply/GrantRest.lean:160` (`grantRestA_leasesF`: `f' id = t` at the new id) | the record's TTL `t`, with `apply.grantTTLOk rq t` (`apply/Chain.lean:580`, lower bound only) | **Not available today.** `t` comes from `apply.isApplyLessor`'s Grant clause (`apply/Contracts.lean:461-462`: `⌜sint.Z ttl ≤ sint.Z t⌝` only). That clause is derived in `apply/LessorDerive.lean:334-337` from `lease.lessor.Grant.spec`'s post (`Spec/.../lease/lessor__Grant.lean`: `∃ mt, minLeaseTTL ↦□ mt ∗ ttl ↦□ grantTTL mt ttl`), so `t = grantTTL mt ttl ≤ max ttl mt`. Missing: `mt ≤ B`. That needs a per-member fact about the lessor's `minLeaseTTL` (see §3). Given `mt ≤ maxLeaseTTL`, an applied grant has `g.ttl ≤ maxLeaseTTL` (`leaseGrantOk`), so `t ≤ maxLeaseTTL`. |
| P2 | `apply/applierV3backend__LeaseGrant.lean:202` (`grantTTLOk_of … Htge`, success) | `t` from P1's clause | Same as P1 (`Htle` would come from the extended clause). |
| P3 | `grantTTLOk_w` / `grantTTLOk_of … (le_refl)`: `applierV3backend__LeaseGrant.lean:124` (rejected), `applierV3Capped__LeaseGrant.lean:73`, `applierV3Corrupt__LeaseGrant.lean:73`, `ApplyRec.lean:251`, `uberApplier__Apply.lean:123`, `uberApplier__dispatch.lean:143,873`, `ApplyCmpArm.lean:652` | `t = g.ttl` (the request's own TTL) | **Yes, trivially, in the relative form** `t ≤ max g.ttl B`. Not in an absolute form `t ≤ B`: a rejected request's `g.ttl` may exceed `maxLeaseTTL`. So the per-request bound must be relative. |
| P4 | Empty-table images: `InvImage.lean:108`, `ImageLeases.lean:94`, `SnapRecvOn.lean:253`, `EtcdServer__applySnapshot.lean:320`, `InvRest.lean:1306`, `SnapSendBranch.lean:574` | `fun _ => 0` / `of_ids_nil` / `_nil` | Yes, vacuous (empty table). |
| P5 | Revoke and other non-grant steps: `RestOn.lean:542`, `ApplyCmpArm.lean:878` (`leaseTTLsGeReq_sub`); the congr steps | the old `f` on a subtable | Yes. `_sub` and `_congr` keep any per-entry property. |
| P6 | **Snapshot receive / restore.** `EtcdServer__applySnapshot.lean:172-173` (`imageLeasesAtT_recs`, then `obtain ⟨f, hfT, hfb⟩ := hleaseI`), `SnapApplyPost.lean:160`, `SnapApplyRest.lean:57` | the image's `f`, passed through to the receiver's `srvRest` | Passes through from the image certificate (`SnapImageFactsOn.hlease`, `SnapRecvOn.lean:368`; `imageLeasesAtT`). That is a **cluster-shared** object (sender's TTLs), so `B` must be one constant for every member. |
| P7 | **Snapshot send.** `SnapSendBranch.lean:509-574` (the image `bkRestAtL`/`imageRestAt` from the sender's `srvRest`) | the sender's `f` | Passes through. |
| P8 | **Restart / disk image.** `NewServerRFacts.lean:546-620` (`HbkR : bkRestAtNAL …`, `obtain ⟨f, hf, hb⟩`), `NewServerR.lean:970-977`, `BootRestartImg.lean`, `StopImage.lean:106`, the dist crash images | the disk image's `f`, passed through | Passes through from `imageRestAt`/`bkRestAtNAL` (in `srvDiskImage`). |
| P9 | **Initial image (first start).** `NewServer` | no records: the lease bucket is empty / boot | Vacuous. |

Summary: the only real producer is P1/P2, the grant. Everything else is vacuous or a pass-through. The
pass-throughs only need the bound to live inside the same `∃ f` (design (a) does that for free).

## 2. Consumers

- **The lessor-recover path that the floor will read.** Neither `lease.lessor.Recover.spec`
  (`Spec/.../lease/lessor__Recover.lean`) nor `NewLessor.spec` (`Spec/.../lease/newLessor.lean:55-65`,
  `NewLessor.lean:292-302,332-342`) reads an upper bound. Their posts are exact: `lessorAt … (recTTLs mt recs)`,
  with `minLeaseTTL ↦□ mt` (Recover: `∃ mt`; NewLessor: `cfg.MinLeaseTTL'`). The only TTL premise they take
  is the lower bound `sint.Z (reqOf x.1) ≤ sint.Z x.2.1`. **Their specs need no change.** The callers derive
  the bound from `recTTLs mt recs ≤ max (max recs) mt`:
  - `ImageLeases.lean:317` `imageLeasesAtT_recs` gains a conjunct `∀ x ∈ recs, sint.Z x.2.1 ≤ B` (from `f`'s upper bound).
  - Its two users thread that conjunct to wherever the lease-timing invariant wants the history TTLs bounded:
    `EtcdServer__applySnapshot.lean:173` (snapshot) and `NewServerR.lean:975-977` (restart).
  - Plus one pure lemma, `recTTLs_le` (TTLs ≤ B given records ≤ B and `mt ≤ B`). `mt ≤ B` comes from the lessor fact in §3.
- **Grant's stored TTL.** It does not need the bucket: `lsF "ttl" l ↦□ grantTTL mt ttl` is in
  `lessor.Grant.spec`'s post. It needs only the same `mt ≤ B` fact.
- **The rest-image laws** only pass `f` through: `srvRestAt` (`InvRest.lean:968-971`), the laws at
  `InvRest.lean:1144,1199,1214`, `KVModelM.lean:165,180`, `ApplyRDefs.lean:397,415,477,490`, `ApplyCmpArm.lean`
  (5 `hfb` sites), `RestOn.lean` (5), `SnapSendBranch.lean` (3), `StopImage.lean:106`, `SnapApplyPost`/`SnapApplyRest`,
  `RestLeased.lean:30-37` (`bkRestAtL`, `bkRestAtL_of_rb`), `InvImage.lean:195-230` (`bkRestAtNAL`, `imageRestAt_rest`),
  `ImageLeases.lean:53,61` (`imageLeasesAt(T)`). None of them reads the bound. The lease-timing invariant would
  be the first real reader, and it is not on lean.

## 3. Where `B` comes from (cluster-wide)

Existing facts that name `minLeaseTTL`:

- `lessorCfg` (`InvLessor.lean:1385`): unbounded `mt`.
- `newLessor`/`NewLessor` posts: `minLeaseTTL ↦□ cfg.MinLeaseTTL'`.
- `Grant`/`Recover` posts: `∃ mt`.
- `NewServer.lean:749-755` and `NewServerR.lean:863-869`: arbitrary `minTTLsecs`.
- Deployments fix `TickMs` 100 and `ElectionTicks` 10, so `MinLeaseTTL = ⌈1.5⌉ = 2`:
  `Proof/.../examples/etcd/dist/server/MemberDefs.lean:143-144`, `examples/lib/etcdstart/Defs.lean:152,186`,
  `examples/etcd/leaseexpiry/Defs.lean:117`. `mvccfull/runner__open.lean:107` uses `MinLeaseTTL: 1`.
- **There is no cluster-wide field.** `KVNames` (`InvRequest.lean:192`) has none.

**Recommendation: no `mtAll` field. Take `mtAll := maxLeaseTTL`, a constant, with a per-member premise
`minLeaseTTL ≤ maxLeaseTTL`.**

- Then `B = max(maxLeaseTTL, mtAll) = maxLeaseTTL`. Every member's records satisfy it, so the shared image
  certificates need no names.
- Why not a field: `KVNames` is in the deep-fingerprint closure of **24 axioms**: every `etcd_dist.authd.*_dist`,
  `Watch_dist`, `RequestProgress_dist`, `monitorClusterVersions`, `monitorStorageVersion`, `etcd_noRefusal`,
  `leaseTimeToLive`, `rangeStream`, `Serve_dist`, `NewPeerHandler_dist`. A `KVNames.mt` field moves all 24,
  as `ReqNames.lw` moved its seven in d6 B2.

Where the premise goes:

- (i) A sealed `lease.minTTLCfg cfg : Prop`, modelled on `raftNode.bootCfg` (`RaftNodeApi.lean:32`): Go's wrapped
  `Duration((3*ElectionTicks)/2) * (TickMs*1e6)` is at most `9e18` ns. Plus `_of` at `TickMs = 100`, `ElectionTicks = 10` (`decide`).
- (ii) Added to `MemberDir.cfgOk` (`MemberDir.lean:224`) and to the premises of `Spec/.../etcdserver/NewServer.lean`
  and `NewServerR.lean`. None of these is in any axiom's closure (checked: `MemberDir.cfgOk`, `raftNode.bootCfg`,
  `lease.bootCfg`, `NewServer` specs: none). `bootCfgOk` IS in the closure of the bootstrap axioms. **Do not put it there.**
- (iii) After the ceilpin bump, `minTTLsecs ≤ ⌈secs⌉ ≤ 9e9` replaces `wp_ArbitraryInt`.
- (iv) A lessor-side fact `mt ≤ maxLeaseTTL`, either:
  - (iv-a) a conjunct of `lessorCfg`, which needs a premise `sint.Z cfg.MinLeaseTTL' ≤ maxLeaseTTL` on
    `newLessor`/`NewLessor` specs. `lessorCfg` and the lessor specs are in no axiom's closure. Callers to discharge:
    `NewServer` (h24), `NewServerR` (3), `mvccfull/runner__open`, `dist/MemberLessor.lean`. Or
  - (iv-b) an extra hypothesis of the `isApplyLessor` derivation (`LessorDerive.lean:272`).
  - (iv-a) is cleaner: Recover's post `∃ mt, minLeaseTTL ↦□ mt` then agrees with `lessorCfg`'s cell, which gives the restore-side `mt ≤ B`.

Alternative with **no premise at all**: `B := 9223372037`. If the ceilpin rule gives `≤ ⌈x⌉` and
`Seconds() ≤ 9223372036.85` for any `Duration`, this bound is unconditional. But `Duration(9223372037)*time.Second`
overflows int64, which is exactly what `refresh` computes. **Lease-timing must say whether its floor needs
`B*1e9 < 2^63`.** If it does, the premise is unavoidable, and in real Go a huge `ElectionTicks*TickMs` really does
wrap the expiry.

## 4. Axioms, top-level statements, fingerprints

- **No axiom's text names** `leaseTTLsGeReq`, `restLeasesWith`, `imageLeases*`, `bkRestAt*`, `srvRest*`. **No axiom text changes.**
- **Deep fingerprints that move, either design:**
  - `etcd_dist.Serve_dist.wp_proof` and `etcd_dist.NewPeerHandler_dist.wp_proof` reach `leaseTTLsGeReq` and `restLeasesWith`:
    - `Serve_dist.spec → etcdstart.memberUpL → srvStopRight → srvDoneInv → srvDiskImage → srvDiskImageAt → imageRestAt → bkRestAtNAL → leaseTTLsGeReq`
    - `NewPeerHandler_dist.spec → srvNetMember → srvProcOk → srvNet → srvImageM → srvImageOn → dbImageOn → imageRestAtOn → bkRestAtNAL → leaseTTLsGeReq`
  - `EtcdServer.leaseTimeToLive.wp_proof` and `EtcdServer.rangeStream.wp_proof` (and the two above) reach
    `apply.grantTTLOk` and `apply.isApplyLessor`:
    - `… srvKVInvsU → srvUberOn → apply.uberKVC → uberOwn → applierSpecW → applierSpec → applierTriples → grantPost → grantTTLOk`
  - So making the grant's per-request bound two-sided (needed for P1 in both designs) moves these **4**. These are
    the same four "§13.7" axioms that moved in d6 B1/B2. It needs E's `--check --update` approval and the
    `d6-*` collections refreshed.
  - Not reached by any axiom: `srvRest`, `srvRestM`, `srvRestAt`, `bkRestAtL`, `imageAt`, `imageLeasesAt(T)`,
    `SnapImageFactsOn`, `lessorCfg`, `lease.grantTTL`, `recTTLs`, the lessor specs, `MemberDir.cfgOk`, the `NewServer` specs.
- **Top-level statements: no new premise.**
  - No `TopLevelRobustness` statement reaches `leaseTTLsGeReq`. Its 102 reaching roots are intermediate exported
    results (`wp_NewServerG*`, `wp_NewServerR*`, `server_*`, `etcd_all_Main`, `restart*_Main`, and kvremote's
    `kvMemberBoot`/`kvShares_*` lemmas).
  - The new `lease.minTTLCfg` premise lands on the `NewServer`/`NewServerR` specs and `MemberDir.cfgOk`. It is
    discharged inside by the deployments' literal config. **Flag: this is a new premise on `wp_NewServer*`**, an
    exported result but not a top-level theorem.

## 5. Designs

**(a) Generalize in place (recommended).** Same name and signature. The body becomes
`∀ p ∈ T, sint.Z p.2 ≤ sint.Z (f p.1) ∧ sint.Z (f p.1) ≤ maxLeaseTTL`, an absolute upper bound. This works because
the table's TTLs are already ≤ `maxLeaseTTL`. `kvTableOf_ttlLeMax` is then not even needed by the producer: an
applied grant has `leaseGrantOk`. `apply.grantTTLOk` becomes relative: `g.ttl ≤ t ∧ t ≤ max g.ttl maxLeaseTTL`.

Lines:

| Change | Lines |
|---|---|
| `KVModelDefs.lean:306-321`: the def and four lemmas | ~10 |
| `Chain.lean:580-594`: `grantTTLOk` and `_w`/`_of` | ~10 |
| `AppliedTable.lean:158-209`: the grant case | ~10 |
| `Contracts.lean:461-462` and `LessorDerive.lean:334-337`: the clause and its derivation | ~20 |
| `applierV3backend__LeaseGrant.lean:202` and the other `grantTTLOk_of` sites | ~5 |
| `ImageLeases.lean:317`: the new conjunct, plus `recTTLs_le` | ~25 |
| The lessor fact (iv-a): `InvLessor`, `newLessor` proof, two specs, ~6 callers | ~50 |
| `lease.minTTLCfg` with `_of`, `NewServer`/`NewServerR` premises, `MemberDir.cfgOk`, etcdstart/dist discharges, the ceilpin use at `NewServer.lean:755` and `NewServerR.lean:869` | ~80-120 |

The ~80 pass-through sites are untouched. **Total ~210-250 lines. One session**, after the ceilpin pin lands. The
cost is in builds: `KVModelDefs`, `Chain`, `Contracts` are wide, so it is a near-full server rebuild, plus the
4-axiom fingerprint approval.

**(b) A separate `leaseTTLsLe f` conjunct.** The same grant, lessor and `NewServer` plumbing (~170 lines), and the
same 4 fingerprints. On top of that, the conjunct threads through:

- 5 image definitions: `srvRestAt`, `bkRestAtL`, `bkRestAtNAL`, `imageLeasesAt`, `imageLeasesAtT`;
- every `∃ f` pack and unpack (the 25 `restLeasesWith` files, ~60-90 sites);
- ~45 `hfb` hypotheses;
- the laws in `InvRest`, `KVModelM`, `ApplyRDefs`.

**~+200-300 lines, 1.5-2 sessions.** It has no fingerprint advantage, because `bkRestAtNAL` and `grantPost` move in
both. It also breaks the one-canonical rule: two predicates over the same `f` and `T`, always together.

**Recommend (a).** If the name should match the new meaning, a mechanical rename (`leaseTTLsOk`) is
a separate ~80-site sed, optional.

---

## Summary (15 lines)

1. The only real producer is the grant: `InvRest.lean:1439`, `RestOn.lean:478`, via `AppliedTable.lean:158` and `apply.grantTTLOk` (`Chain.lean:580`). Every other producer is vacuous (empty table) or a pass-through: snapshot send/receive, restart disk image, revoke via `_sub`.
2. The grant's upper bound is not available today. `isApplyLessor` (`Contracts.lean:461-462`) keeps only `ttl ≤ t`, though `lessor.Grant.spec` gives `t = grantTTL mt ttl`. What is missing is `mt ≤ B`.
3. Correction: `minLeaseTTL ≤ maxLeaseTTL` is NOT in `lessorCfg` (`InvLessor.lean:1382`). `minLeaseTTL` is `wp_ArbitraryInt` at `NewServer.lean:755` and `NewServerR.lean:869` until the ceilpin bump.
4. Consumers: the Recover/NewLessor specs need no change (exact `recTTLs mt recs` posts). `imageLeasesAtT_recs` (`ImageLeases.lean:317`) gains `recs ≤ B`; `applySnapshot.lean:173` and `NewServerR.lean:975` thread it.
5. `B`: recommend `mtAll := maxLeaseTTL` (constant). The per-member premise `lease.minTTLCfg cfg` is sealed like `raftNode.bootCfg` and goes in `MemberDir.cfgOk` and the `NewServer`/`NewServerR` specs. Deployments (TickMs 100, ElectionTicks 10, so mt = 2) discharge it.
6. Do NOT add a `KVNames` field: `KVNames` is in 24 axioms' fingerprint closure. Do NOT put the premise in `bootCfgOk`: it is in the bootstrap axioms' closure.
7. Lessor side: add `mt ≤ maxLeaseTTL` to `lessorCfg`, with a premise on the `newLessor`/`NewLessor` specs (6 callers). None of these is in any axiom's closure.
8. No-premise alternative: `B = 9223372037` (any Duration's ceil-seconds). But `Duration(B)*Second` overflows in `refresh`, so lease-timing must say whether it needs `B*1e9 < 2^63`.
9. No axiom text changes. No axiom text names these predicates.
10. FINGERPRINTS move for 4 axioms in either design: `Serve_dist` and `NewPeerHandler_dist` (via `bkRestAtNAL → leaseTTLsGeReq`), `leaseTimeToLive` and `rangeStream` (via `grantPost → grantTTLOk` / `isApplyLessor`). These are the same four §13.7 axioms as d6 B1/B2. E's `--update` approval is needed.
11. NEW PREMISE flag: `lease.minTTLCfg cfg` on the `wp_NewServer*`/`wp_NewServerR*` specs and `MemberDir.cfgOk` (exported, not top-level). No `TopLevelRobustness` statement changes.
12. Design (a): generalize in place. Body `p.2 ≤ f p.1 ∧ f p.1 ≤ maxLeaseTTL`; `grantTTLOk` relative (`t ≤ max g.ttl maxLeaseTTL`, so rejected grants stay trivial). The ~80 pass-through sites are untouched.
13. (a) is ~210-250 Lean lines and 1 session after the ceilpin pin lands. Most of it is `NewServer`/lessor plumbing (~130-170). There is a near-full server rebuild.
14. Design (b) (separate `leaseTTLsLe`) adds ~200-300 lines (5 image definitions, ~60-90 `∃ f` sites, ~45 `hfb`), 1.5-2 sessions, with no fingerprint saving.
15. Recommend (a), with `B = maxLeaseTTL`, lessor fact (iv-a), and a ledger entry before the spec edits (`grantTTLOk`, `isApplyLessor`, `newLessor`/`NewLessor`, `NewServer`/`NewServerR`).
