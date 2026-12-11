# Lease timing, stage B: the lessor ghost, the promises' authority, and the floor (design, for review)

**Size: about 6,150 lines (±800) on this side, above the 5k mark** (§8; r3 dropped the lease budget, r4 the
token's moves; etcd-grove-03's `pf` side, about 150-250, and their claim row, 100-200, are theirs).

**Held (re-review 2, #90 7512245450):** step 4 onward waits for the fork's combined pin with the saturating sum
(N2, decided: B1 = (c) with saturation, Upamanyu #90 7512315263), `promoteDelay`'s own saturation (§0), etcd-grove-03's `pf` floor and claim row (N1, r4), and fix12's TTL cap (N4),
pinned only after Upamanyu rules on the driver edits (#90 7513643486).
This is r3 (below). The server side above the lease package is most of the size: the promote token and its
crash homes (H2, N1), `remainingTTL = 0` (H4), the epoch owner in `W` (M2), the lessor's clauses (M3), `τ0` on
the renew path.

#90, item 1, choice (A) (coordinator-E 7510851262). This note is the design, written before any code. It
closes the `KV-DEP: §10` `sorry` of `EtcdServer.revokeExpiredLease.wp_proof` without a vacuous closure and
without an interim axiom. `renewMint.law` becomes a lemma that `leaseRenewAsPrimary.wp_proof` proves.

**Revisions.**
- r14 (2026-12-09, session "nowwall", branch `lease-nowwall/2026-12-09` off r13): **r13 (e) item 2 done: an
  in-class refresh keeps its monotonic reading, in `Lease.refresh.spec`.** Ledger entry 2026-12-09. The clock read's
  specs (`time.now`/`runtimeNow`/`Now.atomicSpec`) pass on, under `ClockStepSat ReadingCond`, the reading's wall
  seconds in Go's window and before 2125 and `0 < mono < 2^62` (from `readAU`'s `R prev …`, which `now`'s proof already
  had; `readAU` and its `Q τ mono` unchanged); `Now.atomicSpec` adds `∃ sec`, Perennial's "in window ⇒ `hasMono`" and
  the packing `uint.Z t.wallSec = sint.Z sec + 2682288000` (`now_wall_bits`, `now_wall_sec`); `Add.monoSpec` gains
  the keep direction for `0 ≤ d` (the seconds field plus `d`'s seconds and the carry below `2^33`, `ext + d < 2^63`;
  not Perennial's `addMonoOk`, whose borrow margin fails at a 1885 reading); `refresh.spec`'s post gains `ClockStepSat
  ReadingCond → 0 ≤ extend ≤ promoteDMax → 0 ≤ ttl ≤ 946080000 → e'.hasMono` (`ttl` the TTL the refresh adds), proved
  from `inclass_keeps_mono`. `ReadingCond` relates `sec` and `mono` in nothing more than their separate bounds, and
  needs nothing more here. No axiom, no `sorry`, no Perennial change needed (`notes/perennial-changes.md`, the packing
  and the margin as proposals). Left of r13 (e): items 1, 3, 4.
- r16 (2026-12-09, step 4 session "s4lease, the split"; coordinator-E's direction for this session: H4 deferred):
  **(a) H4 is not needed for the floor.** `xClass mt rr D T Rm` now bounds, per lease, the TTL the refresh *adds*
  (`addedTTL r t := if 0 < r then r else t`, `addedTTL_sint`: `Lease.refresh.spec`'s `if 0 < r then r else t` over
  words), with `Rm` the leases' `remainingTTL`s beside `T`'s stored TTLs; `xClass_of_cfg` takes `Rm id = some r → r ≤
  MaxLeaseTTL` (which H4's `r = 0`, or a `Checkpoint` bound, gives). `Lease.refresh.spec`'s posts are already over
  the added TTL, so the floor's per-lease `t` (`XEntry.t`) is the added TTL; H4 stays §1.2's plan for other reasons
  (recovered leases), not a dependency of the floor. **(b) `Promote`'s sort, decided classically**
  (`SortByExpiry.lean`): `promoteSortC ls s E T0` (`¬ leasesNoExpiry`, `xS3`, every lent expiry monotonic with a key
  in `(0, T0 + pileB]`), `promoteSortG` (`some (expiryGap s E T0)` under it, `none` otherwise), one sorter state
  `sorterRE` for both (`sorter_promote`; the `none` arm `sorter_byExpiryRE`, `Less` lending nothing),
  `sortStart_promote`. `Promote` lends the halves (`leaseMeta_lendE`: the halves as a list at `E id`, the rest of
  each lease as a map of `leaseMetaE γl id l (E id)`; `leaseMeta_joinE` the way back, at any `E` the two agree on),
  sorts, joins. `T0` is `startNano`'s reading for now (item 4 moves it to the last first-loop reading); `s` is
  `startNano` (`time.isPkgInit_startNano`). `xClass` is not yet in `promoteSortC`: "in class → `promoteSortC`" is
  the bridge item 4 needs from the first loop (each in-class refresh keeps `hasMono`, its key `a + D + t·10^9` with
  `a ≤ T0`). **(c) r13 (e) (3) done: the start is a boot reading.** `epochStart γl ε τs ms D` holds `∃ a, xAnchor a
  ∗ ⌜a.2 = τs ∧ sint.Z a.1 = ms⌝` (moved below `xAnchor` in `InvLessor.lean`); `lessorTimeMu_start`/`_startO` take
  the anchor (`Promote`: the first refresh's `leaseAnchor_xAnchor`, moved to `InvLessor.lean` from
  `LessorTimeTie.lean`). With an entry's `xAnchor x.a`, `Clock.readingDrift` and the real-time order
  (`driftOk_of_pair`) give `promote_entry_floor`'s `driftOk s x.a`. No spec changed (`epochStart` is read by no
  spec). **(d) Item 4, not done; what it needs, found by this session** (in order): (1) the second loop keeps the
  halves lent (`leaseMeta_joinE` after it, not after the sort): each `Remaining()` lends lease `n`'s half
  (`expiryFrag … (some (½, E' a.2))`, `E'` the lent values updated at the piled leases, equal to `E` past `n`), a
  piled lease's refresh rejoins its half with its `leaseMetaE`; (2) `Remaining()`'s reading `< 2^62` under S3
  (`inclass_gap`'s ranges, `pileInv_pile`'s `hτl2`): `remainingAt` gives only `machineClockLb mono`, so either
  `remainingAt` passes on the reading's bound (a spec change, as `refresh`'s `leaseAnchor_mono_lt`) or a clock lemma
  `machineClockLb m ⊢ ⌜S3 → m < 2^62⌝` (Perennial: the bound is the boot's last reading's); (3) the piled refresh's
  reading at or after the window's (`promote_floor_piled`'s `τ ≤ x.a.1`, `s ≤ x.a.1`): `Lease.refresh.spec` reads
  at `readAU clockMinReading`, so a spec change: a bound `r0` with `machineClockLb r0` in the pre and `r0 ≤ a.mono`
  in the post (the proof reads at the larger of `r0` and `startNano`'s reading); the real-time order for the drift
  from `readAU`'s `ownRealTime` and the start's `realTimeLb` (`realTimeLb_valid`, a `readAU` wrapper); (4) the IH:
  `∃ mτ, machineClockLb mτ ∗ ⌜promoteSortC … ∧ class → pileInv K ls' s T1 tgt n (sint.Z mτ) bw nw ex⌝`, `T1` from
  `sortGapOut`'s `clkAt`, `tgt = 3·rr/4` (`class_target`), and per piled lease `promoteSortC → e'.hasMono →
  floorOk`, per first-loop lease `xS3 → in class → floorOk` (`promote_floor_first`).
- r17 (2026-12-09, step 4 session "s4lease, the second loop"): **r16 (d) items 1-3 done; item 4 prepared.** (1) The
  second loop keeps the halves of the leases still to come lent: `pendMeta γl ls' E n id l` (`SortByExpiry.lean`) is
  `leaseMetaE` at the sort's `E id` for an id in `ls'.drop n` and `leaseMeta` otherwise; the loop holds it as a map
  beside the list `[∗list] p ∈ ls'.drop n, expiry p.1 ↦{½} E p.2`; `pend_take` hands lease `n` its half and part
  and takes it back as `leaseMeta` (at any expiry: the piled refresh's); `pend_init`/`pend_done` are the ends. This
  replaces r16's plan of a lent map `E'` updated at piled ids and the join after the loop: a visited lease's value
  is never needed again. Each `Remaining()` is lent its half (`expiryFrag_some`), so its `remainingAt` is about `E a.2`.
  (2) Ledger 2026-12-09: `remainingAt`'s right disjunct gains `⌜xS3 → e.hasMono → 0 < mono ∧ mono < 2^62⌝`
  (conditional on `hasMono`: an unset expiry reads no clock). (3) Same entry: `Lease.refresh.spec` takes `r0`, pre
  `machineClockLb r0`, post `r0 ≤ a.mono` (the proof reads at the larger of `r0` and `startNano`'s reading; no
  `readAU` wrapper was needed yet: the real-time order for the drift is left to the floor step). Callers: `Grant`
  (`machineClockLb_min`), `Promote`. (4, prepared) `Promote` threads a clock bound through both loops: the first
  loop's refreshes (`T0` = the last, the sort's start), `sortOut_promote` (the sort's end `T1` and a bound `mS ≥ T1`,
  under `promoteSortC` `T0 ≤ T1` and the output near-sorted within `T1 − T0`), the first `Remaining()` at `mS`, each
  loop `Remaining()` at the loop's bound (`remainingAt_clk`: the new bound, and under `¬ leasesNoExpiry`, S3 and
  `hasMono` its range and exact value), the piled refresh at the window's reading. `promote_rem_exact` turns that
  into `promoteSortC`'s `rem = key − m`; `pileInv_later` lifts the invariant to the refresh's reading.
  **Left for item 4:** the IH's pure conjunct, proposed as `⌜∀ sE, 1 ≤ sE → sE ≤ T0 → Cx → pileInv (expiryKey s0
  E) ls' sE T1 tgt n mτ bw nw ex⌝` (quantified over the epoch's start, so the first loop's start tracking can come
  separately; `Cx := promoteSortC … ∧ 2 ≤ rr ≤ 1333333333`), which needs: the target's word (`targetExpiresPerSecond`,
  `3·rr/4` in Go's `int`; `class_target` for the `tdiv`, a `sdiv` lemma as `SatArith.lean`'s), the branch conditions
  from `wp_if_destruct` (in this loop its `Hif` comes out as `#(decide P) = #true`, the exit's goal as `if decide
  (#(decide P) = #false) = true then … else False`: converted by hand, `GoGlobalContext.intoVal_inj_bool`), `hPD`'s
  post (dropped today), the refresh's `r0 ≤ a.mono` (dropped today); then the first loop's start (`1 ≤ ms ≤ T0`,
  from `lessorTimeMu_startO`'s reading) and the per-lease floor (`promote_floor_piled`/`_first`, with the drift's
  real-time order).
- r18 (2026-12-09, step 4 session "s4lease, item 4"): **r17's item 4 done; no spec changed.** (1) **The second
  loop's pure invariant** `promoteLoopInv ls ls' s E T0 T1 rr n τ bw nw ex` (`SortByExpiry.lean`): for every epoch
  start `1 ≤ sE ≤ T0`, under `promoteSortC ls s E T0` and an in-class rate `2 ≤ rr ≤ 1333333333`, `pileInv` over the
  keys at the target's word `sdiv (3·rr) 4` (`target_word`: in `[1, 10^9]`). Its steps `promoteLoop_init`/`_newwin`/
  `_count`/`_pile` take what `Promote` has: `remainingAt_clk`'s fact (`remFact`), the branch conditions (`wp_if_destruct`
  leaves them plain in these two `if`s: `¬ nw < rem`, `¬ ex + 1 ≤ tgt`), `promoteDelay`'s post, the refresh's
  `r0 ≤ a.mono` (the piled refresh's reading after the window's). (2) **The epoch's start**: the first loop's
  invariant holds `(⌜p = 0⌝ ∗ lessorTimeMuFresh) ∨ (lessorTimeMu ∗ promoteStarted γl (ε+1) D mτ)` (`LessorTimeTie.lean`:
  `promoteStarted` is the start `s`'s `epochStart`, `xAnchor`, `realTimeLb`, `s.mono ≤ mτ` and `xS3 → 1 ≤ s.mono`;
  `lessorTimeMu_startP` records or keeps it at each refresh); after the loop, with a lease in the map, the start `sa`
  with `sa.mono ≤ mT` (the sort's start `T0`). (3) **The floor per refresh**: `promoteEntry ε a m t` (the `.promote`
  entry: anchored at the refresh's reading, `E = reachBound a m`); `driftOk_of_pair_mono` (`PromoteFloor.lean`) gets
  the drift bound from the start to a reading whose monotonic value is at least the start's from the pair bound alone
  (`ρ < 1`: a reading earlier in real time but not in monotonic value would break the pair bound), so **no `readAU`
  wrapper with `realTimeLb_valid` is needed**; `xAnchor_pairOk` (`Clock.readingDrift` of two `xAnchor`s, under S3).
  `Promote` derives per first-loop refresh `xS3 → e'.hasMono → 0 ≤ extend → floorOk τs D (promoteEntry …)`
  (`promote_floor_first_at`) and per piled refresh `xS3 → e'.hasMono → promoteSortC → rate in class → floorOk …`
  (`promoteLoop_floor_piled`, `pileInv_pile`'s delay fact at the refresh's reading). These are `have`s for now: the
  swap (r13 (b)) appends the entries and consumes them. Left: the swap (the `.promote` appends, the start recorded
  only in class), "in class → `promoteSortC`" from the first loop (r16 (d) (4)'s bridge: each in-class refresh keeps
  `hasMono` with key `a + D + t·10^9`, `a ≤ T0`), and a refresh whose expiry loses its monotonic reading (no floor
  fact; out of class).
- r19 (2026-12-09, step 4 session "s4lease, the bridge and the tie under S3"; (B) not landed on `lean`, so
  `NewServer*`, `SnapApplyIsServer` and the `applySnapshot` walk untouched): **the bridge done; the tie under S3;
  the swap stopped at the lessor side.** No spec changed, no ledger entry, no fingerprint moved (`lessorTimeMuT` is
  still outside `lessorMu`). (1) **The bridge** (r16 (d) (4); `SortByExpiry.lean`): `Promote`'s first loop holds
  each lease as `leaseMetaF γl id l (Rm id) (T id) P` (its `leaseMeta` at its remaining TTL and TTL words, chosen
  once before the loop, `leaseMetaF_init` over `bigSepM_choose`; its expiry with the fact `P`), `P` for a visited
  key (`keys.take p`) its `firstFact s D r t m e`: under `xS3`, `0 ≤ D ≤ promoteDMax` and the added TTL in
  `[0, MaxLeaseTTL]`, a monotonic expiry with its key `ext' + s` in `(0, m + pileB]` (`firstFact_refresh` from the
  refresh's posts: the class's `hasMono`, the monotonic sum, `leaseAnchor_mono_lt`; `startNano`'s value read before
  the loop). After the loop `leaseMeta_lendP` lends the halves with the facts, and `promote_bridge_class`:
  `xClass mt rr D (T as a map) (Rm as a map)`, S3 and `¬ leasesNoExpiry` give `promoteSortC ls s E T0` (in
  `Promote`, `_Hbridge`, for the start record the swap makes only in class). (2) **Ruling Q1**: `xTie`/`xTieLoose`
  are `xS3 → …` (the definition `Remaining.spec` takes); `lessorTimeMuT_peek`/`_renew` take `hS : xS3`;
  `lessorTimeMuT_update_noS3` keeps the ties through any record write when S3 fails (the writers' classical split).
  (3) **The swap does not land this session**, as instructed: `Recover` must keep the "forever → not primary" tie
  (`hv` (i)), which needs Q3's `epochEnded`, threaded from `applySnapshot` (a (B) file). **What the server must
  pass** (for (B)'s owner or the next session once (B) lands): `lessor.Demote.spec` pre `+ epochHalf γl ε`, post `+
  epochHalf γl ε ∗ epochEnded γl ε` (and every record `forever`, `lessorTimeMuT_demote`); `EtcdServer.leaseDemote.spec`
  the same, from the apply thread's `epochHalf`; `lessor.Recover.spec` pre `+ epochHalf γl ε ∗ epochEnded γl ε`, post
  `+ epochHalf γl ε` (`lessorTimeMuT_ended` then gives `dc = nil`); `applySnapshot`'s walk passes `leaseDemote`'s
  `epochEnded` to `Recover`; the other `Recover` callers (mvccfull's `runner.restore`, dist's `client/foreign`) pass
  theirs (a lessor never promoted has its epoch-0 `epochEnded` from `NewLessorAlloc`'s `0 ↪[ee]□`, r7's list). Ledger entries first for each. (4) **Found for
  (i)'s conjunct** (`dc ≠ nil → no live record is forever`, in `lessorTimeMuT`): `Grant`'s primary arm must show its
  refresh's record is not `forever` (the zero `Time`), which `Lease.refresh.spec` does not state (under S3 its
  `hasMono` arm does, but an out-of-class refresh may have no monotonic reading): a post `e' ≠ zero_val` (or `ext'`
  positive under S3) is needed, a spec change; and `Demote`'s and `Promote`'s first loops break the conjunct mid-loop
  (records `forever` while `dc ≠ nil`, and the reverse), so they need a loose share (a per-id primacy in the ties, or
  an `X`-exposed `lessorTimeMuX` with the conjunct over the keys done). Not started; the design choice is open.
  Left for the swap, in order: that conjunct and its loose share; `lessorTimeMuT_promote` (the `.promote` appends
  consuming r18's floor `have`s, the start recorded only under `xClass`, the out-of-class mode of
  `xhist_append_core` through `epochEsMu … (ε+1)`); `hv` (ii) (a no-mono record under S3: its wall past Go's window,
  which the tie's no-mono arm must record, against the new reading's wall from `refreshKeepLater`); the methods
  (Grant, Renew with the split, Demote, Revoke, Recover, Checkpoint, `NewLessor`); then `lessorMu`.
- r20 (2026-12-09, step 4 session "s4lease, the swap's lessor side"; (B) not landed: `NewServer*`, `SnapApplyIsServer`,
  the `applySnapshot` walk untouched; Q3 not done): **r19 (4)'s conjunct done, with its loose share and a spec change;
  `lessorTimeMuT_promote` and `hv` (ii) not done.** (1) **The conjunct** (`LessorTimeTie.lean`): `lessorTimeMuX γl M dc
  q Z` is `lessorTimeMuT`'s body plus `⌜xS3 → dc ≠ nil → ∀ id v, X id = some v → ¬ Z id → v ≠ xvForever⌝`; `lessorTimeMuT`
  is `Z` empty, `lessorTimeMuF` has it with no `Z`. Chosen over a per-lease primacy flag (no change to `xTie`, and one
  predicate serves both loops): `Demote`'s loop runs on `X` with `Z` the leases written `forever` so far
  (`lessorTimeMuX_forever` adds the lease; `_demote` from any `Z`); `Promote`'s will enter the primary state with `Z`
  every live lease and remove each at its refresh (the `.promote` append, item 2); `_tight` returns `lessorTimeMuT` when
  no live lease is exempt or `dc = nil`, `_loose` the other way. `_delete`, `_hist`, `_update_noS3` (any `Z` to any
  `Z'`) are on `X`; `_insert_forever` (non-primary `Grant`) takes `dc = nil`; `_grant` takes `xS3 → w ≠ xvForever`,
  `_renew` `w ≠ xvForever` (from `after_forever_false`: `refreshKeepLater` writes `n` only if `n.After(e)`, and `forever`
  is after no time with a monotonic reading); `_notForever` gives `Renew`'s case (i) refuted (`xS3 → dc ≠ nil → v ≠
  xvForever`). (2) **The spec change** (ledger 2026-12-09, r20): `Lease.refresh.spec`'s post `+ ⌜ClockStepSat ReadingCond
  → 0 ≤ extend → 0 ≤ ttl → xv e' ≠ xv (zero_val Time)⌝`, from `time.Time.Add.monoSpec`'s new `t.hasMono → 0 ≤ d →
  ¬ t'.hasMono → 0 < ext'` (`AddMonoInterim.lean`: `addSec_strong`, Perennial's `addSec` proof with that post;
  `secOf_mono_pos`). The premises are needed: with a negative `extend` or TTL Go's `Add` can land on `ext = 0`, the zero
  `Time`'s words. So `Promote` with a negative `extend` cannot clear `Z`: out of class (`xClass` has `0 ≤ D`), for the
  promote lemma to handle (an out-of-class epoch could keep `Z`, but the tight share is what `lessorMu` holds: a
  decision for item 2). (3) **Item 3, `hv` (ii), found not to hold as planned.** "A no-mono record's wall is past Go's
  window" is what the `addSec` strip gives (`wsec + dsec > 2^33 − 1`: Unix seconds `≥ 5907646592`, and `Renew`'s `n`
  under S3 has seconds `< 4891363200 + 946080000 + 1`), but not the monotonic-overflow strip (`Add`'s `te` wraps, `d >
  2^62` ns, with the wall seconds still in the window: a reading before 2011 and `d` between 146 and about 272 years,
  out of class, from a large `extend`, a pile-up delay or a recovered TTL). Such a record is no-mono with its wall in
  the window, a later `Renew`'s `n` can be `After` it, and its `.renew` entry (`m < 2^62`) would be below the tie's
  last entry (`m ≥ 2^62`): `renew_ok`'s growth fails. So the tie's no-mono arm can record the wall bound only for
  records whose writer's duration has `ext + d < 2^63`; for the others either `Renew`'s append needs another entry form
  (a fresh segment) or the class must exclude them (fix12's cap covers `Grant`'s and `Renew`'s own TTLs, not
  `Promote`'s `extend`/delay or recovered TTLs). Also needed for any form: `Add.monoSpec`/`refresh.spec` stating the
  stripped expiry's seconds (the same `addSec_strong` route, one more post). A decision for coordinator-E; not started.
  Left, in order: that decision; `lessorTimeMuT_promote` (the `.promote` appends, `Z` cleared per refresh, the start
  only in class); `hv` (ii); the methods; `lessorMu`.
- r21 (2026-12-09, step 4 session "s4lease, r21"; coordinator-E's brief: item 2's open point `0 ≤ extend`; item 3's
  `hv` (ii) excluded by class, growth required only in epochs with a recorded start; (B) not landed, so `NewServer*`,
  `SnapApplyIsServer`, the `applySnapshot` walk untouched): **(1) done; the client-guarantee check holds with two
  conditions; the exclusion by class does not hold as stated: stopped before (2)-(4).** (1) **`Promote.spec` takes
  `0 ≤ extend`** (ledger 2026-12-09, r21): its pre `+ ⌜0 ≤ sint.Z d⌝`, and the server's contract `lessorOk`'s `Promote`
  triple the same (`lessorOk_of_lessorInv` passes it, `EtcdServer.leasePromote` gives it from `config.leaseD_pos`;
  `leasePromote` is not a (B) file). So `Promote` can always clear `Z` (r20 (2)).
  (2) **The check (r5 §4, r13): the client guarantee needs (mono) only in epochs it also needs the start of, provided
  two things.** (mono) is used only in §4's `c' = ε` arms (the stamp arm and a renewal: `x.E ≤ xs.E`, from the grant's
  or the renewal's entry to the seal, inside the current segment of the revoking member's epoch `ε`); the `c' < ε` arm
  uses L1 alone (`epochFloor_last`), which already needs `ε`'s start. `ε` there is an epoch this lessor promoted (a
  `renewTok` or a primary `Grant`'s entry needs `dc ≠ nil`, which only `Promote` sets; epoch 0 has none), so the
  server, which must discharge `xClass` at every `Promote` for (iii) anyway (r13: the open pieces `mt`, `rr`, `D`,
  `Recover`'s TTLs), would hold the start of every epoch it revokes in, and (mono) conditional on a recorded start costs
  the guarantee nothing. The two conditions: (a) **an empty-map `Promote` must record its start too.** It reads no clock
  (its loops run over no lease), so today it records nothing (`lessorTimeMuFresh_weak`), yet its epoch gets `.grant` and
  `.renew` entries whose promises need (mono). Its floor is vacuous (no lease's segment of `ε` starts with `.promote`),
  so a start with no anchor (any `(τs, ms, D)`, no `epochStart`) or a separate class mark would do; `epochStart`
  as defined needs an `xAnchor`. (b) `Promote`'s post must give the server the start (or the mark) for the `c' = ε`
  arms, not only for (iii).
  (3) **Found: "in an in-class epoch every lease keeps its monotonic reading" is false for a piled refresh.**
  `inclass_keeps_mono` and the bridge cover the first loop's `refresh(extend)` only. The second loop's piled lease is
  refreshed by `addDurationSat(delay, extend)`, and the class bounds neither part of `delay` (`promoteDelayZ`,
  `pile_floor`/`pile_gap`): `10^9·expires/target`, unbounded with the lease count (`expires ≤ n`; saturated to
  `MaxInt64` past `9.2·10^9·target` leases), and `−(remaining − baseWindow) ≤ (T1 − T0) + (τ_l − τ_b)`, the time the
  sort and the loop took, which under S3 is bounded only by `mono < 2^62`. `Lease.refresh.spec`'s `hasMono` post needs
  its argument `≤ promoteDMax`, so the piled refresh's `hasMono` is a premise in `promoteLoop_floor_piled` (r18), not a
  fact. With `d > 2^62` (`ext + d` wraps) and the reading's wall before 2011 (`wall + d` still in Go's window; S3
  allows it, its wall and monotonic bounds are separate), the piled expiry loses its reading with its wall in the
  window: exactly r20 (3)'s case, inside the class. A later `Renew` whose `n` has wall more than about 116 years later
  (S3 allows a stepped wall clock) is `After` it, and its `.renew` entry is below the no-mono entry (`m ≥ 2^62`):
  growth fails in a started epoch, so `hv` (ii) is neither refuted nor vacuous there. Pathological (146 years of uptime,
  or billions of leases, and a wall clock stepped by a century), but not excluded by `xClass` or S3.
  **Options** (a decision for coordinator-E; none started): (A) decide the class after the second loop: record `ε`'s
  start at the end of `Promote`, only when `xClass` holds and every refresh kept its monotonic reading (an observed
  fact per refresh, `e'.hasMono`); `xhists_start` then meets histories with one `.promote` entry of `ε` each (growth
  trivial; the floor from r18's per-refresh facts, carried to the end in the loops' invariants); with the tie's new
  conjunct "started epoch and primary → no live record without a monotonic reading", `Grant` (fix12's cap, `mt` in
  class) and `Renew` keep it if the class also bounds the stored TTLs (`xClass` bounds the added TTL, `remainingTTL`
  when positive, not `l.ttl` that `Renew` adds; `xClass_of_cfg`'s `hT` has the bound). (B) bound the piled duration in
  the class: needs a lease-count bound and a bound on the loop's elapsed time; the latter is not a configuration fact.
  (C) growth only after `.grant`/`.renew` entries (what (mono)'s users read), and `Renew`'s floor after a no-mono entry
  proved directly from the drift to the epoch's start (needs the start's anchor at `Renew`, and still fails when the
  stripped entry's reading is near the start). (A) looks smallest: it moves r13 (b)'s decision point from the first
  refresh to `Promote`'s end, keeps the conditional floor and (mono) as briefed, and covers (2)'s (a) (an empty map
  records at the end with no reading). Not done: (2)-(4) of the brief (class-conditional growth, `lessorTimeMuT_promote`,
  `hv` (ii)), all of which depend on where the class is decided.
- r22 (2026-12-09, step 4 session "s4lease, r22"; ruling (A) of 7541024087: the class decided at `Promote`'s end; (B)
  not landed, so `NewServer*`, `SnapApplyIsServer`, the `applySnapshot` walk untouched): **items 1-3 of the brief done as
  lemmas on `le.mu`'s time share; item 4 (`Renew`'s `hv` (ii)) and `Promote`'s own proof not yet moved.**
  (1) **Class-conditional growth** (ledger 2026-12-09 r22; the one definition a spec reaches that changed):
  `xhistOk`'s `epochMono h` is `epochMonoS Es h` (`InvLessor.lean`: growth within a segment of a started epoch only).
  `xhist_append_core` takes `le.mu`'s half of the starts' authority `Es0` instead of `epochStartO` and asks growth and
  the floor only at `Es0`'s start of the entry's epoch (`epochMonoS_snoc`, `epochMonoS_insert`, `segIn_below`,
  `LessorTimeAppend.lean`); `Grant`'s and `Renew`'s appends pass it (`renew_ok`/`grant_ok` unchanged: their growth is
  unconditional, stronger). (2) **(A), the decision** (`LessorTimeTie.lean`, section `promoteEnd`): `lessorTimeMuP γl M dc
  ε C τs D` is `le.mu`'s whole share at `Promote`'s end before the decision (every live lease's `.promote` entry
  appended: the ties at `ε`, the primacy conjunct, no start of `ε` yet, and per history `promoteFacts ε C τs D`: under
  `C` its segment of `ε` grows and is floored at `(τs, D)`); `lessorTimeMuP_finish` decides `C` classically and returns
  `lessorTimeMuT … 1 ∗ ((⌜C⌝ ∗ epochRec γl ε τs ms D) ∨ ⌜¬ C⌝)`. `epochRec` is the recorded start without the reading
  (`epochStart_rec`, `epochRec_start` with an `xAnchor`): an empty map records it with no reading (r21 (2a)), its
  floor vacuous. `xhists_startP` (`LessorTimeAppend.lean`) is `xhists_start` for histories that already have entries of
  `ε`. `C` is the caller's; by coordinator-E's correction (2026-12-09, after the Go analysis
  `nonissues/etcd-lease-promote-pile-nomono-renew.md` on `lease-nomono-pile/2026-12-09`) it is `xClass … ∧` **no refresh
  overflowed its monotonic sum** (`ext + d < 2^63`): every record lands in the tie's mono arm, or in its no-mono arm with
  its wall past Go's window (the `addSec` strip, a reading in 2100 plus a 93-year delay: harmless, under S3 no `Renew`
  is `After` it), not "every refresh kept its reading", which that analysis shows cannot be discharged. The lemmas take
  `C` abstractly and the append takes either arm (`hxm`), so nothing built changes; the floor of a wall-stripped entry
  (`m ≥ 2^62`) is the caller's `C → floorOk`. (3) **The appends** (`lessorTimeMuQ γl M dc ε C τs D Dn`: the same share with the leases `Dn`
  done, the others with no entry of `ε`, every live lease with a history): `lessorTimeMuQ_promote` appends one lease's
  `.promote` entry (anchor `xAnchor a`, payload `Wp γl id ε`, at the record's `ext' + s` or `≥ 2^62`, its TTL; r18's
  floor fact as `C → floorOk τs D x`; the r20 post `xS3 → v ≠ forever` clears it from the primacy conjunct: `Z` is the
  not-done set); `lessorTimeMuQ_done` gives `lessorTimeMuP` once every live lease is done. **Left, in order:** the
  T-bump into `lessorTimeMuQ … (fun _ => False)` (from `lessorTimeMuT` at `ε − 1`: create every live lease's history
  first, `lessorTimeMuT_hist`; mint the new epoch's primacy element, which needs the time invariant to bound `Ee` by
  the epoch, not stated today; the loops' record writes on not-done leases, `lessorTimeMuQ_update`); `Promote`'s proof
  on `Q`/`P` (its start no longer recorded at the first refresh; `C := xClass … ∧` the refreshes' `hasMono`; the post
  exposing `(⌜C⌝ ∗ epochRec …) ∨ ⌜¬ C⌝`, a spec change, ledger first; the server's floor lemma takes the one named
  hypothesis "no piled refresh overflowed its monotonic sum"); `Lease.refresh.spec` stating a stripped expiry's
  seconds (the r20 `addSec_strong` route; a spec change, ledger first), so that `Promote` can tell the two strips apart;
  item 4, `Renew`'s `hv` (ii): in a started epoch a live non-`forever` record is monotonic or has its wall past Go's
  window (a new conjunct, kept by `Grant` and `Renew` with the class's TTL bounds): the first is no case, the second is
  vacuous under S3 (`now < wallLimitSec`); in an unstarted epoch `Renew` appends with no growth or floor asked (the
  core's `Es0` mode does it); then the methods and `lessorMu`.
- r23 (2026-12-09, step 4 session "s4lease, r23"; coordinator-E's brief: r22's "left", in order; (B) not landed, so
  `NewServer*`, `SnapApplyIsServer`, the `applySnapshot` walk untouched; `ReadingCond` not edited (7541424901)):
  **items 1 and 2 done; item 3 (`Promote`'s proof on `Q`/`P`) blocked on the swap; the margin check holds at the
  server's rate only; item 4 designed, not built.**
  (1) **The bump** (ledger 2026-12-09 r23 item 1). The time invariant holds half of the primacy elements' authority
  `ee` (it held all of it); `le.mu` the other half inside `epochEsMu`, as `epochEeMu γt q b` (every element of an epoch
  below `b`: `ε + 1` at the current epoch `ε`). `NewLessorAlloc` halves `{0}`. During `Promote`'s appends the share holds
  `epochEsMuP γt ε` (no start of `ε`, elements below `ε + 1`). `lessorTimeMuT_bump` (`LessorTimeTie.lean`): from
  `lessorTimeMuT … dc 1` and the apply thread's `epochHalf γl ε`, under the time invariant, to `lessorTimeMuQ … dc' (ε + 1)
  C τs D (fun _ => False)` (`dc' ≠ nil`), `epochHalf γl (ε + 1)`, `epochLb γl (ε + 1)` and `epochEnded γl ε` (the old
  primacy element persisted, `primTie_end`; the new one minted). `lessorTimeMuQ`'s history conjunct is now "every live
  lease **done** has a history" (the bump cannot create one per live lease without an induction over the map):
  `lessorTimeMuQ_hist` makes a not-done lease's (empty if none), and `lessorTimeMuQ_promote` takes its `xhistLb`.
  `lessorTimeMuQ_update`: a record write on a not-done lease (its history has no entry of `ε` and asks nothing of the
  record). **Still needed for `Promote`'s second loop:** a piled refresh rewrites the record of a lease already done
  (its first-loop `.promote` entry appended), so it needs a second `.promote` append on a done lease
  (`lessorTimeMuQ_repromote`: the tie moves to the new entry; `promoteFacts`' growth needs the piled entry's `E` at
  least the first's, which r18's floor gives only as `floorOk`, not as growth over the first entry: to check).
  (2) **A stripped expiry's seconds** (ledger 2026-12-09 r23 item 2). `addSec_strong` (`Proof/time/AddMonoInterim.lean`)
  gains `tv.hasMono → 0 ≤ d → tv'.hasMono = false → 59453308800 + 2^33 ≤ sint.Z tv'.ext'` (Go's `addSec` strips only
  when the seconds field leaves `[0, 2^33 − 1]`, and puts `sec + d`, saturated, in `ext`); `Time.Add.monoSpec` gains
  `t.hasMono → 0 ≤ d → t'.hasMono = false → sint.Z t.ext' + sint.Z d < 2^63 → 59453308800 + 2^33 ≤ sint.Z t'.ext'` (with no
  wrap of `te`, the strip was `addSec`'s); `Lease.refresh.spec` gains `ClockStepSat ReadingCond → 0 ≤ extend → 0 ≤ ttl →
  e'.hasMono = false → sint.Z a.mono − sint.Z a.s + sum < 2^63 → 59453308800 + 2^33 ≤ sint.Z e'.ext'`. So "no refresh
  overflowed its monotonic sum" (the per-refresh `a.mono − a.s + sum < 2^63`) puts every stripped record's wall past
  Go's window (Unix seconds `≥ 5907646592`, after 2157), which no `Renew` under S3 is `After`.
  (3) **`Promote`'s proof on `Q`/`P`: blocked on the swap.** `Promote`'s share comes from `lessorMu`, which holds
  `lessorTimeMu` (no ties) until the swap (r19 (3): `Recover` needs `epochEnded` from `applySnapshot`, a (B) file). There
  is no way from `lessorTimeMu` to `lessorTimeMuT` (the ties are not implied), so `Promote` cannot run
  `lessorTimeMuT_bump`, the appends or `lessorTimeMuP_finish` before the swap, and its post cannot expose the decision
  (`(⌜C⌝ ∗ epochRec …) ∨ ⌜¬C⌝`) without the share it comes from. Not started; no ledger entry for `Promote.spec`. Ready
  for it once the swap lands: `lessorTimeMuT_bump` → per lease `lessorTimeMuQ_hist`, `lessorTimeMuQ_update`,
  `lessorTimeMuQ_promote` (the floor `have`s of r18 as its `hfl`, `C → floorOk`; `hxm` from `refresh.spec`'s sum post
  or, stripped, `2^62 ≤ m`) → `lessorTimeMuQ_done` → `lessorTimeMuP_finish` with `C := xClass … ∧` every refresh's
  `a.mono − a.s + sum < 2^63`.
  **The margin check** (coordinator-E 7541424901: `promoteDelay`'s exact post against the proposed pair, `2^42` leases
  and `mono < 2^60`). `promoteDelay.spec`'s post: `promoteDelayZ e t g`, i.e. `MaxInt64` if `e/t > 9223372036`, else
  `min MaxInt64 (tdiv (10^9·e − g·t) t)`. At the code's rate `rr = 1000` (target `t = 750`), `e ≤ 2^42 − 1`: `e/t ≤
  5864062014`, not saturated, and the delay is at most `⌊10^9·e/750⌋ − g = 5864062014804000000 − g` (the truncation only
  lowers it; a negative numerator gives a delay `≤ 0`). With the reading and `−g` (the sort's and loop's elapsed time)
  each `< 2^60`, `promoteDMax = 7·10^16` and the TTL cap `946080000·10^9`: worst `ext + sum ≤ 2^61 − 1 +
  5864062014804000000 + 7·10^16 + 9.4608·10^17 = 9185985024017693951 < 2^63 = 9223372036854775808`, margin
  `37387012837081857` ns, **1.18 years: positive.** But it holds only for a target of at least 746 (`rr ≥ 995`):
  `xClass` allows `rr ∈ [2, 1333333333]`, and at `rr = 2` (target 1) `2^42` leases saturate the delay to `MaxInt64`, so
  the proved bound "no piled refresh overflowed" must use the server's `lessorCfg` rate (`rr = 1000`, M5), not
  `xClass`'s range (or `xClass` narrows to `rr ≥ 995`).
  (4) **`Renew`'s `hv` (ii): designed, not built.** What it needs, found while designing: (a) `Renew` holds the freeze, and
  `xhist_append_core`'s freeze mode asks a non-grant entry's history to end with an entry of the same epoch; `xTie`'s
  no-mono arm does not say the last entry is of `ε` (its mono arm does), so the arm needs `pr → x.ep = ε` (true: while
  primary every live non-`forever` record was last written by a primary `Grant`, `Promote` or `Renew` of `ε`), kept by
  `xTie_snoc_nomono`, `_unprimary`/`_primary`/`_bump`. (b) For a started epoch, a conjunct of `lessorTimeMuX` (or of
  the tie's no-mono arm) "`ε` started → the record's wall is past Go's window", which must name `Es` (inside
  `epochEsMu`) and is established by `lessorTimeMuP_finish` from `C` and `refresh.spec`'s new post, and kept by
  `Grant` (in class: its record is monotonic) and `Renew` (its record is monotonic, `hm`). Then `lessorTimeMuT_renew`
  with `¬ xvMono v`: started, the wall past the window refutes `n.After(v)` for the reading `n` under S3
  (`wallLimitSec`); unstarted, the core asks neither growth nor floor (`Es0.lookup ε = none`).
- r24 (2026-12-09, step 4 session "s4lease, r24"; coordinator-E 7541424901 (receipt plumbing allowed, `ReadingCond`
  untouched) and 7541382655 (64 per lease); (B) not landed, so `NewServer*`, `SnapApplyIsServer`, the `applySnapshot`
  walk untouched): **item 1 done, 71 receipts per lease; item 2 (a) done; item 2 (b) and the discharge of `hv` (ii)
  not built; item 3 not started.**
  (1) **The receipt plumbing** (ledger 2026-12-09 r24). `Proof/ReceiptTactics.lean`: `wp_tick H` (any pure Go
  instruction: resolutions, `StructFieldRef`, `GoZeroVal`, `CompositeLiteral` and its expansion's `StructFieldSet`
  and `Convert`), `wp_tick_load`/`_loadp`/`_store`/`_alloc H Hl` (typed loads, stores and allocations of `Loc`, `Bool`,
  `GoFunc`, `w64`: the first, internal step taken with `wp_go_step_preceipt'` and `isGoStep_det_internal`, the rest as
  Perennial's `IntoValTyped` instances do: `wp_{load,store,alloc}_heap_tick`, `wp_load_w64_tick`,
  `wp_alloc_w64_tick`), `wp_to_instr`. Not claimed: `time.Time` loads and stores, struct allocations, map loads, the
  map and heap operations' insides. Use with `wp_apply +noauto` (plain `wp_apply` runs `wp_auto` after the call and
  eats the next instructions). `refresh.spec`: `⧖ m` in, `⧖ (m + 20)` out; `RegisterOrUpdate.spec`: `⧖ (m + 25)` (its
  paths claim 25, 25, 26). `Promote`'s first loop: `⧖ (64·p)` in its invariant from `preceipt_zero`, 26 of its own
  per iteration, so **71 per lease, above the target 64**; after the loop `Hk64 : 64·|M| < receiptBound`
  (`preceipt_lt`), from which the sort's `hlen62` is now derived. `Promote.spec`'s premise stays `≤ 2^62`; with (B),
  `Spec/go_etcd_io/etcd/server/v3/lease/lessor__Promote.lean:68` (`receiptBound GF ≤ 2 ^ 62` → `2 ^ 48`),
  `LessorOk.lean:100` (`hr`, the same) and the two `NewServer` call sites (`NewServer.lean:1272-1274`,
  `NewServerR.lean:1409-1411`: pass `Hrb` instead of the weakened `Hr62`) give `|M| < 2^42` at the sort.
  `lessor__Promote.lean` needs `maxHeartbeats 1000000` (the ticks pushed it past the default).
  (2) **`hv` (ii), part (a)**: `xTie`'s no-mono arm gains `pr → x.ep = ε` (`xTie_snoc_nomono` takes it,
  `xTie_unprimary` takes `¬ pr'`, `xTie_primary` the last entry's epoch); nothing else changed. **Not built: (b)**, the
  started-epoch conjunct. What it needs, found while sizing it: `Es0` lives inside `epochEsMu`'s existential, so the
  conjunct "`xS3` → `Es0` has `ε` → every live non-`forever` record without a monotonic reading has its wall past
  Go's window" needs `Es0` lifted into `lessorTimeMuX` (every lemma that opens the share changes its pattern), and
  `Grant` and `Renew` keep it only with bounds on the TTLs they add (`Grant`: fix12's cap; `Renew`: the stored
  `l.ttl`, which `xClass` bounds only at `Promote`): their lemmas gain a premise "a record without a monotonic
  reading has its wall past the window", discharged from `refresh.spec`'s r23 post with "no overflow of the
  monotonic sum" at those TTLs. Then `lessorTimeMuT_renew` with `¬ xvMono v`: started, refuted by `n.After(v)` under
  S3; unstarted, the core's `Es0` mode asks neither growth nor floor, and (a) gives the freeze mode's last entry of
  `ε`.
  (3) **Item 3** (the piled refresh's second `.promote` append, `lessorTimeMuQ_repromote`): not started.
- r25 (2026-12-09, step 4 session "s4lease, r25"; coordinator-E's brief: r24's blockers in order; (B) not landed, so
  `NewServer*`, `SnapApplyIsServer`, the `applySnapshot` walk untouched; `ReadingCond` untouched; `Promote.spec` at
  `2^62`): **item 2 (b) and `hv` (ii) done; item 3 prepared, the lemma not built.** No spec changed, no ledger entry
  (every change is in `LessorTimeTie.lean`, which no spec reaches).
  (1) **The started-epoch conjunct** (`LessorTimeTie.lean`). `xWall v` (`59453308800 + 2^33 ≤ sint.Z v.2`: the wall past
  Go's window), `xWallOn Z X` (under S3, every record of the leases `Z` without a monotonic reading, `forever` aside,
  has it), `xWallOk X` (every lease). `Es0` is lifted by a new form of `le.mu`'s starts, `epochEsMuW γt q ε P` (=
  `epochEsMu γt q (ε + 1)` with `⌜∀ S, Es.lookup ε = some S → P⌝`, fractional, `epochEsMuW_mono`): `lessorTimeMuX`
  and `lessorTimeMuF` hold `epochEsMuW γt q ε (xWallOk X)` instead of `epochEsMu`. The opening patterns did not
  change (one hypothesis as before); every record writer keeps it: `_forever`/`_insert_forever` (`xWallOn_forever`),
  `_delete`, `_update_noS3` (vacuous), `_grant`/`_renew` (below); `_bump` drops it. `Promote`'s shares:
  `epochEsMuP γt ε P` gains `⌜P⌝` (`epochEsMuP_mono`), `lessorTimeMuQ` holds `epochEsMuP γt ε (C → xWallOn Dn X)`,
  `lessorTimeMuP` `epochEsMuP γt ε (C → xWallOk X)`; `lessorTimeMuQ_promote` takes `hwall : C → xS3 → v ≠ forever →
  ¬ xvMono v → xWall v` (the r23 post with `C`'s "no overflow"), `_update` (a lease not done) and `_done` carry it;
  `lessorTimeMuP_finish` gives `xWallOk X` at the recorded start from `C`, and vacuously with no start (`¬ C`).
  **The TTL premises.** `lessorTimeMuT_grant` and `_renew` take the refresh's TTL `tt` in `[0, 946080000]` (fix12's
  cap; `Renew`'s stored TTL), `0 ≤ startNano` and `hstrip` (`Lease.refresh.spec`'s r23 post at `extend = 0`: `xS3 →
  ¬ xvMono w → mono − s + addDurationSatZ 0 (ttlDurationZ tt) < 2^63 → xWall w`); `refresh_wall` discharges the sum
  (`mono < 2^62`, from `xAnchor_mono_lt`, the anchor's S3 bound with no clock instance in scope; the sum is then
  `< 2^62 + 9.47·10^17 < 2^63`; `refresh`'s `extend` is 0 outside `Promote`). Their callers (the methods, after the
  swap) get `tt`'s bound from fix12's cap (`Grant`) and the stored `l.ttl`'s (`Renew`: what `xClass` bounds at
  `Promote`; a recovered lease's TTL needs the same bound, H4's premise), and `0 ≤ startNano` from `time`'s init
  (`nanoOf_pred_nonneg`).
  (2) **`Renew`'s `hv` (ii) discharged.** `lessorTimeMuT_renew`'s `hv : xvMono v` is now `¬ xvMono v → ¬ xWall v`
  (`refreshKeepLater` replaced `v`, and `after_wall_false`: a time with a monotonic reading is not `After` a record
  whose wall is past the window); `hlater` is asked only for a monotonic `v`; `v ≠ forever` comes from the primacy
  conjunct (`hv` (i)). With `¬ xvMono v`: a started epoch (`Es0.lookup ε = some _`) gives `xWall v` from the conjunct,
  refuted; an unstarted one appends the `.renew` entry with no growth or floor asked (`Es0.lookup ε = none`), the
  freeze mode's last entry of `ε` from r24 (a). `lessorTimeMuT_peek` still takes `xvMono v`: for `Renew` of a no-mono
  record its caller needs a peek that freezes without the sealed arm's monotonic bound (to do with the methods).
  (3) **Item 3, `lessorTimeMuQ_repromote`: prepared, not built.** Found: its growth (`promoteFacts`: the piled entry
  `x` at least the segment's entries) needs the last entry `z`'s anchor before the new reading `a` (`driftOk z.a a`, then
  `reachBound_later_ge` with `z.m ≤ x.m`), which needs (i) an order of the readings and (ii) `xAnchor z.a` to get
  `clockPairOk` under S3. Built for (i): `promoteQ`'s done arm records, under `C`, the last entry's anchor reading `≤ mb`
  (a new parameter of `lessorTimeMuQ`; `lessorTimeMuQ_promote` raises it to any `mb' ≥ mb, a.mono`), so the piled
  refresh's reading `≥ mb` (the loops' clock bound) orders it after every first-loop anchor. Left for (ii): the anchor
  is in the time invariant's list, under `▷`, and `xhist_append_core` applies the caller's wand under `▷` when it
  closes, so no pure fact of `z` comes out. Proposed: a variant of the core whose wand also returns `⌜R⌝` (stripped
  with `>` in the update, the pure later timeless), the repromote's wand giving `R := C → z.E ≤ x.E`. Its other premises:
  `C → xS3` (pairOk needs S3: `C` should include it, or the start is recorded only under S3), `C → xvMono v` (the
  first loop's in-class refresh kept the reading), `C → v.2 + s ≤ x.m` (the piled delay is positive), the floor
  `C → floorOk` (r18), `hwall` as `_promote`'s. A per-epoch form of `epochMono_snoc` (pairwise growth of
  `segIn h ε ++ [x]` from the last entry, as `epochMono_snoc`'s body) is needed too.
- r26 (2026-12-09, step 4 session "s4lease, r26"; coordinator-E's brief: r25 (3)'s items, `C` decided to include S3;
  (B) not landed, so `NewServer*`, `SnapApplyIsServer`, the `applySnapshot` walk untouched; `ReadingCond` untouched;
  `Promote.spec` at `2^62`): **items 1-3 done; one spec-reached definition changed (ledger 2026-12-09 r26).**
  (0) **`C`'s definition (decided).** `C := xS3 ∧ xClass … ∧ no refresh overflowed its monotonic sum`: `Promote` records
  its epoch's start only under S3 (the floor and the client guarantee are stated under S3 anyway, so the server loses
  nothing). `C` is the caller's (`Promote`'s, after the swap), a parameter of the lemmas (`lessorTimeMuQ`,
  `lessorTimeMuP_finish`), written in no spec-reached definition: nothing in the ledger.
  (1) **The append core's variant** (`LessorTimeAppend.lean`). `xhist_append_coreR … R`: the caller's wand, which reads
  `h1`'s entries under the invariant's `▷`, also gives `⌜R⌝`, which comes out (the core applies the wand before closing
  the invariant, `▷ ⌜R⌝` stripped as timeless); `xhist_append_core` is it at `R := True`, its statement unchanged.
  `segIn_pairwise_snoc` (`LessorTimeTie.lean`): `epochMono_snoc` at one epoch's segment.
  (2) **`lessorTimeMuQ_repromote`** (`LessorTimeTie.lean`): the piled refresh's second `.promote` append on a done lease:
  writes the record (`v0` to `v`) and appends `x` of `ε` anchored at the reading `a`. Premises beyond
  `lessorTimeMuQ_promote`'s: `hdn : Dn id`, `hmba : mb ≤ a.mono` (the loops' clock bound), `hC3 : C → xS3`, `hv0 : C →
  xvMono v0 ∧ v0.2 + s ≤ x.m` (the old record monotonic and the new expiry not earlier); no `xhistLb` (a done live lease
  has a history). Growth: `promoteQ`'s done arm now says the last entry `z` is a `.promote` entry of `ε` with its reading
  `≤ mb` under `C`; the core's wand reads `z`'s anchor and `entryOk`, `xAnchor_pairOkX` (as `xAnchor_pairOk`, with no
  clock instance in scope) and `driftOk_of_pair_mono` give `driftOk z.a a`, the tie gives `z.m = v0.2 + s`, and
  `reachBound_later_ge` gives `z.E ≤ x.E` under `C`; the floor is `hfl` as in `_promote`. **Found: the seal.** The
  append is not a grant and not under the freeze, so the core asks it to refute a seal of its segment, which would be
  `z`'s; nothing excluded one (a seal needs only the clock past `z.m` and `¬ leasesNoExpiry`; `Promote` holding the write
  lock left no trace in the invariant, and the freeze holds one lease). **Fix (ledger 2026-12-09 r26):**
  `lessorTimeInv`'s seal conjunct gains `x.kind = .promote → (Es k.2.1).isSome` (a seal of a `.promote` entry is of a
  started epoch; `Promote` records its start only at its end). Kept: `xhist_new_core`, `sealStart_insert` (starts only
  added: `lessorTimeMu_start`, `lessorTimeMuP_finish`), `NewLessorAlloc` (no seal); no minter is built yet, and
  `Expired`'s seal post (§2.2) already has `epochStart` for a promoted segment, so the minter has what it asks. The
  core passes the fact to its caller's seal refutation (`xhist_append_coreR`'s wand gains `sx.kind = .promote →
  (Es0 x.ep).isSome`; `xhist_append_core` drops it). The fingerprints reaching `lessorRdInv` move.
  **Open for the caller (`hv0`'s second half):** the piled refresh's expiry is at least the first loop's only if
  `delay ≥ −(the time between the two readings)`. `promoteDelay`'s post allows a negative delay (r23: a negative
  numerator), and the code's `rateDelay` is positive only when `remaining − baseWindow < 1s·expires/target`, which the
  near-sorted order and the time passing between `Remaining()` calls do not obviously give. To check with `Promote`'s
  proof (`pileInv`, r18): if it fails, `C` must also say "every piled expiry is at least its first", or (mono) must not
  be asked of a piled segment.
  (3) **`lessorTimeMuT_freeze`** (`LessorTimeTie.lean`): `Renew`'s freeze of a record without a monotonic reading (under
  S3, primary): the record is not `forever` (the primacy conjunct), so the tie's second arm puts the last entry at `m ≥
  2^62`, which no seal holds (a seal's entry is below `2^62`); the lease is frozen (`lessorTimeMuF`), with no sealed arm.
  `lessorTimeMuT_peek` is unchanged (it keeps `xvMono v`).
  (4) **Swap readiness** (plan only; no method edited). After the swap `lessorMu` holds `lessorTimeMuT γl M dc q`;
  each method's lemma sequence, and what its caller must supply:
  - **`Grant`** (`ls:286-316`), write lock. Primary (`le.demotec ≠ nil`): `lessorTimeMuT_grant` (`M.lookup id =
    none`; it makes the history if the id had none) with the refresh's anchor (`leaseAnchor (some a)`), `lessorWg γl id ε` and `epochHalf γl ε` (the apply thread's, via `Grant.spec`'s
    pre, §2.1), the TTL in `[0, 946080000]` (fix12's cap, `ls:286`), `0 ≤ startNano` (`nanoOf_pred_nonneg`), `hstrip`
    and `hw` (`Lease.refresh.spec`'s r20/r23 posts at `extend = 0`). Not primary: `lessorTimeMuT_ended` (refutes
    primacy from `epochEnded`) and `lessorTimeMuT_insert_forever`. Without S3: `lessorTimeMuT_update_noS3`.
  - **`Renew`** (`ls:441-503`), first section under `RLock` (reads only: the read share), second under the write lock:
    `lessorTimeMuT_notForever` (case (i)), then `lessorTimeMuT_peek` (monotonic record) or `lessorTimeMuT_freeze`
    (no-mono record) before the re-check `ls:470`; the peek's sealed arm refuted by the re-check
    (`xClockPast_lb`, `seal_notExpired_false`); then `lessorTimeMuT_renew` with `hv` from `refreshKeepLater`'s
    `n.After(v)` (`after_wall_false`), `hlater`, `hm`, the stored TTL's bound (what `xClass` bounds at `Promote`; a
    recovered lease's TTL needs the same bound, H4's premise) and `hstrip`. Without S3: `_update_noS3`.
  - **`Revoke`** (`ls:331-370`): `lessorTimeMuT_delete` (the history stays).
  - **`Demote`** (`ls:577-592`): `lessorTimeMuT_loose`, per lease `lessorTimeMuX_forever`, then `lessorTimeMuX_demote`
    (to `dc = nil`); `epochEnded γl ε` persisted when it closes `demotec` (`ls:587-590`; §2.1's post, a ledger entry
    with the methods).
  - **`Recover`** (`ls:641-650`, `:861-870`): `lessorTimeMuT_ended` from `epochEnded γl ε` (§2.1's pre: the server's
    `applySnapshot` passes `Demote`'s, a (B) file), then `lessorTimeMuX_forever` per recovered lease (or
    `_insert_forever`) and `lessorTimeMuX_tight` (not primary).
  - **`Promote`** (`ls:535-575`), write lock: `lessorTimeMuT_bump` (the apply thread's `epochHalf γl ε`; the new
    `demotec` `c ≠ nil`), then the first loop per lease: `lessorTimeMuQ_hist`, the refresh's record write
    (`lessorTimeMuQ_update`), `lessorTimeMuQ_promote` (its reading `a`, `x := promoteEntry (ε+1) a m t`, the floor
    `hfl` from r18's `promote_floor_first_at`, `hw`/`hwall` from refresh's r20/r23 posts, `lessorWp γl id (ε+1)` from
    `Promote.spec`'s pre, `mb' := a.mono`); the second loop per piled lease: `lessorTimeMuQ_repromote` (`hmba` from
    the window's clock bound, `hfl` from `promote_floor_piled_at`, `hv0` from refresh's posts under `C`: see (2)'s open
    point); then `lessorTimeMuQ_done` and `lessorTimeMuP_finish` with `C` (0) and the first reading's `(τs, ms)`
    (`epochRec_start` with its `xAnchor`; an empty map records with no reading, r21 (2a)). `lessorTimeMu_startP`
    (today's path, recording at the first reading) goes. The post exposes `(⌜C⌝ ∗ epochRec …) ∨ ⌜¬ C⌝` (a
    `Promote.spec` ledger entry with the proof). Needs: the swap itself (`Recover`'s `epochEnded`, (B)).
  - **`Checkpoint`**, **`Lookup`/`Leases`/`Remaining`**: no record write; the read share only.
  - **`Expired`'s seal** (item 3 of the design, not built): mints under `RLock` with its reader share (the freeze at
    `none` refutes a frozen lease), at a `.promote` entry only with the epoch's start (`epochStart` from its share's
    `epochEsMuW`), as the r26 conjunct asks.
- r27 (2026-12-09, step 4 session "s4lease, r27"; coordinator-E's brief: r26's open point first, then the mints; (B)
  not landed, so `NewServer*`, `SnapApplyIsServer`, the `applySnapshot` walk untouched; `ReadingCond`, the Clock files,
  `EnvFacts`, the `Now` specs, `leaseAnchor_mono_lt`, `Remaining` untouched; `lease-s3tight` (`edf07fad09`) merged in):
  **the check holds (proved); `renewMint`/`grantMint` done; `Expired`'s seal mint not built: two gaps found, below.**
  No spec changed, no ledger entry (the new lemmas are in `SortByExpiry.lean` and `LessorTimeTie.lean`, which no spec
  reaches; `lessorTimeMuT_renew`'s statement gained a premise and a conjunct, used nowhere else yet).
  (0) **The check: `hv0`'s second half holds.** Fork `e1c6e84`, `ls:567-591`. In the second loop, a piled lease `l`'s
  delay is `promoteDelay(k, target, rem_l − base)`, `rem_l` read after the sort; its first-loop expiry was `a1 + D +
  ttl` at a reading `a1 ≤ T0` (the first loop ends before the sort begins at `T0`), the piled one is `t + delay + D +
  ttl` at the refresh reading `t`. So the piled expiry is at least the first iff `t + delay ≥ a1` (or `delay`
  saturates). The window's case analysis r18 did for the floor gives exactly this at `T0` in place of the epoch start:
  case 1 (`nextWindow = base + 1s`, `k > target`) `delay ≥ 1s·k/target − 1s > 0`; case 2 (`nextWindow = base +
  delay_p`) `delay_l ≥ A_l − delay_p ≥ A_l − A_p + gap_p − 1 ≥ gap_p ≥ T0 − u_p` (near-order `e_b − e_p ≤ T1 − T0`, `T1
  ≤ τ_b`), and `t ≥ u_p`, so `t + delay_l ≥ T0 ≥ a1`. `pileWin`/`pileInv` are already generic in the start `s` with `1
  ≤ s ≤ T0`, and `promoteLoopInv` holds at every such `s`, so nothing new about the loop was needed: at `s := T0`,
  `pileInv_pile`'s delay fact is `delay = MaxInt64 ∨ T0 ≤ t + delay`. Proved (`SortByExpiry.lean`): `pile_delay_first`
  (to `a1 ≤ T0`), `piled_ge_first` (pure: the two saturated sums, `promote_sat_ge` with `s := a1`, the first sum
  unsaturated), `ttlDurationZ_ge`, and `lease.promoteLoop_piled_ge_first` (`promoteLoop_floor_piled`'s hypotheses with
  the first refresh's `a1 ≤ T0`, `m1 = a1 + addDurationSat(D, ttl)` unsaturated, `0 ≤ D`: `m1 ≤ mx`). That is
  `lessorTimeMuQ_repromote`'s `hv0` second half `v0.2 + s ≤ x.m` once `Promote`'s proof ties `v0.2 + s = m1` (the first
  refresh's `Lease.refresh.spec` S3 post) and `x.m = mx`. The first conjunct (`xvMono v0`) is `C`'s (no refresh
  overflowed). No Go bug: `Promote` never moves a piled expiry earlier than its first-loop refresh.
  (1) **The mints** (`LessorTimeTie.lean`, posts in the `xS3 →` form). `renewMint`: `Renew`'s appended entry (the
  post of `lessorTimeMuT_renew`) gives `renewTok γl id ε x` and `x.t = ttl ∧ (xS3 → ∀ τ0 ≤ a.τ, τ0 + ttl·10^9/(1+ρ) ≤
  x.E)` (`promiseUntil`'s body, `promise_le_reach`), from `hnw : xS3 → a.mono + ttl·10^9 ≤ m` (`renewNoWrap` under S3;
  the keep case keeps a later one). `grantMint`: the same for `grantEntry`, `x.kind = .grant`. `lessorTimeMuT_grantMint`,
  `lessorTimeMuT_renewMint`: the appends with their mints, the posts of §2.1 (`Renew`'s with `c ≤ ε`).
  `lessorTimeMuT_renew` now takes the caller's `epochLb γl c` and gives `c ≤ ε` (the share's epoch authority,
  `monoNatLbOwn_valid`). `τ0 ≤ a.τ` is the caller's (the client's `realTimeLbO τ0` before the refresh's clock read).
  (2) **`Expired`'s seal mint: not built; two gaps found while writing it.** The minter holds a reader's share
  (`lessorTimeMuT γl M dc q`, the freeze half at `none`), the lease's record share `xexpFrag γl id qv v` (monotonic, so
  the tie's third arm: primary, the last entry `y` of the current epoch `ε` at `v.2 + s`), `xClockPast (v.2 + s)` and
  `¬ leasesNoExpiry` from `Lease.expired`'s true arm, `v.2 + s < 2^62` under S3. Then it opens `lessorTimeInv` and
  looks up `Sl (id, ε, segIdx h ε)`:
  (a) **already sealed** (a second `Expired` reader of the same segment, or the same reader twice): the seal is `y`
  (`sealOk`), but the invariant holds only `Sl`'s authority, not its elements (`[∗map] k ↦ x ∈ Sl, xClockPast x.m ∗
  ⌜…⌝`), so the reader cannot return `sealed γl id ε n y`, which §2.1's post asks. **Proposed:** the seal map's
  conjunct keeps the persistent element too (`k ↪[γt.sl]□ x ∗ xClockPast x.m ∗ ⌜…⌝`; the mint persists it and keeps a
  copy). A spec-reached definition (`lessorTimeInv`): ledger entry first; no existing proof inserts into `Sl`
  (`NewLessorAlloc`'s map is empty), so the change is the definition and its fingerprints.
  (b) **a `.promote` last entry of an unstarted epoch** (`Promote` of `ε` ended with `¬ C`, no start recorded): r26's
  conjunct (`x.kind = .promote → (Es k.2.1).isSome`) forbids the seal, so `Expired` has no seal to give for that
  segment, and no persistent fact to show why (`Es` lacks `ε`, which only the share's half says, and only while the lock
  is held). §2.1's post (and r26's "the minter has what it asks") assumed every promoted epoch has its start; that holds
  only under `C`. The server's argument (§1.1, (S)) needs the seal, so it must refute this case: it has `C` under S3
  (the named hypothesis "no piled refresh overflowed", r22) and so `epochRec γl ε` for every epoch it promoted, but
  refuting needs a ghost fact the arm can carry. **Options:** (i) `lessorTimeMuP_finish`'s `¬ C` arm mints a
  persistent "unstarted" mark for `ε` (a new ghost map, or `Es` at `Option` values), which `epochRec γl ε` contradicts;
  `Expired`'s post gains the arm `⌜y.kind = .promote⌝ ∗ epochUnrec γl ε`; (ii) `Promote.spec` takes `xS3 → C` from the
  server (its config and the named hypothesis) so that under S3 every promotion records its start, and `lessorTimeMuX`
  gains `xS3 → dc ≠ nil → Es0 has ε` (then the seal mint always has the start, and `Promote`'s post loses the `¬ C`
  arm under S3); (ii) looks smaller (no new ghost; `C`'s discharge moves from the server's floor lemma to `Promote`'s
  call site). For the coordinator.
- r28 (2026-12-09, step 4 session "s4lease, r28"; coordinator's decisions on r27 (2): gap (a) the seal elements kept,
  gap (b) option (ii) refined: under S3 `Promote` always records its epoch's start, proving `C` itself; (B) not landed,
  so `NewServer*`, `SnapApplyIsServer`, the `applySnapshot` walk untouched; `Promote.spec` unchanged): **items 1-4
  done; one spec-reached definition changed (ledger 2026-12-09 r28 gap (a)).**
  (0) **The decision, recorded.** (a) `lessorTimeInv`'s seal map keeps each seal's persistent element. (b) `Promote.spec`
  will take (with the swap, not now) the server-provable premises: `xClass`'s parts, the rate `rr ≥ 995` (the server's
  `rr = 1000`) and `receiptBound ≤ 2^48`; `C`'s overflow part ("no refresh overflowed its monotonic sum") is then
  derived inside `Promote` from S3 (`mono < 2^60`, `readingCond_eq`), `64·|M| < receiptBound ≤ 2^48` (`Hk64`, r24: `|M| <
  2^42`), `rr ≥ 995`, `D ≤ promoteDMax`, the TTLs `≤ maxLeaseTTLZ` and `promoteDelay`'s exact post; so under S3 `C`
  holds and the start is always recorded, and `lessorTimeMuX` says so.
  (1) **Gap (a)** (ledger 2026-12-09 r28 gap (a)): `lessorTimeInv`'s `[∗map] k ↦ x ∈ Sl, k ↪[γt.sl]□ x ∗ xClockPast x.m
  ∗ ⌜…⌝`. Every opener passes the map through; the two readers of an element (`xhist_append_coreR`'s seal refutation,
  `lessorTimeMuT_peek`/`_freeze`) skip the new first component. `NewLessorAlloc`'s map is empty (unchanged proof).
  (2) **The arithmetic** (`PromoteFloor.lean`, pure): `target_ge_746` (`rr ≥ 995 → 746 ≤ 3·rr/4`),
  `promote_no_overflow_first` (`mono − s + addDurationSat(D, ttl) < 2^63`) and `promote_no_overflow_piled` (`mono − s +
  addDurationSat(addDurationSat(promoteDelay(e, tgt, g), D), ttl) < 2^63` for `mono < 2^60`, `0 ≤ s`, `0 ≤ e < 2^42`,
  `tgt ≥ 746`, `−g < 2^60` (the piled gap: `pile_gap`'s `s − τ_l ≤ g` with `τ_l < 2^60`), `D`, `ttl` in class). **The
  numbers:** worst case at target 746 `2·(2^60 − 1) + ⌊10^9·(2^42 − 1)/746⌋ + 7·10^16 + 946080000·10^9 =
  9217427715786080008 < 2^63 = 9223372036854775808`, margin `5944321068695800` ns (about 69 days); at 750 (the
  server's) `9185985024017693950`, margin `37387012837081858` ns (1.18 years). `promoteDelay` never saturates (`e/tgt
  ≤ 5895504706 < 9223372036`); its `+1` from truncation is absorbed. So `rr ≥ 995` suffices.
  (3) **The started conjunct** (`LessorTimeTie.lean`, no spec reaches it): `epochStartedIf γt ε R := ⌜¬ R⌝ ∨ ∃ S, ε
  ↪[γt.es]□ S` (persistent), the fifth component of `epochEsMuW γt q ε P R` (new parameter `R`); `lessorTimeMuX`/`F`
  hold it at `R := xS3 ∧ dc ≠ nil`. Kept: every writer at a fixed `dc` passes `epochEsMuW` through (`_mono` keeps `R`);
  `_demote` weakens to `dc = nil` (`epochEsMuW_weakR`); `_bump` drops it (into `epochEsMuP`); `lessorTimeMuP_finish`
  gains `hSC : xS3 → C` and establishes it: under `C` from the start's new element, under `¬ C` because `¬ xS3`.
  `epochEsMuW_started` reads it off.
  (4) **`Expired`'s seal mint, `lessorTimeMuT_seal`** (`LessorTimeTie.lean`): from `lessorRdInv`, a reader's share
  `lessorTimeMuT γl M dc q`, the record share `xexpFrag γl id qv v` (`xvMono v`, `xS3`), `epochLb γl c`, `startNano ↦□
  s0`, `xClockPast (v.2 + s0)`, `¬ leasesNoExpiry` and `v.2 + s0 < 2^62` (`Lease.expired`'s true arm): gives back both
  shares and `∃ ε x h, ⌜c ≤ ε⌝ ∗ sealed γl id ε (segIdx h ε) x ∗ xhistLb γl id h ∗ ⌜lastInEpoch h ε = some x ∧ x.m =
  v.2 + s0⌝ ∗ ∃ τs ms D, epochRec γl ε τs ms D`. The tie's third arm makes the lessor primary and the last entry `y` of
  `ε`; `epochStartedIf` gives the start (so the r26 conjunct holds for a `.promote` `y`); already sealed, the seal is
  `y` and its element comes from the invariant (gap (a)); else the seal is minted (`ghost_map_insert_persist`,
  `sealOk_insert_self`, `seal_insert_other`; the freeze at `none` from the reader's share). **Left for §2.1's post:**
  the post gives `epochRec` (the start recorded), not `epochStart` (with the start reading's `xAnchor`): the start of an
  epoch promoted over an empty map has no reading (r21 (2a)), so the conjunct can only carry the element; the
  promoted-segment arm of §2.1 (`firstInEpoch` a `.promote` entry) needs the anchor, which either the conjunct carries
  for a non-empty `Promote` (the caller of `lessorTimeMuP_finish` has the reading) or the post weakens to `epochRec`;
  also `firstInEpoch`/payload facts are not yet in the post (the history's `xhistOk` has them; a later lemma).
- r29 (2026-12-09, step 4 session "s4lease, r29"; coordinator's brief: merge `lease-srvghost`, §2.1's seal post with
  `epochStart` for a non-empty `Promote`, the server ghost's lessor hypotheses; (B) not landed, so `NewServer*`,
  `SnapApplyIsServer`, the `applySnapshot` walk untouched; `Promote.spec` unchanged): **items 1-3 done; three
  spec-reached definitions changed (ledger 2026-12-09 r29).**
  (0) **The merge.** `origin/lease-srvghost/2026-12-09` (`LeaseTimeGhost.lean`, note r28-srv) merged clean; STATUS's
  line back to ten entries (r20's moved to `status-history.md`).
  (1) **The start's reading per `.promote` entry** (`xStartA`, in `xhistOk`): a `.promote` entry of an epoch whose start
  `Es` records has that start at a reading of this boot (`xAnchor a`, `a`'s values the start's), or the start is not
  recorded yet. `Promote` appends its `.promote` entries before it records the start, with the start's reading in
  hand: `lessorTimeMuP_finish` now takes the first reading's `xAnchor a` (`ha`: its values the start's) and gives
  `epochStart` (was `epochRec`); `xhists_startP` takes `startAnch S` and anchors every `.promote` entry of the epoch.
  Over an empty map `Promote` appends nothing: `lessorTimeMuQ_finish0` (from `lessorTimeMuQ` with no lease done, `M`
  empty) records the start with no reading, every history having no entry of the epoch (`xhists_start`); after any
  record, a `.promote` append of the epoch is refused (`xhist_append_core(R)`'s new premise `x.kind = .promote →
  Es0.lookup x.ep = none`, which `Promote`'s appends meet: no start yet). So **an epoch promoted over an empty map has
  no `.promote` entry**, and a `.promote` entry's epoch, once recorded, is anchored.
  (2) **No epoch starts with a `.renew`** (`epochFirstOk`, in `xhistOk`'s pure part): `xhist_append_core(R)`'s premise
  `x.kind = .renew → ∃ y ∈ h1, y.ep = x.ep` (`Renew`'s, from its freeze, `hfz`). Hence a segment's first entry is a
  `.grant` or the epoch's first, a `.promote` (`segFirst_kind`, from `lastSeg_head`).
  (3) **`lessorTimeMuT_seal`'s post** gains `∃ τs ms D x0, epochRec γl ε τs ms D ∗ ⌜segFirst h ε = some x0 ∧ (x0.kind
  = .grant ∨ (x0.kind = .promote ∧ firstInEpoch h ε = some x0)) ∧ (promotedIn h ε → floorOk τs D x)⌝` (pure, from
  `xhistOk`; `seal_facts`). **`lessorTimeMuT_sealP`** (one later credit `£ 1`, section `sealPost` at `HasLC.hasLC`):
  §2.1's post with the payloads: the segment's first entry `x0` is a `.promote` (the epoch's first) with `□ lessorWp γl
  id ε`, `epochStart γl ε τs ms D` and `floorOk τs D x`, or a `.grant` with `□ lessorWg γl id ε`. The payload and the
  anchor are under the invariant's `▷`, hence the credit (`xhist_entry_read`: an entry of a lower bound, its payload,
  and for a `.promote` entry of a recorded epoch its `epochStart`). The arm is the **sealed segment's** first entry,
  not `firstInEpoch` as §2.1 wrote: they differ only for a re-grant of the id in the epoch, where the segment is what
  the seal and the floor are about.
  (4) **`renewTok` names its segment** (`renewTok γl id ε n x`: `x ∈ segAt h ε n`; `segAt`, new: the entries of `ε`
  with `n` grants up to them; `segAt_cur`: the current one is `segIn`; `segAt_mem_prefix`: an entry stays in its
  segment). `grantMint`/`renewMint` give the segment of the append (`segIdx (h ++ [x]) ε`). **`sealOk` keeps the
  seal's bound over its segment** (`∀ z ∈ segAt h ε n, z.E ≤ x.E`), old segments too: minted from `epochMonoS` at the
  started epoch (`seal_facts`), kept by every append (an append to a sealed segment is refuted already; a grant starts
  segment `segIdx + 1`, above every seal). **`renewTok_le_seal`**: `lessorRdInv ∗ sealed γl id ε n xs ∗ renewTok γl id
  ε n x ⊢ |={E}=> ⌜x.E ≤ xs.E⌝` (`lessorTimeN ⊆ E`). That is `closeOkK_of_seal`'s `hseg` at the sealed segment.
  (5) **The server ghost's other hypotheses** (`LeaseTimeGhost.lean`, no users): `promiseOkK`'s token arm takes the
  segment (`∃ γl n x`), `promiseOkK_renew` takes `n`; `closeOkK_of_seal` takes the seal's segment `n`, `hseg` over
  segment `n` only, and **`hinc`** (no refresh token of the epoch in another segment, `n' ≠ n` → `False`). `hinc` is
  not the lessor's: two segments of one epoch mean the id was granted in the epoch after being live at its start or
  granted in it before, which only the server's grant-once fact refutes (r28-srv (6); the grant stamps `gs` already
  assume it). `hgr` (the grant promise at most the seal): the lessor's part is `renewTok_le_seal` at the segment's
  `.grant` token (`grantMint`: `promiseUntil τ0 t ≤ g.E` for every send time before the reading), the server's is
  tying its stamp `τ0` and `ttlK` to that token (grant-once again for the segment). **The older-epoch disjunction:**
  the lessor gives (`lessorTimeMuT_sealP`) either a promoted segment (`□ Wp`, `epochStart γl ε τs ms D`, `floorOk τs D
  xs`) or a granted one (`□ Wg`): the first arm's `promoRecK Γ cε τs γl'` is the server's record made at `Promote`'s
  first reading (the start's: `epochStart`'s anchor), with `D = Γ.D`; the second is `hno`'s `Wg` against the older
  promise's witness. Both are the server's to wire (step 4, with `promoTok`).
- r30 (2026-12-09, step 4 session "s4lease, the swap", after (B) landed on `lean` as `ace9b41a06`): **step 1, the
  merge of (B), not finished; the swap not started.** On `lease-s4lease-swap-wip/2026-12-09` (`d41ca5b39b`, unbuilt;
  `lease-s4lease/2026-12-08` untouched). (B) threads the KV channel `Ch` (`srvApi.srvChan γA ρ.lw`) through the
  applier's contracts, gives `srvEnvOk` the raft names and late slot (`stq` ⅛, `NxT := srvNxT`), `srvBeOwn` the link
  halves (`lendHalf lw`, `unbumpWit lw`), and moves `hook_pre` into each arm with the verdict `X` and the identity fact
  `hid` (`hookClose_srv`). Our stage-B server text (the lease fields of `AEnv`, `srvLpCtx`, `srvGoResLp`, the claim
  lend, the claim and skipped-revocation arms) is combined with it: all 149 hunks resolved (`ac2c6d55b0`), the server
  `Link` builds; our new arms take (B)'s `Ch` as its neighbouring arms do, the `LeasePrimary` arm closes its KV contract at
  the log kept (`csContractK_to_A`, `closeOk_keep`), and the skipped revocation's hook is at `kvOutLT` with the model kept
  (`hidK`, `hook_pre_nonx`: no target witness, no commit). `etcdstart`, the full build and the gates not yet run. Nothing of the lessor's specs changed; the swap's plan is still r26 (4) with
  r28 (0)'s `Promote` premises (`xClass`, `rr ≥ 995`, `receiptBound ≤ 2^48`), r29's `Promote` items and `Expired`'s
  `£ 1`; Q3 (`Demote`'s `epochEnded`, `Recover`'s pre from `applySnapshot`) is now unblocked by (B) on `lean`. Exact
  state and next steps: handoff "r30 (the swap)".
  **Step 1 finished (third r30 session):** the (B) merge `d41ca5b39b` had one parent (lean's `3cacfd5ce8` not
  recorded as merged), so an `-s ours` merge of `3cacfd5ce8` records it (its content was already resolved), then lean
  `7d248a11dd` (rq-ttl2's `KVTableTTL`) merged cleanly. One fix: `NewServer`/`NewServerR`'s use of `NewUberApplier`'s late
  wand gains the channel argument `%(srvApi.srvChan γA ρ.lw)`. Full VM build green (75475 jobs), gates ok, tcb's 71
  CHANGED axioms unchanged as a set, no top-level move; `lease-s4lease/2026-12-08` fast-forwarded to `5bef2c1b73`.
  The swap itself is not started.
- r31 (2026-12-09, step 4 session "s4lease, the swap", on `lease-s4lease-swap2-wip/2026-12-09` off `lease-s4lease`
  `c396f44065`): **the swap started: `lessorExtra` holds `lessorTimeMuT`; `NewLessor` and `Revoke` on it; `Grant`,
  `Renew`, `Demote`, `Recover`, `Promote` not yet, so the WIP branch does not build in full** (`lease-s4lease` not
  fast-forwarded). No spec changed, no ledger entry (no spec-reached definition changed except `lessorExtra`'s share,
  whose ledger entries come with the methods' spec changes), no axiom, no `sorry`.
  (1) **The defs move** (`ab95f43f45`): `xS3` (from `LeaseRealTime`), `xvMono`, `xvForever`, `xTie`, `xTieAt`, `xWall`,
  `xWallOn`, `xWallOk`, `primTie`, `xTtlAt`, `xTtlTie`, `epochStartedIf`, `epochEsMuW`, `lessorTimeMuX`, `lessorTimeMuT`
  (from `LessorTimeTie`) into `InvLessor.lean` (sections `tieDefs`/`tieIris`, after `lessorRdInv`; `InvLessor` imports
  `GooseLang.Ext.Clock.EnvAssumption`); `xhistMu_mono`, `xhists_mono` (from `LessorTimeAppend`), `epochEsMuW_fractional`,
  `xTtlTie_agree`, `primTie_fractional`, `lessorTimeMuX_fractional`, `lessorTimeMuT_fractional` (from `LessorTimeTie`)
  into `LessorMuFrac.lean`, before `lessorExtra_fractional`, which now uses `lessorTimeMuT_fractional`. Names and
  statements unchanged. Builds through `LessorTimeTie`.
  (2) **`NewLessor`** (`e01275a130`): `leaseMeta0`'s expiry is the zero `Time` (what `initAndRecover` writes; its two
  constructors already wrote it; no spec reaches `leaseMeta0`); `xe_record_allT` (records at `forever` and the TTL map
  `xTtlTie`), `lessorTimeMuT_alloc` (epoch 0, not primary: `primTie` from `0 ↪[ee]□`, no history, the freeze's half,
  no start) at the end of `LessorTimeTie.lean`; `newLessor_alloc_at`/`newLessor_alloc` take `startNano ↦□ s`, which
  `newLessor`'s proof reads from `time`'s `isInit` (no clock instance needed). **`Revoke`**: `lessorTimeMuT_delete`.
  `newLessor`, `lessor__Revoke` build.
  (3) **Left, in order** (r26 (4)'s per-method list, r28 (0), r29): `Grant` (keep the `wp_start` disjunct `epochEnded ∨
  □ Wg`; the `wp_join` of `forever`/`refresh(0)` must carry the arm's facts: not primary, `xv e = xvForever`
  (`lessorTimeMuT_insert_forever`), or primary with `oa = some a` and refresh's posts at `d = 0`, `r = 0`, TTL
  `grantTTL mt ttl` (then `lessorTimeMuT_grant` with `m := if xvMono w then w.2 + a.s else 2^62`, `hw`/`hstrip` from
  refresh's 5th/6th posts via `xS3_iff`, the TTL in `[0, 946080000]` from `grantTTL_ge` and the length check;
  `epochEnded` refuted by `lessorTimeMuT_ended`); without S3 `lessorTimeMuT_update_noS3`); `Renew` (spec unchanged:
  `lessorTimeMuT_notForever`, `_peek`/`_freeze`, `_renew` at `c := 0`); `Demote` (`lessorTimeMuT_loose`, per lease
  `lessorTimeMuX_forever`, `lessorTimeMuX_demote`; spec gains `epochHalfO`/`epochEnded`, §2.1, ledger first); `Recover`
  (needs a `lessorTimeMuT_recover`: `xe_unrecord_all`, `xe_record_allT`, the histories' `xTieAt` re-established at the
  new records, `dc = nil` from `lessorTimeMuT_ended`; spec gains `epochHalf γl ε ∗ epochEnded γl ε`, ledger first;
  callers `applySnapshot`, `runner.restore`, `client/foreign`); `Promote` (premises `xClass`, `rr ≥ 995`, `receiptBound
  ≤ 2^48`, ledger first; `C` from the r28 lemmas; `lessorTimeMuP_finish` with the first reading's `xAnchor`;
  `lessorTimeMuQ_finish0` for an empty map); then the old `lessorTimeMu*` lemmas and `lessorTimeMu_startP` go;
  `Expired`'s seal post with `£ 1` (`lessorTimeMuT_sealP`, a spec change). Then the server callers, the full build, the
  gates, tcb.
- r32 (2026-12-09, step 4 session "s4lease, the swap", cont., on `lease-s4lease-swap2-wip/2026-12-09`): **`Grant`, `Demote`
  on `lessorTimeMuT`; `lessorTimeMuT_recover` proved; `Renew` blocked; the WIP branch still does not build in full**
  (`Renew`, `Recover`, `Promote`, and whatever else unfolds `lessorExtra` with the old share, fail at the old lemmas).
  (1) **`lessorMtTie`** (`InvLessor`, in `lessorExtra` grouped with `lessorStopRecv lp`): `demotec` is nil, or
  `minLeaseTTL ↦□ mt` with `0 ≤ mt ≤ 946080000`. A primary `Grant` needs it: its refresh adds `grantTTL mt ttl`, and
  `lessorTimeMuT_grant` needs that TTL in the cap. The request is checked against the cap; `mt` was bounded nowhere.
  `Promote` must establish it when it sets `demotec` (its `xClass` premise has `mt` in the cap). `NewLessor` and
  `Demote` use `lessorMtTie_nil`. Ledger 2026-12-09 r32.
  (2) **`Grant`** (spec unchanged): the `isPrimary` join carries each arm's facts. Not primary: `oa = none`, `e` zero,
  then `lessorTimeMuT_insert_forever`. Primary: refresh posts 5/6 at `d = 0`, then `lessorTimeMuT_grant`; its
  `epochEnded` arm is refuted by `lessorTimeMuT_ended`; `startNano ≥ 0` comes from `time.isPkgInit_startNano`.
  (3) **`Demote`** (spec changed, ledger first): the loop uses `leaseMetaF` with the done-keys fact and
  `lessorTimeMuX … (fun _ => True)` (`lessorTimeMuX_forever`, `_widen`). At the end, `leaseMetaF_forever`, `bigSepM_sep`,
  then `lessorTimeMuX_demote`. The post's `epochEnded` comes from `lessorTimeMuT_nil_ended`. Its caller
  `lessorOk_of_lessorInv` passes `none`.
  (4) **`Renew` blocked**, a design point. `lessorTimeMuT_renew` asks for:
  - the added TTL `if 0 < r then r else t` in `[0, 946080000]`. Under S3 and while primary the epoch is started, so
    the wall bound must be kept;
  - `refreshKeepLater`'s S3 posts (`hw`, `hstrip`, and `hlater` when `n` has no reading). Its spec has only the
    `ext'` equation.

  The second needs a spec change to `refreshKeepLater` (its proof as `refresh`'s). The first needs an invariant
  "while primary, every live lease's added TTL is in the cap". Where to keep it is open:
  - in `lessorTimeMuX` over `T`, with H4's `remainingTTL = 0` (§2.1's `Checkpoint` premise);
  - or `leaseMeta` keeping `remainingTTL`'s bound.

  `Promote` would establish it from `xClass`'s per-lease part. `Grant` keeps it with `lessorMtTie`. `Recover` is
  not primary.
- r33 (2026-12-09, step 4 session "s4lease, the swap", cont., on `lease-s4lease-swap2-wip/2026-12-09`): **r32 (4) decided
  (coordinator): the TTL bound "while primary, every live lease's TTL in `[0, 946080000]`" goes in the time tie, over
  `lessorTimeMuX`'s `T` (not in `leaseMeta`); `Promote` establishes it from `xClass`'s per-lease part, `Grant` keeps it
  (`lessorMtTie`), `Renew` reads it, `Recover`/`Demote` are not primary; `remainingTTL = 0` is H4's (the `Checkpoint`
  premise, §2.1).** Done: (1) **`Lease.refreshKeepLater.spec`** gains `refresh`'s S3 posts at `extend = 0` over the new
  reading's time `n` (the sum exact; in the cap, monotonic; not `forever`; the wall strip), ledger 2026-12-09 r33;
  proved as `refresh`'s (the read now at `startNano`'s reading's bound); `startNano_lt_reading`, `addDurationSatZ_range`,
  `sint_W64_range`, `refresh_nowrap` moved to the defs module `RefreshArith.lean` (names, statements unchanged).
  (2) `lessorTimeMuF_unfreeze` (the freeze lifted with no append: `Renew`'s re-check finding the lease expired under
  the lock) and `after_mono_lt` (`Renew`'s `hlater`), `LessorTimeTie.lean`. Built: `Lease__refresh`,
  `Lease__refreshKeepLater`, `LessorTimeTie`.
  (3) **Not done, `Renew`'s two prerequisites, found too large for this session:**
  - (a) the tie's conjunct `⌜dc ≠ chan.nil → ∀ id t, T.lookup id = some t → 0 ≤ t ∧ t ≤ 946080000⌝` in `lessorTimeMuX`
    and `lessorTimeMuF` (a spec-reached definition: ledger first). Cheapest form: a second component of the existing
    pure conjunct `HPF` (patterns `%HPF` still bind; the uses `HPF hS hdc …`, 18 in `LessorTimeTie`, 2 in
    `LessorMuFrac`, become `HPF.1 …`). Lemmas that change `T` or `dc` need it: `lessorTimeMuT_insert_forever` (`dc` nil
    in `Grant`'s non-primary arm, else a premise), `lessorTimeMuT_grant` (a premise `sint.Z tw` in the cap: `tt =
    grantTTL mt ttl` and `lessorMtTie`), `lessorTimeMuT_bump` (`Promote`, from `xClass` with H4's `Rm = 0`),
    `_demote`/`_recover`/`_alloc` (to or at `dc = nil`: vacuous), `_delete` (a submap). A reader
    `lessorTimeMuT_ttl : dc ≠ nil → M.lookup id = some l → lessorTimeMuT ∗ ttl ↦□ tw ⊢ … ∗ ⌜0 ≤ tw ≤ 946080000⌝`
    (through `xTtlTie_lookup`).
  - (b) H4: `leaseMeta`'s three variants (`InvLessor.lean:2023`, `:2034`, `:2045`) hold `remainingTTL ↦{q} W64 0` in
    place of `∃ r`; `lessor.Checkpoint.spec` pre `+= ⌜rem = 0⌝`; `NewLessor`/`Recover`/`initAndRecover` take `∀ x ∈
    recs, x.2.2 = W64 0` (the bucket's records, §1.3's lease-bucket invariant), their server callers the same premise
    until the bucket's image carries it (ledger first, listed; about 56 `⟨%r, Hrem⟩`-style sites in the lease package).
  - (c) `Renew`'s proof then, at the write lock with `some l'`: open `leaseMeta` before the re-check (`e`, `Hxe`,
    `Hexp`); `by_cases xS3`. Without: as now, `lessorTimeMuT_update_noS3` for the old `lessorTimeMu_update`. With, no
    monotonic reading: no freeze; `refreshKeepLater`'s P2 (H4 gives `tt = t`, (a) its bound) makes `n` monotonic, the
    record's wall is past the window (a reader to add: under S3 while primary a no-mono record has `xWall`, from
    `epochStartedIf`, `HW0`, `HPF`; as in `lessorTimeMuT_renew`'s proof), so `after_wall_false`: the record is
    unchanged. With a monotonic reading: `lessorTimeMuT_peek`; the re-check `hRem γl l' (some (DFrac.own ½, e)) none r1`
    with `r1` from `xClockPast_lb` (sealed arm, its `▷` stripped with a credit) or `Hmin0` (frozen arm); not expired:
    `remainingLb_pos`, `seal_notExpired_false` refute the sealed arm; expired: `lessorTimeMuF_unfreeze`. After the
    refresh, `lessorTimeMuT_renew` with `m := if xvMono w then w.2 + a.s else 2^62`, `hw` from P2/P3 or
    `lessorTimeMuT_notForever`, `hlater` from `after_mono_lt`, `hstrip` vacuous (`w` monotonic), `c := 0`
    (`epochLb γl 0`: a lemma from `monoNatLbOwn` at 0 to add).
- r34 (2026-12-09, step 4 session "s4lease, the swap", cont., on `lease-s4lease-swap2-wip/2026-12-09`): **r33 (3)(a) done:
  the tie's TTL cap** (ledger 2026-12-09 r34, first entry). (1) `xTtlCap dc M T` (`InvLessor`): `xS3 → dc ≠ nil → ∀ id t,
  (M id).isSome → T id = some t → 0 ≤ t ≤ 946080000`, the second component of the pure conjunct `HPF` of
  `lessorTimeMuX`, `lessorTimeMuF`, `lessorTimeMuP`, `lessorTimeMuQ` (`HPF.1` at the old uses). Under S3 (as the
  primacy conjunct; what `Renew` reads) and over live leases only (`T` may keep a revoked lease's TTL). Two choices
  beyond r33's suggestion, both looser: the `xS3 →` guard and the `(M id).isSome` guard.
  (2) `LessorTimeTie.lean`: `xTtlCap_nil`/`_delete`/`_insert`/`_at`; `xTtlsCapped M` (persistent: each live lease's
  `l.ttl ↦□ tw` with `xS3 → tw` in the cap) and `xTtlTie_cap`; readers `lessorTimeMuT_ttl`, `lessorTimeMuF_ttl`.
  `lessorTimeMuT_grant`/`_grantMint` take `htw : xS3 → 0 ≤ tw ≤ 946080000` (`Grant` passes its `ht0`, `ht1`);
  `lessorTimeMuT_bump` takes `xTtlsCapped M` (what `Promote` must build from `xClass`'s per-lease part; unused
  yet); `_insert_forever` (dc nil), `_demote`, `_recover`, `_alloc` (nil: `xTtlCap_nil`), `_delete` (a submap).
  (3) **H4 investigated, its chain written (ledger 2026-12-09 r34, second entry), NOT applied.** Dischargeable
  everywhere, no `Link` hypothesis, no top-level premise: `Checkpoint`'s `rem = 0` goes up `isApplyLessor`'s
  `Checkpoint` clause (`apply/Contracts.lean`, `LessorDerive`), `applierV3backend.LeaseCheckpoint`'s premise and
  `apply.reqFacts`'s `LeaseCheckpoint` case (`apply/Chain.lean`), which nothing produces: every dispatcher refutes
  the arm (`rqOk … .leaseCheckpoint = False`). The recovered records' `rem = 0` is already in
  `imageLeasesAt_recs`/`imageLeasesOn_recs` (server); mvccfull's `leaseRecsOk` gains it. No `client/foreign`
  caller exists. Size: `leaseMeta*` are destructured in about 20 lease files (`⟨%r, Hrem⟩`, `iexists _; iexact
  Hrem`: `Checkpoint`, `Promote`, `Renew`, `Grant`, `NewLessorGhost`, `LessorRecoverLemmas`, `LessorMuFrac`,
  `SortByExpiry`, `initAndRecover`); with `↦ W64 0` (no `∃`) these become `Hrem` / `iexact Hrem`.
- r35 (2026-12-09, step 4 session "s4lease, the swap", cont., on `lease-s4lease-swap2-wip/2026-12-09`): **H4 applied** (ledger 2026-12-09 r34 H4 and its r35 note, `23619c13fb`). (1) `leaseMeta0`/`leaseMeta`/`leaseMetaAt` hold `remainingTTL ↦{q} W64 0`. (2) `Checkpoint.spec`'s pre ends in `⌜rem = W64 0⌝`; `isApplyLessor`'s clause the same, `LessorDerive` passes it; `applierV3backend.LeaseCheckpoint.spec` and `apply.reqFacts`'s case put `∀ cm ∈ cms, cm.remainingTTL = W64 0` in the conjunct with `cms.length ≤ 1` (no pattern moved). (3) The recovered records' `x.2.2 = W64 0` is the last premise of `Recover.spec`, `NewLessor.spec`/`specAt`, `newLessor.spec`/`specAt` (not `initAndRecover.spec`: its post's `recLease` keeps the record's value; `recover_one`, `recover_all`, `closers_recover`, `recover_locks`, `recover_locks_all`, `newLessor_alloc(_at)` take it). Callers: `applySnapshot_walk` gains `hrem` (`applySnapshot` passes `imageLeasesAtT_recs`'s, `(by simp)` at `[]`), `NewServer` (`[]`), `NewServerR` (`imageLeasesAtT_recs`), mvccfull `runner.open`/`runner.restore` (`leaseRecsOk`'s third conjunct now `3600 ≤ … ∧ x.2.2 = W64 0`; `leaseRecsOk_grant` gives it). (4) Lease-internal: `leaseMetaE` at `W64 0`; `leaseMetaF` keeps its `r` parameter, `leaseMetaF_init` gives `⌜∀ id, Rm id = W64 0⌝` (patterns `⟨%Rm, %Tw, %HRm, Hmeta⟩` in `Promote`, `Demote`), `leaseMetaF_drop`/`_E`/`leaseMetaF_forever` take `r = W64 0`. `Promote`'s piled refresh and `Renew`'s refresh pass `W64 0`. (5) `Renew`'s two other swap breaks fixed (`Hstr` is the pair `lessorStopRecv ∗ lessorMtTie`; `_root_.decide_true`): it now stops only at line 411, the refresh's `lessorTimeMu_update`, i.e. r33 (3)(c) proper, not started. Built (VM, `tmp/s37-b*.log`): `InvLessor`, `LessorMuFrac`, `SortByExpiry`, `Demote`, `Grant`, `Checkpoint`, `Expired`, `Leases`, `findExpiredLeases`, `LessorRecoverLemmas`, `NewLessorGhost`, `NewLessorAlloc`, `newLessor`, `NewLessor`, `initAndRecover`, apply's `Chain`, `LessorDerive`, `LeaseCheckpoint`, `SnapApplyWalk`, `applySnapshot`, `NewServer`, `NewServerR`, mvccfull `LeaseRecLemmas`, `runner__open`/`restore`/`apply`. Still failing, as before H4: `Promote` (line 114, old `lessorTimeMu`), `Recover` (line 142, `lessorTimeMu_recover`), `revokeExpiredLeases` (line 58, `Hstr` pair), `Renew` (line 411).
- r36/r37 (2026-12-09, two parallel sessions on the swap): `Renew` on the time share (`lessorTimeMuT_peek`/`_wall`/
  `_renew`, `lessorTimeMuF_unfreeze`; no spec change; branch `lease-s4lease-swap2-wip/2026-12-09` `cc63e6dc6d`) and,
  on `lease-s4lease-swapB-wip/2026-12-09` (`48ae9cde18`), `revokeExpiredLeases` on the pair, `Recover` taking the ended
  epoch (`epochHalf ∗ epochEnded`, `lessorTimeMuT_ended`, `lessorTimeMuT_recover`), `lessorOk`'s `Demote` and
  `EtcdServer.leaseDemote` lending the epoch half (`lessorEpochO`; ledger 2026-12-09 r36). r37 found the TTL
  invariant's form (`mt ≤ tw ∧ (tw ≤ MaxLeaseTTL ∨ tw = mt)`, the one a non-primary `Grant` keeps) and that the
  records' cap premise reaches the server's `Link` (handoff "r37-RecPro").
- r38 (2026-12-09, the swap, cont., on `lease-s4lease-swap2-wip/2026-12-09`): **swapB merged in; the TTL invariant**
  (ledger 2026-12-09 r38). `lessorExtra`'s read-only part is the triple `lessorStopRecv ∗ lessorMtTie ∗ lessorTtls lp M`,
  `lessorTtls` every live lease's `ttl ↦□ tw` in `ttlInv mt tw` against `minLeaseTTL ↦□ mt`; kept by `Grant`
  (`ttlInv_raise`, `lessorTtls_insert`), `Revoke` (`_delete`), `Recover`/`newLessor` (`lessorTtls_rec`, from
  `closers_recover`'s new `ttl` list and the new premise `∀ x ∈ recs, sint.Z x.2.1 ≤ 946080000`); `lessorTtls_capped`
  gives `Promote` its `xTtlsCapped` from `0 ≤ mt ≤ MaxLeaseTTL`. mvccfull discharges the premise (`leaseRecsOk` gains
  the cap; `lessorW` holds `minLeaseTTL ↦□ 1`). **The server's two record sites (`applySnapshot`'s walk, `NewServerR`)
  are not discharged:** the image's TTLs are bounded only by 03's 6(c); an interim `Link` hypothesis would reach the
  top-level results (every `Results`/dist theorem uses `wp_applySnapshot`/`wp_NewServerR`), the brief's STOP. `Promote`
  not started. Handoff "r38".
- r48 (2026-12-09, the swap, cont., on `lease-s4lease-swap2-wip/2026-12-09`): **r47's snapshot gap (6(c)'s claim order) closed.** InvRequest: `claimAfter_ge` (`uint.Z c ≤ uint.Z (claimAfter c₀ c L)` when `uint.Z c + |L| < 2^64`: a step adds 0 or 1, `claimStep_cases`) and `kvClaim_mono_prefix` (`A <+: A'`, `|A'| < 2^64` → `uint.Z (kvClaim A) ≤ uint.Z (kvClaim A')`: `kvClaim (A ++ B) = claimAfter c0 (kvClaim A) B`, no wrap by `kvClaim_le_length`). The relation between the applied `A` and the image's `A'` was already in the walk (`hAA' : A <+: A'`, `hiA`: the index is `ai0 + |A'|`, so `|A'| < 2^64`); what it lacked was `cw`'s value: `applySnapshot`'s proof lends the walk `srvRestRpM`'s `claimHalf E (srvClaimM γr A)`, so the walk now takes `hcwA : cw = srvClaimM γr A` (its callers pass `rfl`; a proof-internal theorem, no spec, `Link` or top-level change). `hcw` at `SnapApplyWalk:806` is proved. Left: `:801` (6(c)'s records' TTL cap, was `:799`) with its cascade `:827`, `NewServerR:1009` (+ `:1031`, `:1034`), `Promote:887`. The two `rfl`s in `EtcdServer__applySnapshot` are not compiled yet (the walk does not build past `:801`). No new `sorry`, no axiom. Handoff "r48".
- r47 (2026-12-09, the swap, cont., on `lease-s4lease-swap2-wip/2026-12-09`): **the lessor's epoch after a promotion is the claim, exactly.** Ledger 2026-12-09 r47. (1) **The tie, as a claim parameter of `E.LE`** (the smaller of r46's two options: naming `γcl` in `srvLessorEpoch` would need a share of the claim ghost, whose apply-thread half every claim user holds whole): `AEnv.LE : w64 → IProp`, `claimHalf E c` holds `E.LE c`, `srvLessorEpoch s γl c` adds `⌜ε ≤ uint.nat c⌝` (`srvLessorEpoch_intro` takes it; `NewServer`/`NewServerR` at epoch 0). `leLend` is per claim and gives back at the same epoch (its one user, the grant, did), so `grantPre`/`grantPost` and the four `LeaseGrant` specs take the claim `cl` (dispatch passes its own). (2) **`ApplyLeasePrimary`** at claim `c` with `ε ≤ uint.nat c` promotes at `n = uint.nat (c+1) = uint.nat c + 1 > ε` (`leasePromote.spec`: `⌜ε < uint.nat index⌝`, post `lessorEpoch l γl (uint.nat index)`), giving `srvLessorEpoch … (c+1)` at `n`; the demote branch keeps `ε ≤ uint.nat c < uint.nat (c+1)`. (3) **No wrap**: `ApplyLeasePrimary.spec` takes `uint.Z c + 1 < 2^64`, `lpOk`'s triple too; `dispatch` gets it from `lpWT E rq cl v3` (a lease-primary request's token `∗ ⌜v3 = true → uint.Z cl + 1 < 2^64⌝`; `lpWT_of_adminWTs` takes it), and `applyEntryNormal` proves it at its four `v3` sites from `kvClaim_le_length` (InvRequest: `claimAfter_le`, a step moves the claim by at most one) and `uint.Z m.index = ai0 + |A| + 1` (`hnwA`); the replay site (`v3 = false`) owes nothing. (4) **`promiseOkK`**: its (S) arm's `renewTok γl id (uint.nat c)` at `uint.nat c ↪[eo]□ some γl` is now the lessor's own epoch for claim `c`: a promotion at claim `c` makes the epoch `uint.nat c` (was `max (ε+1) c`), and `claimMineTie`'s `epochLb γl (uint.nat m)` is the epoch itself. (5) **The snapshot path** (`SnapApplyWalk`): the walk takes `E.LE cw` (the apply thread's claim `cw`, arbitrary) and gives `E.LE (srvClaimM γr A')`; the epoch is unchanged by the restore (`Demote` keeps it), so it needs `uint.nat cw ≤ uint.nat (srvClaimM γr A')`: `cw = srvClaimM γr A` for the applied log `A`, `A` a prefix of the image's log `A'` (the snapshot's index at least the applied one), and the claim monotone along a prefix without wrap (`claimAfter_le`'s kind). That is 03's 6(c) (the walk's caller relation); left as `fail "r47 gap (6(c))"` at `SnapApplyWalk:806`, beside the known `:799`, no hypothesis added. `NewServerR:1009` is unchanged (a restart starts at epoch 0: `srvLessorEpoch_intro … 0`). Unchanged: `Promote:887`. No new `sorry`, no axiom. Handoff "r47".
- r46 (2026-12-09, the swap, cont., on `lease-s4lease-swap2-wip/2026-12-09`): **r45's gap (c) closed on the lessor's side: the lessor's epochs are the claims, and `revokeExpiredLease` passes its claim to `Expired`.** Ledger 2026-12-09 r46. (1) **`Promote(n)`** (the coordinator's option (i), §1.2's plan): `lessor.Promote.spec` takes a ghost `n` with `ε < n` and gives `epochHalf γl n` (the `Wp` premise at `n`); `lessorTimeMuT_bump` raises the epoch to `n` (the fresh primacy element `n` is not a key, every key being `≤ ε`; the histories' `epochBelow (ε+1)` gives `epochBelow n`); `lessor__Promote.lean` replaces `ε + 1` by `n` and nothing else (its one error is still the r42 `fail` at `:887`). `lessorOk`'s `Promote` triple takes `n` too. (2) **The tie** `claimMineTie s m` (InvLeasePrimary, in `srvLeaseClaimInv`'s invariant beside `leaseClaimMine`): `m = 0`, or `∃ lp γl, s.lessor ↦□ lessorIface lp ∗ lessorInv lp γl ∗ lessorRdPool γl ∗ epochLb γl (uint.nat m)`. The name `γl` is the tie's own, not `lessorOk`'s: `lessorOk`'s `γl` is existential and nothing maps a lessor's location to one name (`lessorPin_agree` goes from a name to its location, not back), so the brief's "through the lessor pin" cannot identify them; the tie carries what the reader needs at its name (the invariant and the reader pool), and the reader takes its lessor from the tie, its location agreeing with `lessorOk`'s by the field's `↦□`. `srvLessorEpoch` carries the pool (`srvLessorEpoch_intro` takes it), so `leasePromote` has it at the apply thread's name. (3) **Its users**: `leasePromote.spec` takes `ε < n ∧ uint.nat index ≤ n` and the pool, gives `lessorEpoch l γl n`, and stores `index` with `epochLb γl (uint.nat index)` from the half (`lease.epochHalf_lb`); `leaseDemote` stores `0`; `srvClaimMine_wp_load` returns the tie; `revokeExpiredLease` refutes `claim = 0` and calls `Expired` at the tie's lessor with `c = uint.nat claim` (r44's `epochLb_zero` gone). (4) **Not `n = index`**: `ApplyLeasePrimary` would have to show `ε < c + 1` for its epoch half `ε` and its claim half `c`, and nothing ties them (`srvLessorEpoch`, the environment's `E.LE`, names no claim; `claimHalf` holds both halves side by side). It passes `n = max (ε+1) (uint.nat (c+1))`. (5) **`promiseOkK`** numbers epochs by claim: its (S) arm is `uint.nat c ↪[eo]□ some γl ∗ renewTok γl id (uint.nat c) …`, the entry's `ep` the claim. A promotion at claim `c` now makes the lessor's epoch `max (ε+1) c`, and that epoch's entries carry it: so the two numberings agree exactly when `ε < c` at the promotion, which needs the apply thread's tie `ε ≤ uint.nat (latest claim)` (claims are applied in log order, +1 each; `loadLeaseClaim` after a snapshot is 6(c)'s) and no wrap of `c + 1`. Next: that tie (in `srvLessorEpoch`, which would then name the claim ghost `γcl`, or a claim parameter of `E.LE`), then `leasePromote` at `n = uint.nat index`. Unchanged: `Promote:887`, `SnapApplyWalk:799`, `NewServerR:1009`. No new `sorry`, no axiom. Handoff "r46".
- r51 (2026-12-10, s4lease session 20, on `lease-s4lease-swap2-wip/2026-12-09`): **Perennial pinned at `lean` `76283fd2f` (with `Time.Sub`'s wall branch, `bca675385`); gap 2 of the §10 `sorry` written but NOT built.** (1) **The pin.** `76283fd2f` contains the WIP's `b6b17e76e` and `bca675385`; also new: goose's type-parameter naming (#722-#726; `etc/goose.py --check` differed for etcd, vr, epaxos, epaxos-star, swiftpaxos, models-net, putget-dist, k8s-apiserver: regenerated, 50 files, binder names only), `unicode`'s memory fix (#729), `Time.Add`/`addSec`'s wall-clock posts. Full VM build: only the known `lessor__Promote:887` fails (`tmp/s20-full1.log`). (2) **Gap 2, written (`tmp/s20-gap2.patch`, ledger entry included), not built or committed** (the session ran out of budget): `time.Now.atomicSpec` `+ ⌜sint.Z t.nsecOf < 1e9⌝` (proof: `now_nsec_small_mask`, `now_nsec_mono_mask`, `now_nsecOf_of_mask`); `time.Until.atomicSpec` `+ ⌜t.hasMono = false → ClockStepSat ReadingCond → sint.Z t.nsecOf < 1e9 → wallLimitSec + 62135596800 ≤ sint.Z t.secOf → 0 < sint.Z d⌝` (proof: a local `wp_ptr_Sub_post` keeping `Sub`'s post, `now_secOf_lt`, `subWallOf_pos`, `wallDiff_pos_of_secOf`); `lease.xWallT e` (`LeaseRealTime.lean`); `remainingAt`'s clock arm `+ ⌜xS3 → e.hasMono = false → xWallT e → 0 < sint.Z d⌝`; `Lease.expired.spec`'s true arm `+ ⌜xS3 → e.hasMono = false → ¬ xWallT e⌝`; `lessor.Expired.spec`'s escape `⌜¬ xS3 ∨ (e.hasMono = false ∧ ¬ xWallT e)⌝`; the five `Now` callers' patterns `+ %-`. Next: `git apply tmp/s20-gap2.patch`, build `Proof.time.UntilAtomic`, `Proof.time.NowAtomic`, the lease package (`Lease__Remaining`, `Lease__expired`, `lessor__Expired`, `leasesByExpiry__Less`, `SortByExpiry`), the leasetiming cache proofs, the server `Link`; the likeliest fixes are the `word` steps (`now_nsecOf_of_mask`, `now_secOf_lt`, `hm0`) and the Until mono branch's `exfalso` (which `if` hypothesis). (3) **What is left of gap 2 after the patch:** every no-mono record of a live lease has `xWallT` under S3: the seconds from the invariant's `xWall` (`59453308800 + 2^33 = 67043243392 > wallLimitSec + 62135596800 = 67026960000`), but (a) `xWall` does not carry the nanoseconds (a no-mono record's nanoseconds below `1e9`: to thread from `Now` through `Time.Add`/`addSec`'s new wall posts into `Lease.refresh.spec`'s wall post and `xWall`), (b) `xWall` is kept only for a started epoch's records under `C` (`xWallOn`), not for a non-primary lessor's records, (c) the piled refresh's `hwall` (`Promote:887`) needs S3's wall floor (1970: a reading's wall at least `unixToInternal`; awaits Upamanyu). Then `Expired`'s escape is `¬ xS3` only. The §10 `sorry` (`revokeExpiredLease`) is unchanged: besides gap 2 it needs the seal → `expiryEvK` argument (§1.1 (S)). (4) **axiom-tok** (coordinator-E #84 7582768736, approved, NOT applied): the `MaxBytesReader_ok` entry of `tmp/s19-atok-proposal.txt` with all 6 keys (`etc/axiom-tok-check.py --check -v` on the VM's `.lake/tcb.json`), and the 5 rule-7 lines: `pair` needs a partner axiom consuming the type (the file's format, `pair NAME PARTNER`), so the reasons given fit `entry NAME 7:<binder>:<type>` lines (as `monitorStorageVersion`'s `7:Φ:Unit-n>IPropGF`): `7:Φ:lease.WArg→IPropGF` for `EtcdServer.leaseTimeToLive.wp_proof`, `EtcdServer.rangeStream.wp_proof`, `etcd_dist.Serve_dist.wp_proof`, `etcd_dist.NewPeerHandler_dist.wp_proof` ("the swap's lease witness …, stage B's shape (#84 7582768736)") and `7:cd:…` for `http.ReqContext_isContext_interim` (exact keys from `-v`); confirm which form the coordinator wants. Not run: tcb `--check` (no `tmp/s20-tcb.txt`). No axiom, no new `sorry`.
- r52 (2026-12-10, s4lease session 21, on `lease-s4lease-swap2-wip/2026-12-09`): **axiom-tok applied and passing; gap 2's first half and (a) built and committed; (b), (c) open.** Branch `lease-s4lease-swap2-wip/2026-12-09`. (1) **`etc/goose.py --check`** after r51's regeneration: every project up to date (rc 0; `tmp/s21-goose-check.log`). (2) **axiom-tok applied** (approved, coordinator-E #84 7582768736), commit `a07a36f141`: on the VM, a full build with `lessor__Promote:887` a temporary, uncommitted `sorry` (green, 75695 jobs, `tmp/s21-full.log`), `etc/tcb-report.py --check` (saved, `tmp/s21-tcb.txt`: exit 1 as in r50, 71 CHANGED fingerprints, NEW axioms `http.MaxBytesReader_ok`/`ReqBodyClose_ok`/ `ReqContext_isContext_interim`, opaques `http.srvHandedRaw`/`srvReqCtxRaw`, sorries `EtcdServer.revokeExpiredLease`, `lessor.Promote` (the temporary one), `leasetiming.Node`, no fingerprint for `lease.leasesNoExpiryUntil.wp_proof`, nothing REMOVED; not updated), then the gate with every key printed (`tmp/s21-atk-keys.log`; `-v` still truncates at four): `MaxBytesReader_ok` has SIX keys, the proposal's four plus `3:S:produced2/consumed1` and `7:S':Listw8→IPropGF` (the same reader contract's state predicates: `S` the wrapped reader's, handed back with `F`; `S'` the limited reader's own, bound with its `readerOkUntil`), entered with the proposal's reason and a sentence for those two; `entry … 7:Φ:lease.WArg→IPropGF` for `leaseTimeToLive`, `rangeStream`, `Serve_dist`, `NewPeerHandler_dist`, `entry … 7:cd:context.ContextDesc(IPropGF)` for `ReqContext_isContext_interim`, with the reasons given. **axiom-tok: ok** (306 walked, 256 pass, 50 by an entry or pair). (3) **Gap 2's first half built**, commit `d13fd8deec`: r51's patch (ledger r51) with two fixes (`Spec/time/UntilAtomic` imports `Clock.EnvAssumption`; `now_nsecOf_of_mask` takes `[GooseExts]`); the time, lease and leasetiming modules and the server `Link` green (with the temporary `sorry`). `lessor.Expired`'s escape is now `¬ xS3 ∨ (e.hasMono = false ∧ ¬ xWallT e)`. (4) **(a), the nanoseconds** (ledger 2026-12-10 r52): `Add.monoSpec` `+ (t.nsecOf < 1e9 → t'.nsecOf < 1e9)`; the local `addSec_strong` `+ ⌜tv'.nsecOf = tv.nsecOf⌝`; `Lease.refresh.spec`'s and `refreshKeepLater.spec`'s wall posts `+ ∧ e'.nsecOf < 1e9` (from `Now`'s, r51); `xWall v` `+ ∧ sint.Z (W32 (uint.Z (v.1 &&& W64 1073741823))) < 1e9` (`Time.nsecOf` of the record's wall word); `after_wall_false` takes `hw.1`. Built, commit `820fc2ad36` (fixes on build: `addSec_strong`'s nanosecond steps by `rw` only, `nsecOf_setExt`/`nsecOf_stripMonoOf`/`wall_addSec_nsec`, since `exact`/`rfl` on the bit-vector words time out or recurse in the kernel); the time, lease and leasetiming modules, the server `Link` and mvccfull's `Link` green (with the temporary `sorry`). (b) NOT started (budget). (5) **Left of gap 2:** (b) `xWall` for a non-primary lessor's records: today `xWallOk X` lives only in `epochEsMuW … (xWallOk X) (xS3 ∧ ¬ leasesNoExpiry ∧ dc ≠ chan.nil)` (a started epoch, primary); scoping: Go's `Demote` sets every expiry to `forever` and a non-primary `Grant` writes `forever`, so a non-primary lessor's no-mono non-forever records come only from before a demotion that has not run yet, or from `Recover`; whether `xWallOk` can be an unconditional conjunct of `lessorTimeMuT` (rather than inside `epochEsMuW`) is the question to settle first (its writers: `Grant`, `Renew`, `Promote`'s two loops, `Demote`, `Revoke`, `Recover`; `LessorTimeTie.lean` lines ~549-3340). (c) `Promote:887` (S3's 1970 wall floor, awaiting Upamanyu). Then `xWall (xv e) → xWallT e` for a no-mono `e` (`secOf = ext'`, `59453308800 + 2^33 = 67043243392 ≥ wallLimitSec + 62135596800`), and `Expired`'s escape is `¬ xS3` only. The §10 `sorry` (`revokeExpiredLease`) also needs §1.1 (S), the seal → `expiryEvK` argument: untouched. No axiom, no committed `sorry`.
- r54 (2026-12-10, s4lease session 23, on `lease-s4lease-swap2-wip/2026-12-09`): **the server half of the claim-numbered promise ghost planned; S1 and S2 built.** (1) **The plan** (`tmp/s23-plan.md`): nothing of the server ghost is wired today (the pins `srvWPins` are `True`, no one owns `γk.lp`'s authority, no `eo` authority, no promote token, no record or registration, no server spec mints a promise; the client laws are hypotheses). Nine steps: S1 the witness, S2 the mirror, S3 `KVNames.lt` (with `D`, `mt`), S4 `leaseTimeInvK γk` (the two invariants, the mirror, the `eo` authority) in `kvInvOff`, allocated at the starts, S5 the real pins `srvW`/`srvWp`/`srvWg` at `NewLessor` (Promote's `Wp` live-list, `srvLeLend`'s `Wg` from the grant), S6 the promote token (`eo` minted at the claim's commit, spent in `leasePromote` over `pf`), S7 the record at `Promote`'s first reading and the registration at `leaseFreshRead`'s, S8 the mints and the swap `validUntilK := validUntilKP`, S9 `revokeEvOwn` → `promisesPastUpTo`, the commit arm (`expiryEvKP_of_commit`, `hmono` by `kvClaim_mono_prefix`), the `sorry`. About 2200-4000 lines. Rulings: **R1** `KVNames.lt` carrying `D`/`mt`, tied by `bootCfgOk` (r28-srv (0) left it open); **R2** the mirror's allocation for the server (today the leasetiming workload's start allocates it); **R3** 03's `Pf` instantiation (`srvBeHooked`'s `Pf` is `True` everywhere); **R4** `xS3` at the server (S3's ruling) and `:887`. Risk (S8): `grantedOnce`'s token is at the name of the promise list, which `pev_append` allocates fresh in the list's camera only. (2) **S1** (`73d1ac42e6`, defs, no users, no fingerprint): (W) is carried by every promise, `promiseWitK γk id c` (a committed prefix of claim `c`, the lease live, its grant ids `Nodup`), in `promiseOkK` and `validUntilUnderK`; `promiseClaim_law_holds` (by definition, `Ok` the `Nodup`); `srvWp`/`srvWg` carry `ε ↪[eo]□ some γl` (so `Expired`'s payload names the sealed epoch's owner) and the `Nodup` (for `hinc`); the mints take the witness; `closeOkK_of_seal`'s no-older-promise arm is stated over the witness. (3) **S2** (`7231856442`): `ClockMirror.lean` moved down to the server's defs (names, namespace, statements unchanged) and `clockTieInv_raise` (`realTimeLb τ` → `realTimeLbK γk τ`, no clock read). Built (VM): `LeaseTimeGhost`, `ClockMirror` and the leasetiming modules above it (`tmp/s23-b1.log`, `s23-b3.log`). Not run: full build, tcb, collections (nothing spec-reached moved). Next: R1/R2, then S3-S4. No axiom, no new `sorry`.
- r53 (2026-12-10, s4lease session 22, on `lease-s4lease-swap2-wip/2026-12-09`): **gap 2 of the §10 `sorry` closed except `Promote:887`; `Expired`'s escape is `¬ xS3` alone; §1.1 (S) not started.** (1) **(b), settled** (ledger 2026-12-10 r53, first entry): `xWallOk X` cannot be unconditional: with `leasesNoExpiry` a piled refresh's delay may saturate, its monotonic sum overflow, and Go's `Add` strip the reading with the wall inside Go's window. It can be unconditional while `¬ leasesNoExpiry`, which is all `Expired` needs (`ex = true → ¬ leasesNoExpiry`). `epochEsMuW`'s pure fact is now `(∀ S, Es.lookup ε = some S → P) ∧ (¬ leasesNoExpiry → P)` (`InvLessor.lean`). Its writers: `Grant` and `Renew` insert with the same `hwall` as before (`xWallOn_insert`); `Demote`, `Recover`, `NewLessor` (`lessorTimeMuT_alloc`) leave only `forever`; `Revoke` deletes; `Promote`'s end (`lessorTimeMuP_finish`) gives it from `C → xWallOk X` and `hSC : xS3 → ¬ leasesNoExpiry → C`, the `¬ C` arm vacuously; `lessorTimeMuQ_finish0` has an empty map. `Promote`'s loops are unchanged (`C → xWallOk X` in `epochEsMuP`), so `:887`'s `hwall` (a negative extension `addDurationSat(delay, extend) < 0`, r42) is still the one gap in keeping it. (2) **The close** (ledger r53, second entry): `xWallT_of_xWall` (a no-mono `e` with `xWall (xv e)` has `xWallT e`: `secOf = ext' ≥ 59453308800 + 2^33 = 68043243392 ≥ wallLimitSec + 62135596800 = 67026960000`, the nanoseconds from `xWall`), `lessorTimeMuT_wallAny` (at any shares: `¬ leasesNoExpiry → xS3 → v ≠ xvForever → ¬ xvMono v → xWall v`; `lessorTimeMuT_wall`, r36's primary-only form for `Renew`, kept). `forever` needed a fact: `remainingAt`'s wall clause `xS3 → e.hasMono = false → xWallT e ∨ (e.wall' = 0 ∧ e.ext' = 0) → 0 < d` (`Remaining`'s `IsZero` branch returns `MaxInt64`; the clock branch has `IsZero` false), `Lease.expired.spec`'s `… → ¬ xWallT e ∧ ¬ (e.wall' = 0 ∧ e.ext' = 0)`. `lessor.Expired.seal`'s no-mono branch is refuted, and `lessor.Expired.spec`'s escape is `⌜¬ xS3⌝`. (3) **axiom-tok**: `http.MaxBytesReader_ok`'s entry gains coordinator-E's sentence for `7:S'` (#84 7584375534), text only. (4) **Build (VM):** the time, lease and leasetiming modules, `lessor__Promote`, `LessorMuFrac`, the server `Link` and mvccfull's `Link` green with `:887` a temporary, uncommitted `sorry` (`tmp/s22-b2.log`). Not run: the full build, tcb `--check`, the collections, axiom-tok (fingerprints of `Lease.expired`/`Expired`/`Remaining` move with the strengthened posts). (5) **What is left for §10 (`revokeExpiredLease`'s `sorry`, `HGe : expiryEvK ρ.kv lid`), exactly:** it cannot be narrowed to the S3 floor; the server-side argument is not wired. (a) The promise ghost: `promiseInvK`/`promoInvK` (`LeaseTimeGhost.lean`) are in no server invariant (no use outside that file); the server's `KVNames.lp` still holds `validUntilK`'s `List Rat` lists, not `PEv` lists, so step 4's swap `validUntilK → validUntilKP`, `expiryEvK → expiryEvKP` is undone. (b) `revokeEvOwn` carries `expiryEvK` (every promise past); `revokeExpiredLease` can mint only `promisesPastUpTo Γ.kv lid claim` (claims `≤ c`: `promisesPastUpTo_mint` from `closeOkK_of_seal`), so the proposal must carry that and the commit convert it, which needs (W) (a promise's claim is at most the committed prefix's latest claim). (c) `closeOkK_of_seal`'s inputs at the call: `ε ↪[eo]□ some γl` for the `Expired` epoch (the promote token, §1.3 [H2]), `hseg` (`lease.renewTok_le_seal` with the `sealed` of `Expired`'s post: available), `hinc` (no token of `ε` in another segment: the server's grant-once fact), `hgr` (the grant promise below the seal), and the `.promote`/`.grant` disjunction from `Expired`'s post (`epochStart` → `promoRecK`, `lessorWg` → no older promise). (d) `Expired`'s escape `¬ xS3`: the server must have `xS3` (S3's ruling), and `:887`. No axiom, no new `sorry`.
- r45 (2026-12-09, the swap, cont., on `lease-s4lease-swap2-wip/2026-12-09`): **r44's gap (a) closed: the seal's `x.E ≤ τn`; gaps (b) and (c) scoped.** Ledger 2026-12-09 r45. (1) **H1, without ordering the readings.** §1.2 planned to keep `machineClockLb x.a.1` beside each anchor so that `expired()`'s reading is later than the entry's anchor; no such order is needed: `reachBound_le_max` (`LessorTime.lean`) bounds `reachBound a m` by `max τ_a τ_y` for any reading `y` within the drift bound of `a` (either order, `clockPairOk`) with `m ≤ v_y` (if `y` came first, the lower drift bound gives `v_y ≤ v_a`, so `m ≤ v_a` and the bound is at most `τ_a`); `entry_reach_le` for an entry (`entryOk`). What is needed is `realTimeLb τ_a`: `xAnchor` carries it (its one maker, `leaseAnchor_xAnchor`, has it from `anchorAt`; `xAnchor_realTime`). (2) **The reading as a boot reading:** `remainingAt` gains `⌜e.hasMono = false⌝ ∨ ∃ τ, realTimeLb τ ∗ Clock.bootReading (mono, τ)` (now at `[ClockSemOk]`), and `Lease.expired.spec`'s true arm passes it on. (3) `xhist_entry_read` reads a second entry's `entryOk`/`xAnchor` in the same credit's opening; `lessorTimeMuT_sealP` hands out the sealed entry's; `lessor.Expired.seal` raises the arm's `τn` to the max of `Lease.expired`'s `τn`, the anchor's and the reading's real times (all reached) and proves `x.E ≤ τn` under S3 (`Clock.readingDrift`). (4) **Gap (c), the claim's epoch, scoped (not done).** The lessor's epoch is a counter: `lessor.Promote.spec` and `EtcdServer.leasePromote.spec` move `epochHalf γl ε` to `ε + 1` (ruling 1, ledger 2026-12-08), while the server's ghost numbers epochs by the claim: `promiseOkK`'s (S) arm is `uint.nat c ↪[eo]□ some γl ∗ renewTok γl id (uint.nat c) n x`, `promiseOkK_renew` likewise, and §1.2/§1.3 plan `Promote(n)` raising the epoch to `n = index` with `srvLeaseClaimInv`'s `m ≠ 0 → epochLb γl m ∗ m ↪[eo]□ some γl`. So `c` = the claim's epoch needs, first, a decision: (i) `Promote` raises to `n = index` (§1.2's plan; `Promote.spec` and `leasePromote.spec` change, `lessorTimeMu_bump` to `n`, `lessor__Promote.lean` edited away from `:887`), then `srvLeaseClaimInv` gains the tie, kept by `srvClaimMine_wp_store` (`leasePromote` stores `index` after `Promote(index)`: `epochLb γl index` from the half; `leaseDemote` stores `0`), read by `srvClaimMine_wp_load`; or (ii) a claim→epoch ghost map beside the counter, and `promiseOkK` rewritten over it. Either way `srvLeaseClaimInv` must name the lessor's `γl`, which `lessorOk` hides (`∃ γl`): through the pin, as `lessorPin_agree` does (22 files mention `srvLeaseClaimInv`). (5) **Gap (b) scoped.** `time.Until.atomicSpec` is this repository's (`Spec/time/UntilAtomic.lean`, proved over Perennial's `time.Time.Sub.spec`); for a `t` without a monotonic reading `Until` is `t.Sub(Now())`, and Perennial's `Time.Sub.spec` (`Perennial/Spec/time/Time__Sub.lean`) says nothing unless both carry one. What is needed of Perennial (a change through the #91 queue, not made): `Time.Sub.spec`'s wall branch, at least its sign: `(t.hasMono && u.hasMono) = false → secOf u < secOf t → 0 < sint.Z d` (Go `time.go` `Sub`: `d := (t.sec()-u.sec())·Second + (t.nsec()-u.nsec())`, kept if `u.Add(d).Equal(t)`, else `minDuration` if `t.Before(u)`, else `maxDuration`: positive when `t`'s seconds are larger). Then, here: `Until.atomicSpec`'s post `+ ⌜t.hasMono = false → ClockStepSat ReadingCond → wallLimitSec + 62135596800 ≤ secOf t → 0 < sint.Z d⌝` (the `Now()` reading's seconds below `wallLimitSec`, from `Now.atomicSpec`), `remainingAt`/`Lease.expired`'s false-for-no-mono, and `xWall` for every no-mono record (non-primary included, and the piled `hwall` of r42/r43). S3's wall bound is not edited (it may become 1970, pending). Unchanged: `Promote:887`, `SnapApplyWalk:799`, `NewServerR:1009`. No new `sorry`, no axiom. Handoff "r45".
- r44 (2026-12-09, the swap, cont., on `lease-s4lease-swap2-wip/2026-12-09`): **`Expired`'s seal post (r32 item 6), with `£ 1`; conditional on S3 and a monotonic record.** Ledger 2026-12-09 r44. (1) `Lease.expired.spec`'s true arm gains the reading (`∃ s mono, startNano ↦□ s ∗ machineClockLb mono ∗ ⌜xS3 → e.hasMono → e.ext' + s ≤ mono < 2^62⌝`, from `remainingAt` at a result `≤ 0`; a positive result inside `remainingOf`'s second arm now goes to the false arm). (2) `lessor.Expired.spec` (now at `HasLC.hasLC`) takes `epochLb γl c ∗ £ 1` and its true arm gains `⌜¬ xS3 ∨ e.hasMono = false⌝ ∨` the seal: `sealed γl id ε (segIdx h ε) x` for `ε ≥ c`, `xhistLb γl id h`, `lastInEpoch h ε = some x`, `x.m = e.ext' + startNano`, and the sealed segment's first entry `x0`: a `.promote` (the epoch's first, `floorOk τs D x`, `□ lessorWp`, `epochStart`) or a `.grant` (`□ lessorWg`). Proved: `lessor.Expired.seal` (proof file) mints with `lessorTimeMuT_sealP` under the read lock, before the unlock. (3) **Found: `xClockPast` was unmakeable at a generic clock semantics.** Its `∃ hX : HasExt clockExt` was at the instance in scope in `InvLessor`, `clock_semantics`, so no proof over the program's semantics `S` (all of the lessor's) could produce one (`HasExt` at `clock_semantics` needs `S = clock_semantics`); nothing had made one before the seal mint. Now `∃ S (_ : ClockSemOk) (hX : HasExt at S)`, as `xS3` quantifies; `xClockPast_lb`/`_lbAt` subst the semantics as before. (4) The caller `revokeExpiredLease` takes a third credit (`wp_auto_lc 3`) and passes `c = 0` (`epochLb_zero`), and still drops the post. **Differences from §2.1, open:** (a) no `realTimeLb τn ∗ ⌜x.E ≤ τn⌝`: it needs H1's `reachBound_le` (the entry's anchor against the reading; not built) and `Lease.expired`'s reading as a boot reading (`Clock.bootReading`); (b) the seal is not given for a record without a monotonic reading under S3 (`forever` included): refuting `Expired` for one needs `time.Until.atomicSpec`'s wall branch (`t.Sub(Now())`, today unspecified) and every such record's wall past the readings' window (`xWall`: only for a started epoch's records under `C`, and the piled ones wait on the r42/r43 `hwall` decision; a non-primary lessor's no-mono records are not tied at all); (c) `c` at the caller is `0`: the claim's epoch is not tied to the lessor's epoch yet (`srvLeaseClaimInv`'s `epochLb`, §1.1, M-c). The §10 `sorry` at `revokeExpiredLease` needs (a)-(c).
- r43 (2026-12-09, the swap, cont., on `lease-s4lease-swap2-wip/2026-12-09`): **`hw` closed; `hwall` open, its planned fix does not hold.** (a) done (`6fb31961bc`, ledger r43): `time.Time.Add.monoSpec`'s third conjunct and `Lease.refresh.spec`'s r20 post drop `0 ≤ sint.Z d` (a stripped result's `ext` is `t.sec() ≥ wallToInternal` plus `d`'s seconds `≥ -9223372037`; `addSec_strong`'s post now takes `d > -wallToInternal`); `Grant`, `refreshKeepLater` follow; `Promote`'s piled `hw` is `Hnf (hS _) (hcapt hS).1`. **The wall conjunct has a reader**: `lessorTimeMuT_renew`'s `hY` (`HW0 … hnm` against `hv hnm`): `Renew` replaces a frozen no-mono record when `n.After(e)` (`lessor__Renew.lean`, the `haf` case), and the wall conjunct of a started epoch is what shows the epoch has no recorded start, so that the `.renew` append asks no floor (`lessorTimeMuT_wall` reads it too, but has no user). **Exempting the piled records does not keep it**: `lessorTimeMuQ_done` turns `C → xWallOn Dn X` into `C → xWallOk X` for the start `Promote` records (`epochEsMuW … (xWallOk X)`), so the exemption would have to live on in `lessorTimeMuX`, and `Renew` on an exempt record of a started epoch needs the floor `y.m ≤ m`, false: the piled `.promote` entry of a no-mono record has `m ≥ 2^62` (the tie's no-mono arm), the renewal's is a reading plus a TTL. In S3's corner (a wall clock within `|d|` of 1885) the stripped record's wall is before every later reading's, so `After` holds and `Renew` does replace it (S3 does not tie the wall clock's progress to the monotonic one, so `Remaining()`'s wall check before the refresh does not exclude it either). What is left (coordinator): (b) S3's wall bound (excluded so far), the tie's no-mono arm or `Renew`'s case (ii) reworked, or the piled refresh's record given another tie. Also (`09555112d8`): the old share's `lessorTimeMu_dc`, `_insert`, `_delete`, `_update`, `_recover`, `_alloc`, `_startO`, `_startP` deleted (no user; the lease package's importers build, VM `tmp/r43-b3.log`).
- r42 (2026-12-09, the swap, cont., on `lease-s4lease-swap2-wip/2026-12-09`): **`Promote`'s body rewritten onto `lessorTimeMuT`; two obligations open, a gap in the plan.** r41's six steps are in `lessor__Promote.lean` (`034e010a18`, WIP); `lease.firstFact` now carries the first reading `a1 ≤ m` and the unsaturated sum (`9dcc699e27`, built). New helpers in the proof file: `not_mem_take_self`, `take_succ_pred` (the first loop's done set), `isChan_ne_nil'`, `addedTTL_zero`, `target_word_ge`, `leaseMetaF_ttls` (the leases' TTLs `Tw` kept persistent for the second loop), `promote_finishQ`, `promote_finish0`; the sort's end bound is raised to the first loop's `mT` (so Q's bound threads through the second loop). **The gap**: `lessorTimeMuQ_repromote` asks, for the piled refresh's record `v`, `xS3 → v ≠ forever` and `C → xS3 → ¬ xvMono v → xWall v`; `Lease.refresh.spec`'s posts for these take `0 ≤ d`, and the piled refresh's `d = addDurationSat(delay, extend)` can be negative: `promoteDelay`'s only lower bound is `start − reading` (`pile_floor`), minus the loop's elapsed time. `≠ forever` is true for every `d` (a stripped time's `ext` is its seconds since year 1, at least 1593's) but the spec does not say so; `xWall` is false when the wall clock is less than the elapsed time after 1885 (`addSec` strips below the window and `ext` is then a pre-1885 time), which S3 (`wallMonoWindow`) allows. Options: (a) `Lease.refresh.spec`'s `≠ forever` post without `0 ≤ d` (ledger entry, reprove from `time.Add`'s model); (b) for the wall: S3's wall bound raised (e.g. after 1921, `2^60` ns past 1885) and the wall post taken at `sum ≥ −2^60`, or `xWallOn` exempting piled records, or the invariant's wall conjunct weakened; to decide (coordinator). The non-piled leases and the first loop need neither (their `d` is `extend ≥ 0`).
- r41 (2026-12-09, the swap, cont., on `lease-s4lease-swap2-wip/2026-12-09`): **`Promote.spec`'s premises added, discharged at their callers; `Promote`'s body not rewritten.** Ledger 2026-12-09 r41: `Promote.spec` takes `receiptBound ≤ 2^48` and `d ≤ promoteDMax`; `lessorCfg` keeps `995 ≤ rr ≤ 1333333333` (`NewLessor.spec`'s rate premise `rr = 0 ∨ rr ∈ [995, 1333333333]`, the default `1000`); `lessorOk`'s `Promote` triple takes `d ≤ config.leaseDMax` (`leasePromote`: `config.leaseD_range` from `srvLeaseClaimInv`), `lessorOk_of_lessorInv` the server's `2^48`. Pure/ghost helpers for the proof: `promote_sum_piled_lt` (a piled sum `< maxI64`), `floorOk_promoteEntry_mono` (a no-mono piled entry's floor at a raised `m`), `lease.promoteLoop_gap` (`sE − m ≤ g`, so `−g < 2^60` from the start `sE ≥ 1` and `m ≤ ra.mono < 2^60`), `leaseAnchor_mono_lt60`, `lessorTimeMuQ_mb` (Q's clock bound raised). Handoff "r41" has the proof's exact plan.
- r40 (2026-12-09, the swap, cont., on `lease-s4lease-swap2-wip/2026-12-09`): **`Promote`'s configuration premises traced; `Promote` not started.** r39 decided (coordinator-E #84 7559695191). Ledger 2026-12-09 r40: `leaseExtOk` bounds a set extension by `config.leaseDMax` (= `promoteDMax`); `bootCfgOk` gains `0 < TickMs ≤ 2^20 ∧ ElectionTicks ≤ 2^19` (E approved `2^20`, which leaves the minimum TTL up to about 52 years, past MaxLeaseTTL: `2^19` to confirm); `NewServer`/`NewServerR` prove `0 ≤ minLeaseTTL ≤ 946080000` from Perennial's exact `Duration.Seconds`, `math.Ceil` and `float64Trunc_ceil_seconds` (`Seconds_ptr.specV`, `minTTL_secs_bound`), `NewLessor.spec` takes it, `lessorCfg` keeps it. Every driver's configuration is a Go literal (`TickMs: 100`, `ElectionTicks: 10`, no extension). Next: tcb `--check` (E's condition 2: list the moved fingerprints), `Promote.spec`'s `D`/`receiptBound`/`rr` premises, then r39's plan. Handoff "r40".
- r39 (2026-12-09, the swap, cont., on `lease-s4lease-swap2-wip/2026-12-09`): **`Promote` not proved; two findings, one
  fixed.** (1) **`hSC : xS3 → C` is not dischargeable**: a piled `.promote` entry's floor needs the keyed sort
  (`promoteSortC`), which needs `¬ leasesNoExpiry`, a deployment premise `Promote` cannot exclude. Fixed (ledger 2026-12-09
  r39, proposed): the started conjunct's `R` is `xS3 ∧ ¬ leasesNoExpiry ∧ dc ≠ nil`, `hSC : xS3 → ¬ leasesNoExpiry → C`, so
  `C := xS3 ∧ ¬ leasesNoExpiry` works (each entry's floor proved under it); its one other reader, `Renew`'s
  `lessorTimeMuT_wall`, is replaced by freezing every no-mono record under S3 (`lessorTimeMuT_freeze`; after the
  refresh `lessorTimeMuT_renew` when `After`, whose `hv` is `after_wall_false`'s contrapositive, else unfreeze).
  (2) **The `Promote.spec` premises do not trace to program constants (STOP)**: `minLeaseTTL` is the server's
  `int64(math.Ceil(minTTL.Seconds()))`, a float conversion Perennial leaves unconstrained (`wp_float64_to_int64`), so
  `0 ≤ mt ≤ MaxLeaseTTL` is not provable at `NewServer` (it would be a `NewServer.spec` premise, i.e. the dist `Link`s');
  `D ≤ promoteDMax` is `leaseD x` of the configured `LeasePromoteExtension`, bounded only by `bootCfgOk`'s
  `leaseExtOk` (`≤ 0 ∨ ≥ 3`), a deployment premise; `rr` is the default `1000` (the server sets no rate: provable);
  `receiptBound ≤ 2^48` is `NewServer.spec`'s (`Hrb`, passed to `lessorOk_of_lessorInv` today as `≤ 2^62`). So
  `Promote.spec` was not changed. Plan for the proof (handoff "r39"): the bump at the first loop's first iteration
  (where the reading `a` fixes `τs := a.2`), `lessorTimeMuQ_update`/`_hist`/`_promote` per lease, `mb` the loops'
  clock bound, `_repromote` per piled lease with `hv0` from `promoteLoop_piled_ge_first` (needs `firstFact` to carry
  the first reading `a1 ≤ m` and the exact sum), `_done`, `lessorTimeMuP_finish`/`lessorTimeMuQ_finish0`.
- r15 (2026-12-09, step 4 session "s4lease, Less over keys"): **r13 (e) (1) done in part**: `leasesByExpiry.Less.spec` answers over lent expiries (ledger 2026-12-09); `sorter_byExpiryGap` (the `some g` arm, `SortByExpiry.lean`); `Promote` takes `gapLessSpec` (at `none` until the split); `leaseMeta_lend` lends the lessor's expiry halves by id. H4 is blocked on `NewLessor`/`Recover` premises whose callers are (B)'s files. Next: the split in `Promote`, then (3), (4).
- r13 (2026-12-09, step 4 session "s4lease, the floor's class"; coordinator-E #84 7534433047 (r11 (a): the floor
  under "every lease in class", (b) and (c) rejected) and 7534776374 (the floor under the `lessorCfg` fact
  `minLeaseTTL ≤ MaxLeaseTTL` meanwhile; prove everything above it; the server's discharge the one open piece, never
  an axiom, a lasting `Link` hypothesis or a top-level premise)): **the floor is stated under the class `xClass`, as
  the tie is under `xS3`; its arithmetic and `Promote`'s second-loop invariant are proved, pure.** No spec changed, no
  ledger entry, no fingerprint moved (`PromoteFloor.lean` is a new leaf of the defs tier, imported by nothing yet).
  (a) **`xClass`'s exact form** (`PromoteFloor.lean`): `xClass mt rr D T := (0 ≤ mt ∧ mt ≤ maxLeaseTTLZ) ∧ (2 ≤ rr ∧
  rr ≤ 1333333333) ∧ (0 ≤ D ∧ D ≤ promoteDMax) ∧ ∀ id t, T id = some t → 0 ≤ t ∧ t ≤ maxLeaseTTLZ`, with
  `maxLeaseTTLZ = 946080000` (fix12's `MaxLeaseTTL`), `mt` the lessor's `minLeaseTTL`, `rr` its revoke rate, `D`
  `Promote`'s extension, `T` the live leases' TTLs (`xTtlTie`'s map, `T.lookup`). Two parts beyond the ruling's, found
  necessary by the arithmetic: the rate (`Promote`'s target `3·rr/4` must be in `[1, 10^9]` and `3·rr` must not wrap,
  `class_target`; `lessorCfg` has only `0 < rr`: M5's `rr = 1000`, which `NewLessor` proves from the code, not a
  premise) and `D` (in-class leases keep their monotonic reading only for `D ≤ promoteDMax`, `inclass_keeps_mono`;
  the server's `leaseD` with etcd-dist's extension, r8). Their discharges join `mt`'s as open pieces of the server's
  side; none is an axiom or a premise of a statement.
  (b) **Where the condition sits: the start is recorded only in class.** The time invariant's floor reads the
  epoch's start in `Es` (`xhistOk`: `Es.lookup ε = some (τs, ms, D) → epochFloor h ε τs D`), so "`xClass → floorOk`"
  is "`Promote` records `ε + 1`'s start only when `xClass mt rr D T` holds", evaluated over `lessorTimeMuT`'s `T`
  (classically, a pure `Prop`). No type or definition changes: an out-of-class epoch has no start, so its floor is
  vacuous, and its `.promote` appends meet the floor obligation through `le.mu`'s `epochEsMu … (ε + 1)` (no start of
  `ε + 1`), a mode `xhist_append_core` gains with the swap. A consumer of the floor (the server's (iii)) gets the
  start from `Promote`'s post once `xClass` reduces to facts it holds. Rejected: a class bit in `Es`'s value (a type
  change through `epochStart`, `epochStartO`, `epochEsMu`, the invariant, for the same reach). Today's `Promote`
  records the start unconditionally (r12): harmless while no `.promote` entry is appended (the floor of a history
  with no entry of `ε + 1` is vacuous); the swap makes it conditional.
  (c) **The TTL bookkeeping.** The per-lease TTL is `xTtlTie`'s `T` already (each live lease's `l.ttl ↦□`); `Grant`
  keeps a stored TTL in `[mt, max MaxLeaseTTL mt]` (`grant_ttl_bound`: its cap check, fix12, and its clamp);
  `Recover`/`initAndRecover` record the recovered TTLs as they are (`xTtlTie_insert` at the record's `tw`). No new
  ghost field: nothing about a recovered TTL is invariant until `Recover`'s premise lands, and then the invariant
  "every TTL in `[mt, max MaxLeaseTTL mt]`" makes `xClass` follow from the configuration's facts (`xClass_of_cfg`).
  One dependency: the refresh adds `remainingTTL` when positive (`Lease.refresh.spec`'s `if 0 < r then r else t`),
  and `Checkpoint` sets it to anything; §1.2's [H4] (`leaseMeta` holds `remainingTTL ↦ 0`, planned since r2) makes
  the added TTL `T`'s. Until H4 lands the per-lease lemmas take the added TTL as their `t`.
  (d) **Proved (pure, `PromoteFloor.lean`):** the in-class sum is exact (`inclass_sum`); a lease's key, its first-loop
  expiry's monotonic value, is `a + D + t·10^9 ∈ (0, T0 + pileB]` (`inclass_key`); `Remaining()`'s exact value is the
  key less the reading, unsaturated (`inclass_rem`), in `(−2^62, pileB]` (`inclass_rem_bounds`); `Less`'s answers
  over the keys, as `sorterGapSpec … (some g)` takes them (`less_keys`); 64-bit wraparound (`sint_add_cases`,
  `sint_add_exact`, `sint_sub_exact`); **the second loop's invariant** `pileInv K l s T1 tgt n τ bw nw ex` (the base a
  lease `b ≤ n` read in `[T1, τ]`, `pileWin`, `0 ≤ expires ≤ n`) with `pileRange` (the class's key ranges) and its
  steps over words: `pileInv_init` (`leases[0].Remaining()`), `pileInv_newwin` (`nextWindow = remaining + 1s`,
  exact), `pileInv_count`, `pileInv_pile` (the gap's word `remaining − baseWindow` exact, from the near-order
  `nearSorted K (T1 − T0)`; the delay saturated or `≥ s − t` for every later refresh reading `t`; `nextWindow =
  baseWindow + delay`'s wrap, above `MaxInt64` only, lowers it below `baseWindow + 1s`: the window's first arm,
  `pile_next_word`); per lease, the floor of a piled entry (`promote_floor_piled`) and of an unpiled one
  (`promote_floor_first`): `floorOk τs D x`, what the `.promote` append's obligation needs.
  (e) **Not done, for the Iris loop in `lessor__Promote.lean`, in order** (each a spec change with its ledger entry
  first): (1) `leasesByExpiry.Less.spec` returning its answer over the keys (it returns nothing about `r` today):
  `R` holding each lease's expiry half at a known `e` (lent to `Remaining`, `expiryFrag l (some (q, e))`), under `xS3`
  and the class, `less_keys` at the two readings; `sorter_byExpiry` for `some g` (`g.clk = machineClockLb`, `g.key`
  the keys); `Promote` splits on `xS3 ∧ xClass` (classically) and sorts with `some g` or `none` (`wp_gapLess` for
  both: its `Link` changes from `wp_anyLess`). (2) The first loop's leases keep their monotonic reading:
  `time.now.atomicSpec`/`runtimeNow`/`Now` pass on the reading's wall seconds and, under `ClockStepSat ReadingCond`,
  `wallMonoWindow sec ∧ sec < wallLimitSec` (`now`'s proof has them from `readAU`'s `R prev …`); `Add`'s keep
  direction (`monoSpec`: in-window and no wrap ⇒ kept; `inclass_keeps_mono` is its arithmetic); then
  `Lease.refresh.spec`'s `xS3 → in class → e'.hasMono`. (3) A boot-reading fact with the start (the drift bound
  `driftOk (ms, τs) x.a` of `promote_entry_floor`; r12). (4) The loop's `IH` over `pileInv` with the readings chained
  (`T0` before the sort, `T1` after, each `Remaining()`'s `mono`, each refresh's `a.mono`), `promoteDelay.spec`'s
  value (`e = expires + 1 ≥ 0`, `1 ≤ tgt ≤ 9223372036` by `class_target`), `addDurationSat.spec`'s. The open pieces
  outside the lease package: `mt`'s bound ((β), Perennial's float laws), `Recover`'s TTL premise with the server's
  two-sided `leaseTTLsGeReq` (after (B), sized with etcd-grove-03), `rr = 1000` (M5), `D`'s bound (the server's
  `leaseD`).
- r12 (2026-12-08, step 4 session "s4lease, the epoch's start and the epoch bound"; the floor and the loop invariant
  wait on coordinator-E's ruling on r11): **`Promote` records its new epoch's start; the histories carry the epoch
  bound.** `lessorTimeInv`'s starts' authority `Es` is halved with `le.mu` (`epochEsMu γt q b`: its half, every start
  of an epoch `< b`); `le.mu`'s share (`lessorTimeMu`, and `lessorTimeMuT`/`lessorTimeMuF` for the swap) keeps every
  history's entries of an epoch `≤ ε` (`epochBelow (ε + 1)`, in `xhistMu`'s property; in `lessorTimeMuT`, a second
  conjunct of `xTieAt`) and its starts' half at `epochEsMu … (ε + 1)`. Kept by every transition (`_insert`,
  `_delete`, `_update`, `_recover`, `_hist`, `_forever`, `_insert_forever`, `_demote`, the appends `_grant`/`_renew`
  by `epochBelow_snoc`, an entry of the current epoch). The bump now returns `lessorTimeMuFresh γl M (ε + 1)`: the
  same resources at the new epoch with every entry and start of an epoch `< ε + 1`; `lessorTimeMu_start` records
  `ε + 1`'s start `(τs, ms, D)` from it (the key is fresh, `epochEsMu`; each history's new floor is vacuous,
  `epochFloor_below`, transferred into the invariant by `xhists_start`), and gives `epochStart` and `le.mu`'s share
  back. `Promote`'s first loop carries `lessorTimeMuFresh ∨ lessorTimeMu` and records the start at its first
  refresh's reading (`lessorTimeMu_startO`, with the reading `ra`: `(ra.τ, sint.Z ra.mono, sint.Z d)`); with no
  lease, the share is weakened unrecorded (`lessorTimeMuFresh_weak`). No spec changed. Not yet recorded with the
  start: a boot-reading fact of it (the floor's drift step will need `xAnchor (ms, τs)`-like evidence beside `Es`'s
  entry; `Promote` has `leaseAnchor (some ra)` at the record). Option (a) of r11 sized in "r11 (a): sizing" at the
  end of this note: about 200-250 lines in 15-18 files, plus a fork change: the lessor's `minLeaseTTL` is a float
  conversion, an arbitrary `int64` in the model, so `ttl ≤ 946080000` holds of granted and recovered leases only with
  a clamp in `newLessor` (a1).
- r11 (2026-12-08, step 4 session "s4lease, r9 (ii)'s check"; **a finding, for review: (ii)'s locality lemma is
  false**). The check holds: under S3 an in-class lease (`ttl ≤ 946080000`, `0 ≤ D ≤ promoteDMax = 7·10^16` ns) keeps
  its monotonic reading through the first loop's refresh (`LessorTime.lean`'s `inclass_keeps_mono`, the arithmetic;
  wiring it into `Lease.refresh.spec` needs `time.Now.atomicSpec` to pass on the reading's wall seconds and S3's facts
  of them, and `Add`'s keep direction: ledger). But "out-of-class leases are covered by the locality lemma wherever
  the sort puts them" fails: a lease without a monotonic reading, after the base in the sorted order but reading below
  it in the loop (its `Remaining()` is the wall clock's), piled, widens the window by `bw − rem_p`, and the next
  in-class lease of the window gets a delay that much below its floor (`pile_locality_counterexample`: `delay_l =
  −4.997 s`). Kind (1) no-mono leases (wall past 2157) have `rem_p > 1.016·10^18 ns`, above every in-class lease, so
  "monotonic first" with their wall-clock facts would do; kind (2) (`ext + d` wrapping, `ttl > 4.6·10^9 s`, a
  first-loop wall clock before 2011) can read anything, and no order or key covers them. So the per-lease floor needs
  a lessor-wide condition, or a lower bound on the wall clock in S3. Options (a)-(c) in the ledger's entry; Go side:
  `nonissues/etcd-lease-promote-nomono-window.md`. Stopped there (the session's instruction: a genuine gap, stop and
  report; it is not Perennial's: the facts Perennial lacks, kind (1)'s wall clock, would not suffice). Nothing of
  item 2 (the loop invariant) is built; `pileWin` and its lemmas stand for whichever option.
- r10 (2026-12-08, step 4 session "s4lease, the merge and `Remaining`"; r9 ruled by coordinator-E #84 7533559945:
  **(ii)**, the floor for the class `ttl ≤ 946080000` with `D` bounded, plus a locality lemma in its ledger entry (a
  misordered out-of-class lease does not break another lease's floor); to check first whether "monotonic first" can
  be dropped: every in-class lease keeps its monotonic reading under S3 (`now + ttl < 2157`), so only in-class leases
  need ordering by `e_l`). Done: `origin/lean` (d6 (S), d6 (C)) merged; **Q1**: `xS3` (r7's text) in
  `LeaseRealTime.lean` with `xS3_iff`, `remainingOf` restated over it; **§2.1's `Remaining`**: post `+ remainingAt e r
  d` (`xS3 → hasMono → sint.Z d = max (ext + s − mono) MinInt64`, the reading `mono ≥ r`; ledger). **Not done, and
  why:** (a) `Pf := srvOutK k` in `NewServer`'s/`applySnapshot`'s posts: the proved arms (`solo`) run the backend in
  plain mode, where `bSynced` is `bModeTag γ none` and gives no `monoNatLbOwn γpf (idx D)`; the `gen` arms' keep
  `KbL` is abstract (dist instantiates `KeepB`), so its output is not `srvOutK k` in the spec; and `applySnapshot`'s
  new backend opens at the caller's mode, plain today. A real instance needs (i) `Pf` by custody (`solo`: a plain-mode
  invariant raising `γpf`, or `True` with the lease's spent record custody-dependent), (ii) `gen`'s `KbL` fixed to
  `KeepB` (or its output exposed), (iii) `applySnapshot` reopening in crash mode with the payload carried (03's
  "carrying `pf` through the swap", §1.3), and (iv) `Pf` threaded through every spec from the built part to
  `ApplyLeasePrimary` (`isServer`'s users default it today). A design decision (coordinator / etcd-grove-03).
  (b) **Q3** (`Demote`'s post `epochEnded`, `Recover`'s pre): the epoch's end element (`ε ↪[γt.ee]`) is held only by
  `lessorTimeMuT`'s `primTie`, which is not in `lessorMu` until the swap; with today's `lessorTimeMu`, `Demote` has no
  element to persist, so its post cannot give `epochEnded` and `applySnapshot` cannot pass it to `Recover`. Q3 lands
  with the swap (or with `primTie` moved into `lessorTimeMu` first, which makes `Promote` take `epochEnded γl ε` and
  allocate `ε + 1`'s element: part of the swap's (2)).
- r9 (2026-12-08, step 4 session "s4lease, option (b)"): **the refresh's floor premise is gone; the pile-up loop
  invariant is blocked on the sort's mixed comparisons.** Done (ledger entry): `time.Time.Add.monoSpec` states the kept
  reading without wrap (`sint.Z t'.ext' = sint.Z t.ext' + sint.Z d`, proved over Perennial's translation);
  `Lease.refresh.spec`'s post gains, under `ClockStepSat ReadingCond`, `e'.hasMono → sint.Z e'.ext' + sint.Z a.s =
  sint.Z a.mono + S ∧ S < MaxInt64` (`S` the refresh's saturating sum; from `Now()`'s `ext = mono − startNano ≥ 1`,
  `startNano + 1 = nanoOf mono0` of an earlier reading, `0 < mono < 2^62`); `promote_entry_floor` takes `S < MaxInt64`
  in place of `0 ≤ D`, `0 ≤ ttl`, `D + ttl·10⁹ ≤ MaxInt64` and the readings' order (`promote_DT_cap` removed). `D ≥ 0`
  is not needed (and the server's `leaseD` is positive anyway, `leaseD_pos`). **Not done, and why:** §2.2's sort on
  `wp_gapLess` needs, besides `Remaining`'s exact monotonic value (its post today gives only `remainingLb`'s
  `0 < d → hasMono → r < ext + s`; §2.1's `+ ∃ mono, … d = ext' + s − mono` is unmade; the proof has
  `d = subMonoOf ext (nanoOf mono − s)` in hand), keys for the leases without a monotonic reading. Point 5 (§6)
  showed their comparisons with a monotonic lease are consistent ("mono first") only when every monotonic lease's
  remaining time is below `W ≈ 1.0·10^18` ns, which needs `D` small and a TTL cap that holds of `Recover`ed leases
  too; option (b) removes the sum's premise but not this one. With (b) and no such bound, `Promote.spec`'s arbitrary
  `d` (or a `Recover`ed TTL over 32 years) makes large monotonic leases whose order against no-mono leases depends on
  the wall clock, so the floor's case 2 is unprovable for them (point 5's second option). To decide (coordinator):
  (i) a bound `0 ≤ D ≤ W − 946080000·10^9`-ish (from `leaseD` and etcd-dist's extension) in `Promote.spec` or the
  server's tie, plus the TTL cap in `lessorMu` (Grant's 946080000; `Recover`'s bucket TTLs), then `wp_gapLess`
  generalized to the two-class order; or (ii) the floor only for the consistent class, the others excluded from the
  promises. Either way the wall-clock facts of a no-mono `Remaining` (`Until`/`Sub` on the wall, Perennial's specs
  give none) are needed for "mono first".
- r8 (2026-12-08, step 4 session "s4lease, (P1)"; coordinator-E #84 7532176176: **(P1) confirmed, (P2) rejected**;
  Q1 yes: the tie is `xS3 → xTie …` with `xS3` the very definition `Remaining.spec`'s hypothesis uses, moved to a
  defs module and `Remaining.spec` restated over it, ledger lines before the mints' posts change; Q3 yes: `Recover.spec`
  takes `epochEnded` (threaded from `applySnapshot` after `leaseDemote`) and `Demote`'s post gives every record
  `forever` and the epoch ended, both in place, ledger first). Done under (P1): `Promote.spec` takes the `.promote`
  entries' payload `□ (∀ id, Wp γl id (ε + 1))` (§2.1, stated of every id while the server's `Wp` is trivial; ledger);
  `xhist_append_core`'s floor obligation reads the epoch's start (`epochStartO γl x.ep oS`, agreed with the time
  invariant's `Es`: a `.promote` entry meets only its own epoch's start's floor; `Grant`/`Renew` pass `none`); the
  floor's arithmetic for `Promote`'s entries (`LessorTime.lean`: `promote_sat_ge`, `promote_entry_floor`,
  `promoteDelayZ_bounds`, the window invariant `pileWin` with `pile_floor`, `pile_next`, `pileWin_count`, `pile_gap`).
  **`Recover` is not a segment start** (recorded at the coordinator's request; r6 (b)): the fork calls `Recover` only
  at `server.go:1126` (`applySnapshot`), right after `s.leaseDemote()` (`:1124`, lease-fix7's comment `:1116-1123`), on
  the apply goroutine (`applyAll` → `applySnapshot`), which is the only promoter (`ApplyLeasePrimary` →
  `leasePromote`, `lease_primary.go:99`); `newLessor`'s `initAndRecover` runs before any promotion. So a `Recover`
  never meets a primary lessor, `Recover.spec`'s `epochEnded` gives `dc = nil`, and no `.recover` entry or segment
  start is needed (one would break L1 for promoted leases: its first entry is only `≥ τ_now + t/(1+ρ)`).
- r7 (2026-12-08, step 4 session "s4lease, the swap", **a proposal, for review**): **the swap of `lessorTimeMuT`
  into `lessorMu` cannot carry a named hypothesis.** `lessorMu` is the write lock's invariant: every method's
  `wp_proof` restores it, so a hypothesis of `Promote`'s or `Renew`'s tie step (`hPromoteTie`, `hv`'s case (ii))
  becomes a premise of that `wp_proof`, which the server's `Link` can pass only as a proved law. So the swap lands
  only once every writer keeps the tie outright. Two writers cannot yet:
  (1) **`Renew` of a record without a monotonic reading, while primary** (`hv` (ii)). Such a record comes from
  `Promote`'s saturated or overflowed `Add` (wall past Go's window end, 5907646592 s, or `MaxInt64`'s ≈ 2262); a
  `Renew` replaces it only if `now + ttl` is after it by wall, and `now`'s wall is below `wallLimitSec` (4891363200)
  only under `ClockStepSat ReadingCond` (S3: `ReadingCond` holds of the readings only under it, as `mono < 2^62`,
  `leaseAnchor_mono_lt`). Without S3 the replace case is reachable in the model and its entry (`m < 2^62 ≤` the last
  entry's) breaks (mono). The exact form of the gap: in `lessorTimeMuT_renew`'s situation with `¬ xvMono v`,
  `refreshKeepLater`'s result `w` is `v` (or its entry is not appended). **Proposed:** the tie holds under S3, `xS3 →
  xTie …`, with `xS3 := ∀ (S : ExtSemantics clockExt) [ClockSemOk] [HasExt clockExt], ClockStepSat ReadingCond`
  (`HasExt.sem_eq` pins `S` to the program's clock, so in a proof's context `xS3 ↔ ClockStepSat ReadingCond`); each
  writer splits on `xS3` (classically): without it the tie is vacuous and nothing is appended; with it, the
  no-monotonic arm records the wall bound and `Renew`'s replace case is refuted. Every use of the tie downstream is
  S3-conditional already (`Remaining`/`expired`'s posts, `grantMint`/`renewMint`'s `m`), so the mints' posts take the
  same `ClockStepSat ReadingCond → …` form. S3 enters only through `ReadingCond` (ruling 7522595641).
  (2) **`Promote`'s `.promote` entries** (`hPromoteTie`). The append needs the payload `□ lessorWp γl id (ε+1)` per
  lease (not in today's `Promote.spec`; §2.1's pre has it) and a floor at the epoch's start (`xhist_append_core`'s
  floor obligation is `∀ τs D`, impossible for a segment's first `.promote` entry; it must read the epoch's `Es`
  entry, item 4); and the histories need an epoch bound (`∀ x ∈ h, x.ep ≤ ε`, kept by the bump and every append), so
  the bumped epoch has no entry. The exact form of the gap: after the loops, `lessorTimeMu`'s state at `ε+1` with
  every live lease's final record and anchor (`leaseMeta`) ⊢ `lessorTimeMuT γl M c 1` (`c` the new `demotec`).
  **Options:** (P1) thread §2.1's `Promote` pre and item 4's floor before the swap; (P2) an interim fourth arm,
  `xvMono v ∧ pr ∧ entriesIn h ε = []` ("`Promote`'s entry not yet appended"), which `Promote` establishes (with the
  epoch bound) and `Renew` leaves by appending the epoch's first `.renew` entry (growth, floor and seal are vacuous
  for it), removed by item 4. Under (P2) `Expired`'s seal (item 3) cannot be minted for such a lease.
  (3) `hv` (i), a `forever` record while primary: the tie's `forever` arm gets `¬ pr` at lock release; `Demote`'s
  loop (which writes `forever` while primary) needs a loose form over the keys done (`wp_map_for_range`'s
  `keys.take i`), and `Recover` §2.1's `epochEnded` (its spec and `Demote`'s post, §2.1, ledger entries; the server's
  `applySnapshot` passes `Demote`'s `epochEnded` to `Recover`). Done this session: `lessorTimeMuT_fractional` (with
  `xTtlTie_agree`, `primTie_fractional`), the swap's one prerequisite independent of the arms.
- r6 (2026-12-08, step 4 session "s4lease, the seal freeze"): **the seal freeze; `Recover` never meets a primary
  lessor.** (a) §1.2's seals: a mint must hold a reader's share of `le.mu`, so that none appears while `Renew` holds
  the write lock between its re-check (`ls:484`) and its append. `LessorTimeNames.fz` is a ghost variable
  `Option w64` (the frozen lease), half in `lessorTimeInv`, half in `le.mu`'s share (`lessorTimeMuT`, at `none` in
  every share `q`); the invariant keeps, per history, `fzOk f id h`: if `id` is frozen, the segment of its last entry
  has no seal. `Renew`, before the re-check, peeks (`lessorTimeMuT_peek`): either that segment is sealed, at the last
  entry, `v.2 + s` (`▷` the seal's `xClockPast`, `¬ leasesNoExpiry`), which the re-check refutes when given the
  seal's bound as `r` (`xClockPast_lb`, `seal_notExpired_false`), or it freezes `id` (`lessorTimeMuF`); the append
  core lifts the freeze (`xhist_append_core` at `f0 = some id` needs no seal refutation). A minter (`Expired`'s
  seal, item 3), at its reader share `fz (q/2) none`, refutes `f = some id` by agreement, so it never meets a frozen
  segment. `Expired.spec` is unchanged (its seal post is item 3's). (b) `Recover` on a primary lessor is not
  reachable in the fork: `applySnapshot` demotes right before it (`leaseDemote()`, `srv:1124-1126`, lease-fix7), on
  the apply goroutine, which is the only promoter (`ApplyLeasePrimary`, `lp:99`); `newLessor`'s `initAndRecover`
  runs before any promotion. So §2.1's `Recover.spec` pre `epochEnded γl ε` (with `primTie`, `lessorTimeMuT_ended`)
  makes `dc = nil` at `Recover`. The proposed alternative, a `.recover`-like segment start for a `Renew` of a
  `forever` record while primary, does not work: the segment's first entry, `reachBound (now, now + TTL)`, is only
  `≥ τ_now + t/(1+ρ)`, not L1's `τs + (D + t)/(1+ρ)`, so a promise of an earlier claim `k < ε` handed over by
  `Promote` (§4 (iii), `X ≤ τ + (D + t)/(1+ρ)`, `τ ≤ τs`) is not covered, and `Expired`'s post (the epoch's first
  entry a grant or a promote) fails. In Go the same: a `Recover` on a primary would reset a promoted expiry to
  `forever` and a `Renew` would then shorten it below `Promote`'s extension; lease-fix7's demote prevents it.
- r5 (2026-12-08, ruling 2 of #90 7522595641, option (i)): **per segment.** A client may grant with an explicit ID,
  one it just revoked, within the same epoch (`EtcdServer.LeaseGrant`, `v3_server.go:435-439`, picks an ID only for
  `r.ID == NoLease`), so "`id` is never re-granted" is false of etcd. An epoch's entries of a lease are cut into
  **segments** at each `.grant` (`segIn`: from the lease's last grant within the epoch; `segIdx`: the grants so far).
  L1 (`epochFloor`), (mono) (`epochMono`) and the seals (`sealOk`, keyed `(id, ε, segIdx)`) are per segment
  (`LessorTime.lean`, `InvLessor.lean`): a re-grant may start below the old segment (a shorter TTL) and is not
  stopped by the old segment's seal. §4's "Per segment" says what this asks of the server side.
- r1 (`d1c64b5e46`), r1.1 (`ddf38d23e8`: no `pile` kind; the `KVNames.clk`/`lp` tie).
- r4: N1 on etcd-grove-03's formulation (#84 7515748836): the tokens stay in the cluster invariant, a spent claim
  records `monoNatLbOwn pf_m j` over a per-member persisted-index floor in `srvKB`; r3's homes and moves dropped.
  N4 is fix12's TTL cap (#90 7512523125, 7512815445).
- r3: re-review 2 (`/shared/tmp/stage-b-review2-2026-12-08.md`, #90 7512245450), its findings tagged `[N1]`…`[N5]`,
  `[M-b]`, `[M-c]`, `[L-a]`…`[L-c]`: the token's durable and volatile homes (N1; superseded by r4); the refresh's overflow and its
  decision, B1 = (c) with a saturating sum (N2, N3, Upamanyu #90 7512315263; the lease budget dropped); leases
  without a monotonic reading (N4); the combined fork pin (N5).
- r2: the spec review of r1 (`/shared/tmp/stage-b-review-2026-12-08.md`, #90 7511526405), each
  finding answered where the design changes, tagged `[H1]`…`[L3]`; the coordinator's adoptions of the review's
  §6 recommendations; B1 = (c), the integer form of the fork's `lease-fix10` (`25bfbf4`, `promoteDelay`),
  pending Upamanyu's confirmation.

The approved statements (ledger 2026-12-08, "the expiry evidence is made in two halves", revisions 1-3) stay
as they are:
- `validUntilUnderK` (the witness folded in);
- `validUntilK := ∃ c, validUntilUnderK`;
- `promisesPastUpTo`;
- `promiseClaim` as a lemma;
- `expiryEvK_of_commit`;
- `revokeEvOwn`'s `some` arm carries `£ 1 ∗ promisesPastUpTo γk L c`.

**The fork pin** [N5]: `lease-fix10` (`25bfbf4`, `promoteDelay`) and `lease-fix11` (`73400ee`, `Promote` closes
the old `demotec`, L4) are **siblings** off `84bbc6b`; neither contains the other. The pin will be a commit
combining whichever are chosen (both, if B1 = (c) and fix11 are confirmed), and §5's `Promote` row is re-run on
it: with fix11, `Promote`'s body begins by closing the old channel, which persists the old epoch's `ee` entry.

This note adds the ghost state that proves them. Go line numbers are at the fork's `84bbc6b` (read from the
`etcd-fix9` checkout, not `.lake/go-src/etcd`, which is at `8c28a42`), except `Promote`'s pile-up, at
`25bfbf4`:
- `ls` = `server/lease/lessor.go`;
- `lp` = `server/etcdserver/lease_primary.go`;
- `lg` = `server/lease/lease.go`;
- `srv` = `server/etcdserver/server.go`.

## 0. Summary for the reviewer

**(B1) The pile-up's float step: (c), decided** (Upamanyu, #90 7512315263): upstream's float `delay` replaced by
its exact integer truncation, plus saturation; within ±1 ns on etcd's range (review H3, M4, M5; N2 below).
- At `84bbc6b`, `Promote`'s pile-up computes `delay` in float64 (`ls:562-566`), which Perennial leaves
  uninterpreted (`ArbitraryInt` at the conversion): the floor is unprovable as modelled.
- The fork's `lease-fix10` (`f2c6bf9`, `25bfbf4`) computes it in integers: `promoteDelay(expires, target, gap)`
  (`ls:586-602` at `25bfbf4`) is **exactly** `trunc(1e9·e/t − gap)`, toward zero, with
  `q = Second·(e/t) + Second·(e%t)/t = ⌊1e9·e/t⌋` (the split form: no overflow for `e/t ≤ 9.22·10^9`) and `d =
  q − gap`, plus 1 when `d < 0` and the remainder is nonzero. A target below 1 is taken as 1.
- So the proof works on exact integers, with no float error term: `q − gap ≤ delay ≤ q − gap + 1`. The floor's
  lemmas (`LessorTime.lean`) take the two sides as hypotheses (`lo`, `hi`; under (c) `lo = 0`, `hi = 1`),
  which keeps them agnostic of B1's form, and need `1e9·e/t`'s step of the rate term: `S ≤ A` past the target
  (`rate_ge`) and `lo + hi ≤ A_l − A_p` (`rate_step`, which needs `t ≤ 10^9`; here `t = 750`).
- Nothing about rounding is in `Promote.spec`'s pre [M4]: under (c) there is no such fact; it is arithmetic
  inside `Promote.wp_proof`.
- The rate is pinned in `lessorCfg` [M5; coordinator-E 7511900390]: `leaseRevokeRate = 1000`, so `target =
  750`. This is fixed by the code, not assumed: etcd's only `NewLessor` call (`srv:358`) passes a `LessorConfig`
  without the field, and `newLessor` takes `defaultLeaseRevokeRate = 1000` for 0 (`ls:227-229`).
- `promoteDelay`'s range at `target = 750` is `expires/750 ≤ 9.22·10^9`, fewer than about `6.9·10^12` leases;
  past it, it must saturate too (N2 below). No lease-count premise (r2's derived `2^42` budget is dropped, §6
  point 7).
- The fork change goes in `etc/goose.py`'s fork list, with the pile-up row re-run (§5).

**(N2, N3) The refresh's sum, decided: B1 = (c) with saturation** (Upamanyu, #90 7512315263). The fork
replaces upstream's float `delay` by its exact integer truncation, plus saturation; within ±1 ns of upstream on
etcd's range. The refresh's sum `delay + extend + ttl·Second` saturates within `int64`, always to a **later**
expiry than the exact value (fork agent: `lease-fix10`, then the combined `lease-fix10-11`).
- **The sum.** The pile-up refreshes with `l.refresh(delay + extend)` (`ls:566` at `25bfbf4`), and `refresh`
  computes `extend' + time.Duration(l.getRemainingTTL())*time.Second` in `int64` (`lg:85`), with `extend' =
  delay + D` and `getRemainingTTL() = ttl` (H4): `delay + D + ttl·10^9`, which must stay below `2^63 ≈ 9.223·10^18`.
- **Which inputs wrapped** (before saturation). `ttl ≤ MaxLeaseTTL = 9·10^9` s (`ls:40`), so `ttl·10^9 ≤ 9·10^18`
  and about `2.2·10^17` ns is left; `D = 10^9` (§6 point 3); `delay ∈ [q − gap, q − gap + 1]`
  (`SatArith.lean`: the value `promoteDelayZ`, its pieces' bounds `pd_bounds`), `q = ⌊10^9·k/750⌋`, `−gap` up to the second loop's elapsed time (below `2^62`, the
  clock's range, `EnvFacts.lean`). With leases at `ttl ≈ MaxLeaseTTL` in one window: (a) `k > 1.65·10^11 ≈
  2^37.3` leases (`q > 2.2·10^17`), or (b) any `k > 750` with the loop stalled about 7 years. The wrapped duration
  is about `−9·10^18`: the expiry is centuries in the past (by the monotonic reading, or by the wall clock when
  `addSec` strips it, go1.27.3 `time.go:192-203`), the lease is `Expired` at once and revoked, below L1's floor.
  (`nextWindow = baseWindow + delay`, `ls:565`, can wrap too; harmless: the wrapped value is smaller, and
  `remL ≤ wrapped` implies case 2's bound over `ℤ`.)
- **Why saturation closes it.** The floor is a lower bound on the new expiry. A saturated sum is `≥` the exact
  one, which is `≥` the floor (§2.2, over `ℤ`): so the floor holds whether or not the sum saturates. A saturated
  duration (`MaxInt64`, 292 years) makes `Time.Add` drop the monotonic reading (the wall seconds pass 2157 from any
  reading after 1885): the lease is in N4's wall-stripped class, recorded with `m ≥ 2^62`, never sealed, never
  `Expired` in the wall window. **`Promote.spec` gets no new `receiptBound` premise**: r2's `2^42` budget is
  dropped (§6 point 7).
- **What still needs a bound, and why.**
  - **`promoteDelay`'s own range** (`ls:594-596`): `q = Second·(e/t) + …` overflows once `e/t > 9.22·10^9`
    (`e > 6.9·10^12` leases at `t = 750`), and `d = q − gap` once `q − gap ≥ 2^63`. The lessor's map is only
    known to be below `receiptBound = 2^48 + 1 ≈ 2.8·10^14` (`preceipt_lt`), which does not exclude it. A wrapped
    `q` is not `≥` the exact value, so the refresh's saturation does not help. **Needed: `promoteDelay` saturates
    too** (`q` and `d` at `MaxInt64`, a later delay, hence a later expiry), or a count bound of `6.9·10^12`
    (§6 point 7's budget, sized down). Asked of the fork agent with this revision.
  - **The sort's existing premise** `receiptBound GF ≤ 2^62` (r1's, `lessor__Promote.lean:48`: `sort.Sort` takes at
    most `2^62` elements) stays as it is; it is not new and the callers discharge it (`2^48 + 1 ≤ 2^62`).
- **Upstream wraps the same way.** At `f061acd09` (etcd main), `refresh` is the same (`lease.go:84-89`), `Promote`'s
  pile-up is `l.refresh(delay + extend)` (`lessor.go:527`) with `delay = time.Duration(float64(time.Second)·
  (float64(expires)/750) − float64(remaining − baseWindow))` (`:521-525`), `extend = s.Cfg.ElectionTimeout()`
  (`server.go:1960`), and `Grant` accepts `ttl ≤ MaxLeaseTTL = 9·10^9` s (`lessor.go:40`). So (a) about
  `1.65·10^11` maximal-TTL leases in one window, or (b) a seven-year stall of the second loop, wraps upstream's
  sum and revokes the lease at once, before its TTL. A `nonissues/` candidate (far beyond real use; no Go
  demonstration yet), not an `issues/` one.

**The size** is above (top of the note). **Specs above the lease package that change** (they need
coordinator-E's OK before anything is built on them; §2.3):
- `leaseRenewAsPrimary.spec`, `waitLeaseAckWindow.spec`, `leaseFreshRead.spec`, `leasePromote.spec`,
  `ApplyLeasePrimary.spec` (the epoch half, the promote token), `confirmLeaseClaim.spec` (unchanged text; its
  invariant changes), `LeaseRenew.spec`, `leasehttp`'s renew handler (`τ0`), apply's `Checkpoint` caller;
- the defs `lessorOk`, `lessorCfg`, `srvLeaseClaimInv`, `srvLeaseConfInv`, `KVNames` (one nested record),
  `kvInv`'s grant and claim arms, the lease bucket's image (`rem = 0`), the restart's durable invariant (the
  promote tokens).

**One fingerprint round** [M6]: the definitions that reach axioms change once, in one series, with the real
`W`s (§9).

## 1. The ghost

### 1.1 What each part is for (the closure, in one paragraph)

At `revokeExpiredLease`, claim `c` is read first (`lp:350`), then `Expired(L) = true` under `le.mu`'s read lock
(`lp:354`, `ls:498-503`). Let `ε ≥ c` be the lessor's epoch at the reading (`Expired`'s post, from the caller's
`epochLb γl c` [M1]). Every promise `(k, X)` of `L` with `k ≤ c` must be `≤` real time now (`realTimeLbK γk X`),
including promises minted later. Three facts give this:
- **(S) same epoch** (`k = ε`, so `ε = c`): every promise tagged `ε` is `≤` some entry of L's expiry history in
  epoch `ε` on the lessor that owns `ε`. Within an epoch the entries only grow. A reader that finds L expired
  *seals* `(L, ε)` at the current entry, and no entry follows a seal. So every promise tagged `ε` is `≤` the
  sealed expiry `≤ τn`.
- **(F) older tags** (`k < ε`): every promise tagged `k` is `≤ τ_reg + (D + t)/(1+ρ)` for a registered real time
  `τ_reg` that every later promotion record exceeds (`stampOkK`). L's first entry in epoch `ε` decides the rest:
  - **promoted** (L was in the map at `Promote(ε)`): every entry of `(L, ε)` is `≥ τ_rec(ε) + (D + t)/(1+ρ)`
    (L1). With `τ_reg ≤ τ_rec(ε)`, this gives `X ≤ τn`;
  - **granted in ε**: no promise of L has a tag `< ε`. L's only grant is after `ε`'s entry, so L is live at no
    prefix whose claim is `< ε`, which contradicts the promise's folded witness.
- **(W) the witness** (`validUntilUnderK`'s second conjunct, from O1): `L` is live at a committed prefix whose
  latest claim is the tag.

All three rest on **one lessor per claim** (`c ↦ γl`, minted once): the promote token of §1.3 [H2].

### 1.2 Lessor-level ghost (package `lease`, generic: it names no KV state)

A new component of `LessorRdNames`, `lrnTime γr : LessorTimeNames`, pinned like the others:

```lean
structure LessorTimeNames where
  ep  : GName   -- the promotion epoch: monoNat (authority split: lessorMu's half, the apply thread's half)
  xh  : GName   -- ghost map: id ↦ GName of the lease's expiry history (monoList XEntry)
  sl  : GName   -- ghost map (id, ε) ↦ XEntry, persistent elements: the seals
  ee  : GName   -- ghost map ε ↦ (): own 1 while ε is primary, persistent once it ended [M3.1]
  es  : GName   -- ghost map ε ↦ (Rat × w64 × Duration), persistent: the epoch's start (first reading's τ, mono; D)
  wv  : GName   -- saved predicates fixed at NewLessor: W (live ids at an epoch), Wp (promotion), Wg (grant)

inductive XKind | promote | grant | renew

/-- One finite expiry write of a lease, in epoch `ep`: the expiry's monotonic value `m`, its real-time lower
bound `E`, the anchor reading `a` (a reading of this boot), the TTL `t` (seconds). [H1] -/
structure XEntry where
  ep : Nat
  kind : XKind
  m : Int
  E : Rat
  a : w64 × Nat
  t : Int
```

(As coded in `LessorTime.lean`, `ep : Nat`, `m t : Int`.)

**An entry's bound** [H1]. The invariant keeps, for every entry, `entryOk x := x.E = reachBound x.a x.m` and
`Clock.bootReading x.a` (persistent, a reading of the lessor's boot). So `E` is a lower bound of the real time at
which the clock reaches `m`, valid against every **later** reading `y` of the boot with `v_y ≥ m` [L-a] (`reachBound_le_pair`,
`RealTime.lean:89-90`, which also needs `v_a ≤ v_y`; a pile-up entry's `m` can be below its anchor's `v`):
`x.E ≤ τ_y`. The invariant keeps `machineClockLb x.a.1` beside the anchor, so the seal's reading, later than the
anchor, has it. That is the seal's
`x.E ≤ τn`. Each writer's choice of anchor:
- a new expiry (`refresh`, `refreshKeepLater` taking the new value): the writer's own reading `a`, so `E =
  reachBound a m`; `(mono)` against the previous entry `o` of the epoch is `reachBound_later_ge` (the upper drift
  bound, `m_o ≤ m`);
- `refreshKeepLater` keeping the old expiry (`lg:102`): `keepAnchor o a m`, the one of the old anchor and the new
  reading with the larger bound (`E = max(E_o, reachBound a m)`); `(mono)` is `keepAnchor_ge_old`, the promise
  `keepAnchor_ge_new` with `promise_le_reach` (`m ≥ v_a + ttl`). (r1 kept `E_o`, which a slow clock puts below
  the promise: ρ = 0.1, 10 s real over 9 s of clock, `m_o = v_a + ttl`, `E_o` about 0.8 s short.)

**The epoch** is `monoNatAuthOwn γt.ep q ε` (fractional, so a reader under `RLock` reads it).
- `lessorMu q` holds `q/2`. The apply thread holds `1/2` (`epochHalf γl ε`), passed to `Promote`, `Grant`,
  `Revoke` and `Recover`.
- `epochLb γl ε := monoNatLbOwn γt.ep ε`.
- `Promote(n)` raises it to `n` (a ghost argument, `ε < n`) under the write lock with both halves. `Demote`
  leaves it.
- A reader with `q/2` and a caller's `epochLb γl c` concludes `c ≤ ε` (`monoNat` auth-lb) [M1].

**The epoch's primacy** [M3.1, M3.2]. `γt.ee`'s entry for `ε` is `ε ↪[γt.ee] (DfracOwn 1) ()` while `ε` is
primary and `ε ↪[γt.ee]□ ()` (`epochEnded γl ε`) once it ended:
- `NewLessor` allocates the map with `0 ↪□ ()`, and returns `epochEnded γl 0` with `epochHalf γl 0`: at boot
  `demotec = nil`, and the apply thread's tie `ε = cl ∨ epochEnded γl ε` holds by the right arm whatever claim it
  loads (`srv:405`, `lp:116-126`);
- `Promote(n)` inserts `n ↪ (DfracOwn 1) ()` (`n` is fresh: every key is `≤ ε < n`) into `lessorMu`;
- `Demote` persists it (`ls:587-590`), minting `epochEnded γl ε`;
- so `lessorMu` with `demotec ≠ nil` owns `ε`'s entry, and `epochEnded γl ε` contradicts it
  (`ghost_map_elem_valid_2`): Grant's primary arm refutes the caller's `epochEnded` alternative.

**The history** of lease `id` is `monoListAuthOwn γh q h` (`id ↪[γt.xh]□ γh`).
- `lessorMu q` holds `q/2`; the invariant `lessorTimeInv` holds `1/2`.
- Writers (write lock) append with both. Readers take `xhistLb γl id h := ∃ γh, id ↪[γt.xh]□ γh ∗
  monoListLbOwn γh h`.

**The invariant** (persistent `inv`, not under `le.mu`):

```lean
def lessorTimeInv (γl : GName) : IProp GF := iprop(∃ (H : GMap w64 (List XEntry))
    (Sl : GMap (w64 × Nat) XEntry) (Ee : GMap Nat Unit) (Es : GMap Nat (Rat × w64 × Duration)),
  ([∗map] id ↦ h ∈ H, xhistHalf γl id h) ∗ ghost_map_auth γt.sl 1 Sl ∗ ghost_map_auth γt.ee 1 Ee ∗ -- the fraction is in the element
  ghost_map_auth γt.es 1 Es ∗
  -- (anchor) every entry's bound is its anchor's, the anchor a reading of this boot [H1]
  ([∗map] id ↦ h ∈ H, [∗list] x ∈ h, ⌜entryOk x⌝ ∗ Clock.bootReading x.a) ∗
  -- (mono) within an epoch, the entries of a lease never go down
  ⌜∀ id h, H !! id = some h → epochMono h⌝ ∗
  -- (seal) a seal is the last entry of its epoch, and the clock has passed it
  ([∗map] (id, ε) ↦ x ∈ Sl, machineClockLb x.m ∗
     ⌜∃ h, H !! id = some h ∧ lastInEpoch h ε = some x⌝) ∗
  -- (L1) after a promote entry of epoch ε, every entry of ε is at least the epoch's floor
  ⌜∀ id h ε τs ms D, H !! id = some h → Es !! ε = some (τs, ms, D) → epochFloor h ε τs (sint.Z D)⌝ ∗
  -- the entries' payloads: a grant entry of epoch ε carries `Wg γl id ε`, a promote entry `Wp γl id ε`
  ([∗map] id ↦ h ∈ H, [∗list] x ∈ h, xPayload γl id x))
```

where (all in `LessorTime.lean`, step 2):
- `epochMono h`: the entries of each epoch, in order, have growing `E`;
- `lastInEpoch`/`firstInEpoch`: the last/first entry with that epoch; `promotedIn h ε`: the first is `.promote`;
- `epochFloor h ε τs D := promotedIn h ε → ∀ x ∈ segIn h ε, τs + (D + x.t·10^9)/(1+ρ) ≤ x.E` (r5: per segment,
  `segIn h ε` the entries of `ε` from the lease's last grant within `ε`, `promotedIn` its first being `.promote`;
  `epochMono` and the seals likewise per segment);
- `(seal)` with `(mono)` gives that no `ε` entry follows a seal of `ε`. A writer that would append one has just
  read the clock below `x.m` (`Renew`'s re-check, `ls:470`), while the seal holds `machineClockLb x.m`. That
  contradicts the boot's monotonic clock (`machineClockLb_le_readAU`, S2's `machineHist` fact; to check).

**Persistent facts it hands out:**

```lean
def sealed (γl : GName) (id : w64) (ε : Nat) (x : XEntry) : IProp GF := (id, ε) ↪[γt.sl]□ x
def epochEnded (γl : GName) (ε : Nat) : IProp GF := ε ↪[γt.ee]□ ()
def epochStart (γl : GName) (ε : Nat) (τs : Rat) (ms : w64) (D : Duration) : IProp GF := ε ↪[γt.es]□ (τs, ms, D)
/-- [L2] the entry's kind: (S) needs the token's entry to be a renewal or a grant -/
def renewTok (γl : GName) (id : w64) (ε : Nat) (x : XEntry) : IProp GF :=
  iprop(∃ h, xhistLb γl id h ∗ ⌜x ∈ h ∧ x.ep = ε ∧ (x.kind = .renew ∨ x.kind = .grant)⌝)
```

**`lessorMu q` gains:**
- `q/2` of the epoch;
- `q/2` of every live lease's history;
- the primacy tie: `demotec ≠ nil → ε ↪[γt.ee] (DfracOwn 1) () ∗ □ W γl L ε ∗ (every live id's last entry
  is of epoch ε)`; `demotec = nil → epochEnded γl ε`;
- **the expiry tie** [M3.3], per live lease: its expiry (the lessor's half of `leaseExp`) is `forever`, or it has a
  monotonic reading and `ext' + s = x.m` for `x` the history's last entry, with `x.ep = ε` and `demotec ≠ nil`,
  or it has no monotonic reading (L1 below). After `Demote` (`ls:580-582`) every expiry is `forever` and the
  history keeps `ε`'s last entry; the seal and `Renew`'s re-check read the current expiry through this tie.

**The saved predicates** pinned at `γt.wv` take the lessor's name [M2's care point]: `W : GName → List w64 →
Nat → IProp GF` (the live ids at the epoch), `Wp, Wg : GName → w64 → Nat → IProp GF` (an id live when the epoch
began; an id granted after it began). `NewLessor` takes them before `γl` exists and pins them; the lessor uses
them at its own `γl`. `lessorW γl ids ε := W γl ids ε` read at the pin. A law `W γl ids ε ⊢ W γl ids' ε` for
`ids' ⊆ ids` (a premise of `NewLessor`, which the server's instance meets) spares `Revoke` its `W (L.erase id)`
obligation [L3].

**`isLeaseObj`/`leaseMeta`** gain `remainingTTL ↦ 0` in place of `∃ r, remainingTTL ↦ r`
(`InvLessor.lean:1362-1365`) [H4], so `getRemainingTTL() = ttl` (`lg:76-81`) and every entry's `t` is the lease's
`ttl`. The history is per id, not per `*Lease` (Recover makes new objects). **`lessorRdInv`** gains
`inv lessorTimeN (lessorTimeInv γl)` through `LessorRdNames`.

**`lessorCfg`** [M5] gains `⌜sint.Z rr = 1000⌝` (in place of `0 < sint.Z rr`); its docstring says the rate is
fixed by the code (`srv:358` passes none, `ls:227-229` defaults it to 1000), not by an assumption. (Changed in
step 4's one fingerprint round, not before.)

**Leases without a monotonic reading** [N4; r2's L1 misjudged them]. They are **client-reachable**. `Time.Add`
strips the monotonic reading whenever the wall seconds leave Go's packed window, 1885 to 2157 (`addSec`, go1.27.3
`time.go:192-203`), and the model's wall clock is anywhere in `[1885, 2125)` (`EnvAssumption.lean:26-37, 79`): a
lease of `ttl ≳ 1.0·10^9` s (32 years, below `MaxLeaseTTL`) granted or renewed at a wall reading near 2125, or of
`ttl > 2157 − now`, has none. Two other sources: the monotonic sum's overflow (`time.go:1182-1186`, `ttl > 146`
years), and N2's wrap. Such a lease's `Remaining` falls back to the wall clock (`lg:139`).
- **Entries:** a write that gives (or keeps) an expiry with no monotonic reading is recorded, with an unreachable
  `m := max(2^62, v_a + ttl·10^9)` and `E = reachBound a m`. The clock stays below `2^62` (`EnvFacts.lean`), so
  the entry is never sealed (a seal needs `machineClockLb m`); `promise_le_reach` gives `Renew`'s post
  (`m ≥ v_a + ttl·10^9`); `(mono)` holds, since a no-mono expiry stays so (a later `now + ttl` with a reading has
  wall seconds below 2157 and is not `After` it, `refreshKeepLater`, `lg:97-104`), and the next mono entry is a new
  epoch's; L1 holds (`E` is huge).
- **The expiry tie's third arm** is "no monotonic reading, and the last entry has `m ≥ 2^62`".
- **"Never `Expired`"** holds only for the `addSec` strip: the wall expiry is past 2157 and the wall reading below
  2125. It fails for the monotonic-overflow strip (`ttl > 146` years from a wall reading before 1979, which the
  model allows: the wall expiry is then before 2125). N2's wrap is gone with the saturation (§0), and a saturated
  expiry is in the `addSec` class. The monotonic-overflow strip (such a lease's `Expired` follows the wall clock,
  which the model does not tie to real time) is **closed by fix12's TTL cap** (r4; `lease-fix12` @ `b4fcf0f`, OK'd
  as a fork change, #90 7512815445): `Grant` refuses a TTL above about 30 years through `ErrLeaseTTLTooLarge`, the
  cap derived from S3's `wallLimitSec` (wall below 2125) and Go's window (2157), so every grant's and renewal's
  expiry keeps its monotonic reading (`nonissues/` records the defect at upstream `f061acd09`: the reading stripped
  at TTL 130.3 y, `expiry.Sub(now)` losing the wall step). Pinned only after Upamanyu rules on the driver edits
  (#90 7513643486). (A 1979 wall lower bound is false at boot on a machine whose clock starts at the epoch; not
  used.) **What stays in this class:** a pile-up delay of more than about 2.2 years can still push a capped
  lease's wall expiry past 2157 and strip its reading; such an expiry is in the `addSec` class (never `Expired` in
  the wall window), recorded with `m ≥ 2^62`, and enters the sort as a no-mono lease (§6 point 5).
- **The sort's key** is §6 point 5 (open, and not a corner: the class is reachable).

### 1.3 Server-level ghost (package `etcdserver`, defs tier)

**`KVNames` gains one field** (§6, adopted): `lt : LeaseTimeNames`, a nested record of names, no agreement ghost:

```lean
structure LeaseTimeNames where
  pr : GName   -- the promotion records, a ghost map c ↦ (τ, γl)
  rg : GName   -- the registrations, a mono-list of (τ, S) with S : List w64
  eo : GName   -- the epoch owners, a ghost map c ↦ Option GName: own 1 `none` = the promote token, persistent `some γl`
  gs : GName   -- the grant stamps, a ghost map id ↦ τ0, persistent
```

`D` and `minTTL` stay out of `KVNames`: pinned by `bootCfgOk`, equal on every member (§6, adopted).

**One promotion per claim, across members and reboots** [H2]. Go: `ApplyLeasePrimary(self)` commits the claim
with the consistent index (`ForceCommit`, `lp:98`) before `leasePromote` (`lp:99`); raft replays only the
entries above the persisted consistent index, so a claim promotes its member at most once, across restarts.
The ghost:
- **the token** `promoTok γk c := c ↪[γk.lt.eo] (DfracOwn 1) none`, minted by `kvInv`'s commit step for a claim
  entry (its number `c = kvClaim` of the prefix it ends, its member `m`, its log index `j`). [N1, r4: etcd-grove-03's
  formulation, #84 7515748836, accepted by coordinator-E.] The tokens **stay in the cluster invariant** until
  spent; there is no per-member durable or volatile home and no move at any commit (r3's two homes and five moves
  are dropped);
- **the spent record**: the invariant records, for a spent claim `c` (member `m`, index `j`),
  `monoNatLbOwn pf_m j`, where **`pf_m`** is member `m`'s **persisted-index floor**, a monoNat under a name stable
  across boots. Its authority lives in the backend's crash payload `srvKB`, beside `γf`, with `pf ≤ metaIdxOf Dl ∧
  pf ≤ metaIdxOf Dn` (the pattern of `γf`, `BackendKeep.lean:84-90`);
- **raising the floor**: at `kbSyncI` the sync's output is `monoNatLbOwn pf_m (metaIdxOf Dn)`. `ForceCommit`'s
  `bSynced` (`lp:98`) hands the apply thread that bound, and `leasePromote` spends the token with it (`j ≤
  metaIdxOf Dn`: the claim's write and the consistent-index hook are in the transaction `ForceCommit` commits).
  The other commits (the background timer commit, `be:466-482`; `Unlock` at `batchLimit`, `batch_tx.go:328-345`;
  `CommitAndStop`) need not raise it: a lagging floor is safe. `applySnapshot`'s swap starts the new payload at
  `pf ≤` the snapshot's index;
- **at restart**: `srvKB` at `(D, D)` gives `pf_m ≤ metaIdxOf D = i`, and raft's replay applies only entries
  `j > i`; a spent claim at `j` would give `monoNatLbOwn pf_m j` with `j > i ≥ pf_m`, which `monoNatLbOwn_valid`
  refutes. So a replayed claim's token is unspent, still in the invariant. A claim at `j ≤ i` is never applied
  again, and its token, if unspent, is never spent. Another member cannot promote (the token is minted for the
  named member; the others demote, `lp:100-101`), and a token is exclusive, so it is spent once;
- **what etcd-grove-03 provides** (their side, about 150-250 lines, riding on their plan's step 4b, which waits on
  b4r-wire; neither gates this branch's landing): the `pf` authority in `srvKB`/`srvKBWF`; the sync's output at
  `kbSyncI` (`bSynced`); a monotone conjunct `metaIdxOf Dn ≤ metaIdxOf S` in `IC` (from the `γ.mt` mirror and
  `mi ≤ k`; theirs to trace); carrying `pf` through `applySnapshot`'s swap and the restart;
- **the claim row** (03's dependency, pending coordinator-E's ruling): `ForceCommit` fits 03's owned-`Hk` mint as
  is, but their certificate's meta row holds only the consistent index and the term, so `claimNum (dget D Meta
  claimKey) = kvClaim (pre ++ A)` is not certified today. 03 extends `srvLink` with an eighth of the claim ghost in
  `consInv` (`ixLinkOk` relating it to `kvClaim` of the linked prefix; `idRow` with `kvClaim A = kvClaim
  A.dropLast`, about 100-200 lines). This design's `srvClaimLoad_tie` and the numbering of a replayed claim
  (`claimNum D + …` matching `kvClaim`) rest on it (the alternative, the open rest-bucket law, is E's call);
  - **(B)'s hand-off, the parked eighth (done, 2026-12-08, #84 7519754546, ledger 2026-12-08):** the apply thread's
    `½` of `γck` is now `⅜` (`apply.claimFrac38`) plus `apply.claimPark E c := dghostVar E.γck (DFrac.own ⅛) c`,
    a separate conjunct of `apply.claimHalf` (`apply/InvUber.lean`); `EtcdServer.ApplyLeasePrimary.spec` names the
    `⅜` and `claimPark` apart and its write updates `γck` with `⅜ + ⅛ +` the batch lock's `½`
    (`apply.claimPark_join`). (B)'s `TLink` moves `claimPark` into `srvLink` (`consInv`), where
    `ixLinkAt_claimBump` takes it; `ApplyLeasePrimary`'s proof then fetches it from there. The allocations
    (`bootstrapBackend.lean`, `SnapApplyWalk.lean`) still split `½ + ½`; the apply thread's `½` is split where it
    becomes `claimHalf` (`apply.claimHalf_split`), so moving the eighth out touches `claimHalf`, `claimHalf_split`
    and `ApplyLeasePrimary` only;
- **the spend**: `leasePromote(c)` updates the token to `c ↪[eo]□ some γl` *before* calling `Promote` [M2] and
  passes it into `Promote`'s `□ W γl L c`. The persistent entry is unique (an owned and a persisted entry of one
  key are exclusive), so `c ↦ γl` names one lessor of one boot of one member: the (S) case's "same `γl` by `eo`"
  and `stampOkK_rec` rest on it;
- the size is in §8 (on this side: the mint at commit, the spent record, the apply thread's spend with
  `ForceCommit`'s bound, the restart's refutation; the `pf` authority is 03's).

**The promotion records' invariant** `promoInvK γk`:

```lean
def promoInvK (γk : KVNames) : IProp GF := iprop(∃ (R : GMap w64 (Rat × GName)) (G : List (Rat × List w64)),
  ghost_map_auth γk.lt.pr 1 R ∗ monoListAuthOwn γk.lt.rg 1 G ∗
  ([∗map] c ↦ r ∈ R, realTimeLb r.1 ∗ c ↪[γk.lt.eo]□ some r.2 ∗
     ∃ P, monoListLbOwn γk.rlog P ∗ ⌜kvClaim γk P = c⌝) ∗
  ([∗list] g ∈ G, realTimeLb g.1) ∗
  ⌜∀ g ∈ G, ∀ c r, R !! c = some r → c ∉ g.2 → g.1 ≤ r.1⌝)

def promoRecK (γk : KVNames) (c : w64) (τ : Rat) (γl : GName) : IProp GF := c ↪[γk.lt.pr]□ (τ, γl)

/-- A registered real time `τ`, validated for claim `k`: every record existing at registration is for a
claim `≤ k`, so every record of a claim `> k` was made later, at a real time `≥ τ`. -/
def stampOkK (γk : KVNames) (k : w64) (τ : Rat) : IProp GF :=
  iprop(∃ i S, monoListIdxOwn γk.lt.rg i (τ, S) ∗ ⌜∀ c ∈ S, uint.Z c ≤ uint.Z k⌝)

theorem stampOkK_rec : inv promoN (promoInvK γk) ∗ stampOkK γk k τ ∗ promoRecK γk c τp γl ∗ ⌜k < c⌝
    ={↑promoN}=∗ ⌜τ ≤ τp⌝
theorem stampOkK_mono : k ≤ k' → stampOkK γk k τ ⊢ stampOkK γk k' τ
```

A record is created **inside a clock read's atomic update** (`readAU`'s `ownRealTime τ'` at `⊤`), at `Promote`'s
first reading. At that point every registered `g.1` has `realTimeLb g.1 ≤ τ'`, so the last clause holds for the
new record. A registration is made inside a clock read too (`leaseFreshRead`, `lp:214`), with `S := dom R`.

**The promises' invariant** `promiseInvK γk`. It owns `γk.lp`'s authority (O2's answer: neither the lessor's
invariant nor `kvInv`; a cluster-level invariant beside `kvDepInv`):

```lean
def promiseInvK (γk : KVNames) : IProp GF := iprop(∃ (Lm : GMap w64 GName),
  ghost_map_auth γk.lp 1 Lm ∗
  [∗map] id ↦ γp ∈ Lm, ∃ ps : List (w64 × Rat), monoListAuthOwn γp 1 ps ∗
    [∗list] p ∈ ps, promiseOkK γk id p.1 p.2)

def promiseOkK (γk : KVNames) (id c : w64) (X : Rat) : IProp GF := iprop(
  -- (F) older tags: below every later promotion's floor
  (∃ τ t, stampOkK γk c τ ∗ ttlK γk id t ∗ ⌜X ≤ τ + (sint.Z γk.D + sint.Z t * 10^9 : Rat) / (1 + rho)⌝) ∗
  -- (S) the same epoch: below an entry of epoch c on c's lessor, or a grant promise with its stamp
  ((∃ γl x, c ↪[γk.lt.eo]□ some γl ∗ lease.renewTok γl id c x ∗ ⌜X ≤ x.E⌝) ∨
   (∃ τ0 t, id ↪[γk.lt.gs]□ τ0 ∗ ttlK γk id t ∗ ⌜X = promiseUntil τ0 t⌝)))
```

Here `ttlK γk id t` says `t = grantTTL minTTL ttl` for the grant entry of `id` (`kvGrantTTL`; persistent, from
`kvInv`'s log), with `minTTL` the cluster's (§6, adopted: equal on every member, so Grant's and Recover's clamp,
`ls:306-308`, `:858-860`, give every member the same `t`). (`γk.D` reads `bootCfgOk`'s pinned `D`.)

**The server's instances of the lessor's saved predicates** (at `NewServer`; defined in step 5, before the
lessor's invariants change, so the fingerprints move once [M6]):
- `W γl ids ε := ε ↪[γk.lt.eo]□ some γl ∗ ∃ P, monoListLbOwn γk.rlog P ∗ ⌜kvClaim γk P = ε ∧ ∀ id ∈ ids, id ∈
  (kvLeases γk P).ids⌝` [M2: the epoch's owner is in `W`, which `Renew`'s post returns];
- `Wp γl id ε := ∃ P, monoListLbOwn γk.rlog P ∗ ⌜lastIsClaim P ε ∧ id ∈ (kvLeases γk P).ids⌝` (P ends with ε's
  entry);
- `Wg γl id ε := ∃ P, monoListLbOwn γk.rlog P ∗ ⌜kvClaim γk P = ε ∧ id ∉ (kvLeases γk (claimPrefix P ε)).ids ∧
  id ∈ (kvLeases γk P).ids⌝ ∗ ∃ τ0, id ↪[γk.lt.gs]□ τ0`.

`W` is monotone in `ids` (the law of §1.2).

**The apply thread's epoch tie** (beside `apply.claimHalf`): `epochHalf γl ε ∗ ⌜ε ≤ cl⌝ ∗ (⌜ε = cl⌝ ∨ epochEnded γl
ε)`, with `cl` the latest applied claim [M-b: `leasePromote`'s `ε < index` needs `ε ≤ cl`; it holds at boot (0), at
a promote (`= cl`) and across `loadLeaseClaim`, since claim numbers only grow along the log].
- At boot: `NewLessor`'s `epochEnded γl 0` with `ε = 0` [M3.2].
- `ApplyLeasePrimary(own)`: `ForceCommit` hands it the token (H2), `leasePromote(n)` spends it and gives
  `ε := n = cl`.
- `ApplyLeasePrimary(other)`: `leaseDemote` gives `epochEnded γl ε`.
- `loadLeaseClaim`: it demotes unless the loaded claim is `mine = ε`.

`srvLeaseClaimInv` gains `m ≠ 0 → lease.epochLb γl m ∗ m ↪[γk.lt.eo]□ some γl` for `leaseClaimMine = m`.

**The confirmation pointer** `confPtrOk` gains, for a confirmation `(claim, at)`:
- `stampOkK γk claim τc ∗ Clock.bootReading (at.mono, τc)`: validated at `confirmLeaseClaim`, as below.

**The lease bucket** [H4]: the backend's lease records hold `rem = 0` (`leaseEnc id t 0`), an invariant of the
lease bucket's image (`ImageLeases.lean`), which `NewLessor`'s and `Recover`'s `initAndRecover` read (`ls:869`).
It is kept because `Grant` persists `remainingTTL = 0` (a new lease, `lg:42-49`) and `Checkpoint`, the one other
writer, takes `rem = 0` (§2.1). Apply's `Checkpoint` caller is unreachable because no checkpointer is installed [L-c]:
`NewServer.spec` turns the feature off and `lessorInv` records `cp = nil` (`InvBoot.lean:286-289`), so no member
proposes a `LeaseCheckpoint` (`srv:408-419`), and the proposal and dispatch facts give `rq.leaseCheckpoint = none`
(`uberApplier__dispatch.lean:1079`, `DispatchKVL.lean:1147`). (r2 said `E.RW` is the server's `False`; it is a
real write right, `E.RW = srvRestRWH γB H`, `InvApplier.lean:864`, `InvRest.lean:758`.) The bucket's writers are
only `Grant` (`ls:317`), `Checkpoint` (`ls:380`) and `Revoke`'s delete (`ls:362`); a snapshot's bucket is another
member's, under the same invariant.

## 2. The spec changes

### 2.1 Lease package (before → after; each with its drafted ledger entry in §7)

**`lessor.Renew.spec`** (O1). It gains `(τ0 : Option Nat)`, the caller's `realTimeLbO τ0` and its epoch lower
bound `epochLb γl c` [M1]. Success gives the refresh's token:

```
before:  {{ … ∗ levelTok lessorLvl ∗ ⌜threadBound GF ≤ 2 ^ 30 - 1⌝ }} … {{ (ttl err), levelTok lessorLvl ∗
           (⌜err = nil⌝ ∨ ErrNotPrimary ∨ ErrLeaseNotFound) }}
after:   ∀ … (τ0 : Option Nat) (c : Nat),
         {{ … ∗ levelTok lessorLvl ∗ ⌜threadBound GF ≤ 2 ^ 30 - 1⌝ ∗ realTimeLbO τ0 ∗ epochLb γl c }} …
         {{ (ttl err), levelTok lessorLvl ∗
           ((⌜err = nil⌝ ∗ ∃ (ε : Nat) (x : XEntry), renewTok γl id ε x ∗ ⌜c ≤ ε ∧ x.t = sint.Z ttl⌝ ∗
              (∃ ids, ⌜id ∈ ids⌝ ∗ □ lessorW γl ids ε) ∗
              (∀ τ, ⌜τ0 = some τ⌝ -∗ ⌜promiseUntil τ (sint.Z ttl) ≤ x.E⌝)) ∨ ErrNotPrimary ∨ ErrLeaseNotFound) }}
```

- The entry is `refreshKeepLater`'s write, `.renew` kind, anchored as in §1.2 [H1]: in both cases
  `promiseUntil τ ttl ≤ x.E` by `promise_le_reach` (`τ ≤ τ_a`, the read's `ownRealTime`; `m ≥ v_a + ttl·10^9`),
  with `keepAnchor_ge_new` in the keep case.
- `x.t = ttl`: `remainingTTL = 0` [H4], so `refreshKeepLater` extends by `ttl`, which Renew returns (`ls:489`).
- A refresh that gives (or keeps) an expiry with no monotonic reading records an entry with `m ≥ 2^62` (§1.2,
  N4), so the post holds for it too.
- `c ≤ ε`: the caller's lower bound against the lock's `q/2` [M1].
- The proof's new step: at the re-check (`ls:470`), inside `expired()`'s read update, `lessorTimeInv` holds no
  seal of `(id, ε)`. A seal would hold `machineClockLb x.m` with `x` the current entry (the expiry tie, M3.3),
  and the reading `< x.m` contradicts it. So the append keeps `(seal)`.

**`lessor.Promote.spec`.** It gains the epoch, the ghost number, the payload and the first reading's update. No
fact about rounding [M4]:

```
before:  ∀ lp γl d, {{ … ∗ levelTok lessorLvl ∗ ⌜threadBound⌝ ∗ ⌜receiptBound GF ≤ 2^62⌝ }} … {{ levelTok lessorLvl }}
after:   ∀ lp γl d (ε n : Nat) (L : List w64) (PQ : Nat → w64 → IProp GF),
         {{ … ∗ levelTok lessorLvl ∗ ⌜threadBound⌝ ∗ ⌜receiptBound GF ≤ 2^62⌝ ∗ ⌜ε < n⌝ ∗
            epochHalf γl ε ∗ leaseLiveList γl L ∗ ([∗list] id ∈ L, □ lessorWp γl id n) ∗ □ lessorW γl L n ∗
            Clock.readAU clockMinReading PQ }} …
         {{ levelTok lessorLvl ∗ epochHalf γl n ∗ leaseLiveList γl L ∗
            ((⌜L = []⌝ ∗ Clock.readAU clockMinReading PQ) ∨
             (∃ τ m, PQ τ m ∗ epochStart γl n τ m d)) }}
```

- `leaseLiveList γl L` is the owner's agreement on the live ids (from `leaseOwnW`'s half, which the apply thread
  holds).
- `□ lessorW γl L n` carries `n ↪[eo]□ some γl`, spent from the token before the call [M2, H2].
- `PQ` runs at the first lease's `refresh` clock read (`ls:529`). The server creates `promoRecK` there.
- `Promote` appends one `.promote` entry per lease, its final expiry, before it releases the lock (the pile-up
  loop's intermediate values are seen by nobody). L1 by §2.2's floor.
- `receiptBound GF ≤ 2^62` is r1's, the sort's (`sort.Sort` takes at most `2^62` elements), unchanged and
  discharged by the callers (`2^48 + 1`); no new bound: the floor holds by saturation (§0, N2).

**`lessor.Demote.spec`:**

```
before:  {{ isPkgInit ∗ lessorInv lp γl }} … {{ True }}
after:   ∀ lp γl (oε : Option Nat), {{ isPkgInit ∗ lessorInv lp γl ∗ epochHalfO γl oε }} …
         {{ epochHalfO γl oε ∗ (∀ ε, ⌜oε = some ε⌝ -∗ epochEnded γl ε) }}
```

`oε = none` is `updateLeadership`'s caller (`srv:791`), which holds no half. `epochEnded` is the current epoch's
entry persisted at `demotec := nil` (`ls:587-590`); with no `demotec` it is already persistent.

**`lessor.Grant.spec`.** It gains the epoch half, the grant stamp and the primary branch's obligations:

```
pre   += epochHalf γl ε ∗ realTimeLbO oτ0 ∗ (epochEnded γl ε ∨ □ lessorW γl (L ++ [id]) ε ∗ □ lessorWg γl id ε)
post  += epochHalf γl ε ∗ (success arm) ((primary: ∃ x, renewTok γl id ε x ∗ ⌜x.kind = .grant⌝ ∗
           (∀ τ0, ⌜oτ0 = some τ0⌝ -∗ ⌜promiseUntil τ0 x.t ≤ x.E⌝)) ∨ (not primary: True))
```

The primary branch refutes `epochEnded γl ε` with `lessorMu`'s owned entry [M3.1].

**`lessor.Revoke.spec`.** pre `+= epochHalf γl ε ∗ (epochEnded γl ε ∨ □ lessorW γl L ε)` (with `W`'s monotonicity
for `L.erase id` [L3]); post `+= epochHalf γl ε`. The history auth of `id` goes back to the invariant whole, since
`id` is never granted again.

**`lessor.Recover.spec`.** pre `+= epochHalf γl ε ∗ epochEnded γl ε` (the restore demotes first, lease-fix7,
`srv:1124-1126`); post `+= epochHalf γl ε`. Every recovered lease starts forever, with no new entry. It reads the
lease bucket at `rem = 0` [H4].

**`lessor.Checkpoint.spec`** [H4]: pre `+= ⌜rem = 0⌝` (`Checkpoint` sets `remainingTTL` whatever `cp` is,
`ls:378`). Apply's caller discharges it by the unreachability of `LeaseCheckpoint` (§1.3).

**`lessor.Expired.spec`** (the seal) [M1, L3]. Pre `+= epochLb γl c`. Post, true arm, `+=`:

```
∃ (ε : Nat) (x : XEntry) (h : List XEntry), ⌜c ≤ ε⌝ ∗ sealed γl id ε x ∗ realTimeLb τn ∗ ⌜x.E ≤ τn⌝ ∗
  xhistLb γl id h ∗ ⌜lastInEpoch h ε = some x⌝ ∗
  (∃ x0, ⌜firstInEpoch h ε = some x0⌝ ∗
     ((⌜x0.kind = .promote⌝ ∗ □ lessorWp γl id ε ∗ ∃ τs ms D, epochStart γl ε τs ms D) ∨
      (⌜x0.kind = .grant⌝ ∗ □ lessorWg γl id ε)))
```

The seal is minted after `expired()` returns true, still under `RLock`. The expiry tie [M3.3] says the current
expiry is the last entry of epoch `ε` (a forever or no-mono lease is never expired); `Lease.expired.spec`'s post
gives `machineClockLb mono` with `mono ≥ x.m`, and `realTimeLb τn` with `x.E ≤ τn` by the entry's anchor [H1].
`epochStart` exists for a promoted entry because the record was made at `ε`'s first reading.

**`Lease.expired.spec`.** The true arm `+= ∃ mono, machineClockLb mono ∗ ⌜e.hasMono → e.ext' ≤ mono − s⌝`.

**`Lease.Remaining.spec`.** Post `+= ∃ mono, machineClockLb mono ∗ ⌜e.hasMono → sint.Z d = e.ext' + s − mono⌝`
(§2.2).

**`NewLessor.spec`.** It takes `W Wp Wg` (functions of `γl`, with `W`'s monotonicity), and returns
`epochHalf γl 0`, `epochEnded γl 0` [M3.2] and `lessorTimePins γl W Wp Wg`. The epoch starts at 0 (claims start
at 1). It reads the lease bucket at `rem = 0` [H4].

**Unchanged:** `Lookup`, `Leases`, `Attach`, `Detach`, `GetLease`, `refresh`, `refreshKeepLater`, `forever`. Their
pre/post texts stay, but the definitions they name (`lessorInv`, `lessorRd`, `leaseMeta`) change.

### 2.2 `Promote` on `wp_gapLess`

The sort at `ls:542` uses `sort.«Sort».wp_gapLess` at `some g`, with:
- `g.clk t := machineClockLb (W64 t)` (this boot's monotonic clock, `Int` nanoseconds);
- `g.key l := sint.Z (expiry of l).ext' + s` for a lease with a monotonic reading (the open point for the others:
  §1.2's L1, §6 point 4);
- `g.T0 := ` the `mono` of the last first-loop reading, which the caller holds as `machineClockLb`.

**The `Less` premise.** `sorter_byExpiry` becomes `sorter_byExpiryGap`. `Less(i, j)` calls `Remaining()` on `a`,
then on `b` (Go's left-to-right evaluation). `Remaining`'s new post gives `d = e.ext' + s − mono`, and
`mono ≥ t` from the `readAU r` bound with `r := t`. So:
- `u := mono_a`, `v := mono_b`, `u ≤ v`;
- `r = (d_a < d_b)` gives `true → key a < key b` and `false → key b ≤ key a + (v − u)`.

That is `notes/sort-gapless.md` §2, in Lean.

**The floor** (`notes/sort-gapless.md` §1; the review's Q2). The post gives `nearSorted key (T1 − T0) l'` and
`machineClockLb T1`. In the second loop, `τ_b` (the base's reading) `≥ T1`, `s := ms` (the epoch start's
`mono`) `≤ T0`, and with B1 = (c) [H3]:
- `delay = promoteDelay(k, target, rem − base)`, so `A − (rem − base) ≤ delay ≤ A − (rem − base) + 1` with
  `A = ⌊1e9·k/target⌋` (`rate_split`; `SatArith.lean`'s `promoteDelayZ` and `pd_bounds`; tied to the translated `promoteDelay` with the translation);
- **case 1** (`nextWindow = base + 1s`, `k > target`): `A ≥ 1e9` (`rate_ge`), so `delay ≥ 0` and
  `t + delay ≥ s` (`pile_floor_case1`, `lo = 0`);
- **case 2** (`nextWindow = base + delay_p`, `ls:567`): needs the **upper** bound on `delay_p` (`hi = 1`) and
  `A_l − A_p ≥ 1` (`rate_step`: `target = 750 ≤ 10^9`, from `lessorCfg` [M5]); with `t ≥ u_p`, `T1 ≤ τ_b`, `s ≤ T0` and
  near-sortedness `e_b − e_p ≤ T1 − T0` (`b` precedes `p` in `l'`): `t + delay_l ≥ s` (`pile_floor_case2`);
- the refresh's sum `delay + D + ttl·10^9` would wrap at code limits; the fork
  saturates to a later expiry (§0, N2), so the floor over `ℤ` bounds the saturated one too; `promoteDelay` must
  saturate as well (or the lease count be below `6.9·10^12`); `rem − base` and `nextWindow` are harmless (§0).

Both give `t + delay_l + D + TTL ≥ s + D + TTL`, in monotonic nanoseconds. The floor's premise `D + TTL·10^9 ≤
MaxInt64` (the first loop's refresh not saturating) is discharged from fix12's cap (`TTL ≤` about 30 years,
`≈ 9.5·10^17` ns) and etcd-dist's `LeasePromoteExtension = 0` (`D = 10^9`, §6 point 3), r4. The real-time form for L1 is
`x.E = reachBound (t_mono, τ_t) (t_mono + delay + D + TTL) ≥ τs + (D + TTL)/(1+ρ)` (`reachBound_floor`): it holds
because `delay ≥ −(t_mono − s)` and the drift law between the epoch start's reading and the anchor
(`Clock.readingDrift`, pairwise in one boot, conditional on `ClockStepSat ReadingCond`, `ReadingDrift.lean:96-98`).

The keys are first-loop values: `rem_j` is read (`ls:551`) before `j`'s own pile refresh (`ls:568`), and `b` is
never pile-refreshed before it is read.

### 2.3 Above the lease package (flagged: coordinator-E's OK needed before building on them)

| Spec / def | Change |
|---|---|
| `lessorOk` (`InvApplier.lean:711`) | the `Promote`, `Demote`, `Grant`, `Revoke`, `Recover`, `Checkpoint` triples take §2.1's new pre/posts at the lessor's names; it adds `lessorTimePins γl W Wp Wg` at the server's `W Wp Wg` |
| `lessorCfg` (`InvLessor.lean:1550`) | `rr = 1000`, fixed by the code (`srv:358`, `ls:227-229`) [M5] |
| `EtcdServer.leaseRenewAsPrimary.spec` | `+ (oτ0 : Option Nat) ∗ realTimeLbO oτ0 ∗ inv promiseN (promiseInvK γk) ∗ inv promoN (promoInvK γk)`; success `+ ∀ τ0, ⌜oτ0 = some τ0⌝ -∗ ∃ e, validUntilUnderK γk id e (promiseUntil τ0 ttl)` |
| `EtcdServer.waitLeaseAckWindow.spec` | `+ realTimeLbO oτ0`; nil arm `+ ∃ τc, stampOkK γk claim τc ∗ (∀ τ0, ⌜oτ0 = some τ0⌝ -∗ ⌜τ0 ≤ τc + D/(1+ρ)⌝)`, with δ from `bootCfgOk` |
| `EtcdServer.leaseFreshRead.spec` | post `+ ∃ τc i S, monoListIdxOwn γk.lt.rg i (τc, S) ∗ Clock.bootReading (t.mono, τc) ∗ (⌜err = nil⌝ -∗ ∀ c ∈ S, ∃ P, record c's prefix P ∗ P ⊑ the served applied prefix)` (§6, adopted: over the committed log the records store) |
| `confirmLeaseClaim` | text unchanged; `srvLeaseConfInv`'s `confPtrOk` gains `stampOkK` (validation: `LeaseClaimCurrent(claim)` true after the read, `kvClaim` monotone on prefixes, so `c ∈ S ⇒ c ≤ claim`) |
| `srvLeaseClaimInv` | `+ m ≠ 0 → epochLb γl m ∗ m ↪[γk.lt.eo]□ some γl`; `+` the latest claim pointer as `kvClaim` of an applied-prefix lower bound |
| `EtcdServer.leasePromote.spec` | `+ epochHalf γl ε ∗ ⌜ε < index⌝ ∗ promoTok γk index ∗` the applied prefix ending at `index`'s entry `∗ inv promoN …`; post `epochHalf γl index ∗ index ↪[γk.lt.eo]□ some γl` [H2, M2] |
| `EtcdServer.ApplyLeasePrimary.spec` | the apply thread's epoch tie threaded; `ForceCommit`'s step takes the token from the durable invariant [H2] |
| `ForceCommit`'s `bSynced` / `srvKB` (etcd-grove-03's side) | `monoNatLbOwn pf_m (metaIdxOf Dn)` out of `kbSyncI`; the `pf` authority in `srvKB` [N1, r4] |
| `srvLink`'s claim eighth in `consInv` (etcd-grove-03's side; E's ruling) | `ixLinkOk` and `idRow` with `kvClaim`: the claim row certified, for `srvClaimLoad_tie` and a replayed claim's number [N1, r4] |
| `NewServer`/the starts | allocate `lt`'s maps, `promoInvK`, `promiseInvK` (with `lp`), tie `clk` to the clock's `timeName`; `epochEnded γl 0` into the apply thread's tie |
| `KVNames` | one field `lt : LeaseTimeNames` |
| `kvInv`'s grant commit arm | mints the grant stamp `id ↪[γk.lt.gs]□ τ0`, registers `(τ0, dom R)` in `promoInvK`, mints the grant promise (`grantMint`, §3) |
| `kvInv`'s claim commit arm | mints `promoTok γk c` into the cluster invariant; a spent claim's record `monoNatLbOwn pf_m j` [H2, N1] |
| the lease bucket's image (`ImageLeases.lean`) | records hold `rem = 0` [H4] |
| apply's `Checkpoint` caller | discharges `rem = 0` (unreachable: no `LeaseCheckpoint` admitted) [H4] |
| apply's `Grant`/`Revoke`/`Recover` callers, `applySnapshot`, `updateLeadership` | pass the epoch half and `W`/`Wg` obligations; `applySnapshot` threads `epochHalf` through `leaseDemote` and `Recover` |
| `LeaseRenew.spec`, `leasehttp.RenewHTTP`, `LeaseHandler` | thread the client's `τ0` (§6, adopted) |

## 3. O1, O2, and the two mint lemmas

**O1** is `Renew`'s post (§2.1): the refresh's token `renewTok γl id ε x`, `c ≤ ε`, `promiseUntil τ0 ttl ≤ x.E`,
and `□ W γl ids ε` with `id ∈ ids`. Through the server's `W`, that is `ε ↪[eo]□ some γl` and
`∃ P, monoListLbOwn γk.rlog P ∗ ⌜kvClaim γk P = ε ∧ id ∈ (kvLeases γk P).ids⌝`, the witness of
`validUntilUnderK`.

**O2** is `promiseInvK`'s authority (§1.3), opened at the acknowledgement.

**`renewMint`** (a lemma, defs tier, `LeasePromise.lean`; no longer a law):

```lean
-- [L-b] the lessor's epochs are `Nat` (`XEntry.ep`, `epochLb`); the server's claims `w64`: `ε = uint.nat εw`
theorem renewMint (γk : KVNames) (γl : GName) (id ε claim : w64) (x : lease.XEntry) (τ0 τc : Rat) (t : w64) :
    uint.Z claim ≤ uint.Z ε → x.t = sint.Z t → promiseUntil τ0 t ≤ x.E →
    τ0 ≤ τc + (sint.Z γk.D : Rat) / (1 + rho) →
    inv promiseN (promiseInvK γk) ∗ ε ↪[γk.lt.eo]□ some γl ∗ lease.renewTok γl id ε x ∗
      (∃ P, monoListLbOwn γk.rlog P ∗ ⌜kvClaim γk P = ε ∧ id ∈ (kvLeases γk P).ids⌝) ∗
      stampOkK γk claim τc ∗ ttlK γk id t
    ={↑promiseN}=∗ validUntilUnderK γk id ε (promiseUntil τ0 t)
```

Proof sketch:
1. Open `promiseInvK`. If `id` has no list, allocate one (`ghost_map_insert_persist`).
2. Append `(ε, X)` with `X := promiseUntil τ0 t` (`monoListAuthOwn_update_snoc`) and take the lower bound.
3. `promiseOkK`'s (F) comes from `stampOkK_mono` (`claim ≤ ε`) and
   `X = τ0 + t/(1+ρ) ≤ τc + (D + t)/(1+ρ)` (`ack_promise_le`). Its (S) left arm comes from `renewTok` and
   `X ≤ x.E`.
4. The witness is given.

In `leaseRenewAsPrimary.wp_proof`, the facts come from:
- `ε ↪[γk.lt.eo]□ some γl` and the witness: `Renew`'s `□ W γl ids ε` [M2];
- `claim ≤ ε`: `Renew`'s post from the caller's `epochLb γl claim` (`srvLeaseClaimInv` at `claim`, `lp:256`,
  nonzero) [M1];
- `stampOkK` and the `τ0 ≤ τc + D/(1+ρ)` bound: `waitLeaseAckWindow`'s nil arm (`lp:235`). The ack's clock read
  gives `τ_ack ≥ τ0` (`ownRealTime`) and `mono_ack − at.mono ≤ δ`. The drift law gives
  `τ_ack ≤ τc + δ/(1−ρ) ≤ τc + D/(1+ρ)` (`bootCfgOk`'s `δ = ⌊D(1−ρ)/(1+ρ)⌋`, `config.go:363-369`).

A `Renew` that refreshes at epoch `n` between `Promote(n)` and `Store(n)` (`lp:131-132`) is covered: `n`'s
`eo` entry was minted before `Promote` (§1.3), and `Renew`'s `W` carries it [M2].

**`grantMint`** (a lemma at `kvInv`'s grant commit arm, for `grantPromise.law`'s server side):

```lean
theorem grantMint (γk : KVNames) (id : w64) (τ0 : Rat) (t : w64) (P : List EntryModel) :
    lastIsGrant P id → ttlOfGrant γk P id = t →
    inv promiseN (promiseInvK γk) ∗ inv promoN (promoInvK γk) ∗ monoListLbOwn γk.rlog P ∗ realTimeLb τ0 ∗
      id ↪[γk.lt.gs]□ τ0 ∗ stampOkK γk (kvClaim γk P) τ0
    ={↑promiseN ∪ ↑promoN}=∗ validUntilUnderK γk id (kvClaim γk P) (promiseUntil τ0 t)
```

- (F) comes from `stampOkK` (registered at the commit, inside the commit's step). The registration needs no clock
  read: it registers `τ0` itself, and every record made after it reads a real time `≥ τ0`. Records existing then
  are of claims committed before this entry, so `≤ kvClaim P`.
- (S) is the stamp arm.
- The witness is `P` itself (the grant is its last entry).

## 4. L1 and (iii) over the new ghost

**L1 (the floor).** (r5: per segment, below.) For a lease `id` whose current segment of epoch `ε` starts with a
`.promote` entry, every entry of that segment has
`x.E ≥ τs + (D + x.t)/(1+ρ)`, where `epochStart γl ε τs ms D` holds (`epochFloor`). Each writer keeps it:
- `Promote`: its one entry per lease, at a reading `τa ≥ τs`, the first loop's value or the pile-up's (§2.2);
- `refreshKeepLater`: the new value is later than the last entry (`reachBound_later_ge`), the kept one has
  `E ≥ E_o` (`keepAnchor_ge_old`) [H1];
- `Grant`: a different first kind, so not constrained (`epochFloor_snoc`): it starts a new segment.

**Per segment (r5, ruling 2 of #90 7522595641).** A grant of an id within epoch `ε` (a client's explicit ID, possibly
one it revoked in `ε`) starts a new segment of `ε`; L1, (mono) and the seal are the current segment's
(`epochFloor`, `epochMono`, `sealOk` keyed `(id, ε, segIdx h ε)`; `epochFloor_last`: the seal's entry, the epoch's
last, is in the current segment). **The client guarantee still follows** (checked 2026-12-08): a grant at local time
`τ0` is safe until `promiseUntil τ0 TTL`, measured from that grant's segment. At the expiry revoke of `id`, sealed at
`xs` (the current segment `n` of `ε`), take a promise `(k, X)` of the **current incarnation** of `id` (the one whose
grant is the last grant of `id` in the log):
- `k = ε`, the stamp arm: the incarnation's grant is in `ε`, its `.grant` entry starts segment `n` with
  `E ≥ promiseUntil τ0 t` (Grant's post), and (mono) in segment `n` gives `≤ xs.E ≤ τn`;
- `k = ε`, a renewal: its `renewTok` entry is in segment `n` (no grant since, same incarnation), so `≤ xs.E`;
- `k < ε`, the incarnation granted in `ε` (`n`'s first entry `.grant`): its payload `Wg id ε` and the witness's
  `Pw` (claim `k < ε`, the incarnation live) contradict as below, the grant being this incarnation's;
- `k < ε`, the incarnation older than `ε` (segment `n = 0`, promoted): L1 on it, as below.
What this asks of the server side (not built yet): promises are **per incarnation** (`promiseInvK`'s list keyed by
`(id, grant index)`, or emptied at the revoke; the witness of `validUntilUnderK` names the incarnation's grant), and
`renewTok` records its segment. A promise of an older incarnation is void: that incarnation was revoked through the
log (its keys deleted with it), so the expiry revoke of the new one owes it nothing. **Driver coverage:** the lease
workload (`examples/etcd/dist/leasetiming`) grants through `clientv3.Lease.Grant`, which sends no ID, so it never
re-grants an explicit ID; per the ruling the driver is not changed (a change needs Upamanyu).

The cross-boot clause of revision 3 ("L1's clock") holds because histories do not survive a restart. `NewLessor`
allocates a fresh `γl` per boot, and `eo` names the boot's lessor (once per claim, H2).

**(iii) (the handover).** A promise `(k, X)` of `id` with `k < ε`:
- **promoted** `id`: `promiseOkK`'s (F) gives `stampOkK γk k τ` and `X ≤ τ + (D + t)/(1+ρ)`. `ε`'s record exists
  (`id` in the map at `Promote(ε)` means a nonempty map, so the first reading created `promoRecK γk ε τs γl`, and
  `ε ↦ γl` is the only owner of `ε`), and `k < ε`, so `τ ≤ τs` (`stampOkK_rec`). L1 then gives `X ≤ x.E`
  (`late_le_floor`). This needs `D` and `t` to be the same on the promising and the revoking member (§6,
  adopted).
- **granted** `id` (first entry of `ε` is `.grant`): its payload `Wg id ε` gives that `id` is not live at
  `claimPrefix P ε` and is live at `P`. The promise's witness gives `Pw` with `kvClaim Pw = k < ε` and `id` live.
  Prefixes of one log are ordered, and `kvClaim` is monotone, so `Pw ⊑ claimPrefix P ε`. `id` live at `Pw`
  needs its grant in `Pw`; (r5) that grant is the incarnation's (the witness names it), so the incarnation is live at
  `claimPrefix P ε`. That is a contradiction. (Until r5: "`id` is never re-granted (`kvGrantIds`)", false of etcd.)

**Where each is held:**

| Fact | Held by |
|---|---|
| L1, mono, seal, anchors | `lessorTimeInv` (lessor package) |
| primacy (`ee`), the expiry tie | `lessorMu` |
| (iii)'s `τ ≤ τs` | `promoInvK` (server) |
| one lessor per claim | the promote token, `kvInv`'s claim arm and the durable invariant (H2) |
| (F), (S) per promise | `promiseInvK` (server) |
| the epoch ↔ claim tie | the apply thread's resources and `srvLeaseClaimInv` |

**`promisesPastUpTo` at `revokeExpiredLease`** (the `sorry`'s replacement, after `Expired` true). `Expired`'s post
gives `c ≤ ε` from the caller's `epochLb γl c` [M1]. Fix `c' ≤ c ≤ ε` and `validUntilUnderK γk L c' X`. Open
`promiseInvK` (the list's authority agrees with the lower bound), then `promoInvK`:
- `c' = ε` (so `ε = c`), (S) left arm: `renewTok γl L ε x` and `sealed γl L ε xs` (same `γl` by `eo`'s
  uniqueness). The `(seal)` and `(mono)` clauses give `x.E ≤ xs.E ≤ τn`.
- `c' = ε`, the stamp arm: the first entry of `ε` is `.grant`, whose `x.E ≥ promiseUntil τ0 t` (Grant's post,
  where the apply thread passed the stamp's `realTimeLb τ0`). If the first entry were `.promote`, `Wp L ε` would
  make `L` live at the prefix ending at `ε`, while the stamp's grant comes after it (`kvClaim` of the grant's
  prefix `= ε`): `kvGrantIds` refutes it. Then `≤ xs.E ≤ τn`.
- `c' < ε`: (iii) above.

Each case ends with `realTimeLbK γk X` from `realTimeLb τn` (`γk.clk` the clock's `timeName`, §6 point 1).

## 5. The per-writer table, re-run (fork `84bbc6b`; the pile-up at `25bfbf4`)

| Writer | Location | Kept |
|---|---|---|
| `refresh(0)` in `Grant` (primary) | `ls:310-311` | Appends a `.grant` entry of epoch `ε`, the first for a new id (`ls:302`), anchored at its reading; `t = ttl` (a new lease's `remainingTTL = 0`, `lg:42-49`). Payload `Wg`: the apply thread's prefix has claim `ε` (primary refutes `epochEnded`, M3.1, so the tie gives `ε = cl`). `promiseUntil τ0 t ≤ E` (`τ0 ≤` the reading). No seal of `(id, ε)` exists (a new id has no history). |
| `forever` in `Grant` (not primary) | `ls:313` | No entry. The caller's `epochEnded γl ε` agrees with `demotec = nil`. |
| `refreshKeepLater` in `Renew` | `ls:483` | Under the write lock after `demotec` equality (`ls:454`), so the epoch is `Renew`'s first section's: no `Promote` and no `Demote` in between (`Promote` always makes a fresh channel, `ls:525`; lease-fix9). The re-check `ls:470` reads the clock `< x.m`, so no seal. Anchor: the new reading, or `keepAnchor` in the keep case [H1]; `t = ttl` [H4]. Mono and L1 as §4. |
| `refresh(extend)`, `Promote`'s first loop | `ls:529` | New epoch `n > ε`, owned by `γl` through the spent token (H2, M2). The first reading creates `epochStart`/`promoRecK`. Payload `Wp`: the apply thread's prefix ends with `n`'s entry, and the map is `kvLeases` of it (owner's list). |
| `refresh(delay+extend)`, pile-up | `ls:568` (`25bfbf4`) | No entry of its own: `Promote`'s one `.promote` entry per lease is its final expiry, appended before the lock is released. L1 by §2.2's floor, with `promoteDelay` exact (B1 = (c)), `lessorCfg`'s rate range (M5) and the monotonic keys (L1, §6 point 4). |
| `forever` in `Demote` | `ls:581` | No entry; histories stay; the expiry tie's first arm. `epochEnded γl ε` persisted at `ls:587-590`. A later `Renew` with the old `demotec` is refused (`ls:454`). A forever lease is never `Expired` (`ls:502`, `Remaining = MaxInt64`). |
| `forever` in `Recover` | `ls:641-650`, `:861-870` | Demoted lessor (`epochEnded`), new map; `remainingTTL` loaded from the bucket, `0` [H4]. An id recovered again keeps its history (a ghost map entry); its entries are of earlier epochs only. |
| `Checkpoint` / `remainingTTL` | `ls:372-388` | Sets `remainingTTL` whatever `cp` is (`ls:378`) and may persist it: `rem = 0` by its new premise, which apply's caller meets because the server admits no `LeaseCheckpoint` [H4]. |
| `Revoke` | `ls:331-370` | No expiry write. `delete` at `ls:360` under the lock; the history remains (r5: a re-grant of the id in the epoch starts a new segment of it). The lease stays renewable between `:342` and `:358`; harmless. |
| `revokeExpiredLease`'s reading | `lp:350`, `:354` | Mints `sealed (L, ε)` under `RLock`; `c ≤ ε` from `Expired`'s post [M1]. |
| `leasePromote` / `leaseDemote` | `lp:129-146` | The token spent to `n ↪[eo]□ some γl` before `Promote` [H2, M2]; `Promote` before `Store(n)`; `Store(0)` before `Demote`; both under `leasePrimaryMu`. `srvLeaseClaimInv`'s `m ≠ 0 → epochLb γl m ∗ m ↪ γl` is kept. |
| `ApplyLeasePrimary`'s `ForceCommit` | `lp:98` | Persists the consistent index past the claim's entry: the token leaves the durable invariant [H2]. |
| ack | `lp:228-236` | `leaseClaimMine = claim` re-read, `conf.claim = claim`, `δ` window: `stampOkK γk claim τc`. `τ0 ≤ τ_ack ≤ τc + δ/(1−ρ) ≤ τc + D/(1+ρ)`. |

**No writer violates the invariant. No new Go safety race** (the review agrees).

**L4, a liveness bug in the fork the review found** (not safety): `Promote` overwrites `demotec` without closing
the old channel (`ls:525`), and the fork makes two `Promote`s without a `Demote` reachable (a
`claimLeasePrimary` timeout after its proposal is logged, a re-proposal, both claims commit), so a `Renew`
waiting on the old channel (`ls:429`) hangs until `Stop`. Not part of this design: handled by the fork protocol
(lease-fix11, `73400ee`, closes the old channel; it is in the combined pin `lease-fix10-11-12`, `e1c6e849a`). With
it, `Promote`'s proof closes the old channel as `Demote` does, which persists the old epoch's `ee` entry: the
design accommodates it (`Promote`'s pre then needs nothing more). (The table's `Renew` and `Promote` rows re-run
at `73400ee`, both kept, `notes/lease-fix11-demotec.md`; at the final pin, `notes/lease-fix10-int-delay.md`.)

## 6. Design points

Adopted (coordinator-E, #90 7511526405, on the review's §6):
1. **`KVNames`: one nested record of names** (`lt : LeaseTimeNames`, §1.3), no agreement ghost. `D` and `minTTL`
   out of `KVNames`, pinned by `bootCfgOk`. **`KVNames.clk` and `KVNames.lp` are tied** before any post names
   `expiryEvK`/`validUntilK` (coordinator-E, review 7511145239). Today both default to name `0`:
   - `clk`: `γk.clk := ` the clock extension's real-time name (`Clock.timeName`, the name `realTimeLb` is over).
     Then `realTimeLbK γk X ⊣⊢ ∃ n, realTimeLb n ∗ ⌜X ≤ n⌝` by unfolding. Every `KVNames` producer (the starts,
     `SrvLink`'s projection, the alloc's records at `NewServerAlloc.lean:609`, `:666`, `:676`,
     `NewServerAllocOn.lean:339`, `:348`) carries `γk.clk = timeName` as a fact.
   - `lp`: allocated with `promiseInvK` at the cluster's start, once for the cluster.
   - `lt`'s maps are allocated in the same step, with `promoInvK`.
2. **The read registration over the committed log** the records store: each record's prefix was committed
   before the read's clock read (`lp:214`), so before its `ReadIndex`; `Q A := ∀ c ∈ S, P_c ⊑ A`. This needs
   `LinearizableReadNotify` to serve at an applied prefix including the log committed at the call: to confirm
   with the read proof's owner (fallback: register at the `ReadIndex` send).
3. **Equal `D` and equal `minLeaseTTL` on every member**, not a premise; Grant and Recover clamp to each
   member's own minimum (`ls:306-308`, `:858-860`), so equality is required. In etcd-dist it holds by the
   member's configuration literal, with no `WellFormed` check needed: `memberCfg` (`examples/etcd/dist/server/
   server.go:111-135`) sets neither `LeasePromoteExtension` (so `D` is the default, one second, on every member)
   nor anything but `TickMs: 100` and `ElectionTicks: 10` for `minTTL` (`srv:354`). `bootCfgOk`'s
   `config.leaseExtOk` (`LeaseWindow.lean:36`, `InvBoot.lean:329`) is discharged by that zero value:
   `bootCfgOk_of`'s `hlpe : cfg.LeasePromoteExtension' = W64 0` (`examples/lib/etcdstart/Defs.lean:148-162`,
   `Or.inl`), applied with `rfl` at `examples/etcd/dist/server/MainLogger.lean:321`, `:572` and
   `examples/etcd/dist/crash/MemberCrashBoot.lean:555`, `:996`. `bootCfgOk` pins it as `D = leaseD 0`, which
   `γk.D` reads.
4. **`τ0` threaded now** on the gRPC and HTTP renew paths (`LeaseRenew`, `leasehttp.RenewHTTP`, `LeaseHandler`),
   so the client-visible guarantee is proved in this round (§2.3, §8).

Open:
5. **The sort's key with leases that have no monotonic reading** [N4.3]. r2's "key from its wall `Remaining`" is
   **unsafe**: a no-mono lease's `Remaining` is its wall expiry minus an arbitrary wall reading, above `(2157 −
   2125)` years `≈ 1.0·10^18` ns; against a monotonic lease of remaining time below that, every comparison says
   "mono first" (consistent), but against a monotonic lease of remaining time `≥ 1.0·10^18` (`ttl > 32` years from
   an early wall reading) the answers depend on the two clocks' readings and can change between calls, so pdqsort
   can place two large monotonic leases in either order, and case 2 fails for them (`b` before `p` with `e_b ≫ e_p`:
   `delay_l ≈ 1 + rem_p − base`, negative by decades). The design must not rely on a key for those. Options:
   - **the TTL cap** (fix12, r4; pinned after Upamanyu's ruling): no large monotonic leases (a 30-year TTL from a
     wall reading below 2125 stays below 2157), so every monotonic lease's remaining time is below `W ≈ 1.0·10^18`
     ns and its comparisons with a no-mono lease are consistent ("mono first"). The no-mono leases that remain are
     the pile-up's (a delay over about 2.2 years, N4) and the saturated ones; the key is `ext' + s` for the
     monotonic leases and the near-order is stated over them, the no-mono ones after them all. The remaining
     work: `wp_gapLess`'s generalization to that two-class order (the floor's case 2 then needs `b`, `p` monotonic,
     or `p` no-mono with `rem_p ≥ W ≥ rem_b`, which gives `e_b ≤ e_p` directly);
   - **without a cap:** generalize `wp_gapLess` to "near-sorted among the elements whose comparisons are
     consistent" (here the monotonic leases of remaining time below `W = 1.0·10^18` ns, each before every
     no-mono lease), and state the floor's case 2 only for a window whose base and previous lease are in that
     class; a window that involves a large monotonic or a no-mono lease then needs its own argument, which does
     not exist for large monotonic leases (their order is arbitrary): the floor is unprovable for them without a
     cap, and they would need to be excluded from the closure's promises (a weaker theorem). Not recommended.
6. **B1 = (c)**: Upamanyu's confirmation (the coordinator's assumption here), with N2's option (§0); the pin is
   the commit combining `lease-fix10` (`25bfbf4`) and `lease-fix11` (`73400ee`), siblings off `84bbc6b` [N5].
7. **The lease budget: dropped** (r3). With the saturating sum (§0, N2) and `promoteDelay` saturating, the floor
   needs no lease count, and `Promote.spec` keeps only the sort's existing premise. r2's design is kept below as
   the findings (coordinator-E 7512045487 asked for them), in case `promoteDelay` does not saturate and a count of
   `6.9·10^12` is needed instead. r2's text, `|leases| < 2^42` derived (coordinator-E 7511900390, 7512045487:
   option (ii)):
   - **Why:** `promoteDelay`'s range at `target = 750` is fewer than about `6.9·10^12` leases, and the step bound
     is etcd-dist's `etcdSteps = 2^48` (`examples/etcd/dist/TopLevelDefs.lean:319`, from three lifetime
     counters: `idutil`'s 48-bit suffix, mvcc's changes, auth's fuel); the server's proofs hold
     `ReceiptBoundLe GF (2^48)` (`NewServer.lean:1012`, `NewServerR.lean:1132`, `etcdserver/Results.lean:655`,
     `:727`). So `receiptBound ≤ 2^42` cannot be assumed: each granted id pays `2^6` receipts, and
     `2^6·|ids| < receiptBound ≤ 2^48`.
   - **What a receipt is:** one **counted step** of the bounded semantics, which is every Go instruction
     (`redexKind`: `App (GoInstruction _) v` with `v` not a panic is `.counted`,
     `Perennial/GooseLang/BoundedLang.lean:107-113`): every `GoAlloc`, `GoZeroVal`, `GoLoad`, `GoStore`,
     `GoOp`, `StructFieldRef`, `FuncResolve`/`MethodResolve`, `Convert`, `CompositeLiteral`. One counter for all
     machines of the deployment (`rafthttp/Stream.lean:581`). A proof takes `⧗ 1` at any such step
     (`wp_go_step_receipt`, `PostLifting.lean:407`, for the pure deterministic ones; `wp_GoInstruction_receipt`
     in general); tokens are exclusive, so `⧗ n ⊢ ⌜n < receiptBound⌝` (`preceipt_lt`, `Receipts.lean:272`).
     There is no per-event charge: the count is of Go instructions.
   - **The count, on the cheapest path:** `processInternalRaftRequestOnce` (`v3_server.go:1062-1117` at
     `84bbc6b`), from its entry to the call of `s.r.Propose` (`:1117`), on every path that reaches the call
     (no error return): the translation's straight-line statements before the call
     (`Code/go_etcd_io/etcd/server/v3/etcdserver/chunk0.lean:16317`, the impl's first 70 lines) hold **65
     counted instructions**, all executed unconditionally before `Propose`: 17 `GoAlloc` and 13 `GoZeroVal`
     (the parameters `s ctx r` and the locals `ai ci reqType start err data id ch cancel cctx span`, the
     header), 17 `GoLoad`, 6 `MethodResolve` (`getAppliedIndex`, `getCommittedIndex`, `idutil.Next`,
     `Register`, `ReqTimeout`, `Propose`), 5 `FuncResolve` (`getRequestType`, `time.Now`, `proto.Marshal`,
     `context.WithTimeout`, `trace.SpanFromContext`), 5 `StructFieldRef`, 1 `Convert`, 1 `CompositeLiteral`.
     That is a **lower bound of 65 ≥ 2^6**, without the four `if` conditions (`:1066`, `:1080`, `:1102`,
     `:1107`: `GoOp`/`GoUnOp`/`Convert` each), `EtcdServer.LeaseGrant`'s own body (`:435-452`) and
     `raftRequest`'s (`:1016-1017`), or any callee's body (`idutil.Next`, `proto.Marshal`, `wait.Register`,
     `context.WithTimeout`, `requireAuthInfo`), each of which adds more. Every grant is proposed by this
     function (the only proposer of `InternalRaftRequest{LeaseGrant}` is `EtcdServer.LeaseGrant`,
     `v3_server.go:452`).
   - **Where the budget lives** (`notes/bounds-plan.md`, B4: a counter ticked by receipts, kept by its owner):
     `kvGrantIds` (`InvRequest.lean:947`, in `kvInv`), the cluster's owner of the granted ids, gains
     `⧗ 2^6` per id: `[∗list] u ∈ U, idUnclaimed γk.ids u ∗ ⧗ 64`. Its lemma `kvGrantIds_count`
     (`[ReceiptBoundLe GF (2^48)]`: `|U| < 2^42`) is the only new `receiptBound` mention, in the owner's file
     (listed in `etc/bounds-allow.txt`); `Promote.spec` loses its `receiptBound GF ≤ 2^62` mention, so
     `etc/bounds-check.py` goes down by one.
   - **How the receipts get there:** `processInternalRaftRequestOnce.wp_proof` takes `⧗ 64` at 64 of the 65
     instructions above and gives them to its proposal resource: its spec's pre takes the proposal's
     `reqPropOk` as `⧗ 64 -∗ reqPropOk …` (a caller whose request is not a grant passes `fun _ => P`, the
     receipts dropped). `reqPropOkL`'s grant arm gains `grantRcpt γk rq := ⧗ 64` beside `grantIdOwn` and
     `grantDepOwn`, carried through the proposal into `kvInv`'s commit step, which moves it into `kvGrantIds`
     with the id (the first commit granting the id: a duplicate commit of the same proposal finds the id
     granted, `ErrLeaseExists`, and drops its copy, whose receipts are then lost, which is harmless).
     A failed or dropped proposal loses its receipts, which is sound (they bound nothing).
   - **How `Promote` gets `|L| < 2^42`:** its live-id list `L` is the owner's `leaseOwnW` list, the live ids of
     the apply thread's prefix `P` (`kvLeases γk P`), a subset of the masked grant ids of `P` ⊆ `U`; so
     `leasePromote`'s caller (`ApplyLeasePrimary`) opens `kvInv`'s lower bound at `P` and applies
     `kvGrantIds_count`. A lessor recovered from a snapshot holds the leases of the snapshot's prefix, also a
     prefix of the committed log, so the same bound holds (no per-member counting). `Grant` needs nothing (the
     bound is only `Promote`'s); if the lessor's invariant keeps `|M| < 2^42`, `Grant`'s and `Recover`'s pres
     take the same derived fact.
   - **To check:** that every lease of a lessor running `Promote` is a revocable-mode grant (`kvGrantIds` holds
     `logRevGrantIds`, the revocable mode's), i.e. that `Promote` runs only in the lease-primary (revocable)
     mode; and the Perennial lemma for a receipt at an impure step (`GoAlloc`) in `wp_auto`'s flow.

## 7. Drafted ledger entries (one per lease-package spec; to be added to `notes/specs-only/ledger.md` with the code)

All are dated at coding time and headed "(#90 stage B, `notes/lease-stage-b.md`)". Each has the same shape:
Spec / Defect / Change / Who loses what / Decision.

- **`lessor.Renew.spec`: the refresh's token (O1).**
  - Defect: the post says nothing of the refresh. The acknowledgement cannot mint a promise or name its
    witness.
  - Change: §2.1 (with the caller's epoch bound and `c ≤ ε`, M1; the keep case's anchor, H1).
  - Who loses: the caller supplies `epochLb γl c` (any `c`: `epochLb γl 0` is free). The post is stronger. The
    pre's `realTimeLbO none` is `True`.
- **`lessor.Promote.spec`: the epoch, the first reading's update, the payload.**
  - Defect: no epoch, no floor, no record. The handover bound (iii) and L1 are unprovable.
  - Change: §2.1, and the `wp_gapLess` sort (§2.2); no new bound (`receiptBound ≤ 2^62`, the sort's, unchanged).
  - Who loses: the caller supplies the epoch half, `n > ε`, `W`/`Wp` of its prefix and `n`'s owner
    (`leasePromote`, the apply thread).
- **`lessor.Demote.spec`: `epochEnded`.**
  - Defect: the apply thread cannot learn that its epoch's primacy ended.
  - Change: §2.1. Stronger with a half, the same without.
- **`lessor.Grant.spec`, `lessor.Revoke.spec`, `lessor.Recover.spec`: the epoch half and the primacy
  obligations.**
  - Defect: the lessor's primacy tie `□ W L ε` must survive map changes.
  - Change: §2.1. The caller (the apply thread) gives `W` of the new map or `epochEnded`.
- **`lessor.Checkpoint.spec`: `rem = 0`** [H4].
  - Defect: `Checkpoint` sets `remainingTTL` to any value (`ls:378`), which breaks every entry's `t = ttl`.
  - Change: pre `+ ⌜rem = 0⌝`.
  - Who loses: apply's caller, which is unreachable (no `LeaseCheckpoint` is admitted).
- **`lessor.Expired.spec`: the seal.**
  - Defect: an `Expired` reading gives no fact about promises minted later.
  - Change: §2.1 (with M1).
- **`Lease.expired.spec`, `Lease.Remaining.spec`: the reading's `machineClockLb`.**
  - Defect: the seal and the sort's `Less` premise need the monotonic reading.
  - Change: §2.1, §2.2.
- **`NewLessor.spec`: the time names, the saved predicates, `epochEnded γl 0`.** Change: §2.1.
- **`lessorCfg`: `leaseRevokeRate = 1000`** [M5]. Who loses: nobody etcd builds (`srv:358` sets no rate,
  `ls:227-229` defaults it to 1000).
- **B1 = (c):** a fork entry: upstream's float `delay` replaced by its exact integer truncation, plus
  saturation; within ±1 ns on etcd's range (`promoteDelay` and the saturating refresh sum, in the combined
  `lease-fix10-11`), with the table's pile-up row re-run.

The entries above the lease package (§2.3) are drafted when coordinator-E has ruled on them.

## 8. Fingerprint impact and size

**Definitions that would reach axioms** (for the lessor-pool reviewer's brief), from `s5b-fp-per-axiom.txt`'s
reach column:
- `lessorMu`, `lessorRdInv`, `LessorRdNames` (the new `lrnTime`), `lessorTimeInv`, `XEntry`, `leaseMeta`
  (`rem = 0`), `lessorCfg` (the rate), `lessorOk` (its triples), `NewLessor`'s pins. They reach the **21 axioms
  that reach `lease.lessorPoolBody`**:
  - `EtcdServer.leaseTimeToLive`, `rangeStream`;
  - `etcd_dist.NewPeerHandler_dist`, `Serve_dist`, `RequestProgress_dist`, `Watch_dist`;
  - the 14 `etcd_dist.authd.*_dist`;
  - `etcd_noRefusal` if it reaches `lessorOk`.
- `validUntilK`/`validUntilUnderK`, `promiseInvK`, `promoInvK`, `stampOkK`, `promiseOkK`, `ttlK`, `revokeEvOwn`,
  `reqPropOkL`, the server's `W`/`Wp`/`Wg`. These reach the **24 axioms that reach `kvDepInv`**.
- `KVNames` (the one `lt` field), the claim arm's token, the lease bucket's image: the claim-tie group (32),
  including `bootstrap.wp_proof{One,Restart,Unserved,_dist}`, `auth.NewAuthStore`, `proto.MarshalIRR`,
  `txn.WarnOf{Expensive,Failed}Request`.
- `srvLeaseClaimInv`, `srvLeaseConfInv`/`confPtrOk`: through `srvLeaseFacts` → the AEnv, the claim-tie group
  again.

**One fingerprint round** [M6]: the server's `W`/`Wp`/`Wg` and `lt` are defined (step 4) before the lessor's
invariants change (step 5), so nothing is instantiated trivially and replaced later. The series builds step by
step on the branch and lands once, after one axiom review of all the moved fingerprints.

New axioms: none. The 44 `pbXT_reg`-like axioms (no reach) do not move.

**Size estimate** (new or changed lines, by part; r1's rows, then what r2 adds):

| Part | Lines |
|---|---|
| Lessor ghost defs and lemmas (`LessorTime.lean` and `lessorTimeInv`, pins) | 500 |
| `NewLessor` alloc, `lessorMu`/`lessorRdInv` threading through existing lessor proofs (frames) | 300 |
| `Renew` (token, anchors, seal check at the re-check) | 300 |
| `Promote` (epoch, hook, entries, `wp_gapLess` with `sorter_byExpiryGap`, the floor, drift to real time) | 650 |
| `Grant`, `Revoke`, `Recover`, `Demote`, `Expired` (seal), `Lease.expired`/`Remaining` posts | 450 |
| Server ghost defs (`promoInvK`, `promiseInvK`, `stampOkK`, mints, `promisesPastUpTo`, `expiryEvK_of_commit`) | 600 |
| `leaseFreshRead`, `confirmLeaseClaim`, `waitLeaseAckWindow` | 400 |
| `leaseRenewAsPrimary` (mint), `revokeExpiredLease` (the `sorry`) | 300 |
| `leasePromote`, `ApplyLeasePrimary`, `loadLeaseClaim`, `applySnapshot`, `updateLeadership` (the epoch tie) | 350 |
| `kvInv` grant commit arm (stamp, registration, grant promise), `ttlK` | 300 |
| `NewServer`/starts, `KVNames` churn, the Link | 300 |
| B1 = (c): re-translation, `promoteDelay`'s proof | 100 |
| **r2:** H2, the promote token, its durable invariant through the restart, `ForceCommit`, the claim arm | 350 |
| **r2:** H4, `rem = 0` through `leaseMeta`, `Checkpoint`, the lease bucket's image, `NewLessor`/`Recover`'s reads | 200 |
| **r2:** M2/M3, `eo` in `W`, the primacy entry, the expiry tie | 250 |
| **r2:** `τ0` threaded (`LeaseRenew`, `leasehttp`) | 300 |
| **r2:** M5, `lessorCfg`'s rate and its producers | 50 |
| **r4:** N1 on 03's formulation: the spent record and the restart's refutation on this side (03's `pf` authority, sync output, `IC` conjunct and claim row are theirs, not counted) | 50 |
| **r3:** N2/N3, the saturating sum's and `promoteDelay`'s saturation in the floor (`promoteDelay`'s spec, the refresh spec's saturated arm) | 150 |
| **r3:** N4, no-mono entries (`m ≥ 2^62`), the expiry tie's third arm; without a cap, the generalized `wp_gapLess` | 100-300 |
| **Total** | **about 6,150 (±800)** |

The lease package itself is about 2,500; the server side about 3,200.

## 9. Order of work (steps that build)

1. **B1 = (c) and N2 decided (Upamanyu):** the etcd project's pin to the commit combining `lease-fix10` and
   `lease-fix11` (and N2's fork change if option 2) and the re-translation, `promoteDelay`'s spec and proof.
2. **`LessorTime.lean`:** the defs and pure lemmas, with no users. **Done** (`ddf38d23e8`; H1's anchor and H3's
   two-sided hypotheses in r2's commit).
3. **Server defs, no users:** `LeaseTimeNames`, `promoInvK`, `promiseInvK`, `stampOkK`, the server's `W`/`Wp`/`Wg`,
   `renewMint`, `grantMint`, `promisesPastUpTo`'s construction, `expiryEvK_of_commit`. Defs tier; they move no
   fingerprint until used.
4. **Coordinator-E's OK on §2.3**, then, in one series [M6]:
   - `KVNames.lt`, the `clk`/`lp` tie, the starts' allocation;
   - the promote token (H2, N1): the claim arm, the spent record over 03's `pf_m` (after their step 4b and the
     `srvLink` claim eighth), `leasePromote`'s spend with `ForceCommit`'s bound, and
     `srvLeaseClaimInv`'s `epochLb`/`eo` [M-c: `Promote`'s `W` and `Renew`'s/`Expired`'s `epochLb` need them
     before the lessor specs' callers are reproved];
   - the lessor's invariants (`lessorMu`, `lessorRdInv`, `leaseMeta`'s `rem = 0`, `lessorCfg`), `NewLessor` with
     the server's real `W`s;
   - the lessor specs one at a time, each with its ledger entry (`Expired` + `Lease.expired`; `Renew`; `Demote`;
     `Grant`/`Revoke`/`Recover`/`Checkpoint`; `Promote` with its floor, after N2's decision), each with its callers
     (`ApplyLeasePrimary`, `leasePromote`, the apply thread's epoch tie);
   - the epoch tie's other users (`loadLeaseClaim`, `applySnapshot`, `updateLeadership`);
   - the read path (`leaseFreshRead`, `confirmLeaseClaim`, `waitLeaseAckWindow`);
   - the mint (`leaseRenewAsPrimary`, the grant arm in `kvInv`), `τ0` on the renew paths;
   - the revoke: `revokeEvOwn`'s `some` arm to `promisesPastUpTo`, the commit arm with `expiryEvK_of_commit`, and
     `revokeExpiredLease`'s `sorry` closed.
5. **Gates, one axiom review of the moved fingerprints, then `tcb-report --check --update`**, STATUS.

Each sub-step builds `sorry`-free on the branch; the branch lands once, after step 5.

## r11 (a): sizing (2026-12-08, s4lease r12; read-only survey, no code)

Option (a) of r11 (ledger "r9 (ii)'s floor class and its locality lemma"): **every lease in the lessor has `ttl ≤
946080000`** (fix12's `MaxLeaseTTL`), kept by `Grant` and required of `Recover`'s and `NewLessor`'s recovered TTLs,
so that no kind (2) lease (`ttl > 4.6·10^9 s`) exists and the floor class is the whole lessor. What it would take.

**The blocker first: the lessor's minimum TTL is unbounded in the model.** `Grant` checks the *requested* TTL against
`MaxLeaseTTL` and then raises the lease's to `minLeaseTTL` (`grantTTL mt ttl`, `LeaseRecord.lean:89`); `Recover`
raises a record's TTL the same way (`recTTLs mt recs`). So the cap holds of a granted or recovered lease only if `mt
≤ 946080000`. The server sets `MinLeaseTTL = int64(math.Ceil(minTTL.Seconds()))` (`server.go`, `NewServer`), a float
conversion, which Perennial models as an arbitrary `int64` (`NewServerR.lean:860`, `wp_ArbitraryInt`; the same at
`NewServer.lean:742`). Nothing in the model bounds it, and a Lean premise on it is excluded ("Assumptions are named
axioms"). In etcd it is unreachable in practice (`minTTL = 1.5·ElectionTicks·TickMs`, and `embed`'s config
validation keeps the election timeout under 50 s), but that validation is not on this path. Choices:
- (a1) a fork change clamping it: one line in `newLessor` (`if cfg.MinLeaseTTL > MaxLeaseTTL { cfg.MinLeaseTTL =
  MaxLeaseTTL }`), or `Grant`/`Recover` checking the raised TTL, with a re-translation. It changes behaviour only
  for configurations `embed` already rejects. A decision (Upamanyu: a change to the code under test, not to the
  protocol);
- (a2) a named axiom on the conversion's result: no (an axiom about `math.Ceil`'s float result);
- (a3) `lessorCfg` gaining `⌜sint.Z mt ≤ 946080000⌝` with `NewLessor.spec` taking it of `cfg.MinLeaseTTL'`: the
  server cannot discharge it without (a1) or (a2).
So (a) needs (a1).

**The lessor side** (package `lease`; no file (B) is editing):
- the invariant: per live lease, `⌜sint.Z t ≤ 946080000⌝` of its `l.ttl ↦□ t`, in `xTtlTie`'s `xTtlAt` (the swap's
  `lessorTimeMuT`, `LessorTimeTie.lean`, which already reads every live lease's TTL; the floor's loop invariant reads
  the TTLs there) rather than in `leaseMeta` (read by every method). About 20 lines (`xTtlAt`, `xTtlTie_insert`,
  `xTtlTie_lookup`'s post);
- `lessorCfg` gains `⌜sint.Z mt ≤ 946080000⌝` (`InvLessor.lean`, `def lessorCfg`), which `NewLessor`'s proof gets
  from (a1)'s clamp in the translated `newLessor`. About 10 lines, plus one pattern element at each of the 8 sites
  that unfold `lessorCfg`;
- `Grant` (`lessor__Grant.lean`, 306 lines): `grantTTL mt ttl ≤ cap` from the success arm's `sint.Z ttl ≤ 946080000`
  (already in `Grant.spec`'s post) and `mt ≤ cap`, into `xTtlTie_insert`. About 10 lines;
- `Recover.spec` and `NewLessor.spec` (via `initAndRecover.spec`): a premise `∀ x ∈ recs, sint.Z x.2.1 ≤ 946080000`
  beside the existing `∀ x ∈ recs, sint.Z (reqOf x.1) ≤ sint.Z x.2.1`; their proofs (`lessor__Recover.lean` 179
  lines, `lessor__initAndRecover.lean` 297) record it per lease, the raise `recTTLs mt recs` bounded by `mt ≤ cap`.
  About 30 lines.

So the lease package: about 80-100 lines in 6 files; spec changes to `Recover`, `initAndRecover`/`NewLessor`, and
`lessorCfg`'s content (a definition the specs name), each with its ledger entry.

**The server side** (package `etcdserver`). The persisted lease bucket is modelled by the records' TTL function `f` of
`restLeasesWith f T.ids` (`apply/RestLease.lean:85`), existential wherever the bucket is stated, with only a lower
bound, `leaseTTLsGeReq T f := ∀ p ∈ T, p.2 ≤ f p.1` (`KVModelDefs.lean:409`): the member's rest buckets
(`srvRest`/`srvRestAt`/`srvRestB`, `InvRest.lean`), the image certificate (`bkRestAtL`, `RestLeased.lean`; `imageAt`,
`InvImage.lean`), the image's lease bucket (`imageLeasesAt`/`imageLeasesAtT`, `ImageLeases.lean`), and their auth-on
and mode variants (`ApplyRDefs`, `RestOn`, `ImageLeasesOn`). The cheapest change strengthens that one predicate,
`∀ p ∈ T, p.2 ≤ f p.1 ∧ f p.1 ≤ 946080000` (renamed `leaseTTLsOk`, or kept), so that most of its 64 occurrences in
16 files, which only pass it along, do not change. What does:
- its lemmas (`_nil`, `_of_ids_nil`, `_sub`, `_congr`): about 20 lines;
- the two grant steps that extend `f` (`InvRest.lean` near 1464, `RestOn.lean` near 497: `f` updated at the new id
  to `grantTTL mt ttl`): the bound from `Grant.spec`'s post and `lessorCfg`'s `mt ≤ cap` (the server holds
  `lessorCfg`). About 15 lines each;
- the records' conclusions (`imageLeasesAtT_recs`/`imageLeasesAt_recs`, `ImageLeases.lean:434`;
  `imageLeasesOn_recs`): a conjunct `∀ x ∈ recs, sint.Z x.2.1 ≤ 946080000`, from the bucket equation
  (`restLeasesWith`'s records are `leaseEnc id (f id) 0`). About 20 lines;
- the call sites passing it to the lessor: `NewLessor`'s on restart (`NewServerR.lean`; `NewServer.lean`'s fresh
  start has `recs = []`) and `Recover`'s in `applySnapshot` (`EtcdServer__applySnapshot.lean`). A few lines each,
  **in the files (B) is editing**: to be sequenced after (B) lands, or done by its owner.

So the server side: about 100-150 lines in 8-10 files, no spec text changed, but a definition change
(`leaseTTLsGeReq`, read by `srvRest` and `imageAt`) that moves the fingerprints of every server result naming
them; the tcb baseline moves with it.

**A snapshot from another member needs a cluster-wide fact, but no new axiom or premise.** The image's records were
written by the *sender's* `Grant`s at the sender's `minLeaseTTL` (`imageLeasesAt`'s `f`: "each member's
`minLeaseTTL` is its own", B1). The receiver's `Recover` needs them `≤ cap` (and raises them to its own `mt ≤ cap`).
The bound reaches it through the image certificate (`imageAt`, the cluster invariant the images are stated in): the
sender proves it of its own rest buckets (its own `lessorCfg`, its own `Grant`s), the certificate carries it, the
receiver reads it. So every member needs `mt ≤ cap`, which (a1) gives each from its own code.

**Total: about 200-250 lines in 15-18 files**, plus (a1)'s fork change and re-translation, three ledger entries for
the lease specs, and the server's call sites in (B)'s files after (B). Compared with (b) (an S3 lower bound on the
wall clock, kind (1)'s wall-clock facts, the two-class key) and (c) (the floor only when every lease is monotonic
after the first loop), (a) is the only option that makes the floor hold for every lease the lessor holds. Its cost is
mostly mechanical; its one real dependency is (a1).

## r28-srv: step 3, the server-side ghost (2026-12-09, session "srvghost", branch `lease-srvghost/2026-12-09` off `lease-s4lease/2026-12-08`)

New module `Proof/go_etcd_io/etcd/server/v3/etcdserver/LeaseTimeGhost.lean` (defs tier, no users; no spec reaches it, so
no fingerprint moves). It follows §1.3, §3 and §4, with these choices:

(0) **No `KVNames.lt` yet.** Adding the field changes `KVNames`, which every server spec reaches. Until step 4 the
definitions take a bundle `LeaseTimeK` (`kv : KVNames`, `lt : LeaseTimeNames`, `D : Int`, `mt : w64`): `D`
(`bootCfgOk`'s) and the cluster's minimum TTL `mt` (§6, point 3) are parameters, as §6 point 1 asks ("out of
`KVNames`"). Step 4 either keeps the bundle (built from `γk`, `γk.lt` and the boot's `D`/`mt`) or replaces `Γ.lt` by
`γk.lt`.

(1) **Promise lists of events, with closes (a change of design).** §4 builds `promisesPastUpTo` (and, through it,
`expiryEvK`) by opening `promiseInvK`, `promoInvK` and the lessor's time invariant for each promise. But both are
persistent wands with **no update** (`expiryEvK` is spec-reached, its `□ ∀ X, validUntilK -∗ realTimeLbK` fixed), and
they must also cover promises made *after* the reading: renewals acknowledged late under an older claim (ledger
2026-12-08, (iii)), which only the invariants bound. So the bound cannot be re-derived at use time. Instead, the
per-id list (`γk.lp`) holds events `PEv := Bool × w64 × Rat`: a promise `(false, c, X)` or a **close** `(true, c, τn)`,
"every promise under a claim `≤ c` is at most `τn`", and every lower bound handed out carries `pevOk` (no promise
above a close it is under; prefix-closed). Then `promisesPastUpTo_of_closed : closedK γk id c τn ⊢ promisesPastUpTo γk
id c` needs no invariant: the close's and the promise's lower bounds are ordered, and the longer one carries `pevOk`.
The work moves to the **appends** (`pev_append`): a close checks every promise already there (its justification
`closeOkK`, a persistent wand at `⊤ ∖ promiseN`, is §4's case analysis), and a promise appended after a close is
checked against it (the close's `closeOkK` applied to the promise's `promiseOkK`). The invariant keeps each event's
justification (`pevOkK`), which is not timeless: **the appends take a later credit `£ 1`** (`lc_fupd_elim_later`).
`validUntilUnderK` (the ledger's pair form) becomes `(false, c, X) ∈ ps ∧ pevOk ps` over these lists.

(2) **`validUntilKP`/`expiryEvKP`.** The ledger's step-4 forms of `validUntilK`/`expiryEvK` (`∃ c, validUntilUnderK`),
defined beside them under new names (the current ones, over `List Rat`, are spec-reached). Step 4 redefines
`validUntilK := validUntilKP`'s body (a ledger entry; `etcd_dist.validUntil` follows), and `expiryEvKP_of_commit`
then states `expiryEvK`.

(3) **The lessor's facts as hypotheses** (`closeOkK_of_seal`; brief: no edits to the lessor files):
- `hseg : □ ∀ x, renewTok γl id ε x -∗ |={⊤∖promiseN}=> ⌜x.E ≤ xs.E⌝`: every refresh token of the sealed epoch is
  at most the seal. From `lessorTimeInv`'s `sealOk` and `epochMonoS` at the seal's segment, **if** the token is in
  that segment: at `.revocable` the id is granted once, so its history has one segment per epoch, but the lessor
  ghost does not know it (a re-grant starts a new segment after the seal, whose token is not bounded). Step 4 needs
  either the server's grant-once fact passed to the lessor's lemma, or `renewTok` to name its segment (§4, r5's "what
  this asks of the server side": per-incarnation promises).
- `hgr`: the grant promise of the sealed epoch is at most the seal (the segment's `.grant` entry, `Grant`'s post, and
  (mono)); the `.promote` first entry case is refuted by `Wp` against the stamp's grant (§4, second bullet).
- the older-epoch case as a disjunction: the segment promoted (`ε`'s record `promoRecK Γ cε τs γl'`, `floorOk τs D
  xs` from L1, and the TTL agreement `ttlK Γ id t -∗ ⌜xs.t = sint.Z t⌝`), or no older promise exists (`Wg` against the
  promise's witness). r27 (2)'s two gaps are exactly where these come from: the seal's element (a) and the start of a
  promoted epoch (b).
- `ε ↪[eo]□ some γl`, the seal's lessor as the epoch's owner.

(4) **`promiseClaim.law γk Ok`** (an `abbrev … .law : Prop`): a promise `(c, X)` is witnessed by a committed prefix `P`
with `kvClaim P = c`, the lease live at `P`, and log facts `Ok P`. `expiryEvKP_of_commit` takes `hgone : ∀ P, L₀ ++
[e] <+: P → Ok P → id ∉ (kvLeases γk P).ids` ("revoked by `e`, never granted again", the ledger's (b)): the
contradiction must be pure, since `expiryEvK` has no update, so the witness carries `Ok` (step 4: the prefix's grant
ids distinct, from `kvGrantIds`, which the minter holds). And `hmono : ∀ P <+: L₀, kvClaim P ≤ c`: `kvClaim` is a
`w64` count, monotone only below `2^64` claims (a step-bound fact, step 4's).

(5) **`eo` keyed by `Nat`** (the lessor's epochs), `pr` by the claim (`w64`); `srvW`'s epoch `ε = uint.nat (kvClaim
P)` ([L-b]). `srvWp`'s "the prefix ends with `ε`'s entry" is `lastIsClaim` (latest claim `ε`, the one before `ε − 1`);
`srvWg`'s `claimPrefix P ε` is an existential prefix `Pc <+: P` with `lastIsClaim Pc ε`.

(6) **`ttlK Γ id t`**: at a committed prefix the lease is live with requested TTL `tr`, and `t = grantTTL mt tr`.
Agreement of two `ttlK`s of one id needs the id granted once (step 4, with (3)'s first point).

(7) **`promiseUntilK`** has `etcd_dist.promiseUntil`'s value in the lessor mints' form (`τ0 + ((t·10⁹ : Int) : Rat)/(1+ρ)`;
`etcd_dist`'s module is an example's, which the server must not import). Step 4 states one in terms of the other.

Built: `pev_pair`, `pev_against`, `pev_append`, `promiseK_mint`, `closedK_mint`, `promisesPastUpTo_mint`,
`promisesPastUpTo_of_closed`, `expiryEvKP_of_commit`, `stampOkK_mono`, `stampOkK_rec`, `srvW_mono`, `srv_wvLaw`,
`promiseOkK_renew` (§3's `renewMint`: the promise justified; minting is `promiseK_mint`), `promiseOkK_grant` (§3's
`grantMint`, `0 ≤ D`), `closeOkK_of_seal`.

Not built here (step 4's, beside the wiring): `promoTok` and its spend (the `eo` authority's home is not chosen: the
cluster invariant of §1.3, with the claim arm); the record's creation inside `Promote`'s clock read and the
registration inside `leaseFreshRead`'s (both need the clock's `ownRealTime` at the `readAU`); `ttlK`'s agreement;
`promiseClaim.law`'s proof.

## r49 (2026-12-10, s4lease session 18: ttl2's merge and lean (7(b) Phase A, txn-leaseok, hNS H7 N4) merged into the swap WIP; does NOT build)

Branch `lease-s4lease-swap2-wip/2026-12-09`. Merges: `origin/lease-s4lease-ttl2/2026-12-10` (`351151e49c`, clean) and
`origin/lean` (`65516ed864`; it has 7(b) Phase A `02514c5441` and txn-leaseok `a4ef4f3437`). Perennial pin: the WIP's
`b6b17e76e` kept (it contains lean's `277a05ad`).

**The lean merge's real conflict: hNS H7 N4 (lean: the first start in any open mode `BModeF`, `Fx mf D0 Qc0 Qo0 xb`, the kept
inode `i0`/`ik`, `Qu0`/`QuJ`/`Qo`, `bootIcLaw … (md.at i)`) against d6 4a′ + claim tie step 4 (WIP: the index-indexed row `Q`/`Qm`,
`bootQMono`, `bootIcLaw`'s `Q` parameter, `snapOpenK … D Ir Qm`, `bootBackendNewM`'s claim-ghost half `dghostVar γA.ph.ck`).**
Resolved by keeping both: `bootBackendNewM`/`bootBackendNew_M`/`bootIcLaw` (moved by lean to `Spec/…/bootstrapBackend.lean`) now
take `Q` and carry the claim half; `bootstrapBackend.spec`'s first-start arm is lean's plus `(∀ γB, Q γB 0)` (`bkPreImage`: no meta
key) and `bootIcLaw … (mf.at i0) Q`; `specRestartAtM`'s laws are lean's `□ ∀ i` forms at WIP's `if … then True else Q` rows; the first
start's claim ghost is allocated at `claimOfP P D0` (was `∅`). The first-start proof is lean's (with the `Validate` branch) with the
WIP's `Q γB`, `HnOk`, `HnCk` patched into both branches. `txnAppliedAns`/`KVService`'s post: the WIP's `lm`-only `lt = []` guard plus
lean's `PathsLeaseOk` conjunct. proving-2's three handler merge points came in by git's merge unchanged.

**Build (full, VM): 6 modules fail, 27 errors.** Left:
1. `lease/lessor__Promote.lean:887`: the S3 site (r42), unchanged.
2. `etcdserver/bootstrapBackend.lean:291, 638, 740, 1689`: the merged proof (291: an argument of the restart arm's apply;
   638/740: `iapply` of a `□ ∀ i` law, lean's form, where WIP's proof applied the law directly; 1689: the first start's call).
3. `etcdserver/recoverSnapshot.lean:472, 497, 513` (type mismatches in the revival's `ihave Hrd`), `587, 638, 747, 832, 869`
   (`subst` on the merged equality conjunction: the `obtain ⟨rfl, …⟩` patterns need one more component for `Qo1 = Qo`/`QoR p`).
4. `etcdserver/robust/BootRestartG.lean:344, 401, 491, 563, 623, 931, 1552` (lean's M6 file against the WIP's claim ghost/`Q`).
5. `etcdserver/E/BootFirstKOpen.lean:848`.
6. `examples/etcd/dist/crash/robust/RestartGlue.lean:244, 250`.
Nothing downstream of these was checked.

**Gates:** featuregate fixed (the allow list's three etcd lines at the fork pin `e1c6e849aa41`, verdicts unchanged); models'
pbetcd fixed (the generated `examples/models/pbetcd/pb_gen*.go` regenerated by `pbgen.py`: `InternalRaftRequest`'s two new fields;
`go test ./models/pbetcd/...` and `pbmodel_forks.py` pass); dist-axiom-diff NOT fixed: the source's new auth-off precondition
conjunct (`7220a1de85`) the dist copies lack, vacuous under their `Γ.auth = true`: proposed `dev` lines (or an axiom-text change) in
`tmp/s18-dad-proposal.txt`, needing approval; axiom-tok (`MaxBytesReader_ok`) not investigated (needs `.lake/tcb.json`, i.e. a green
build); `etc/gates.sh` and `etc/tcb-report.py --check` NOT run (the build is red); `tmp/s18-tcb.txt` not written.

## r50 (2026-12-10, s4lease session 19: the lean merge's breakages fixed; builds but `lessor__Promote:887`)

Branch `lease-s4lease-swap2-wip/2026-12-09`. Proof fixes only (no spec text, no ledger entry), keeping both sides of r49's merge:
- `bootstrapBackend`: the restart arm's laws in lean's `□ ∀ i` form at the WIP's `if … then True else Q` rows (`HicQ0`; the
  recovery's and revival's opens restate `HicLJ` per inode through `bootIcLaw_eqQ`); the first start's `snapOpenK … D0 Ir Q`.
- `recoverSnapshot`: the recovery tuple's `Qo1 = Qo`/`QoR p` component in the pure proofs and the `obtain ⟨rfl, …⟩` patterns.
- `E/BootFirstKOpen`: the first-start arm at `Q := True` (`bootQMono_true`, the `∀ γB, True` row).
- lean's M6 `robust/BootRestartG` and `BootFirstG`: `bootBackendNewM_metaSlot`/`_tagIno` keep the claim half (and take `Q`,
  default `True`); the claim half split off before `Finalize` (dropped on the error arms) and framed into `bootOkRK`/`bootOkK`
  (`bootRestartG.okRK`, `bootOkK_of_partsF` take `dghostVar γA.ph.ck ½ (claimOfP d.P D)`; the first start's is `0` by
  `claimOfP_none (bootBackendData_claim0 hD)`); `newPostKM`'s `okCl` row; `bootBackendRowsRAtX`'s metaSnap row at `Q'`; the
  restart arm's calls at `Q := True` with the two laws restated in the spec's `if` form (`ite_self`); `bootCfgOk`'s `leaseExtOk`
  projected off `Hcok`.
- dist crash robust: `bootCfgOk_of`'s `LeasePromoteExtension` premise and `cfgOk_intro`'s `minTTLCfg` (`RestartGlue`,
  `SlotNewServerC/F`), `Hcok`'s projection (`BootFirstComp`, `BootRestartComp`), `etcd_start_stable`'s clock-tie wand, vacuous at
  `.none` (`ThmA`, as `EtcdBootCOff`), `slotImgRest` with `srvCrashImageAt`'s claim row (A3 G2(a)) (`SlotRealize`).

**Build (full, VM):** with `:887` a temporary `sorry` (not committed), green (75695 jobs). Without it, only `:887` fails.

**dist-axiom-diff:** option (A) approved (coordinator-E #84 7581831110): the two `dev` lines in `etc/dist-axiom-diff-allow.txt`
and the reason in `Lease_GrantOn_dist`'s and `Lease_RevokeOn_dist`'s docstrings (axiom text unchanged); the gate passes. The
docstrings do not enter the fingerprint (`meaningHash` of the type, `etc/tcb-report.lean`); both axioms' fingerprints move with
every other dist axiom's, from the WIP's spec changes, not from this edit.

**Gates.** `etc/gates.sh` cannot run whole on the VM (its sync dir is no git checkout, `/shared` is read-only there) nor locally
(it runs `lake build`): its source checks run locally (`tmp/s19-src-gates.sh`: tier, bounds, links, gen-init, mode, issues,
dist-axiom-diff and selftest, featuregate, ufwrite, log-new, cachedsize, iris-premise, merge-status selftest, exit, errdesc,
lease-order, recursive groups: all ok; reader-slot ok on the VM), its Lean checks on the VM:
- tcb `--check` (not updated; its CHANGED/NEW lines in `tmp/s18-tcb.txt`, the whole output `tmp/s19-tcb.txt`): 71 CHANGED fingerprints; NEW axioms
  `http.MaxBytesReader_ok`, `http.ReqBodyClose_ok`, `http.ReqContext_isContext_interim`, opaques `http.srvHandedRaw`,
  `http.srvReqCtxRaw`, sorries `EtcdServer.revokeExpiredLease`, `lessor.Promote` (the temporary one), `leasetiming.Node`; no
  fingerprint for `lease.leasesNoExpiryUntil.wp_proof`; nothing REMOVED.
- collections: 60 match, 27 differ (`tmp/s19-coll.txt`).
- axiom-tok: 32 need an entry. Root: `http.MaxBytesReader_ok`, new in the trust base (the WIP links `leaseHandler.ServeHTTP`),
  no entry; its rule-3 findings are the caller's predicates `E`/`F` handed back (`F` through the state's way back, `E` through
  lean's 7(b) Phase A EOF clause); it taints `http.respHdrs`, whence 26 rule-5 cascades. Entry proposed, NOT applied
  (`tmp/s19-atok-proposal.txt`). The other 5: rule-7 transfers needing `pair` lines (`leaseTimeToLive`, `rangeStream`,
  `Serve_dist`, `NewPeerHandler_dist`: `∃ Φ : lease.WArg → …`; `ReqContext_isContext_interim`: `∃ cd`).

Open: `:887` (S3), the axiom-tok entry and pairs (approval), tcb/collections `--update` (approval).

## pg1 (2026-12-10, promise ghost session 1, branch `lease-promise-ghost/2026-12-10`: S3's first half, `KVNames.lt`)

Done (S3a): `LeaseTimeNames` moved from `LeaseTimeGhost.lean` to `InvRequest.lean` (before `KVNames`) and gains the
two constants of ruling R1, `D : Int := 1000000000` and `mt : w64 := W64 2` (every deployment's values; the names
default to `0` until S4 allocates them). `KVNames.lt : LeaseTimeNames := {}` (after `dep`). `LeaseTimeK` dropped:
everything in `LeaseTimeGhost.lean` takes `γk : KVNames` (`Γ.kv` → `γk`, `Γ.lt` → `γk.lt`, `Γ.D` → `γk.lt.D`,
`Γ.mt` → `γk.lt.mt`). Positional `KVNames` literals gain `lt` (`NewServerAlloc`, `NewServerAllocOn`: `{}` at the
cluster's allocation, `γk.lt` at the members'; `etcdstart/Restart.restartReqNames`: `ρ.rd.kv.lt`); `SrvLink`'s
`Pos.Countable` gains `leaseTimeNames_countable`. Ledger: 2026-12-10 "pg1 (S3 of the promise ghost)".
`kvCongr` NOT extended yet (nothing reads `lt`; S4 adds `γk.lt = γk'.lt` when `kvInvOff` reads it: 287 uses,
many `⟨rfl, …⟩` tuples, so add it as one more conjunct and fix the tuples, or fold it into the `clk` conjunct as a
pair equality `(γk.clk, γk.lt) = (γk'.clk, γk'.lt)`, which the `rfl` tuples still prove).

NOT done (S3b, R1's member side): the configuration's equality with `γk.lt.D`/`γk.lt.mt`. Design found:
- `bootCfgOk cfg` has no KV names and sits in the bootstrap specs (`bootstrapRaft`, `bootstrapBackend`, ...), so the
  tie goes with the lessor's condition, `lease.minTTLCfg`, which sits beside `ρ.rd.kv` in every `NewServer` spec and
  `MemberDir.cfgOk`: `lease.minTTLCfg (D : Int) (mt : w64) cfg := <today's range> ∧ lease.minTTLSecsOf cfg = mt ∧
  sint.Z (config.leaseD cfg.LeasePromoteExtension') = D` (`LeaseCfgApi.lean` stays light: it takes the two
  constants, not `LeaseTimeNames`), the specs pass `ρ.rd.kv.lt.D ρ.rd.kv.lt.mt`.
- **Risk (mt):** `lease.minTTLSecsOf cfg` would be the exact ceiling `(minTTLOf + 999999999) / 10^9`; Go computes
  `int64(math.Ceil(minTTL.Seconds()))` in floating point, and the specs `NewServer` has today (`Seconds`'s bounds,
  `ieee754.float64Trunc_ceil_seconds`) give only `tdiv ≤ k ≤ ceil`, so NewServer's proof cannot show that the
  lessor's minimum is `mt` (S9 needs it for `ttlK`) without an exact `Duration.Seconds` spec (exact for the
  deployments' 1.5 s; for large `sec` Go's sum rounds the nanoseconds away and the float ceiling is `tdiv`). Decide
  before S3b: an exact `Seconds` spec at small durations (Perennial), or a premise in the form Go computes.
- Threading: the 13 `lease.minTTLCfg_of _ rfl rfl` sites (`etcdstart/newServerMode` ×4, `StartMemberAuth`,
  `auth/startServer`, `auth3/startMember`, `dist/server/MainLogger` ×2, `dist/crash/MemberCrashBoot` ×2,
  `crash/robust/RestartGlue` ×2, `SlotNewServerC`, `SlotNewServerF`) need `ρ.rd.kv.lt.D = 1000000000 ∧ ρ.rd.kv.lt.mt
  = W64 2`: through `kvCongr` (above) from the allocation's post (`srvClusterBoot_allocGW`/`…On_allocG` gain a
  `lt` parameter, post `γk.lt = lt`, as `clk`), and `memberBoot` (and the dist/crash member-boot forms, ~30 files)
  gaining that pure conjunct.

Build: full VM build green (`tmp/pg/s3a-b2.log`, 75695 jobs) with `lessor__Promote:887` a temporary, uncommitted `sorry`.
Next: S3b (after the `mt` decision), then S4 (`leaseTimeInvK` in `kvInvOff`, allocated at the starts; R2's mirror in
the lease-mode dist start), S5 (the pins at `NewLessor`; `Promote`'s `Wp` live-list, approved with a ledger entry).

## pg2 (2026-12-10, promise ghost session 2, branch `lease-promise-ghost/2026-12-10`: S3b's plumbing, the parts independent of rulings (a) and (b))

Done (ledger 2026-12-10 "pg2"; no statement text changes, plumbing a names field):
- `kvCongr` gains a last conjunct `γk.lt = γk'.lt` (`kvCongr.symm`, `kvInv_congr`, `kvCongr_trans`, the two
  `srvMemberBoot_allocK` tuples, `restartReqNames_restartNames`, `memberRestartFacts_alloc`'s destructuring). Its
  meaning strengthens the preconditions of `Serve_dist.spec` and of the axioms `Serve_dist.wp_proof`/`Watch_dist.wp_proof`
  (a stronger premise: weaker axioms); their texts are unchanged.
- The cluster allocation takes `lt : LeaseTimeNames := {}` after `clk`, post `γk.lt = lt`, as `clk`:
  `srvClusterBoot_allocGW`, `srvClusterBootOn_allocG` (appended to the pure list), `etcdstart.clusterAllocNC`,
  `etcd_dist.clusterStartDCK` (a separate `⌜γk.lt = lt⌝` after `clk`'s). `clusterAllocN`, `clusterStartDC`,
  `srvClusterBoot_allocG`/`_alloc` keep their statements (they drop the post, as they drop `clk`'s).

NOT done: the boot forms' conjunct (the member's `ρ.rd.kv.lt`). A WIP patch of its first half (the definition and the
destructuring sites) is kept outside the repository (the session's `tmp/pg/pg2-memberBoot-wip.patch`; reverted, not built). Design found:
- **Form.** `memberBoot … (m) (lt : LeaseTimeNames := {})` with a last pure conjunct. The brief's `ρ.rd.kv.lt = lt` puts,
  in every `Spec/` file that states `memberBoot` at its defaults (14 files: `newServer`, `StartServer`, `BuildServer`,
  `StartMember`, cluster3, restartN, ...), "the member's lease-timing names are `0`", which S4 falsifies (it allocates
  them). Proposal: `ρ.rd.kv.lt.D = lt.D ∧ ρ.rd.kv.lt.mt = lt.mt` (the constants only: what the configuration's tie
  reads; the names' agreement between members is `kvCongr`'s). Needs the coordinator's OK (a deviation from the brief).
- **Producers state it at the cluster's `γk.lt`** (no new hypothesis): `memberBoot_ofK` (`Alloc3.lean`) gets it from
  `kvCongr ρ.rd.kv γk`, and `memberBoot_of`, `memberBoot_of_sliceK`, `memberBoot_of_slice`, `memberBoots_of`
  (`AllocN.lean`) state `memberBoot … lm γk.lt`; a lemma `memberBoot_lt_congr` (`lt.D = lt'.D → lt.mt = lt'.mt →`
  equal bundles) converts.
- **The meeting points** (where a `γk.lt` bundle meets a default one, needing `γk.lt = {}` or its D/mt): `alloc3`
  (`Alloc3.lean:316`, from `srvClusterBoot_alloc`'s post: add `lt` and `γk.lt = lt` to `srvClusterBoot_allocG`/`_alloc`,
  callers `Alloc.lean:71`, `Alloc3.lean:316`), `alloc1` (`Alloc.lean:117`, from `srvMemberBoot_allocK`'s `kvCongr` and
  the same post), `AllocN.lean:676` (call `clusterAllocNC … 0` instead of `clusterAllocN` to keep `γk.lt = lt`), the
  dist starts at `c` (`StartOneSlice.lean:101`, `MainLogger.lean:187`, `putgetk/Member.lean:351`: `ClusterOk` gains
  `c.γk.lt = lt`, proved from `clusterAllocNC`'s/`clusterStartDCK`'s post), and the crash forms at `C`
  (`MemberBootHolds.lean:54`: `memberGen_boot.law` states `memberBoot … .none` at the default, so `memberClOk C` gains
  `C.γk.lt = {}` or its D/mt, proved in `BootOnlyRobust.lean:408` and `NewServerFacade.lean:124`).
- **Destructuring sites** of `memberBoot`'s pure list (in the WIP patch): `newServerMode.lean:64,194,332`,
  `MainLogger.lean:274`, `MemberCrashBoot.lean:501`, `SlotRealize.lean:488`, `CompFirst.lean:603`,
  `Restart.lean:128,138`; the re-packing sites (`cluster3`, `leaseN/Main`, `k8s/etcd3/StartLemmas`) take the list
  whole. `memberBootOn` and `memberRestartBoot` are left alone (decide with the form).

Build: full VM build green (75695 jobs; the session's `tmp/pg/pg2-b2.log`) with `lessor__Promote:887` a temporary,
uncommitted `sorry`. `etc/tcb-report.py --check` not run (no local build). Next: the boot forms (after the
coordinator's OK on the form), then S4.

## pg3 (2026-12-10, promise ghost session 3, branch `lease-promise-ghost/2026-12-10`: S3b's boot forms, first half)

Done (ledger 2026-12-10 "pg3"; NOT building yet beyond the etcdstart allocation modules):
- `etcdstart.memberLtOk ρ lt := ρ.rd.kv.lt.D = lt.D ∧ ρ.rd.kv.lt.mt = lt.mt` (`Defs.lean`, section `pure`), the last
  conjunct of the first pure list of `memberBoot`, `memberBootOn`, `memberRestartBoot`, `memberRestartFacts`, each
  taking `(lt : LeaseTimeNames := {})` last. All four: every `NewServer` builds a lessor. No `TopLevelRobustness`
  statement (nor a definition it imports) names a boot form: checked.
- `kvLtOk γk lt` (the cluster's constants), `kvLtOk_of_eq`, `memberLtOk_of_kvCongr`, `memberLtOk_congr`/`_self`, and
  `memberBoot_lt_congr` (+ `On`, `RestartBoot`, `RestartFacts`).
- Producers take `(lt) (Hlt : kvLtOk γk lt)`: `memberBoot_ofK`/`_of` (after `Hns`/`n`), `memberBoot_of_sliceK`/`_slice`
  (before `E`), `memberBoots_of` (after `Hx`), `memberBootOn_ofMC`/`_ofM`/`_of`, `memberBootOn_of_slice` (after `Hau`),
  `memberBootsOn_ofM` (after `Hau`). `memberBoot_restartFacts`, `memberRestartFacts_alloc` take `lt` (default `{}`).
- `srvClusterBoot_alloc`, `srvClusterBootOn_alloc` take `lt : LeaseTimeNames := {}`, post `… ∧ γk.au = … ∧ γk.lt = lt`;
  `allocNW` calls `clusterAllocNC … false _ 0` for its `γk.lt = lt`; `alloc1`, `alloc3`, `alloc3OnHttp`, `allocNOnM`,
  auth's `MainAlloc` pass `kvLtOk_of_eq hlt`.
- VM build of `etcdstart.{AllocN,Alloc3,Alloc3On,AllocNOn,Alloc,Restart}` and `auth.MainAlloc` green (`tmp/pg3/b1.log`).

Left for step 1 (breaks today, unbuilt):
- The six callers of the slice producers need `kvLtOk c.γk {}` / `kvLtOk C.γk {}`: `dist/StartOneSlice:101`,
  `dist/server/MainLogger:187,459`, `dist/putgetk/Member:351` (from `ClusterOk`, `ClusterStart.lean:105`: add a last
  conjunct `kvLtOk c.γk {}`, proved from `clusterAllocNC`'s/`clusterStartDCK`'s `γk.lt = lt`; its destructurings
  `obtain ⟨…, hcau⟩ := Hcok` at those files and `.2…` projections elsewhere), and `crash/MemberBootHolds:54`,
  `crash/robust/SlotRealize:448`, `crash/robust/CompFirst:593` (from `memberClOk`, `MemberBoot.lean:78`: the same
  conjunct, proved at `BootOnlyRobust:408`, `ClusterStartCC:181`, `ThmA:382`, `NewServerFacade:124`).
- The destructuring sites of the forms' pure list (pg2's WIP patch, applied: `newServerMode` ×3, `MainLogger:274`,
  `MemberCrashBoot:501`, `SlotRealize:488`, `CompFirst:603`, `Restart`), and the forms' other unfold/refold sites
  (`MemberCrash:451,837,854`, `CrashImageKRF`, `CompImgPieces:112`, `SlotRealize:592`, `newServerMode:479`,
  `MemberCrashBoot:809`, `leaseN/Main`, `k8s/etcd3/StartLemmas`, `AllocNOn:293`, restart/restartN/restart1 `Run`):
  most pass the tuple whole; check with a full build.
- Then step 2 (ruling (a): `lease.minTTLCfg D mt cfg`, the 13 `minTTLCfg_of` sites from `memberLtOk`; the `mt` conjunct
  in the configuration's terms only, (b) pending) and step 3 (S4).

## pg4 (2026-12-10, promise ghost session 4, branch `lease-promise-ghost/2026-12-10`: S3b finished, ruling (a); S4 not started)

Done:
- **Step 1, pg3's boot forms' callers** (`c8dd0d9d19`, ledger 2026-12-10 "pg4 (S3b …, the boot forms' callers)"):
  `etcd_dist.ClusterOk` and `etcd_dist.memberClOk` gain a last conjunct `kvLtOk c.γk {}` (resp. `C.γk`;
  `memberClOk.lt` reads it). `etcdClusterStart` and putget's start call `clusterAllocNC … 0 {}`; `clusterStartDCK`
  takes the auto-parameter `Hltd` (`lt`'s constants the defaults); the three `memberClOk` proofs read it off
  `ClusterOk`; the slice producers' six callers pass `{} hlt`; the boot forms' new last conjunct named at the remaining
  destructurings (`newServerMode` ×4, `MainLogger` ×2, `MemberCrashBoot`, `CompImgPieces`, `SlotRealize`);
  `server_cluster_alloc_on` (`Results.lean`) keeps its statement, proved through `srvClusterBootOn_alloc` dropping
  `γk.lt = lt`. Full VM build green (`tmp/pg4/f4.log`).
- **Step 2, ruling (a)** (`94a6a7029c`, ledger 2026-12-10 "pg4 (ruling (a))"): `lease.minTTLCfg D mt cfg` := the range ∧
  `sint.Z (config.leaseD cfg.LeasePromoteExtension') = D` ∧ `lease.minTTLSecsOf cfg = mt` (the configuration's own
  exact ceiling `W64 ((minTTLOf + 999999999) / 10^9)`; not the lessor's float minimum: ruling (b)). Laws
  `minTTLCfg_D`, `minTTLCfg_mt`. Every `NewServer` spec (`specG`, `specGAt`, `specGAtA`, `specR`, `specC`,
  `specG_dist`, `specRAt`) and `MemberDir.cfgOk` pass `ρ.rd.kv.lt.D ρ.rd.kv.lt.mt`. `minTTLCfg_of` takes the field
  `LeasePromoteExtension' = 0` and `D = 10^9`, `mt = 2`: the 13 sites from the boot forms' `memberLtOk ρ {}` (`hmlt`)
  or, in the crash arms (`SlotNewServerF/C`, `RestartGlue` ×2), from `memberLtOk_of_kvCongr` with `memberClOk.lt`.

Axioms: no axiom's statement names `lease.minTTLCfg`, `MemberDir.cfgOk`, the boot forms, `ClusterOk` or
`memberClOk` (grep of every file declaring an axiom); `etc/tcb-report.py` not run (the branch's fingerprints already
move with `KVNames`, pg1). For M6's packet: no axiom's meaning moves through pg4's definitions as far as the grep shows;
`etc/tcb-report.py --check` on this branch will show the whole swap's moves.

S4 (not started; findings for its design, before the ledger entry):
- **`clockTieInv` cannot simply go into `kvInvOff`.** It is `inv clockTieN (clockMirror γk.clk)` over
  `[ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]` and `GooseGlobalGS` (`ClockMirror.lean`); `kvInvOff`
  (`InvRequest.lean`, section `kvGhost`) is over `HeapGS` with no clock instances, and 97 modules name
  `kvInv`/`kvInvOff`. Putting the tie inside threads the clock extension's instances through every server and example
  proof. Options for coordinator-E: (i) keep `clockTieInv` beside `kvInvOff` (a separate persistent fact the lease paths
  take, as the leasetiming workload already does; the dist start allocates the mirror, R2); (ii) a clock-free
  `kvInvOff` conjunct (the mirror's authority under `γk.clk` without the extension's `realTimeLb`, the tie added at the
  lease paths). (i) looks smallest.
- **`promoInvK`/`promiseInvK` are above `InvRequest`** (`LeaseTimeGhost.lean` imports `InvRequest` and
  `lease.LessorTimeTie`; `pevOkK`/`closeOkK` read the lessor's time defs). Into `kvInvOff` they need moving down: a
  new defs module below `InvRequest` importing `lease.LessorTimeTie` (no cycle: the lease package does not import the
  server), the names unchanged (CLAUDE.md "moved down").
- **The `eo` authority's initial state**: `c ↪[eo] none` tokens for the claims not yet committed is a map over all of
  `w64` at the allocation; allocate the authority empty and mint `c ↦ none` at the claim's commit (the plan's [N1]:
  the claim arm mints them), so the allocation is `ghost_map_alloc ∅` for `pr`, `eo`, `gs`, `lp`, `mono_list_own_alloc
  []` for `rg`, then the two invariants at the empty states.

## pg5 (2026-12-10, promise ghost session 5, branch `lease-promise-ghost/2026-12-10`: Perennial pin bump; S4 written, not built)

Done:
- **Perennial pinned at `lean` `4905c17aa`** (`exact-seconds-ceil`; `54af3cceca`): `Duration.Seconds.spec`'s fourth
  conjunct (`0 ≤ d < 2^53`, not whole seconds → `sec < d.Seconds()`) and `ieee754.float64Trunc_ceil_seconds_exact`.
  `etc/goose.py --check` ok (no translation changes). Only `Proof/time/Duration__Seconds_ptr.lean` needed a fix: its
  spec keeps three conjuncts and the proof drops the fourth. Full VM build green (`tmp/pg5/f1.log`, 75695 jobs; the
  usual temporary, uncommitted `sorry` at `lessor__Promote:887`). Recorded in `notes/perennial-changes.md` ("Landed").
  Ruling (b)'s use of it (the lessor's float `MinLeaseTTL` is `mt` at `NewServer`) is not done.

S4 (clock-free part) is written but NOT built. It is not committed: it is in **`tmp/pg5/s4-wip.patch`** (707 lines; `git
apply --check` ok at `54af3cceca`; the ledger entry "2026-12-10 pg5" is in the patch). What it does:
- **`kvInv`, not `kvInvOff`.** The KV invariant that the starts allocate and that the request path reads
  (`isServerReqM_kvInv`) is `kvInv` (`KVAuthModel.lean`), since N3 m5a. `kvInvOff` is the auth-off form, which
  nothing allocates at the live start chain. So the conjunct goes into `kvInv` and `kvInvOff` is unchanged. The plan
  and the brief said `kvInvOff`: say so to coordinator-E.
- A new defs module **`LeaseTimeInv.lean`** (imports `InvRequest`, `lease.LessorTimeTie`; imported by `KVAuthModel`
  and `LeaseTimeGhost`). It holds the definitions moved down from `LeaseTimeGhost.lean` with names and statements
  unchanged: `promiseN`, `promoN`, `promiseUntilK`, `PEv`, `pevOk`, `promiseWitK`, `promoInvK`, `promoRecK`,
  `stampOkK`, `ttlK`, `promiseOkK`, `closeOkK`, `pevOkK`, `promiseInvK` and their instances. It also adds
  `leaseTimeInvK γk := inv promiseN (promiseInvK γk) ∗ inv promoN (promoInvK γk)` and `leaseTimeInvK_alloc` (from
  the empty authorities of `lp`, `lt.pr` and `lt.rg`).
- `kvInv := inv kvMainN … ∗ kvDepInv γk ∗ leaseTimeInvK γk`. `kvInvOn_alloc_boot` takes `leaseTimeInvK γk` as a new
  last premise. Its three callers (`NewServerAlloc` `srvClusterBoot_allocGW`; `NewServerAllocOn` ×2) allocate `lp`,
  `pr` and `rg` fresh (`γk := {γk0 with …, lp := γlp, lt := {γk0.lt with pr, rg}}`), then the invariants.
- The allocations' post `γk.lt = lt` becomes `(γk.lt.D = lt.D ∧ γk.lt.mt = lt.mt)`, in four statements in
  `NewServerAlloc`/`NewServerAllocOn`, in `clusterAllocNC` (`AllocN.lean:277`) and in `clusterStartDCK`
  (`ClusterStartD.lean:504`). `etcdstart.kvLtOk_of_eq` takes that pair, so its callers are unchanged. The proving
  tuples gain one `rfl` (`NewServerAlloc:405`, `NewServerAllocOn:271,599`).
- `kvInvOn_congr` takes `γk.lt = γk'.lt`, with the new definitions added to its unfold list. Its callers were updated
  (`NewServerAlloc`, `NewServerAllocOn`, `etcdstart/Restart.lean:286`).
- Not in S4:
  - the `eo` authority (S6): it goes in `kvMainN`'s body beside the claim arm, because a standalone invariant would
    let anyone mint the promote token. That body has about 42 unfold/destructuring sites.
  - `gs` (S8).
  - Both names stay `0`.

What is left (next session):
1. Apply the patch and run a full VM build. Expected breakages:
   - destructurings of `kvInv` as `⟨#Hinv, #Hdi⟩` that then use `Hdi` as `kvDepInv`: `KVApplyOn:762`,
     `api/v3rpc/ReplyBound:338`, `dist/ServeOffWatchBound:47`, the `KVPropOff` sites if they are `kvInv`;
   - proofs that build `kvInv` by hand (`iunfold kvInv` on the goal);
   - `kvInvOn_congr`'s `simp only` (the `pevOkK` match, `kvClaim`);
   - `leaseTimeInvK_alloc`'s proof (unchecked);
   - possibly `lease.Assumptions`: if `lease.renewTok` takes `[lease.Assumptions]`, `promiseOkK`, and with it `kvInv`,
     would need that instance, and `kvInv`'s section has none. That would be a blocker for putting `promiseInvK` into
     `kvInv`: check `#check @lease.renewTok` first.
2. Commit with the ledger entry, then run `etc/tcb-report.py --check` on the VM (`tmp/pg4/tcb.sh`).
3. R2 (optional, approved): allocate the clock mirror at the dist start; the workload takes it from there.

Axioms whose meaning moves through `kvInv` (premises, so weaker; no text changes): `Serve_dist.wp_proof` (through
`memberUpL`'s `isServerReqM`), `etcd_noRefusal`, `etcd_noOtherRefusal`. `Watch_dist.wp_proof` only if `etcdAddrAt`
reaches `kvInv` (not checked). No clock-reading lease path's precondition changed (the mirror is not added anywhere),
so there is nothing to fpwalk yet.

## pg6 (2026-12-10, promise ghost session 6, branch `lease-promise-ghost/2026-12-10`: S4's clock-free part built; R2)

Done:
- **S4 (clock-free) built and committed** (`28ba5335d9`): pg5's patch (`tmp/pg5/s4-wip.patch`) plus:
  - `lease.Assumptions` was not the problem (`renewTok` takes none). `HeapGS` was: `kvInv`'s section is at
    `GooseGlobalGS`, and `renewTok` (with `lessorPinT`, `epochHalf`/`epochHalfO`, `epochLb`, `epochEnded`, `xhistLb`,
    `xhistAuth`, `sealed`) was declared in `InvLessor.lean`'s `HeapGS` section. They moved to a `defsHF` section of their
    own, as `lessorPinR` already was: the same names and bodies, over `[GooseGlobalGS]`, which every `HeapGS` caller
    supplies (`HeapGS.goose_globalGS`). Nothing else broke from it. `LeaseTimeInv.lean`'s `srv` section is at
    `GooseGlobalGS` too.
  - `KVPropOff:428,553` (`⟨#Hinv, #Hdi, -⟩`); `kvInvOn_alloc` (unused) takes `leaseTimeInvK γk`; `kvInvOn_congr`
    unfolds `kvInv`, then the lease timing's definitions, then the rest (else `realTimeLbK`/`kvLeases`/`promiseOkK`
    inside the new conjunct stayed folded). The other expected breaks were not breaks: `KVApplyOn:762` and
    `ReplyBound:338` destructure `kvInvOff`; `ServeOffWatchBound:47` binds the second conjunct whole and does not use it.
  - The ledger entry "2026-12-10 pg5" records the build notes and coordinator-E's ruling (`kvInv`, `clockTieInv` beside).
- **R2** (the next commit): `leasetiming.clusterStartDC_tie` moved from `examples/etcd/dist/leasetiming/ClusterAllocTie.lean`
  to `examples/etcd/dist/server/ClusterStartClock.lean`, beside `clusterStartDCK`; name, namespace and statement
  unchanged, `Start.lean` imports it there. It already was the dist start's allocation (session 17: `etcd_start`
  allocates the mirror, then `clusterStartDCK` at its clock name, and hands it to `ltNodeShare_alloc` under
  `lmOf d = .revocable`); the workload allocated no mirror of its own. The other starts (`clusterStartDC`) are unchanged.
  Ledger "2026-12-10 pg6". The server's lease paths do not take `clockTieInv` yet (no member share carries it): that is
  S7/S9's, when a clock-reading path needs it (then the member's share, or `srvEnvOk`, gets it from `etcd_start`).
- Full VM builds green (`tmp/pg6/f2.log`, `r2b.log`; the usual temporary, uncommitted `sorry` at `lessor__Promote:887`).

Axioms whose meaning moves (through `kvInv`, a premise: weaker; no text changes): `Serve_dist.wp_proof`, `etcd_noRefusal`,
`etcd_noOtherRefusal`. `Watch_dist.wp_proof`: no, by grep (`/shared/tmp/ps2/f12/fpwalk.py` does not exist): its spec
names `watchClientAt`/`etcdAddrAt`, whose service tables (`etcdSvcW`: `etcdKvSvcW`, `etcdLeaseSvc`, `etcdWatchSvc`,
`etcdSvcOn`; `S2Interim.lean`, `SvcOnDefs.lean`, `client/v3/KVServiceV.lean`) name no `kvInv`. Confirm with
`etc/tcb-report.py --check` (not run).

Next: `etc/tcb-report.py --check` on the VM (`tmp/pg4/tcb.sh`; every fingerprint through `kvInv` moves, no `--update`);
then S5 (the real pins `srvW`/`srvWp`/`srvWg` at `NewLessor`), S6 (`eo` inside `kvMainN`), S8 (`gs`).

## pg7 (2026-12-10, promise ghost session 7, branch `lease-promise-ghost/2026-12-10`: S5 planned, not started; blocked on S6/S8)

No code changed. S5 (the real pins `srvW`/`srvWp`/`srvWg` at `NewLessor`) is planned below; its ledger entry is
"2026-12-10 pg7 (S5, proposed)". It stopped on the brief's STOP rule: every pin needs a fact of S6 or S8, and none can
be carried without a `sorry` as a named conjunct, because the parts that do belong to S5 are themselves new
apply-thread invariants (below).

**Why it is blocked.**
- All three pins (`LeaseTimeGhost.lean:432,461,472`, S1) start with `ε ↪[γk.lt.eo]□ some γl`. `eo` has no authority
  (`KVNames.lt.eo = 0`; S6 puts it in `kvMainN`'s body, minted at the claim's commit and spent in `leasePromote`).
  Today nothing can produce the token, so no use of a real pin can be proved.
- `srvWg`'s stamp `id ↪[γk.lt.gs]□ τ0` is S8's (`gs` unallocated).
- A placeholder (`srvWpPfx`/`srvWgPfx`: the pins without `eo`/`gs`, swapped at S6/S8) would avoid the `sorry` for
  those parts. But the prefix facts left in it are not available either (items 2 and 3 below). So S5 is not a
  one-session step. **Proposal for coordinator-E: do S6 first, or S5 and S6 together.** `leasePromote` is where the
  `eo` token is spent and also where `Promote`'s `Wp` is built.

**The threading plan (who supplies `W` at each lessor call).**
1. **`NewLessor`** (`NewServer.lean:874`, `NewServerR.lean:1003`): the pins become `srvW ρ.rd.kv`, `srvWp ρ.rd.kv`,
   `srvWg ρ.rd.kv`, with the law `srv_wvLaw`. Then `srvWPins γl` becomes `srvWPins γk γl` and `γk` enters `lessorEpoch`,
   `lessorEpochO`, `lessorOk` (its `Promote`/`Demote` triples), `srvLessorEpoch`, `srvLeaseFacts`, `srvLR`, `srvLpFix`,
   `srvEnvOk` and `isServer` (`InvApplier.lean`). This is a parameter ripple of about 15 definitions.
   - Rejected alternative: an existential `γk` in `lessorEpoch`. Agreement of the saved predicates gives only
     `▷ (W ≡ W')`, never `γk = γk'`, and the producers need the `γk` of `kvInv`.
2. **`Grant`** (`LeaseGrant`'s apply, `apply.leLend`, `Chain.lean:2907`):
   - Today `E.LE c` lends `∀ id, Wg γl id ε`. With real pins that is false, because `Wg` holds only of a granted id.
   - `leLend`'s shape changes (apply package, a spec-level definition): it lends `epochEnded γl ε ∨ □ (∀ id,
     E.GrantEv id ε -∗ Wg γl id ε)`, where `E.GrantEv` is a new `AEnv` field that `LeaseGrant`'s arm supplies.
   - The server's `E.GrantEv`: an rlog lower bound of the prefix through the grant entry, `id ∉ kvLeases γk Pc`, and
     the `gs` stamp (S8).
   - `srvLessorEpoch s γk γl c` must carry `epochEnded γl ε ∨ (ε = uint.nat c ∧ ∃ Pc, monoListLbOwn γk.rlog Pc ∗
     ⌜lastIsClaim γk Pc ε⌝)`, which is new. `ApplyLeasePrimary` gives the first arm at a foreign claim
     (`leaseDemote`, r36's `epochEnded`) and the second at its own (`leasePromote`, recording the prefix through
     its claim entry).
3. **`Promote`** (`leasePromote` via `ApplyLeasePrimary`): the approved pre change `□ (∀ id, Wp γl id n)` → `leaseLiveList
   γl L ∗ [∗list] id ∈ L, □ Wp γl id n` (`notes/lease-stage-b.md` §2.1). `leaseLiveList` does not exist yet.
   - **Lessor side:** a fraction of the owner's live-set share (`leaseFrag γl q L`). The owner's half is in
     `leaseOwnW`. `Promote`'s proof (`lessor__Promote.lean:377,889`, where `HWp` is applied to a map key) gets `k ∈ L`
     from `lessorMu`'s half and `HL`.
   - **Server side:** `ApplyLeasePrimary` does not hold the owner's share. It is in the store's owner resource,
     inside apply's `kvRest`/`leasesLive` (`lessorUserW`). The claim arm of `dispatch` (`apply.lpOk`) must lend a
     fraction of it through `ApplyLeasePrimary.spec` → `leasePromote.spec` → `lessorOk`'s `Promote` triple.
   - **`Wp` of each id:**
     - `eo`: S6's spend;
     - the prefix `P` through the claim entry: the applied log's rlog lower bound, with `γk.rlog = γ.raft.log`;
     - `id ∈ kvLeases γk P`: from `L` being the mvcc state's live set (`txn.leasesKnown L (stateAfter log)`) and the
       KV model's equivalence (`kvModel_eqv`);
     - `Nodup`: `kv_grantIds_nodup`.
4. **`Renew`** (`leaseRenewAsPrimary`), **`Revoke`**, **`Demote`**, **`Recover`**: none of their current specs take
   `W`. §2.1's `□ lessorW` forms are not in them. There is nothing for S5. S8's renew mint reads `srvW` from `Renew`'s
   post once `Renew` gains it.
5. **`Expired`** (`revokeExpiredLease`): its post gives `□ lessorWp`/`□ lessorWg` at the pins. S9 reads them.

**Spec changes (planned, none made):**
- `lease.lessor.Promote.spec`'s pre: `□ (∀ id : w64, lessorWp γl id n)` → `leaseLiveList γl L ∗ [∗list] id ∈ L, □
  lessorWp γl id n` (approved, #84 7584980576).
- `lessorOk`'s `Promote` triple, `leasePromote.spec` and `ApplyLeasePrimary.spec`: the live-list fraction, given back.
- `apply.leLend`: `Wg` under the grant's evidence.
- `srvLessorEpoch`: the epoch is ended or primary at the claim, with its prefix.

**Axioms whose meaning will move (none yet):**
- No axiom's text names `lessorOk`, `lessorEpoch`, `srvLessorEpoch`, `srvLpFix`, `isApplyLessor`, `leLend`,
  `NewLessor`, `leasePromote`, `ApplyLeasePrimary` or `lessor.Promote`. This is from a grep of the 329 files that
  declare an axiom; the only hit, `ServeDistR.lean`, is a draft definition, not an axiom.
- Through `isServer`/`srvEnvOk`/`srvLpFix`, S5 will move, as premises, the axioms that reach the server's
  environment: expected to be `Serve_dist.wp_proof`, `etcd_noRefusal` and `etcd_noOtherRefusal` (pg6's set). Confirm
  with `etc/tcb-report.py --check`. `/shared/tmp/ps2/f12/fpwalk.py` does not exist.

## pg8 (2026-12-10, promise ghost session 8, branch `lease-promise-ghost/2026-12-10`: S6 steps 6a and 6b built)

Rulings applied: coordinator-E #84 7588335097 (S6-a … S6-e; §3's texts approved with a ledger entry first). Ledger
"2026-12-10 pg8 (S6 of the promise ghost, with S5)" records `kvInv`'s body change.

Names checked before the first edit:
- `lessorTimePins γl W Wp Wg` (`InvLessor.lean:998`): the binder order the design assumed (`srvW γk γl ids ε`,
  `srvWp/srvWg γk γl id ε`).
- `IRRModel.leasePrimary : Option w64`: as assumed.
- **`kv_grantIds_nodup` (`InvRequest.lean:2009`) takes `kvInvOff`, not `kvInv`.** 5c needs a `kvInv` version (the same
  proof over `kvGrantDepM`'s `kvGrantIds`). That is a new lemma, not a statement change.

Done:
- **6a** (`4703197cc0`, built: the module): `LeaseTimeNames.sp` (defaulted); in `LeaseTimeInv.lean` `claimEntry`,
  `claimsOfFrom`, `claimsOf` (with `claims_snoc_ind`, `claimsOf_snoc`, `claimsOf_nil`, `mem_claimEntry`,
  `kvClaim_snoc_moved`, `claimsOf_bounds`, `claimEntry_fresh`, `claimsOf_nodup`), `promoTok`, `eoSpent`, `eoSlot`,
  `eoInvK` (the authority clause is `O.lookup c ≠ none ↔ c ∈ (claimsOf γk L).map (·.1)`, not `dom`), `spRight`, `spRow`.
- **6b** (built: full VM build green, `tmp/pg8/f6.log`): `kvInv`'s body ends `… ∗ kvGrantDepM γk L ∗ eoInvK γk L`. Lemmas:
  `claimEntry_cases`, `eoInvK_snoc` (a claim entry's commit mints its `promoTok`), `eoInvK_snocK` (at `kvLogSmall`),
  `eoInvK_init`, `claimsOf_noNormal`, `claimsOf_congr`. `kvInvOn_alloc_boot` takes the authorities of `eo` (empty) and
  `sp` (`{S}` implicit). Its three callers (`NewServerAlloc`, `NewServerAllocOn` ×2) allocate both empty. `kvInvOn_alloc`
  takes `eoInvK γk []`. `kvInvOn_congr` rewrites with `claimsOf_congr`. `SrvLink`'s `leaseTimeNames_countable` has
  7 fields. The body's destructurings take `Heo` (`tmp/pg8/body.py`, `body2.py`: `ProposeOn`, `ImageLeasesOn`,
  `KVPropOff`, `RestOn`). The commits mint with `eoInvK_snocK … Hok.2.2.2.2.2.2.2.1`. The other read-only sites bind
  `HG` to both conjuncts and close unchanged.

Left (in order, `notes/lease-promise-ghost-s6.md` §5):
- 6b's rows: `etc/tcb-report.py --check` (`tmp/pg8/tcb.sh`; not
  run), and the five `kvInv` rows' classification (`tmp/pg-kvinv-rows.md`).
- 6c: `spRight` in `srvReqIds`'s sealed body. The `sp` allocation becomes `{mid ↦ none | mid}` over every slot of the
  deployment (S6-c: each member, a conf-change member included, takes its right at its own boot). The rights travel to
  `srvReqIds_intro`'s five dist producers (`CompFirst:611`, `SlotRealize:530,635`, `CompImgPieces:157`,
  `MemberCrashBoot:649,1078`). The restart producers need `lm ≠ revocable` in hand to discharge the wand vacuously:
  check that they have it. The registration (`spRight → spRow`) waits for 5c, since only `srvLessorEpoch` holds the row.
- 5a, 5b, 5c+6d, 5d, 5e: not started.
- Temporary, uncommitted: the `sorry` at `lessor__Promote.lean:887` (`tmp/pg8/sorry.sh on|off`; `tmp/pg8/commit.sh`
  reverts it before committing).

## pg9 (2026-12-10, promise ghost session 9, branch `lease-promise-ghost/2026-12-10`: 6b's rows classified; 6c's sealed half built; the right's carrier open)

- **6b's rows** (`tmp/pg-kvinv-rows.md`; the TCB check at `91ed328124`, `tmp/pg8/tcb-h91.log`, no `--update`):
  - `etcd_noRefusal` and `etcd_noOtherRefusal` are entailments that consume `isServerReqM` and conclude only a pure
    fact, so they only read the new body.
  - `Serve_dist`, `NewPeerHandler_dist` and the promote handler's `wp_proofRaft` are triples that keep the invariant,
    so they claim more. That holds of Go: their paths add no `LeasePrimary` entry (the fork builds one only in
    `claimLeasePrimary`, from `leasePrimaryLoop`, which `Start` runs), so `claimEntry = []` and `claimsOf` and both
    authorities are framed. They spend no token (the apply thread does) and register no spender (`NewServer` does).
    Conf changes are not normal entries.
  - The other 67 CHANGED rows are the same set as the swap2 line's run (`tmp/s4l-s32-tcb.log`): inherited, moved
    again by S3/ruling (a)/the pin/S4/6b. `pbTxn*_reg` moved on this branch (likely the pin).
  - The NEW `sorry` `lessor.Promote` is the temporary one.
- **6c, built** (commit below):
  - `srvReqIds`'s sealed body ends `∗ (⌜ρ.rd.kv.lm = .revocable⌝ -∗ spRight ρ.rd.kv id)` (S6-b (i)).
  - `srvReqIds_intro` takes the right; `srvReqIds_intro_nr` takes `ρ.rd.kv.lm ≠ .revocable`; `srvReqIds_elim` drops
    it (5c will register it instead).
  - The six producers (`CompFirst`, `SlotRealize` ×2, `CompImgPieces`, `MemberCrashBoot` ×2, the restart ones
    included) give it vacuously. They all run at `memberClOk`'s lease mode `.none`, through `memberNmOk`'s `kvCongr`
    (`memberClOk.lm_ne`, `MemberBoot.lean`). So the restart producers do have the fact, in a stronger form: no crash
    deployment is revocable.
  - There are no etcdstart or in-process producers of `srvReqIds`. Its only consumer is `NewServer.specCase`'s pre,
    and only the crash deployments call that.
  - No spec text changed. The `sp` allocations stay empty.
- **Open, needs a ruling before 5c: the right has no carrier to a revocable deployment.**
  - The revocable deployments start through `NewServer.specGAtA`:
    - dist's no-crash start: `server/AdequacyMember.lean:144`, `NewServer_dist.wp_proof wp_NewServerGAtA`;
    - `StartAuth`'s `authLease`, which is the same path;
    - etcdstart, through `specG` (`newServerMode.lean`).
  - Those pres take the request-id pieces unsealed (`Hidc` … `Hwtok`), not `srvReqIds`. So S6-b (i) delivers the right
    to no revocable member, and the fresh arm that registers it (5c, in the proof of `specGAtA`,
    `NewServer.lean:3335`) cannot get it.
  - No conjunct of `specGAtA`'s pre is a sealed predicate over both `ρ.rd.kv` and `id` whose body could carry it.
  - Options:
    - (ii) a new conjunct `"Hsp" ∷ (⌜ρ.rd.kv.lm = .revocable⌝ -∗ spRight ρ.rd.kv id)` in `specGAtA`, `specGAt` and
      `specG` (Spec texts, d4's file), with `NewServer_dist.spec` and the start producers passing it;
    - fold the pieces of `specGAtA` into `srvReqIds` (the nsspec direction: d4's phase 2);
    - key the spender's right by something the pre already owns exclusively per member (e.g. `idShare ρ.ids`'s
      prefix: distinct low 16 bits per member), a redesign of §1.3.
  - With the carrier ruled, the allocation becomes `{mid ↦ none | mid}` over the deployment's slots, and the dist start
    passes the rights.
- Left after the ruling: the carrier and the allocations (the rest of 6c); then 5a, 5b, 5c+6d, 5d, 5e.
- Temporary, uncommitted: the `sorry` at `lessor__Promote.lean:887` (`tmp/pg8/sorry.sh`). It is left OFF in the tree.

## pg10 (2026-12-10, promise ghost session 10, branch `lease-promise-ghost/2026-12-10`: S6-b option (3) checked, not available)

- **The re-ruling** (coordinator-E #90 7589764435): try (3) first. Key the spender right by a resource that every
  `NewServer` form already takes exclusively per member, and mint the row in `NewServer`'s proof. Fall back to (1).
- **What (3) needs.** A resource `T(mid)` that is:
  - (P) present in every form's pre;
  - (X) exclusive per member id **across instances**: a second `NewServer` for `mid` cannot get another;
  - (D) spare: the registration can deposit `T(mid)`, or a witness `W` with `T ∗ W ⊢ False`, into `eoInvK`, because
    the registration's freshness (`mid ∉ dom S`) comes only from such a deposit.
- **The check** (details and file:line in the session's `tmp/pg10-s6b.md`):
  - **`idShare ρ.ids`** has (P) in all five forms (`specCase` through `srvReqIds`'s `idMember`), and its prefix is
    tied to the id (`ρ.ids.pfx = idPfxOf (W16 (uint.Z id))`). But it fails (X):
    - it is the **incarnation key**'s entry `(pfx, inc) ↪[cnt] ([], none)` (`idutil/Defs.lean:704`);
    - `idIncarnation_alloc` (`:1069`) mints a fresh one for any prefix from the **persistent** `idClusterInv`
      (`memberRestartFacts_alloc` builds a whole boot from persistent facts; the crash paths use it);
    - no form pins `ρ.ids.inc = 0`.
    - Keyed by `(pfx, inc)`, the registry gives one spender per incarnation, not per member. Keyed by `(pfx, 0)`, it
      leaves the `inc ≠ 0` instances without a row.
    - It fails (D) too: `NewGenerator` takes it whole into `inv idN`, and two `idGen`s of one key cannot be opened
      together.
  - **`nodeVacant γ.cl id`**: exclusive only at a time. `node.Stop` gives it back (`node__Stop.lean:29`), and
    `StartNode` takes it.
  - **`raftState γ.cl id RaftState.init`**: once per id (`cluster_alloc`/`joinAuth_join`), but the raft loop keeps
    it (`readyEnter`), so it is not spare.
  - **The snapshot directory's `ghostMapAuth γd 1 ∅`** (`γ.snapLoc id = some γd`): exclusive at a time; the
    snapshotter takes it.
  - The other pieces (`Hcok`, `Hrev`, `Hrd`, `Hlw`, `Hkvs`, `Hlslot`, `Hγa`) are over names the caller chooses fresh,
    so they are not per id.
- **Answer: no form has it**:
  - `specGAtA`, `specGAt`, `specG`, `NewServer_dist`: none;
  - `specCase`: none, through `srvReqIds` and `srvMemberDir`.
  - Option (1) (a pre conjunct carrying `spRight`, with d4's "Landing 1" and a ledger entry) is the way, after d4's
    OK on the files.
- `dee31dbff1` (`srvReqIds` carries the right) is kept: it stays `specCase`'s carrier under (1).
- Nothing built or changed in Lean this session. The `sorry` at `lessor__Promote.lean:887` is OFF.

## pg11 (2026-12-10, promise ghost session 11, branch `lease-promise-ghost/2026-12-10`: S6-b option (1): walk, ledger, the rights minted)

- **The ruling.** S6-b option (1), approved by coordinator-E as the fallback and OKed by etcd-grove-d4 (#84 7589956416):
  `NewServer.specG`, `specGAt`, `specGAtA` and `etcd_dist.NewServer.specG_dist` each gain the pre conjunct
  `⌜ρ.rd.kv.lm = .revocable⌝ -∗ spRight ρ.rd.kv id`. `specCase` already has it (`srvReqIds`, `dee31dbff1`).
- **The walk** (`tmp/pg11-rows.md`): `etc/fpwalk.py` as landed on `lean` (`677ca3cf49`; the branch
  `tools-fpwalk/2026-12-10` is merged and gone), over the VM's `tcb.json` of `91ed328124` (copied to `tmp/pg11/tcb.json`).
  None of the four forms, `specCase`, `srvReqIds` or `spRight` is in any axiom's deep fingerprint (0 of 319; `kvInv`
  reaches 24, so the walk sees the server's definitions). No axiom's text or meaning moves. Polarity: the forms require
  more, so they claim less; they are proved specs.
- **Ledger:** "2026-12-10 pg11 (S6-b option (1))", written before any form's text changes.
- **Built (`pg11-b2.log`: `NewServerAlloc`, `NewServerAllocOn`, `etcdstart.AllocN`, 10037 jobs, green):** `spRights_alloc` (`LeaseTimeInv.lean`: one `spRight γk id` per member of a
  duplicate-free list, from the `sp` authority with none of them in it). The two root allocations,
  `srvClusterBoot_allocGW` (`NewServerAlloc.lean`) and `srvClusterBootOn_allocG` (`NewServerAllocOn.lean`), mint the
  rights for `ps` with the cluster's names and return `[∗list] id ∈ ps, spRight γk id` as their last post conjunct.
  `srvClusterBoot_allocG` and `srvClusterBoot_alloc` drop it (statements unchanged). `etcdstart.clusterAllocNC`
  (`AllocN.lean`) binds it as `Hspr` in both arms and does not return it yet. Every allocation of the live start chain
  (etcdstart and dist, through `clusterAllocNC`) goes through these two roots.
- **Not done (next session, in order):**
  1. `clusterAllocNC`'s post returns `[∗list] id ∈ ids, spRight γk id` (perm from `ps`, as `Hms`/`Hwns`). Its callers:
     `AllocN.lean:414,684` (`clusterAllocN`, `allocNW`), `dist/server/ClusterStartD.lean:536` (`clusterStartDCK`),
     `dist/ClusterStart.lean`, `dist/putget/TopLevelRobustness.lean`.
  2. The carrier to the forms' callers. In etcdstart: `memberBoot`'s body (`Defs.lean:310`, defs) gains the wand, and
     `memberBoot_of_sliceK`/`_slice`/`memberBoots_of`/`memberBoot_ofK`/`_of` take the right (or the wand) as a premise.
     `memberBootOn` likewise for the auth-on starts. In dist: the member's machine share (the slice lists in
     `StartOneSlice`, `MainLogger`, `putgetk/Member`), or `ClusterOk`, carries the per-machine right.
  3. The four forms' text (`Spec/.../etcdserver/NewServer.lean`: `specG`, `specGAt`, `specGAtA`; `Spec/.../dist/
     NewServerDist.lean`: `specG_dist`), and their proofs:
     - `NewServer.lean`: `wp_proofG` → `wp_proofGAt` → `wp_proofGAtA` pass `Hsp`; `wp_proofGAtA` drops it until 5c.
     - `NewServerOneProof.wp_proof_fresh`: `srvReqIds_elim` must return the right (today it drops it).
     - `NewServerDist.wp_proof` passes it from the dist pre to `hNS`.
     - The callers: `etcdstart/newServerMode.lean` (×3, from `memberBoot`; its restart arm has `hlmr : lm ≠ .revocable`),
       `etcdstart/StartMemberAuth.lean`, `auth/startServer.lean`, `auth3/startMember.lean`, and `NewServer_dist`'s users
       (`dist/server/MainLogger`, `dist/crash/MemberCrashBoot` (vacuous: `memberClOk.lm_ne`), `dist/BootDist`,
       `dist/MemberLessor`).
  4. Then the registration (pg9: the row minted from the right in `wp_proofGAtA`'s fresh arm) and S5 per §5: 5a, 5b,
     5c (`srvLessorEpoch` with the spender row; `kv_grantIds_nodup` for `kvInv`), 5d, 5e.
- The `sorry` at `lessor__Promote.lean:887` is OFF in the tree (`tmp/pg8/sorry.sh`).

## pg12 (2026-12-10, promise ghost session 12, branch `lease-promise-ghost/2026-12-10`: `clusterAllocNC` returns the rights; step 2's map)

- **Built and committed (step 1 of pg11's "Not done"):** `etcdstart.clusterAllocNC` (`AllocN.lean`) returns
  `[∗list] id ∈ ids, spRight γk id` (perm from `ps`) between the members' slices and the client's `etcdKV`.
  Callers: `clusterAllocN` drops it (statement unchanged); `allocNW` binds it as `Hspr` (unused yet);
  `dist/server/ClusterStartD.lean` (`clusterStartDCK`) binds it as `Hspr` (unused yet); `dist/ClusterStart.lean` and the
  proof file `dist/putget/TopLevelRobustness.lean` drop it. No statement under `Spec/` changed.
- **Step 2 (the carrier), tried and set aside uncommitted; the edits are scripts** (`tmp/pg12/e2a.py` in the job directory, `e2b.py`,
  `e2c.py`, each a checked string replacement on the committed files):
  - `e2a`: `memberBoot` and `memberBootOn` (`etcdstart/Defs.lean`) gain `(⌜ρ.rd.kv.lm = .revocable⌝ -∗ spRight ρ.rd.kv id)`,
    right after `⌜¬ clusterNoSnap γ.cl⌝` (memberBoot) / the pure block (memberBootOn).
  - `e2b`: the destructors' patterns gain `Hsp` at that spot: `newServerMode` ×3, `StartMemberAuth`, `Restart`
    (`memberBoot_restartFacts` refolds with `iframe`), `dist/server/MainLogger` ×2, `crash/robust/SlotRealize`, `CompFirst`.
    The ones that destruct only `⟨%Hp, H⟩` and refold (`cluster3/StartCluster` ×3, `StartMember`, `leaseN/Main`,
    `k8s/etcd3/StartLemmas`, `AllocNOn.memberBootsOn_lm`) need no change.
  - `e2c`: `memberBoot_ofK` and `memberBoot_of` (`Alloc3.lean`) take a last premise `(⌜lm = .revocable⌝ -∗ spRight γk id)`;
    `memberBoot_ofK` turns it into the member's (`spRight ρ.rd.kv id = spRight γk id` by `kvCongr`'s last conjunct `lt`;
    `ρ.rd.kv.lm = γk.lm` by `hklg'`) and frames it.
- **What step 2 still needs (inventory, by producer):**
  - the root allocations that drop the rights: `srvClusterBoot_alloc` (`NewServerAlloc.lean:528`, through `allocGW`:
    its pattern's last `-` becomes `Hspr`, framed) and `srvClusterBootOn_alloc` (`NewServerAllocOn.lean:58`, its own proof:
    mint with `spRights_alloc` as `srvClusterBootOn_allocG` does at `:568`). Their callers: `etcdstart/Alloc.lean:71`
    (`alloc1W`, leaseexpiry's revocable member, a direct `iunfold memberBoot` producer), `Alloc3.lean:320` (`alloc3Http`:
    perm the rights to `[id₁,id₂,id₃]`, pass one wand per `memberBoot_of`), `Alloc3On.lean:292`, `AllocNOn.lean:167`
    (authlease's revocable `allocNOnM` → `memberBootsOn_ofM` → `memberBootOn_ofM(C)`), `auth/MainAlloc.lean:60`,
    `etcdserver/Results.lean:2179` (drop).
  - `memberBootOn_ofMC`/`_ofM`/`_of` (`Alloc3On.lean`): as `memberBoot_ofK`.
  - `memberBoot_of_sliceK`/`_slice`/`memberBootOn_of_slice` (`AllocN.lean:478-590`): the wand premise, passed through;
    `memberBoots_of` takes `[∗list] id ∈ L, spRight γk id` and makes each wand; `allocNW` passes `Hspr`.
  - the crash first starts at `.none` (`crash/MemberBootHolds.lean:54`, `robust/SlotRealize.lean:448`,
    `robust/CompFirst.lean:593`): a vacuous wand (`iintro %h; cases h`), built before the `imod`.
  - dist's carrier: `memberSliceOf` (`dist/ClusterStart.lean:123`, an abbrev) gains `∗ spRight c.γk id`; producers
    `memberSlices_of` (`:219`, zip with the rights) and `ClusterStartD` (`Hspr`); consumers `StartOneSlice:101`,
    `server/MainLogger:187`, `putgetk/Member:351` (pass it to `memberBoot_of_slice`), and the crash unfoldings
    (`MemberFirstShare:147`, `robust/CompFirst:513`, `simp only [… memberSliceOf]`: drop it).
  - Other producers of `memberBoot`'s text: `Restart`'s restart-alloc section (check), `leaseN/Main:105` and
    `k8s/etcd3/StartLemmas:95` refold whole (no change).
- Then step 3 (the forms' text and proofs, pg11's list) and step 4 unchanged.
- The `sorry` at `lessor__Promote.lean:887` is OFF in the tree.

## pg13 (2026-12-10, promise ghost session 13, branch `lease-promise-ghost/2026-12-10`: step 2, the carrier, built)

- **Built and committed (pg11's step 2):** every member's `spRight γk id` goes from the cluster allocation to the
  `NewServer` forms' callers. The full affected cone (`etc/importers.py --git HEAD --leaves`, 70 library targets,
  36355 jobs, `tmp/pg12/c3.log` in the job directory) builds on the VM, with the usual temporary, uncommitted
  `sorry` at `lessor__Promote.lean:887` (OFF in the tree). No `Spec/` file, `Link` hypothesis or axiom changed.
  - `memberBoot`, `memberBootOn` (`etcdstart/Defs.lean`) hold `(⌜ρ.rd.kv.lm = .revocable⌝ -∗ spRight ρ.rd.kv id)`
    (pg12's `e2a`); new lemmas there: `spRight_of_kvCongr`, `spWand_congr`, `spWand_intro`, `spWand_of_ne`, `spWand_vac`.
  - The roots: `srvClusterBoot_alloc` (`NewServerAlloc.lean`) returns the rights from `srvClusterBoot_allocGW`;
    `srvClusterBootOn_alloc` (`NewServerAllocOn.lean`) mints them (`spRights_alloc`) and returns them.
    `etcdserver/Results.lean`'s restatement drops them (statement unchanged).
  - The producers take the wand `(⌜lm = .revocable⌝ -∗ spRight γk id)`: `memberBoot_ofK`/`_of` (`Alloc3.lean`),
    `memberBootOn_ofMC`/`_ofM` (`Alloc3On.lean`; `memberBootOn_of` at `.none` gives it vacuously),
    `memberBoot_of_sliceK`/`_slice`, `memberBootOn_of_slice` (`AllocN.lean`); the lists `memberBoots_of`,
    `memberBootsOn_ofM` take `[∗list] id ∈ L, spRight γk id`. Passed by `alloc1W` (leaseexpiry), `alloc3Http`,
    `allocNW`, `allocNOnM` (authlease); `auth/MainAlloc` and `alloc3OnHttp` (mode `.none`) vacuously.
  - The crash first starts at `.none` (`MemberBootHolds`, `robust/SlotRealize`, `robust/CompFirst`): `spWand_vac`.
  - dist: `memberSliceOf` (`dist/ClusterStart.lean`) is `memberSlice … ∗ spRight c.γk id`; producers
    `memberSlices_of` (takes the rights), `etcdClusterStart`, `clusterStartDCK` (`ClusterStartD`),
    `putget/TopLevelRobustness`'s proof (keeps the right); consumers `StartOneSlice`, `server/MainLogger` (×2),
    `putgetk/Member` pass it to the slice producer; the crash shares (`MemberFirstShare`, `robust/CompFirst`) drop it.
  - The destructurings name it `Hsp` (unused until step 3): `newServerMode` ×3, `StartMemberAuth`, `Restart`,
    `auth/startServer`, `auth3/startMember`, `dist/server/MainLogger` ×2, `crash/MemberCrashBoot`,
    `crash/robust/SlotRealize`, `CompFirst`.
- **Next:** step 3 (pg11's list: the four forms' text `specG`, `specGAt`, `specGAtA`, `specG_dist` with the pre
  conjunct, their proofs, and their callers passing `Hsp`), then step 4.
- The `sorry` at `lessor__Promote.lean:887` is OFF in the tree.

## pg14 (2026-12-10, promise ghost session 14, branch `lease-promise-ghost/2026-12-10`: step 3, the forms' text; step 4, the registration)

- **Step 3, built and committed (`ad643e6cd8`):** `NewServer.specG`, `specGAt`, `specGAtA`
  (`Spec/.../etcdserver/NewServer.lean`) and `etcd_dist.NewServer.specG_dist` (`Spec/.../dist/NewServerDist.lean`)
  take `"Hsp" ∷ (⌜ρ.rd.kv.lm = .revocable⌝ -∗ spRight ρ.rd.kv id)` right after `"Hwtok"` (ledger "2026-12-10 pg11",
  status line updated). `NewServer.wp_proofGAtA_keeps` (a proof-file statement) takes it too; `wp_proofGAtA`,
  `wp_proofGAt`, `wp_proofG` pass it inside the whole pre (no edit). `srvReqIds_elim` (`InvReqIds.lean`) returns the
  right as its last conjunct: `NewServer.wp_proof_fresh` keeps it as `Hsp` (framed into `hF`), `wp_proof_stopped`
  drops it. The callers pass `Hsp` in their frame lists: etcdstart `newServerMode` (×3), `StartMemberAuth`,
  `auth/startServer`, `auth3/startMember`, dist `server/MainLogger` (×2), `NewServer_dist.wp_proof`. Affected cone (70
  targets, 36355 jobs, `tmp/pg14/c2.log` in the job directory) green on the VM. No `TopLevelRobustness` statement,
  `Link` hypothesis or axiom text changed (the `Link`s and `Results.lean` name the forms by name only).
- **Step 4, the registration** (see the commit after `ad643e6cd8`): `eoInvK_register` (`LeaseTimeInv.lean`: at
  `lm = .revocable`, `eoInvK γk L ∗ spRight γk mid ⊢ |==> ∃ γa, eoInvK γk L ∗ spRow γk mid γa 0`: a fresh
  `mono_nat` at `0`, `sp`'s entry `none → some γa`, persisted), `kvInv_spRegister` and its guarded form
  `kvInv_spRegisterW` (`KVAuthModel.lean`, `↑kvN ⊆ E`: inside `kvMainN`; the wand `Hsp` to the wand
  `⌜lm = .revocable⌝ -∗ ∃ γa, spRow γk mid γa 0`). `NewServer.wp_proofGAtA_keeps` registers right after
  `iNamed Hpre`, holding the row as `Hspw` (unused until 5c puts it in `srvLessorEpoch`). Since the server's every fresh
  start goes through `wp_proofGAtA_keeps` (`specGAt`/`specG` and `specCase`'s fresh arm derive from it), this is the
  only registration site. The restart (`NewServerR`) needs none: `lm ≠ .revocable` there (§0).
- **Not done: S5 (5a-5e), in §5's order.** 5a (the `γk` threading, §3.6) is a parameter ripple; by grep of
  `lessorEpoch|lessorOk|srvLessorEpoch|srvLpFix|srvEnvOk|srvLpCtx|srvLeaseFacts|srvLR|srvWPins` the sites are:
  `InvApplier` 43, `NewServer` 26, `NewServerR` 24, `LessorOk` 17, `SnapApplyWalk` 13, `EtcdServer__NewUberApplier` 10,
  `ClusterVerApp` 9, `EtcdServer__ApplyLeasePrimary` 8, `LrLend` 7, `EtcdServer__run` 6, `SnapApplyPost`/`SnapApplyOpts`/
  `EtcdServer__leasePromote`/`EtcdServer__applyEntryNormal` 4 each, `apply/Chain`, `SnapApplyIsServer`,
  `EtcdServer__leaseDemote` 3 each, `apply/InvUber`, `InvBuild`, `FieldsOn` 2 each, and one each in `SnapSendBranch`,
  `MemberDir`, `LeasePrimaryOps`, `InvLeasePrimary`, `InvGoAttach`, `EtcdServer__loadLeaseClaim` (all under
  `Proof/go_etcd_io/etcd/server/v3/etcdserver/`), plus the Spec texts §3.6 lists.
- The `sorry` at `lessor__Promote.lean:887` is OFF in the tree.

## pg15 (2026-12-10, promise ghost session 15: S5 step 5a, the `γk` threading; green in pg16)

- (pg16) The WIP commit `b3ad4f8f24` built green unchanged: the same 100-leaf cone, 37003 jobs, with the temporary
  `sorry` (`tmp/pg15/c3.log` in the job directory). Fast-forwarded to `lease-promise-ghost/2026-12-10`.

- **On the WIP branch `lease-promise-ghost-5a-wip/2026-12-10`** (not on `lease-promise-ghost/2026-12-10`): 5a per
  §3.6, ledger "2026-12-10 pg15". `srvWPins`, `lessorEpoch`, `lessorEpochO`, `lessorOk`, `srvLeaseFacts`, `srvLR`,
  `srvLessorEpoch`, `srvLpFix`, `srvEnvOk`, `srvLpCtx` (`InvApplier.lean`) take `(γk : KVNames)` (after `s` if any, else
  first), bodies unchanged (pins still trivial). `srvFieldsBuilt`/`srvFieldsBuiltNA` (`InvStart`, `InvBuild`): `au :
  Bool` becomes `γk : KVNames` (read `γk.au`); callers pass `γr.kv`. `srvFieldsAt`/`srvFieldsAtM` instantiate at `ρ.kv`,
  so `isServer`, `isServerM` and the `NewServer` forms keep their text. Theorems: `srvWPins_wg`, `srvWPins_wp`,
  `srvLessorEpoch_intro`, `srvLeLend`, `lessorOk_of_lessorInv` (and `Results.lessor_server_contract`) take `γk`
  explicitly; `srvLpFix.*`, `srvEnvOk_nxT`, `srvLrOwn_lend_core`, `ClusterVerApp`'s lemmas implicitly; `srv_lpOk`
  explicitly. Spec texts: `leasePromote`, `leaseDemote`, `loadLeaseClaim`, `ApplyLeasePrimary` gain a `(γk : KVNames)`
  binder after `s`; `NewUberApplier`'s wand gains `∀ γk` (after `Ch`; `SnapApplyDefs`/`SnapApplyWalk`'s copies as
  `γk1`); `revokeExpiredLease` uses `ρ.kv`. NewServer(R)'s environment literals use `ρ.rd.kv`.
- **Build:** the affected cone (100 leaves of `etc/importers.py`'s `--leaves` against HEAD, the `notes.*` leaf dropped;
  `tmp/pg15/c2.log` in the job directory) failed at one place only, `EtcdServer__start.lean:492` (`iframe` of `lessorOk
  γr.kv …` against `({ρ with wait := γw}).kv`); fixed in the WIP commit (the `hau` rewrite became `hk : (…).kv = γr.kv`),
  **unbuilt**, and the modules downstream of `EtcdServer__start` were not built. Next: rebuild the cone
  (`tmp/pg15/b.sh LOG`, sorry on/off inside), fix what remains, then fast-forward `lease-promise-ghost/2026-12-10` to it.
- **Left:** 5b-5e untouched (`leaseLiveList`, `Promote.spec`'s live-list pre, `srvLessorEpoch`'s new form with `Hspw`,
  `leasePromote.spec`/`ApplyLeasePrimary.spec` §3.2/§3.4, `srvWPins`' real pins, `AEnv.GrantEv`/`leLend`,
  `kv_grantIds_nodup`). Note for 5b: `lessorOk`'s `Promote` triple needs the live list once `Promote.spec` does, so 5b
  already reaches `leasePromote.spec` and its callers (the §3.2 live-list part); plan 5b and 5c together.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed. The `sorry` at `lessor__Promote.lean:887`
  is OFF in the tree.

## pg16 (2026-12-10, promise ghost session 16: 5a green; S5 step 5b, the live list, threaded from `dispatch`)

- **5a green.** The pg15 WIP commit `b3ad4f8f24` built green unchanged (the 100-leaf cone, 37003 jobs; `tmp/pg15/c3.log`
  in the job directory). Note commit `da2a6213fb`; `lease-promise-ghost/2026-12-10` fast-forwarded to it, the WIP branch
  deleted (local and remote).
- **5b, the live list** (ledger "2026-12-10 pg16"; §3.3, and §3.2/§3.4's live-list parts):
  - `lease.leaseLiveList γl q L := leaseFrag γl q L` (`InvLessor.lean`), with `leaseLiveList_agree` (keeps both).
  - `lease.lessor.Promote.spec`: `∀ … q L`; pre `□ (∀ id, lessorWp γl id n)` → `leaseLiveList γl q L ∗ ([∗list] id ∈ L,
    □ lessorWp γl id n)`; post gives the share back. Its proof agrees the share with `lessorMu`'s `leaseFrag` and gets
    `Wp` of a map key from `HL` (`id ∈ L ↔ M.lookup id` is some).
  - `lessorOk`'s `Promote` triple, `EtcdServer.leasePromote.spec`, `EtcdServer.ApplyLeasePrimary.spec` (at
    `mvcc.api.mvccLeases E.γ`), `apply.lpOk`'s `ApplyLeasePrimary` triple: `∀ q L`, the share lent and given back.
    `lessorOk_of_lessorInv` builds the list's `Wp` from the trivial pins (`srvWPins_wpL`). `dispatch`'s `LeasePrimary`
    arm lends the owner's half out of `leasesLive` (`apply.leasesLive_liveList`); `srv_lpOk` passes it.
  - Build: the affected cone (231 leaves of `etc/importers.py --git HEAD --leaves`, 7461 modules, 42803 jobs, green; `tmp/pg16-c1.log` in the
    job directory), with the temporary `sorry`.
- **Left:** 5c (+6d): `srvLessorEpoch`'s new form (ended or primary at the claim with its prefix; the spender row
  `Hspw`), `leasePromote.spec`/`ApplyLeasePrimary.spec`'s other §3.2/§3.4 conjuncts (`kvInv`, `Pc`, `lastIsClaim`,
  `claimsOf`, the inclusion `∀ id ∈ L, id ∈ (kvLeases γk Pc).ids`, the spender row in and out, the `eo` entry), the
  spend in `leasePromote`, `lpOk`/`dispatch`'s `Pc` (rlog lower bound of the applied prefix) and the inclusion (from
  `txn.leasesKnown` and `kvModel_eqv`), `kv_grantIds_nodup`. Then 5d (real pins), 5e (`GrantEv`, `leLend`; S6-e's grant
  arm a named hypothesis on this branch only).
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed (no axiom file names `lessorOk`, `lpOk`,
  `leasePromote`, `ApplyLeasePrimary`). The `sorry` at `lessor__Promote.lean:887` (now `:895`) is OFF in the tree.

## pg17 (2026-12-10, promise ghost session 17: 5c+6d, the spend's ghost core; stopped at the apply package)

- **Built and pushed (`242b6eb205`), defs tier, no spec text changed:**
  - `LeaseTimeInv.lean`: `claimsOfFrom_append`, `claimsOf_prefix` (a prefix's claims are a prefix of the log's) and
    `eoInvK_spend` (at `lm = .revocable`, `(c, mid, j) ∈ claimsOf γk L` and `f < c`: `eoInvK γk L ∗ spRow γk mid γa f ⊢
    |==> (eoInvK γk L ∗ spRow γk mid γa c ∗ c ↪[γk.lt.eo]□ some γl)`; a spent slot is refuted by its `eoSpent` record:
    the `sp` entries agree, so `monoNatLbOwn γa c` against the row's authority at `f < c`).
  - `KVAuthModel.lean`: `kvInv_spend` (the same inside `kvMainN`, from `monoListLbOwn γk.rlog Pc` and `(c, mid, j) ∈
    claimsOf γk Pc`, `↑kvN ⊆ E`): what `leasePromote`'s proof will call before `Promote`; and `kvInv_grantIds_nodup`
    (`(logRevGrantIds γk.lm P).Nodup` from `kvInv` and a lower bound of the raft log; `kv_grantIds_nodup`'s at `kvInv`).
  - Build: `KVAuthModel` (with `LeaseTimeInv`) on the VM, green; the names are new and taken nowhere else in the tree,
    so the importers are unaffected (no cone run).
- **Stopped: the rest of 5c needs spec text beyond §3** (the task's STOP condition). Not edited: `srvLessorEpoch`,
  `leasePromote.spec`, `ApplyLeasePrimary.spec`, `lpOk`, `dispatch`.
  1. **`lpOk` cannot take §3.4's additions as written.** §3.4: "`apply.lpOk`'s triple (apply package) takes the same
     additions" (`kvInv γ γk`, `Pc`, the inclusion). The apply package cannot name `kvInv`: `KVAuthModel` imports
     `apply.DispatchKVL`, which imports the `dispatch` spec and `InvUber` (`lpOk`). So `lpOk` (and `dispatch`, whose
     `LeasePrimary` arm calls it, and which has no raft entry or prefix, only `rq` and the mvcc `log`) need an abstract
     carrier, e.g. an `AEnv` field `LPEv : w64 → w64 → IProp GF` (member, claim; default `True`) in `lpOk`'s
     `ApplyLeasePrimary` pre and in `dispatch.spec`'s pre for a `LeasePrimary` request, which the server instantiates
     as `kvInv γ γk ∗ ∃ Pc, monoListLbOwn γk.rlog Pc ∗ ⌜lastIsClaim γk Pc (uint.nat (cl + 1)) ∧ ∃ j, (uint.nat (cl + 1),
     m, j) ∈ claimsOf γk Pc⌝` and `applyEntryNormal` supplies from the entry it applies. That is new Spec text (the
     `AEnv` field, `lpOk`, `dispatch.spec`): a ruling for E. Without it, `ApplyLeasePrimary.spec` cannot gain `Pc` (its
     only caller is `srv_lpOk`), so neither can `leasePromote.spec` nor `srvLessorEpoch`'s primary arm (`⌜ε = uint.nat
     c⌝ ∗ ∃ Pc, …`), which only the promotion branch of `ApplyLeasePrimary` produces.
  2. **The inclusion `∀ id ∈ L, id ∈ (kvLeases γk Pc).ids` has no source yet.** §3.2/pg7 item 3 take it "from
     `txn.leasesKnown` and `kvModel_eqv`", but `txn.leasesKnown L s` (`leasesOk L (s.map lease)`) says the keys' leases
     are in `L`: the converse. What gives it is a tie of the lessor's live set (the `leasesLive` list, or `ltHalf`'s
     `γlt` value) to `kvLeases γk` of the applied prefix; not found in `dispatch`'s pre. The carrier of item 1 could
     hold it as `∀ q L, leaseLiveList γl q L -∗ ⌜…⌝`, if the server has such a tie; to be located (or `Wp` weakened).
  3. Also needed, not checked: that the apply thread's claim `cl` (`claimHalf`, `E.γcl`) is `kvClaim γk` of the applied
     prefix, for `lastIsClaim γk Pc (uint.nat (cl + 1))`. The model agrees with Go here: `claimStep` moves the claim by
     one on every normal `LeasePrimary` entry above `c₀`, as `ApplyLeasePrimary`'s `prev + 1` (no ordering concern).
- **What could go ahead without the ruling** (not done, to avoid reshaping the same sites twice): `srvLessorEpoch`'s
  spender-row conjunct alone (`⌜γk.lm = .revocable⌝ -∗ ∃ mid γa f, srvMemberIDAddr s ↦□ mid ∗ spRow γk mid γa f ∗ ⌜f ≤
  uint.nat c⌝`), from `Hspw` (`NewServer.lean:477`) at the intro (`NewServer.lean:2861`), vacuous in `NewServerR`,
  carried by `ApplyLeasePrimary` from `c` to `c + 1`; and the ended arm (`epochEnded γl 0` from `NewLessor`).
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom, no `sorry`. The `sorry` at
  `lessor__Promote.lean:895` is OFF in the tree.

## pg19 (2026-12-10, promise ghost session 19: S5c step 5c, the carrier and the server's evidence; WIP, red at the producer)

- **Ledger** "2026-12-10 pg19 (5c)" (approved texts, coordinator-E #84 7593847685; R-c accepted, `E.LPEv` not pinned in
  `isServerReadM`).
- **Made, on the WIP branch `lease-promise-ghost-5c-wip/2026-12-10`** (texts of `notes/lease-promise-ghost-s5c.md`):
  - apply package: `AEnv.LPEv` (default `True`), `apply.lpEv` with `lpEv_nonPrimary`/`lpEv_v2`, L4
    `leasesLive_liveList_lt` (`Chain.lean`); `lpOk`'s `ApplyLeasePrimary` pre gains `E.LPEv member (cl + 1) T ∗
    ⌜E.lg = true → L = T⌝` (`InvUber.lean`); `dispatch.spec`, `uberApplier.Apply.spec`, `Apply.specRec` gain
    `apply.lpEv E rq cl T v3`; `dispatch`'s `LeasePrimary` arm lends the live list at `T` (L4) and hands the evidence on.
  - server: `claimSpend` (`LeaseTimeInv.lean`), `srvLPEv`, `srvLPEv_to` (`LeaseTimeGhost.lean`), L2 `kvInv_claimSpend`
    (`KVAuthModel.lean`), `srvLpFix` a triple with `srvLpFix.lpev` (`InvApplier.lean`, which now imports
    `LeaseTimeGhost`), the 40 literal environments' `LPEv := srvLPEv ρ.rd.kv (decide (ρ.rd.kv.lm ≠ .none))`,
    `EtcdServer.ApplyLeasePrimary.spec`'s pre gains `srvLPEv γk E.lg member (c + 1) L` (carried unused in its proof
    until 6d), `srv_lpOk` moves the evidence to the lent list (`srvLPEv_to`).
  - `applyEntryNormal`: the replay and the grant, compaction and cluster arms give `lpEv` as `True`.
- **Built on the VM (green):** `InvApplier`, `KVAuthModel`, `apply.uberApplier__dispatch`, `apply.uberApplier__Apply`,
  `apply.ApplyRec`, `EtcdServer__NewUberApplier`, `EtcdServer__ApplyLeasePrimary` (9429 jobs). Also built: `NewServer`, `LrLend`, `SnapApplyIsServer`, `SnapApplyOpts`, `SnapApplyPost` (the literal environments and `srvLpFix`'s users); `applyEntryNormal` fails only at the `fail` below; `NewServerR` was not reached.
- **Not green: the producer.** `applyEntryNormal`'s lease-primary arm has `fail "pg19 (S5c step 3, WIP): the producer
  needs L1 ..."` where it must build `srvLPEv` (design §2.4): L1 `kv_claimPfx_on` (the claim prefix `Pc` of the
  requested log from `srvRLogLb γ (A ++ [m])` across `srvEqv`, with `kvClaim_eqv`), L3 (a lease-primary entry keeps the
  table) not written. The design's "each step builds green with the default `True`" does not hold for step 2 alone:
  `Apply.specRec`'s new pre asks `E.LPEv` of the producer for the server's `E`, which only `srvLpFix` names, so steps
  2 and 3 go green together, once L1 is proved.
- **Left (5c):** L1, L3, the producer (§2.4 items 1-5); then §3.2 (`leasePromote.spec`: `srvLPEv` and the spender row,
  the spend in its proof) and §3.3 (`srvLessorEpoch`'s guarded primary arm and spender row), which need the
  `ApplyLeasePrimary` proof to use the evidence. Then the cone build (`etc/importers.py --git HEAD --leaves`, with the
  temporary `sorry` at `lessor__Promote:895`), fast-forward and delete the WIP branch.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom, no `sorry` (the `fail` above is
  on the WIP branch only). The `sorry` at `lessor__Promote.lean:895` is OFF in the tree.

## pg20 (2026-12-10, promise ghost session 20: S5c step 5c, L1 and the producer green; §3.2/§3.3 written, unbuilt; WIP)

- **On the WIP branch `lease-promise-ghost-5c-wip/2026-12-10`** (texts of `notes/lease-promise-ghost-s5c.md`, ledger
  "2026-12-10 pg19 (5c)"):
  - **L1** (`KVAuthModel.lean`, after `kvInv_grantIds_nodup`): `claimAfter_ops` (the claim above the start is a fold of
    `claimStepLE` over the requested entries), `kvClaim_eqv` (the claim across `srvEqv`), `opsOf_split_last`, and
    `kv_claimPfx_on` (from `srvReqLogLb_of_rlogLb`'s `L₀`: the prefix `Pc` of `L₀` ending at the entry that is `m`'s,
    `lastIsClaim … (kvClaim γk A + 1)`, the member's claim among `claimsOf γk Pc` (stated `∀ mid, rq.leasePrimary = some
    mid → ∃ j, …`, so the producer needs no member before `lpEv`'s), and `kvLeases γk Pc = kvLeases γk (A ++ [m])`).
    L1p is inlined in `kv_claimPfx_on`'s proof (a separate pure theorem got stuck on the section's instance variables).
    **L3** is `kvLeases_snoc_nonwrite` with `primaryPropOk_nonwrite`: no new lemma. Built green on the VM.
  - **The producer** (§2.4): `applyEntryNormal`'s lease-primary arm builds `apply.lpEv` (`srvLpFix.lpev` from `HEo`,
    `ρ.rd = γr`; L1, `kvInv_grantIds_nodup`, `kvInv_claimSpend`; the inclusion from `srvIds_lg`, `appliedTableM_true`,
    `hpreE` and L3); the `fail` is gone. **`EtcdServer__applyEntryNormal` built green on the VM** (9619 jobs, before the
    §3.2/§3.3 edits below).
  - **§3.2 and §3.3, written, NOT built** (the coordinator stopped the session at its token budget):
    `leasePromote.spec` (binders `mid γa f`, `srvLPEv γk lg mid index L` and the guarded row in the pre, the guarded
    row at `index` and the `eo` record in the post) and its proof (the spend through `claimSpend` before `Promote`);
    `srvLessorEpoch`'s guarded S5/S6 arm (`InvApplier.lean`), `srvLessorEpoch_intro` (now takes `epochEnded γl ε` and the
    guarded row), `srvLeLend` (keeps the arm); `ApplyLeasePrimary`'s proof (own claim: the row from the arm, `memberID`'s
    agreement, `leasePromote` with it, the arm rebuilt primary from the evidence's `Pc`; foreign claim: `leaseDemote` now
    lends the epoch (`some (γl, ε)`) and the arm is `epochEnded`); `SnapApplyWalk` (the arm through `Demote`'s
    `epochEnded`); `NewServer` (`NewLessor`'s `epochEnded` kept as `Hlee`, the registration's row `Hspw` threaded into
    the splits down to `srvLessorEpoch_intro`) and `NewServerR` (vacuous by `Hlmr`).
- **Left:** build the edited modules (first `InvApplier`, `EtcdServer__leasePromote`, `EtcdServer__ApplyLeasePrimary`,
  `SnapApplyWalk`, `NewServer`, `NewServerR`), fix what fails (likely spots: `Hif`'s name and orientation in
  `ApplyLeasePrimary`'s own branch, `rw [if_pos hlm]` on the unfolded `srvLPEv` hypothesis, `Hspw` lost in an earlier
  split of `NewServer`); then the cone (`etc/importers.py --git lease-promise-ghost/2026-12-10 --leaves`: 106 leaves,
  `tmp/pg20-leaves.txt`; build by file with `tmp/pg20-bf.sh` because the shell filter refuses the paths) with the
  temporary uncommitted `sorry` at `lessor__Promote.lean:895`; then fast-forward `lease-promise-ghost/2026-12-10` and
  delete the WIP branch.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom, no `sorry`, no `fail`.

## pg21 (2026-12-10, promise ghost session 21: S5c step 5c green, the cone built; fast-forwarded)

- **Built green on the VM** (with the temporary, uncommitted `sorry` at `lessor__Promote.lean:895`, OFF in the tree):
  the five edited modules (`EtcdServer__leasePromote`, `EtcdServer__ApplyLeasePrimary`, `SnapApplyWalk`, `NewServerR`
  as written in pg20; `NewServer` after one fix: the registration's spender row is at floor `0`, so its bound below the
  claim is `Nat.zero_le`, not `Nat.le_refl`), then the whole cone (`tmp/pg20-leaves.txt`, 106 leaves, 37305 jobs).
- `lease-promise-ghost/2026-12-10` fast-forwarded to the WIP branch's head; the WIP branch
  `lease-promise-ghost-5c-wip/2026-12-10` deleted (local and remote).
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom, no `sorry`.

## pg22 (2026-12-10, promise ghost session 22: 5d/5e's first check; stopped, texts beyond §3 needed)

No Lean edited, nothing built. The first check of the task ("do 5d/5e as designed need texts beyond those approved?"):
yes. Read against the tree at `9bc8535763`.

- **5d does not build alone.** `srvLeLend` (`InvApplier.lean:942`) gives `∀ id, lessorWg γl id ε` from the pins
  (`srvWPins_wg`). With §3.1's real `Wg` pin (`srvWg`, which needs `ε`'s `eo` record, a prefix and S8's `gs` stamp)
  that is unprovable, so `srvLpFix.leLend`, `NewServer`, `NewServerR` and `SnapApplyOpts` break until 5e lands. The
  rest of 5d is within §3: `lessorOk`'s `Promote` triple gains `[∗list] id ∈ L, □ lease.lessorWp γl id n` (§3.3,
  approved), `leasePromote` builds each `srvWp` from `srvLPEv` (`Pc`, `lastIsClaim`, `Nodup`, the inclusion) and its
  spend's `eo` record, `lessorWp` from that with `srv_wvLaw`; `NewServer`/`NewServerR` pass the `if`'s pins to
  `NewLessor` (no `wvLaw` premise there).
- **5e needs four texts §3.5 does not give:**
  1. **`lease.lessor.Grant.spec`** (`Spec/.../lease/lessor__Grant.lean:61`) and apply's `isApplyLessor` `Grant` triple
     (`apply/Contracts.lean:454`): the payload is required even for a grant that fails (`id = 0`, TTL too big,
     `id ∈ L`: Go's `ErrLeaseExists`, reachable), and `srvWg` holds `id ∈ (kvLeases γk P).ids`, false there. So the
     payload must be conditional on success:
     `(lease.epochEnded γl ε ∨ □ (⌜id ≠ W64 0 ∧ sint.Z ttl ≤ 946080000 ∧ id ∉ L⌝ -∗ lease.lessorWg γl id ε))`
     (apply's: `□ (⌜grantIdsOk L id ttl⌝ -∗ lease.lessorWg (mvccLeases γ) id ε)`). The lessor's proof reads the
     payload only on the success branch.
  2. **`srvLessorEpoch`'s primary arm** (`InvApplier.lean:897`) has no `eo` record, and `srvWg`'s first conjunct is
     `ε ↪[γk.lt.eo]□ some γl`; nothing else in `srvLeLend`'s reach has it. Text:
     `⌜ε = uint.nat c⌝ ∗ ε ↪[γk.lt.eo]□ (some γl : Option GName) ∗ ∃ Pc, monoListLbOwn γk.rlog Pc ∗ ⌜lastIsClaim γk Pc ε⌝`
     (source: `leasePromote`'s post, in `ApplyLeasePrimary`'s own branch).
  3. **The carrier of `GrantEv` to `LeaseGrant`.** §3.5 changes only `leLend`, but `LeaseGrant`'s proof needs
     `E.GrantEv g.id ε` and `grantPre` (`apply/Chain.lean:2836`) has none; the producer knows the claim `cl`, not `ε`.
     Texts: `leLend`'s right arm `⌜ε = uint.nat c⌝ ∗ □ (∀ id, E.GrantEv id ε -∗ lease.lessorWg (mvccLeases E.γ) id ε)`;
     `grantPre` gains `(⌜grantIdsOk T g.id g.ttl⌝ -∗ E.GrantEv g.id (uint.nat cl))`; `dispatch.spec`,
     `uberApplier.Apply.spec` and `Apply.specRec` gain `apply.grantEv E rq cl T v3` (as `apply.lpEv`:
     `if dispatchKind rq = .leaseGrant ∧ v3 = true then ∀ g, ⌜rq.leaseGrant = some g⌝ -∗ ⌜grantIdsOk T g.id g.ttl⌝ -∗
     E.GrantEv g.id (uint.nat cl) else True`); `srvLpFix` a 4-tuple with `GrantEv` (the 40 literal environments).
  4. **The server's `GrantEv`** needs the grant ids' `Nodup` (`srvWg` has it, §3.5's text does not), and §3.5's
     `claimPrefix` is not defined:
     `srvGrantEv γk id ε := if γk.lm = .revocable then ∃ P, monoListLbOwn γk.rlog P ∗ ⌜uint.nat (kvClaim γk P) = ε ∧
     (∀ Pc, Pc <+: P → lastIsClaim γk Pc ε → id ∉ (kvLeases γk Pc).ids) ∧ id ∈ (kvLeases γk P).ids ∧
     (logRevGrantIds γk.lm P).Nodup⌝ ∗ ∃ τ0, id ↪[γk.lt.gs]□ τ0 else True`.
     Its producer is `applyEntryNormal`'s grant arm (`kv_entry_grantFresh_on` for `id ∉` the claim prefix's table).
- **S6-e's named hypothesis cannot stay out of a `Link`.** Without the stamp the gap sits in `srvLeLend` (or, with it,
  at the producer in `applyEntryNormal`); both are on the linked path (`srvLpFix.leLend` → `NewServer`/`NewServerR`/
  `SnapApplyOpts`; `applyEntryNormal` → its `wp_proof`), so a hypothesis there becomes a hypothesis of a linked
  `wp_proof`. Options for E: (a) 5d with `Wg`'s pin trivial until S8 (`srvWPins` revocable =
  `lessorTimePins γl (srvW γk) (srvWp γk) (fun _ _ _ => True)`; §3.1 differs only in that slot; `srvLeLend` unchanged;
  builds alone), 5e at S8 with texts 1-4; (b) `srvWg` without the `gs` stamp until S8 (nothing reads it yet), then 5e
  now with 1-4 and no hypothesis; (c) allow the hypothesis in the `Link`s. Recommended: (a).
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom, no `sorry`.

## pg23 (2026-12-10, promise ghost session 23: S5 step 5d, ruling (a); `Wg` trivial until S8)

Ruling (a), coordinator-E #84 7595910631; ledger 2026-12-10 pg23.

- **The pins.** `srvWPins γk γl := lessorTimePins γl (srvWl γk) (srvWlp γk) (fun _ _ _ => True)` (`InvApplier.lean`),
  with `srvWl`/`srvWlp` (`LeaseTimeGhost.lean`) `srvW`/`srvWp` in a revocable deployment and `True` otherwise
  (`srvWPins_revocable`: revocable, the pins are `lessorTimePins γl (srvW γk) (srvWp γk) (fun _ _ _ => True)`). The law:
  `srv_wvLawT`. The grant slot is `True` until S8's `gs` stamp (the docstring says so); `srvWPins_wg` and `srvLeLend`
  unchanged in text and proof shape.
- **`lessorOk`'s `Promote` triple** (§3.3): the pre gains `[∗list] id ∈ L, □ lease.lessorWp γl id n`;
  `lessorOk_of_lessorInv` passes it to `lease.lessor.Promote.spec` (the old `srvWPins_wp`/`srvWPins_wpL` of
  `LessorOk.lean`, which made it from the trivial pins, are gone).
- **`leasePromote`** builds each live id's `srvWlp γk γl id (uint.nat index)`: in a revocable deployment `srvWp` from the
  spend's `eo` record (`claimSpend`) and `srvLPEv`'s prefix `Pc` (`lastIsClaim`, the grant ids' `Nodup`, the live list's
  inclusion: pg19's `ltHalf_agree` and `kv_grantIds_nodup`, through `srvLPEv`), `True` otherwise; then
  `lessorWp` of each through the pins (`srvWPins_wp`, `srvWPins_wpL`, `InvApplier.lean`).
- `NewServer`/`NewServerR` pass `(srvWl ρ.rd.kv) (srvWlp ρ.rd.kv) (fun _ _ _ => True)` to `NewLessor`.
- **Built green on the VM** (with the temporary, uncommitted `sorry` at `lessor__Promote.lean:895`, OFF in the tree):
  `LessorOk`, `EtcdServer__leasePromote`, `NewServer`, `NewServerR` and what they import (`InvApplier`,
  `LeaseTimeGhost`; 12005 jobs, `tmp/pg23-b1.log`), all at the first try.
- **Left (stopped at the token budget):** the rest of the cone (`etc/importers.py --leaves
  Proof/go_etcd_io/etcd/server/v3/etcdserver/LeaseTimeGhost.lean`: 108 leaves, 3050 modules) is NOT built, so the
  commit is on the WIP branch `lease-promise-ghost-5d-wip/2026-12-10`, not on `lease-promise-ghost/2026-12-10`. Next:
  build the cone (with the temporary `sorry`), fix what fails, fast-forward `lease-promise-ghost/2026-12-10` and delete
  the WIP branch; then `etc/tcb-report.py --check` (no `--update`) and the fpwalk rows of `srvWPins`, `lessorOk`,
  `srvW`, `srvWp` (not run).
- No Spec file, `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom, no `sorry`.
- **Follow-up (added pg23):** the promise ghost's claims do not yet include the grant-side promise (`Wg` trivial until
  S8); 5e (pg22's texts 1-4) waits for S8.

## pg24 (2026-12-10, promise ghost session 24: 5d's cone green, on `lease-promise-ghost/2026-12-10`)

- **The cone built green on the VM** (`etc/importers.py --leaves Proof/go_etcd_io/etcd/server/v3/etcdserver/
  LeaseTimeGhost.lean`: 100 targets after dropping `notes.*`, 3050 modules; 37005 jobs, 704s; `tmp/pg24-b1.log`), with
  the temporary, uncommitted `sorry` at `lessor__Promote.lean:895` (OFF in the tree), at the first try: nothing to fix.
- Ledger pg23's status set; commit `5898602953` fast-forwarded `lease-promise-ghost/2026-12-10`; the WIP branch
  `lease-promise-ghost-5d-wip/2026-12-10` deleted (local and remote); the worktree is on `lease-promise-ghost/2026-12-10`.
- **TCB** (`etc/tcb-report.py --check`, no `--update`, on the VM, with the temporary `sorry`; `tmp/pg24-tcb.log`,
  `tmp/pg24-rows.md`): the same 71 CHANGED rows as pg21, every fingerprint the same, the same 8 NEW lines; **no row
  moved**. The fixed fpwalk finds none of `srvWPins`, `srvWl`, `srvWlp`, `lessorOk`, `srvW`, `srvWp` in the deep-hash
  graph (no axiom reaches them; control: `kvInv` reached by 24, as at pg21), so 5d changes no axiom's meaning.
- No Spec file, `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom, no `sorry`.
- **Next:** 5e waits for S8 (pg23's follow-up: the grant slot `Wg` trivial until the `gs` stamp; pg22's texts 1-4).

## pg25 (2026-12-10, promise ghost session 25: S7a started, on the WIP branch `lease-promise-ghost-s7a-wip/2026-12-10`)

Coordinator-E approved the S7/S8/5e design (#84 7597332174; R-m with the condition that the existential ties to the
readings' instances). Ledger 2026-12-10/11 pg25 (S7a), with the list of starts that can be revocable (E asked).

- **Made (built green on the VM, with the usual temporary `sorry` at `lessor__Promote.lean:895`, OFF in the tree;
  targets `NewServerAlloc`, `NewServerAllocOn` and their imports, 9309 jobs, `tmp/pg25-b4.log`):**
  - `ClockMirror.lean`: `clockTieX γk` (instance-free: `∃ S ok hX, ⌜∀ S', HasExt clockExt at S' → S' = S⌝ ∗
    clockTieInv γk`; the pure conjunct is E's condition made explicit, the docstrings say why), `clockTieXc c` (the same
    at a clock name, what a start hands the allocation), `clockTieXc_kv`, `clockTieXc_nonRev` (a non-revocable start's
    premise), and at the instances in scope `clockSem_unique`, `clockTieX_elim` (`clockTieX γk ⊢ clockTieInv γk`),
    `clockTieXc_intro`, `clockTieX_intro`.
  - `LeaseTimeInv.lean` (imports `ClockMirror`): `leaseTimeInvK` gains `(⌜γk.lm = .revocable⌝ -∗
    leasetiming.clockTieX γk)`; `leaseTimeInvK_alloc` takes `(⌜γk.lm = .revocable⌝ -∗ leasetiming.clockTieXc γk.clk)`.
  - The server's allocations take `(⌜lm = .revocable⌝ -∗ leasetiming.clockTieXc clk) -∗` as their first premise:
    `srvClusterBoot_allocGW`, `srvClusterBootOn_allocG` (had `clk`); `srvClusterBoot_allocG`, `srvClusterBoot_alloc`,
    `srvClusterBootOn_alloc`, `server_cluster_alloc_on` (`Results.lean`) gain a last binder `(clk : GName := 0)`
    (**pass it by name**, `(clk := clk)`: it follows `lt`); `srvClusterBootOn_alloc`'s KV names now take `clk`.
    `kvInvOn_congr` unfolds `leasetiming.clockTieX leasetiming.clockTieInv`.
- **Written, not built:** `etcdstart.clusterAllocNC` (premise; both branches `iintro #Htie` after `istart`, `$$ Htie`
  to the allocations) and `etcdstart.alloc1W` (premise and `clk`).
- **Left for S7a** (the premise passed up, `tmp/pg25-prem.py FILE THEOREM [--clk]` adds it; check where it inserts the
  `iintro`: in `clusterAllocNC` it picked the next theorem's): `alloc3Http` (its `-- (2026-10-24 …)` comment line sits
  between the binders and the `⊢`, so the script's `--clk` refused it), `allocNOnM`, `clusterAllocN`, `allocNW`,
  `alloc1`, `alloc1_falseW` (`.none`: `clockTieXc_nonRev`), `alloc3W` and its callers (`restart`, `putget3`,
  `cluster3`), `allocNOn`, `Alloc3On`'s and `MainAlloc`'s `srvClusterBootOn_alloc` calls (`.none`), `clusterStartDCK`
  (`ClusterStartD.lean:536`; its `clk` is the mirror's), `clusterStartDC` and its callers (the `.none` ones:
  `clockTieXc_nonRev`), `clusterStartDC_tie` (gives `clockTieXc_intro` of its mirror), `StartAuth`'s two revocable
  starts (switch to `clusterStartDC_tie`), `putget`'s `TopLevelRobustness` proof (`clusterAllocNC` at `[id]`, `.none`?
  check), `ClusterStart.lean:258`, and the examples `leaseexpiry` (`alloc1W` at `.revocable`: allocate a mirror,
  `clockMirror_alloc`, under `Main.wp_proof`'s clock instances), `authlease` (`allocNOnM`, the same), `leasegrant`,
  `lease`. Then the cone of `LeaseTimeInv.lean` (`etc/importers.py --leaves`), commit, fast-forward, delete the WIP.
- **Cost note:** the start chain is ~40 call sites (the design's 150-300 lines underestimated it: every generic start
  is generic in `lm`, so the premise climbs to each example's start).
- No Spec file, `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom, no `sorry`.
  `server_cluster_alloc_on` (`Results.lean`, an exported result with no caller) gains the premise and `clk`.

## pg26 (2026-12-10, promise ghost session 26: S7a's start chain threaded; two errors left, on the WIP branch)

- **Made** (on `lease-promise-ghost-s7a-wip/2026-12-10`):
  - `ClockMirror.lean`: `clockTieXcE_nonRev lm h : ⊢ ∃ c, (⌜lm = .revocable⌝ -∗ clockTieXc c)` (noinst) and, at the
    clock's instances, `clockTieXc_alloc lm E : ⊢ |={E}=> ∃ c, (⌜lm = .revocable⌝ -∗ clockTieXc c)` (`clockMirror_alloc`
    and `clockTieXc_intro`).
  - The generic starts take `(⌜lm = .revocable⌝ -∗ leasetiming.clockTieXc clk) -∗` first and a binder `clk` (default
    `0`), passed down: `alloc1` (`Alloc.lean`), `clusterAllocN` (at clock `0`), `allocNW`, `allocN` (`AllocN.lean`),
    `allocNOnM` (`AllocNOn.lean`), `alloc3Http`, `alloc3W`, `alloc3` (`Alloc3.lean`), `clusterStartDCK`
    (`ClusterStartD.lean`).
  - The clock-`0` dist starts are not revocable, by a trailing autoParam `(hnr : lm ≠ .revocable := by exact fun h =>
    nomatch h)` (no call site changed): `clusterStartDC`, `clusterStartDL` (`ClusterStartD.lean`), `etcdClusterStart`
    (`ClusterStart.lean`). `clusterStartDC_tie` hands its mirror to `clusterStartDCK` (`clockTieXc_intro`).
  - Non-revocable call sites `ihave #Htie := leasetiming.clockTieXc_nonRev (GF := GF) .none|.mono (fun h => nomatch h) 0`
    (`tmp/pg26-site.py`): `alloc1_falseW`, `allocNOn`, `alloc3OnHttp`, `auth/MainAlloc`, `lease`, `leasegrant`,
    `leaseN`, `putgetN`, `txnlinfaultsN`, `restartN`, `k8s/etcd3`, `k8s/compactor`, `restart`, `putget3`, dist
    `putget`'s `TopLevelRobustness` proof (statement unchanged).
  - `StartAuth.lean`'s two starts use `leasetiming.clusterStartDC_tie` (the section has the clock instances).
  - **`cluster3.StartCluster` (no clock instances, generic `lm`): its spec's precondition gains `(∃ clk : GName,
    ⌜lm = .revocable⌝ -∗ leasetiming.clockTieXc clk)`** (a Spec change, not a `TopLevelRobustness` statement, no `Link`
    text; ledger 2026-12-10/11 pg26); its callers `partition/startCluster` (`.none`) and `leasecatchup/run` (`.mono`)
    `ihave #Htie := leasetiming.clockTieXcE_nonRev …` before the `wp_apply` (their `iframe; iframe #` frames it).
  - `authlease`'s `Main.wp_proof` takes `[ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]` (as leaseexpiry's;
    its `MainLinked` has them, its text unchanged) and allocates the mirror (`clockTieXc_alloc`); so does `leaseexpiry`'s.
- **Built** (VM, the cone of `LeaseTimeInv.lean`, `ClockMirror.lean` and cluster3's spec: `tmp/pg26-leaves.txt`, 100
  targets, with the temporary `sorry` at `lessor__Promote.lean:895`, OFF in the tree; `tmp/pg26-b1.log`, 519s):
  **two errors**, everything else built:
  - `authlease/Main.lean:126` and `leaseexpiry/Main.lean:130`: `imod (leasetiming.clockTieXc_alloc (GF := GF)
    .revocable ⊤) with ⟨%clk, #Htie⟩` fails, `icases: iprop(|={⊤}=> ∃ c, …) is not a modality` (inside the WP goal the
    fupd of `clockTieXc_alloc`, at `GooseGlobalGS.gooseInvGS`, is likely not the WP's instance from `hG : HeapGS`). Fix to
    try: state `clockTieXc_alloc` (or a variant) at the `HeapGS` the examples use (`[hG : HeapGS HasLC.hasLC GF]`), or
    allocate the mirror the way these `Main`s allocate other invariants (`inv_alloc` at their instance) and close with
    `clockTieXc_intro`. Not built behind them: their `MainLinked`, `Results`, `InitLinked`.
- **Left:** those two errors; then the cone again, commit, fast-forward `lease-promise-ghost/2026-12-10`, delete the WIP
  branch (local and remote). S7b not started.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom, no `sorry`.

## pg27 (2026-12-10, promise ghost session 27: S7a green and fast-forwarded; S7b's `register_mint`)

- **Fixed** pg26's two errors (`authlease/Main.lean:126`, `leaseexpiry/Main.lean:130`): the cause was the update's
  instance. `clockTieXc_alloc`'s fupd is at `GooseGlobalGS.gooseInvGS` (a local instance of `ClockMirror`'s sections);
  a WP over `hG : HeapGS` eliminates fupds at its `IrisGS` (`goose_irisGS`'s `invGS`, which needs `GoGlobalContext`),
  and `imod` does not see through. New `leasetiming.clockTieXc_allocH lm E` (`ClockMirror.lean`, section `elimH`:
  `[hG : HeapGS …] [GoGlobalContext]`, the clock instances), the same update stated at the `HeapGS` context's
  invariants (proved by `imod` of `clockTieXc_alloc` in a fupd goal, as `NewServerAllocOn` imods `leaseTimeInvK_alloc`);
  both `Main`s call it. Built (`tmp/pg27-b2.log`).
- **S7b, first piece** (`LeaseTimeGhost.lean`, defs tier, no statement elsewhere changed): `register_mint γk E hE τ :
  ⊢ inv promoN (promoInvK γk) -∗ realTimeLbK γk τ -∗ |={E}=> ∃ i S, monoListIdxOwn γk.lt.rg i (τ, S) ∗ □ (∀ c, ⌜c ∈ S⌝
  -∗ ∃ P, monoListLbOwn γk.rlog P ∗ ⌜kvClaim γk P = c⌝)` (design §1.1 (b); `S` the records' domain
  `R.toList.map Prod.fst`, so the new registration's last clause holds vacuously). The invariant's two big
  separating conjunctions are made `Timeless` locally (`bigSepM_timeless`/`bigSepL_timeless`) to strip their laters.
- **Built** (VM, `tmp/pg26-leaves.txt`, 100 targets, with the temporary `sorry` at `lessor__Promote.lean:895`, OFF in
  the tree; `tmp/pg27-b5.log`): green.
- Ledger pg26 (`cluster3.StartCluster`'s pre, option (i)) marked approved, coordinator-E #84 7598177133.
- **Left (S7b, design §1.1 (d), §1.2):** `confPtrOk γk`/`srvLeaseConfInv γk` (45 occurrences to thread),
  `leaseFreshRead.spec`'s registration (time.Now's `atomicSpec` with `register_mint` in the update; the read must pass
  a committed index covering the listed claims' prefixes to give `appliedPrefixLb`, where today it reads at `0` with
  `Q := True`: name and form to fix from `isReadNotify`'s spec), `confirmLeaseClaim` storing `stampOkK`. Then S7c.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom, no `sorry`.

## pg28 (2026-12-11, promise ghost session 28: S7b stopped, the confirmation's stamp unprovable from the approved texts)

- **Stopped before any Lean edit** (the task's "a spec text beyond the approved design"): `confirmLeaseClaim` cannot
  establish `stampOkK γk claim τc` (every claim listed at the registration `≤ claim`) from its callees. Three links of
  Go's argument (record after commit; registration before the read's request; the read applies every entry committed
  before it; `LeaseClaimCurrent` true means `claim` is the latest applied claim) have no text:
  1. `promoInvK`'s records carry only an `rlog` (requested-log) lower bound, not a committed one; `KVNames` names no
     committed log;
  2. `appliedPrefixLb` (design §1.2, "name to fix") has no definition: the read gives an applied index only;
  3. `LeaseClaimCurrent.spec` at `h = none` says nothing of `b`, and `srvLeaseClaimInv` ties the latest claim to no log.
- **Proposed texts T1-T3** (a committed lower bound in the records with a new `LeaseTimeNames.cl`; `appliedPrefixLb`;
  `srvLeaseClaimInv`/`LeaseClaimCurrent` with `γr` and the claim floor over applied prefixes): ledger "2026-12-11 pg28
  (S7b)", open for coordinator-E. T3 is apply-side work (300-600 lines) beyond S7b's estimate.
- **Not done, held:** the `γk` threading of `confPtrOk`/`srvLeaseConfInv` (45 sites plus `srvGoResLp`'s ripple into
  the `apply`/`applyEntries`/`applyEntryNormal` specs): it only serves the stamp, and T3 may make `γr` the parameter.
  The registration in `leaseFreshRead` (time.Now's atomic update with `register_mint`) waits for T2's read index.
- No Lean changed; no axiom, no `sorry`; no `TopLevelRobustness` statement, `Link` hypothesis or axiom text.

## pg29 (2026-12-11, promise ghost session 29: T2 corrected and proved; T1 stopped, ill-typed)

- **T2 first (E's condition, #84 7599010530):** the approved `appliedPrefixLb` is too weak (`pre.length +` admits
  entries past the applied index; no fact of `P`, so T3's invariant could not hold). Corrected and proved in a new
  module `Proof/go_etcd_io/etcd/server/v3/etcdserver/AppliedPrefix.lean` (built on the VM): `appliedPrefixLb γr P :=
  srvRLogLb γr.raft P ∗ ∃ i, appliedAtLeast γr i ∗ ⌜ai0 + |P| ≤ i⌝`; `appliedPrefixLb_of_read` (the read at `ai0 +
  |Pm|` through `committedAtLeast`'s `srvRLogLb` disjunct), `srvRLogLb_longest`, `appliedPrefixLb_of_reads`. Ledger
  "2026-12-11 pg29 (S7b)".
- **fpwalk** of `srvLeaseClaimInv`: 4 axioms, each in a premise only (`leaseTimeToLive`, `rangeStream`,
  `NewPeerHandler_dist`, `Serve_dist`); no producer. Rows in `tmp/pg29-walk/`.
- **Stopped at T1** (not applied): `isCommittedLogLb` takes a `Cluster` (no default), not a `GName`, and the
  committed log holding `P` is `(pre ++ P).map toLE`. Proposed T1′: `LeaseTimeNames.sr : Option ServerRaftNames`, the
  record `srvRLogLbK γk P`, the tie `γk.lt.sr = some γ` in `kvInvOff` beside `γk.rlog = γ.raft.log`; open for E.
- **Per-start discharge (planned for T1′, nothing edited):** fresh `NewServerAlloc.lean:372` and auth-on
  `NewServerAllocOn.lean:236, 572` set `sr := some ⟨γ, [], W64 0⟩` where they build `γk.lt` (every dist, cluster3 and
  test start reaches one of the three); a restart keeps the tie (`kvCongr`: `γk.lt = γk'.lt`; `restartNames`:
  `ρ'.rd.raft = ρ.rd.raft`). T3's restart arm (the image's applied prefix against `loadLeaseClaim`'s claim) not
  started.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom, no `sorry`.

## pg30 (2026-12-11, promise ghost session 30: T1′ stopped, `KVNames` must stay countable; the per-start table)

- **Stopped at T1′ before any Lean edit** (approved by coordinator-E, #84 7599252226): a field `LeaseTimeNames.sr :
  Option ServerRaftNames` breaks `Pos.Countable LeaseTimeNames`/`KVNames` (`SrvLink.lean:93, 97`), which the late
  slot needs (`SrvLate` has a `KVNames` field and is a `dghostVar` value, `SrvLink.lean:139`); `ServerRaftNames` has
  function fields (`SrvRaft.snapLoc`, `Cluster.mode`), so it has no countable instance, and `isCommittedLogLb` is
  sealed. Also: the approved tie's place, `kvInvOff`, is not the invariant the spend opens (`kvInv`,
  `KVAuthModel.lean:857`, since N3 m5a). Ledger "2026-12-11 pg30 (S7b)": T1″ (A), recommended, makes the lease
  timing's invariants take the member's raft names (`promoInvK γk γs`, `leaseTimeInvK γk γs`, `kvInv γ γk` holding
  `leaseTimeInvK γk γ`; the record `srvRLogLb γs P`; no field, no tie); (C) a saved predicate under a `GName` field.
  Open for E.
- **The per-start table** (`tmp/pg30-starts.md`): every dist, cluster3 and test start reaches one of three arms,
  `srvClusterBoot_allocGW` (`NewServerAlloc.lean:372`), `srvClusterBootOn_alloc` (`NewServerAllocOn.lean:236`),
  `srvClusterBootOn_allocG` (`NewServerAllocOn.lean:572`), each at `ServerRaftNames` `⟨γ, [], W64 0⟩`: one value for
  the cluster (T1″ (A)'s `γs`). Dist starts go through `clusterStartDC(K)`/`clusterAllocNC` (A1 with auth off, A3
  with auth on), cluster3 and the three-member tests through `alloc3W` (A1) or `alloc3On` (A2), the one-member tests
  through `alloc1W` (A1), the N-member tests through `allocNW` (A1/A3) or `allocNOn(M)` (A2). A restart allocates
  nothing (`kvCongr`, `restartNames`).
- **Not done (wait for T1):** T3, the threading, `confirmLeaseClaim`'s `stampOkK`, the registration in
  `leaseFreshRead`.
- No Lean changed; no axiom, no `sorry`; no `TopLevelRobustness` statement, `Link` hypothesis or axiom text.

## pg31 (2026-12-11, promise ghost session 31: T1″ (A) green; T3 stopped, its floor is not maintainable)

- **T1″ (A) applied** (coordinator-E, #84 7599471811; ledger "2026-12-11 pg31 (S7b): T1″ (A) applied"): `promoInvK γk γs`
  and `leaseTimeInvK γk γs` take the member's raft names; each promotion record's prefix carries `srvRLogLb γs P`
  (`LeaseTimeInv.lean`); `kvInv γ γk`'s last conjunct `leaseTimeInvK γk γ` (`KVAuthModel.lean`, and `kvInvOn_alloc`'s
  premise); `kvInvOn_alloc_boot`'s premise `leaseTimeInvK γk γs` (`ServerOn.lean`); `register_mint`'s post `∃ P,
  monoListLbOwn γk.rlog P ∗ srvRLogLb γs P ∗ ⌜kvClaim γk P = c⌝`, `stampOkK_rec`/`closeOkK_of_seal` at `promoInvK γk γs`
  (`LeaseTimeGhost.lean`); the three arms A1-A3 (`NewServerAlloc.lean:373`, `NewServerAllocOn.lean:237, 573`) call
  `leaseTimeInvK_alloc γk ⟨γ, [], W64 0⟩`. Fewer sites than estimated (9 in 6 files): no lease path destructures
  `leaseTimeInvK` by name yet. `kvInvOn_congr` unchanged (fixed `γs`).
- **Built** (VM, `tmp/pg26-leaves.txt`, 100 targets, the temporary `sorry` at `lessor__Promote.lean:895` OFF in the
  tree; `tmp/pg31-b1.log`, 406s): green.
- **T3 stopped before any Lean edit** (ledger "2026-12-11 pg31 (S7b): T3 as approved cannot be maintained"): the
  approved floor `□ ∀ P, appliedPrefixLb γr P -∗ ⌜kvClaim P ≤ c⌝` is a closed persistent fact over an index that
  grows (`appliedAtLeast` is a lower bound of `γr.applied`): once a higher claim is applied, a copy a reader kept is
  refuted, so `setAppliedIndex` cannot re-establish it; the post's wand likewise. Also `applied_jump` (a snapshot)
  raises the ghost applied index, a fourth maintainer. Proposed T3′: the floor stated at a state (the claim and the
  ghost applied index `a` read together, `srvRLogLb γr.raft P -∗ ⌜ai0 + |P| ≤ a → kvClaim P ≤ c⌝`, where `a`'s
  authority is: `srvAppliedBody`, with a share of `γcl`), and `LeaseClaimCurrent`'s post pure over the caller's
  prefixes given in the pre. Open for coordinator-E. **Restart-arm discharge: not reached** (it is T3's).
- **Not done (wait for T3′):** the threading, `confirmLeaseClaim`'s `stampOkK`, the registration in `leaseFreshRead`.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom, no `sorry`.

## pg32 (2026-12-11, promise ghost session 32: T3′ approved; the floor's laws proved, its placement planned)

- **T3′ approved** (coordinator-E, #84 7599833134; ledger "2026-12-11 pg32 (S7b)", which records the conditions).
- **Walk first** (`tmp/fpwalk.py` on `tmp/pg24/tcb.json`, chains `tmp/fppath.py`): `srvAppliedBody` reaches no axiom;
  `srvAppliedBodyM` (the floor's mode-`on` home too) reaches 7, each in a premise only (`leaseTimeToLive`,
  `rangeStream`, `monitorClusterVersions`, `monitorStorageVersion`, `NewPeerHandler_dist`, `etcd_noRefusal`,
  `Serve_dist`). No post: not a stop.
- **Writers of the ghost applied index:** `setAppliedIndex`, `applied_jump`/`applied_jumpM`, and the allocations
  `srvIndices_allocM` (fresh), `srvIndices_allocR` (restart), `srvIndices_alloc` (no caller); the openers that close at
  the same index and the `γcl` writers (`ApplyLeasePrimary`, `loadLeaseClaim`) in the ledger entry.
- **Done, green (VM, `tmp/pg32-b1.log`):** `claimFloor γr a c` and its laws (`claimFloor_of_log`, `claimFloor_raise`,
  `claimFloor_applied`, `claimFloor_applieds`) in `AppliedPrefix.lean`.
- **The start/restart table** (`tmp/pg32-restarts.md`): fresh R0 (`NewServer.wp_proofGAtA_keeps`, floor at `A = []`)
  and restart R1 (`NewServer.wp_proofRG`, floor at the image's `A`, claim `kvClaim A` from `loadLeaseClaim`); in both
  `γcl` is allocated and `loadLeaseClaim` run before the applied invariant, so the floor's share splits off the
  apply thread's half in between.
- **Not done (next session):** placing the floor in `srvAppliedBody(M)` (its docstring to name the writers above), with
  `γcl` split `½` (claim inv) `+ ¼` (`claimHalf`) `+ ¼` (the floor); `ApplyLeasePrimary.spec` gains `srvAppliedInvM s E
  γr` (its `Store` moves all three shares; `c + 1` unwrapped by `kvClaim_le_length`); `setAppliedIndex`/`applied_jump(M)`
  take the applied raft log's claim (`srvAppliedPre` can keep `kvLogAt`'s log); `LeaseClaimCurrent`'s T3′ text; then
  `confirmLeaseClaim`'s `stampOkK` and `leaseFreshRead`'s registration (`appliedPrefixLb_of_reads`).
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom, no `sorry`.

## pg33 (2026-12-11, promise ghost session 33: stopped before placing the floor)

- **Stopped (STOP condition: a text beyond T3′ and the approved premise):** placing `claimFloor` with the planned split
  (`½` claim inv `+ ¼` `claimHalf` `+ ¼` the floor) leaves the apply thread `¼` of `γcl`, and `ApplyLeasePrimary.spec`
  names the thread's share as `½` in its pre and post; its caller (the apply thread, `apply.lpOk` through `srv_lpOk`)
  cannot pass `½`. The spec's share must become `¼`, beyond the approved `srvAppliedInvM s E γr`. The alternatives
  that keep `½` break `loadLeaseClaim.spec` or need a new ghost name in `AEnv`. Ledger "2026-12-11 pg33 (S7b)",
  decision pending (coordinator-E).
- **The placement, planned (no text change beyond the above):**
  - the invariant reaches `ApplyLeasePrimary` through `srvLpCtx` (`∃ γr, srvAppliedInvM s E γr`), not `srvLpFix` (an
    equation proved by `rfl`, where `srvAppliedInvM s E γr` would mention `E` itself);
  - `setAppliedIndex.spec` unchanged: the bodies keep the floor at `af ≥ a`, `af ≥ a + 1` while a log is deposited
    (`p = true`); `applied_predeposit(M)` raise it (with the thread's `¼` and the deposited raft log's claim),
    `setAppliedIndex` keeps it, `applied_jump(M)` and the three allocators set it, `ApplyLeasePrimary` raises its
    claim; a monotonicity lemma `claimFloor` in its index to add; `Results.lean`'s `server_applied_predeposit_on`
    follows `applied_predepositM`;
  - the mode-off caller (`cc_kv_applied`) needs `γr.raft.pre = []`.
- No Lean changed; no axiom, no `sorry`; the temporary `sorry` at `lessor__Promote.lean:895` is not in the tree.
- **Next (pg34):** on E's decision, the placement as planned, then steps 2-5 of the pg33 brief (`ApplyLeasePrimary`'s
  raise, R0/R1, `LeaseClaimCurrent`'s T3′ text, `confirmLeaseClaim`'s `stampOkK` and `leaseFreshRead`'s registration).

## pg34 (2026-12-11, promise ghost session 34: T3′'s floor placed, WIP, red; stopped at the token budget)

- **Ledgered** (main branch, `3e661bd733`): pg33's approvals (coordinator-E, #84 7600057239, 7600276006): ledger
  "2026-12-11 pg33 (S7b)" decided, "2026-12-11 pg34 (S7b)" added.
- **WIP branch `lease-promise-ghost-s7b-wip/2026-12-11`** (`ade0db0bdf`, on `3e661bd733`; red, not merged). Written:
  - `InvRequest.lean`: `claimFloor` and `claimFloor_of_log`/`claimFloor_raise` moved here from `AppliedPrefix.lean`
    (the reader's laws `claimFloor_applied(s)` stay there); new `claimFloor_mono`, `dghostVar_quarters`,
    `appliedFloor E γr a p` (`¼` of `E.γcl` at `c`, `claimFloor γr af c`, `a ≤ af`, `p → a + 1 ≤ af`; its docstring
    names every writer), `appliedFloor_set`/`_publish`/`_raise`/`_init`; `srvAppliedBody` gains `appliedFloor E γr a p`;
    `applied_predeposit`/`applied_jump` take `(c)`, the thread's `¼` at `c` and `claimFloor γr v' c` (resp. `i`), and
    return the `¼`; the other openers carry `Hfl`.
  - `ServerOnDefs.lean`: `srvAppliedBodyM` the same; `srvLpCtx` moved here from `InvApplier.lean` (an import cycle
    otherwise: `ServerOnDefs` reaches `InvApplier`), with `∃ γr, srvAppliedInvM s E γr`.
  - `AppliedOn.lean`: `applied_predepositM`/`applied_jumpM` as above; new `srvRestM_floor` (the thread's `¼` and the
    floor at `i` from `srvRestM E γr A` and `srvRLogLb γr.raft A`, the rest back for the `¼`).
  - openers: `ApplyNormalOn`, `ReadOn`, `getAppliedIndex`, `setAppliedIndex` (`appliedFloor_publish` at the publish).
  - allocators: `srvIndices_alloc`/`_allocM` take `(c)` and a `¼` at `c` (floor at `[]`); `srvIndices_allocR` `(c)
    (hc : kvClaim A ≤ c)` and a `¼`; R0 (`NewServer.lean`) and R1 (`NewServerR.lean`) split `HclA` by
    `dghostVar_quarters` before the allocation and pass `srvClaimM ρ.rd []` / `srvClaimM ρ.rd A`.
  - `apply.claimHalf`, `claimHalf_split`, `claimHalfOpt`: `γcl` at `¼`.
  - `ApplyLeasePrimary.spec` (the approved text: `γr`, `srvAppliedInvM s E γr`, `¼` pre and post; imports
    `ServerOnDefs`); its proof stores by the new `srvClaimLatest_wp_storeF` (`LeasePrimaryOps.lean`: opens both
    invariants, `appliedFloor_raise`); `srv_lpOk` passes the context's `γr`; the three `srvLpCtx` producers
    (`NewServer`, `NewServerR`, `SnapApplyPost` from `srvAtomicsM`) give the applied invariant.
- **Built** (VM, 16 foundation targets, `tmp/pg34/b1.log`): the first error,
  `InvRequest.lean:3427:8` (`dghostVar_quarters`: `rw [Qp.half_add_half]` finds no `½ + ½` after `icombine`, the
  combined fraction's form differs; mirror `apply.claimPark_join`'s exact steps or state it with `DFrac.op_own`).
  Nothing after it was checked.
- **Left (pg35):** fix `dghostVar_quarters`, rebuild the 16 targets (`tmp/pg34/b1.sh`); then the callers not yet
  edited: the five predeposit sites (`EtcdServer__apply.lean:89` mode off, `:160`; `EtcdServer__applyEntryNormal.lean:495,
  1532, 1694`) and `ApplyAllSnap.lean:337` (`applied_jumpM`): each takes the thread's `¼` and the floor by
  `srvRestM_floor` (build `srvRestM E γr (A ++ [m])` before the predeposit, not inside the `ihave HKV` block); the
  mode-off site needs an off twin of `srvRestM_floor` over `srvRest` with `γr.raft.pre = []`; `Results.lean`'s
  `server_applied_predeposit_on` (follows `applied_predepositM`); the cone build; fast-forward. Then steps 3-5 of the
  pg33 brief (R0/R1 discharged by the allocation edits above once green; `LeaseClaimCurrent`'s T3′ text;
  `confirmLeaseClaim`'s `stampOkK`, `leaseFreshRead`'s registration).
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom, no `sorry`; the temporary
  `sorry` at `lessor__Promote.lean:895` not used and not in the tree.

## pg35 (2026-12-11, promise ghost session 35: pg34's callers done; stopped, the snapshot walk's `loadLeaseClaim`)

- **WIP branch `lease-promise-ghost-s7b-wip/2026-12-11`** (on pg34's `ade0db0bdf`, `lease-promise-ghost/2026-12-10`
  merged in; red, not fast-forwarded). Done:
  - `dghostVar_quarters` (`InvRequest.lean`): by `dghostVar_dfractional`'s `dfractional` at `¼ • ¼ = ½`.
  - `srvIndices_allocR`'s arithmetic (`NewServerRFacts.lean:703`).
  - The predeposit sites: `EtcdServer__applyEntryNormal.lean`'s three (the request, the skipped request, no data)
    and `EtcdServer__apply.lean`'s mode-on conf change (`cc_kv_appliedOn`, its call site lends the floor), and
    `ApplyAllSnap.lean`'s `applied_jumpM`: each builds `srvRestM E γr (A ++ [m])` first, lends the thread's `¼` and
    the floor by `srvRestM_floor`, takes the `¼` back after the deposit. The mode-off macro `cc_kv_applied` (the
    only mode-off caller) was never invoked: dropped; no off twin of `srvRestM_floor` needed.
  - `Results.lean`'s `server_applied_predeposit_on` follows `applied_predepositM` (`c`, the `¼`, the floor).
- **Built** (VM, 107 leaves of `etc/importers.py --git 3e661bd733 --leaves`, `tmp/pg35-leaves.txt`, with the
  temporary `sorry` at `lessor__Promote.lean:895`, OFF in the tree; `tmp/pg35-c1.log`, 271s): one error,
  `SnapApplyPost.lean:316`; the 16 foundation targets green (`tmp/pg35-b1.log` and the cone). The modules above
  `SnapApplyPost` (`applySnapshot`, `ApplyAllSnap`, the apply loop, `Results`) not checked.
- **Stopped (STOP condition: a text beyond pg28-pg34):** the snapshot install calls `loadLeaseClaim`
  (`SnapApplyWalk.lean:745`) with the apply thread's `½` of `γcl` (`applySnapshot_walk`'s premise `:276`, post
  `:361`); after pg34's split the thread holds `¼`, and the floor's `¼` is in the applied invariant at the old claim,
  so `loadLeaseClaim.spec` (`½`) cannot be met there. Ledger "2026-12-11 pg35 (S7b)": (A) a second triple
  `loadLeaseClaim.specF` (the thread's `¼`, `srvAppliedInvM`, `c ≤ srvClaimM γr A₀`; proved by
  `srvClaimLatest_wp_storeF`, `appliedFloor_raise`), the walk's premise and post at `¼`; (B) one triple, the share a
  parameter; (C) the floor's share optional in the body. Decision pending (coordinator-E).
- **Left (pg36):** on E's decision, the install's `loadLeaseClaim`; rebuild the cone (`tmp/pg35-full.sh LOG`, which
  applies and reverts the temporary `sorry`); merge/fast-forward `lease-promise-ghost/2026-12-10`, delete the WIP
  branch. Then `LeaseClaimCurrent`'s T3′ text (both invariants opened at the `Load`: `srvLeasePrimaryN` and `srvN`
  are disjoint; `claimFloor_mono` to the authority's `a`, `claimFloor_applieds`), `confirmLeaseClaim`'s
  `stampOkK`, `leaseFreshRead`'s registration (`appliedPrefixLb_of_reads`).
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom, no `sorry` in the tree.

## pg36 (2026-12-11, promise ghost session 36: S7b's install `loadLeaseClaim`, green; `LeaseClaimCurrent`'s T3′ text)

- **Ruling applied** (coordinator-E, #84 7600953369, option (B); ledger "2026-12-11 pg35 (S7b)" decided): ONE
  `EtcdServer.loadLeaseClaim.spec`, its first binder `inst : Option (apply.AEnv GF)`. `none` (the starts `NewServer`,
  `NewServerR`): the former pre and post (`½` of `γcl`). `some E` (the snapshot install, `SnapApplyWalk.lean`):
  `⌜γcl = E.γcl ∧ c ≤ srvClaimM γr A₀⌝ ∗ ¼ γcl c ∗ srvAppliedInvM s E γr`, post the `¼` at `srvClaimM γr A₀`; proved by
  `srvClaimLatest_wp_storeF`. The walk passes the install case (its `hcw` moved before the call, the applied invariant
  from `isServerM`'s `srvAtomicsM`); `applySnapshot_walk`'s premise and post and `SnapApplyPost`'s premise at `¼`.
  Built (VM, the 107 leaves of `tmp/pg35-leaves.sh`, with the temporary `sorry` at `lessor__Promote.lean:895`, off in
  the tree; `tmp/pg36-c1.log`): green. Commit `e20bd437e1`; `lease-promise-ghost/2026-12-10` fast-forwarded to it,
  the WIP branch deleted (local and remote).
- **Step 5, first part:** `LeaseClaimCurrent.spec` at T3′ (ledger "2026-12-11 pg36 (S7b)"): binders `E γr Ps`,
  premise `γcl = E.γcl`, pre `srvAppliedInvM s E γr ∗ [∗list] P ∈ Ps, appliedPrefixLb γr P`, post `⌜b = true → claim ≠
  0 → ∀ P ∈ Ps, kvClaim P ≤ claim⌝`, uniform in `h` (E to look). Proof by the new `srvClaimLatest_wp_loadF`
  (`LeasePrimaryOps.lean`, now importing `AppliedPrefix`): both invariants opened at the `Load`, `dghostVar_agree` of
  the floor's `¼` with the claim invariant's `½`, `claimFloor_mono`, `claimFloor_applieds`. Callers: `srv_lpOk`
  (`h = some`, `Ps = []`, the context's `γr`), `confirmLeaseClaim` (`h = none`, `Ps = []`, the applied invariant from
  `isServerReadM`). Built (VM, 36 leaves of `etc/importers.py --git HEAD --leaves`, `tmp/pg36-full.sh`,
  `tmp/pg36-c4.log`): green.
- **Left (pg37):** `confirmLeaseClaim` storing `stampOkK` (its `LeaseClaimCurrent` call with the registration's
  prefixes `Ps`, from `leaseFreshRead`'s post); `leaseFreshRead`'s registration via `appliedPrefixLb_of_reads`.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom, no `sorry` in the tree.

## pg37 (2026-12-11, promise ghost session 37: stopped before the stamp, three texts beyond the approved)

- **Stopped before any Lean edit** (the brief's "if the threading turns out to be a spec text beyond what's approved";
  ledger "2026-12-11 pg37 (S7b)", for coordinator-E):
  1. the `srvLeaseConfInv γk` ripple reaches five spec texts the approved list does not name: `kickLeasePrimary.spec`
     (a new binder `γk`, or the wake-up channel split out), `applyAll.spec`, and through `srvGoResLp s γk E`
     (`apply.AEnv` names no KV names) `apply.specAt`, `applyEntries.specBatchAt`, `applyEntryNormal.spec` (argument
     `ρ.kv`); the names agree (`srvLpFix s ρ.kv E`, the reader's `γr.kv`, `start`'s `ρ.kv = γr.kv`);
  2. `LeaseClaimCurrent.spec`'s `claim ≠ 0 →` leaves `confirmLeaseClaim`'s `claim = 0` swap without a stamp; the
     premise is vestigial (the proof's nil arm answers `false`): drop it, or guard `confPtrOk`'s conjunct;
  3. `lease.xAnchorAt` (in both approved posts) is not defined: proposed for S8, the stamp alone now.
- **Planned, no text beyond the approved** (ledger entry, "The rest"): `leaseFreshRead`'s registration after
  `time.Now` (its `realTimeLb τ'`), before the read; `clockTieX_raiseH`; `register_mint`; a list-choice lemma; the read
  at `appliedPrefixLb_of_reads`' index (`hsm` from `srvIdxOkW`); the callee `time.Now.wp_atomic` in
  `etc/link-lean-first-server.txt`. Then `confirmLeaseClaim`'s `LeaseClaimCurrent` call at the registration's `Ps`.
- **Left (pg38):** on E's decision, the threading, `leaseFreshRead`'s registration, `confirmLeaseClaim`'s stamp; the
  cone (`tmp/pg36-full.sh LOG REV`, which toggles the temporary `sorry` at `lessor__Promote.lean:895`).
- No Lean changed; no axiom, no `sorry`; no `TopLevelRobustness` statement, `Link` hypothesis or axiom text.

## pg38 (2026-12-11, promise ghost session 38: S7b's registration and the stamp's derivation; `start`'s confirmation has no stamp)

- **Rulings** (coordinator-E, #84 7601674157; recorded in pg37's ledger decision line): (1) the `srvLeaseConfInv γk`
  threading through the five specs, parameter-only, `ρ.kv = γr.kv` at `start`; (2) `LeaseClaimCurrent`'s post without
  `claim ≠ 0`; (3) `confPtrOk` stores `∃ τc, stampOkK γk c.claim' τc` alone, `lease.xAnchorAt` at S8 (S8's text
  includes it); (4) the registration after `time.Now`, the read at `appliedPrefixLb_of_reads`' index, the callee
  `time.Now.wp_atomic`, the lemmas.
- **Applied:** (2); `leaseFreshRead.spec`'s post (the registration, its claims' prefixes applied on a nil error; the
  `∀ c ∈ S` under `□`), proved by `time.Now.atomicSpec` and `leaseFreshRead_register` (`clockTieX_raiseH`, new in
  `ClockMirror.lean`; `register_mint`; `appliedPrefixLb_of_regs`); `AppliedPrefix.lean`'s `srvIdxOkW_fits`,
  `appliedPrefix_regs_choose`, `appliedPrefixLb_of_regs`, `appliedPrefix_choose`, `regs_claims_le`; the callee in
  `etc/link-lean-first-server.txt`, `Link.lean` regenerated (`etc/gen-link.py --server --check`: 0);
  `confirmLeaseClaim` asks `LeaseClaimCurrent` at the registration's prefixes and derives the stamp of `claim` on
  `true` (not stored). Built (VM, the leaves of `etc/importers.py --git HEAD --leaves`, `tmp/pg38/full.sh`, with the
  temporary `sorry` at `lessor__Promote.lean:895`, off in the tree): RED, one error: `AppliedPrefix.lean:155:4` (`srvIdxOkW_fits`'s concat arm: `simp only [List.length_append, List.length_singleton]` made no progress; first fix for pg39, e.g. `simp only [List.length_append, List.length_cons, List.length_nil]` or drop it before `push_cast`), so nothing above `AppliedPrefix` was checked (`leaseFreshRead`, `confirmLeaseClaim`, `ClockMirror`'s `clockTieX_raiseH`, `LeaseClaimCurrent`, `Link` unverified; `tmp/pg38/b1.log`). Commit on the WIP branch `lease-promise-ghost-s7b-wip/2026-12-11` (main branch not moved).
- **Stopped at (3)** (ledger "2026-12-11 pg38 (S7b)", for E): `start` stores the first confirmation at claim `0`, and
  no registration it can make is a stamp of `0` on a restart (the records of earlier claims are listed). Proposed:
  guard the conjunct by `c.claim' ≠ 0`. (1) is held with it (both rebuild `InvLeasePrimary`'s cone, ~3000 modules).
- **Left (pg39):** on E's decision, (1) and (3): `InvLeasePrimary`'s `confPtrOk γk`/`srvLeaseConfInv γk` (a section
  with `raftAsm`, importing `LeaseTimeInv`), the ripple (`ReadOn`, `InvRead`, `InvRunRes`, `InvGoAttach`'s `srvGoResLp
  s γk E`, `InvApplier`'s `srvLeaseFacts`, `LrLend`, `ModeSpecs`, `LeasePrimaryOps`, the five specs, `run`, `start`,
  `kickLeasePrimary`, `leasePrimaryLoop`, `applyAll`, `apply`), `confirmLeaseClaim` storing its `Hstamp`; the cone
  (`tmp/pg38/full.sh LOG REV`).
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom, no `sorry` in the tree.

## pg39 (2026-12-11, promise ghost session 39: S7b's registration green; ruling 1's threading reaches `leasePromote.spec`)

- **Fixed:** `AppliedPrefix.lean`'s `srvIdxOkW_fits` (`List.eq_nil_or_concat` gives `L.concat m`: `simp only
  [List.length_concat]`). Built: green (VM, the leaves of `etc/importers.py --git 222ab0f769 --leaves`, 100, with the temporary `sorry` at `lessor__Promote.lean:895`, off in the tree; `tmp/pg38/b2.log`): `AppliedPrefix`, `leaseFreshRead`, `confirmLeaseClaim`, `LeaseClaimCurrent`,
  `Link`. `etc/tier-check.py --check`: ok; `etc/gen-link.py --server --check`: 0. The WIP branch
  `lease-promise-ghost-s7b-wip/2026-12-11` fast-forwarded into `lease-promise-ghost/2026-12-10` (`b5ae802079`) and
  deleted (local and remote).
- **Ruling** (coordinator-E, #84 7602090655, recorded in pg38's ledger decision line): `confPtrOk`'s conjunct guarded
  by `c.claim' ≠ 0`; the `□` on `leaseFreshRead`'s registration fine. (The ruling's text omits the proposal's
  `⌜γk.lm = .revocable⌝ -∗` guard; pg39 reads it as kept, since the stamp is only derivable under it: to confirm.)
- **Stopped before step 4** (ledger "2026-12-11 pg39 (S7b)", for E): ruling 1's `srvLeaseConfInv γk s` reaches a
  sixth spec, `leasePromote.spec` (its premise, passed to `kickLeasePrimary`). Proposed: its existing binder `γk`.
- **Left (pg40):** on E's decision, ruling 1's threading (`InvLeasePrimary`'s `confPtrOk γk`/`srvLeaseConfInv γk`,
  importing `LeaseTimeInv`; the ripple listed in pg38; `leasePromote.spec`), the guarded conjunct, `confirmLeaseClaim`
  storing `Hstamp`, `start` at `c.claim' = 0`; the cone (~3056 modules, `tmp/pg38/full.sh LOG REV`).
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom, no `sorry` in the tree.

## pg40 (2026-12-11, promise ghost session 40: S7b done: the confirmation's stamp stored, ruling 1's threading, green)

- **Rulings** (coordinator-E, #84 7602306279, recorded in pg39's ledger decision line): both OK: `leasePromote.spec`'s
  `srvLeaseConfInv γk s` at its existing binder; `confPtrOk`'s conjunct `⌜γk.lm = .revocable⌝ -∗ ⌜c.claim' ≠ 0⌝ → ∃ τc,
  stampOkK γk c.claim' τc`.
- **Applied:** `InvLeasePrimary.lean` imports `LeaseTimeInv`; `confPtrOk γk p` with the conjunct, `srvLeaseConfInv γk s`
  (its channel names renamed `γch`; the section takes `raftAsm`). The six specs, parameter-only, no premise:
  `kickLeasePrimary.spec` (binder `γk`), `applyAll.specBatch` (`srvLeaseConfInv ρ.kv s`: the ruling's "`C.ρ.kv`" is
  `run`'s local `run_job_body` lemma over `C : ApplyCtx`, which takes `srvLeaseConfInv C.ρ.kv C.s`), `apply.specAt`,
  `applyEntries.specBatchAt`, `applyEntryNormal.spec` (`srvGoResLp s ρ.kv E`), `leasePromote.spec` (`γk`). Defs:
  `srvGoResLp s γk E` (`InvGoAttach`), `srvReadFieldsAt(M)` and `srvRunFieldsAt` at `γr.kv`, `srvLeaseFacts` at its
  `γk`, `ModeSpecs`, `LrLend` (the core at the lessor's `γk`, the wrappers at `ρ.kv`). Proofs: `LeasePrimaryOps`'
  `srvLeaseConf_wp_load/swap γk` (the stamp kept in the invariant), `confirmLeaseClaim` stores its `Hstamp` in the new
  confirmation, `start` establishes the conjunct at claim `0` (vacuous) at `γr.kv`, `run` converts `γr.kv` to `ρ.kv`
  by `ρ.rd = γr` (`isServerM`'s `Hrd`), `kickLeasePrimary`, `leasePromote` (`hK s γk`), `waitLeaseAckWindow`.
- **Built:** green (VM, the leaves of `etc/importers.py --git e135ca58f5 --leaves`, 100, 37007 jobs, with the
  temporary `sorry` at `lessor__Promote.lean:895`, off in the tree; `tmp/pg40/f1.log`; narrow first:
  `tmp/pg40/b1.log`). `etc/tier-check.py --check`: ok.
- **Left (S7c, `notes/lease-promise-ghost-s78.md` §5):** `Promote.spec`'s `reachedBy X`/`epochRec` (the lessor proof:
  the first reading, `promote_finish0` at `(X,0,d)`), `lessorOk`, `kvInv_claimSpendRec`, `leasePromote.spec`'s
  record; ledger entries for `Promote.spec` and `leasePromote.spec` first (with the temporary `sorry` at
  `lessor__Promote.lean:895`, as pg21-24). S8 adds `lease.xAnchorAt` to `confPtrOk`'s conjunct and
  `leaseFreshRead.spec`'s post (pg37's ruling 3).
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom, no `sorry` in the tree.

## pg41 (2026-12-11, promise ghost session 41: S7c stopped before any Lean edit, two texts for E)

- **Read:** pg40, `notes/lease-promise-ghost-s78.md` §1.1 (b)/(c)/(e), §1.2, §5 (S7c), the S7 ledger entries, E's
  approval #84 7597332174; the Promote proof (`lessor__Promote.lean`: the first refresh's `Clock.readAU_true`, the
  loop invariant's started arm, `promote_finishQ`/`promote_finish0` dropping `epochStart`/`epochRec`), `lessorOk`,
  `leasePromote`, `claimSpend`/`kvInv_claimSpend`, `promoInvK`, `register_mint`, `kv_claimPfx_on`, `srvLogCore`.
- **Ledger first** (as asked): "2026-12-11 pg41 (S7c): `Promote.spec`'s reading check …" and "… `leasePromote.spec`'s
  record cannot be minted …", each quoting the approved text it implements; both stop with a proposal, decision pending.
- **Stop 1 (`lessorOk`'s triple):** an unconditional `lease.reachedBy X` cannot be given by `leasePromote` outside a
  revocable deployment (no clock instances in its section or `lessorOk_of_lessorInv`'s, no mirror in `kvInv` there).
  Proposed (A): `Promote.spec`'s and `lessorOk`'s pre `(lease.reachedBy X ∨ ⌜X ≤ 0⌝)`, posts as approved.
- **Stop 2 (the record):** `promoInvK`'s record (T1″ (A)) asks one `P` that is a requested-log and a committed-log
  prefix; the requested log has no filler or empty entries (`srvLogCore`), the committed one has every leader's empty
  entry, so at the spend no such `P` exists in general. Proposed (A): `∃ P Pr, monoListLbOwn γk.rlog Pr ∗ srvRLogLb
  γs P ∗ ⌜srvEqv γs P Pr ∧ kvClaim γk P = c⌝` in `promoInvK`, `register_mint`'s post, and `leaseFreshRead.spec`'s
  post (`∃ P Pr, monoListLbOwn γr.kv.rlog Pr ∗ ⌜srvEqv γr.raft P Pr ∧ kvClaim γr.kv P = c⌝ ∗ appliedPrefixLb γr P`);
  and `claimSpend`'s post carrying the record (`∃ k τp, ⌜uint.nat k = c⌝ ∗ promoRecK γk k τp γl ∗ realTimeLbK γk τp ∗
  leasetiming.clockTieX γk`), since `leasePromote` cannot name `kvInv`. Exact texts in the ledger entry.
- **Left (S7c, on E's decisions):** `lease.reachedBy` (`InvLessor.lean`); `Promote.spec`/`lessorOk` per stop 1; the
  Promote proof (the first refresh's `Q τ' _ := ⌜nX ≤ τ'⌝`, `X ≤ sa.2` in the started arm, `promote_finishQ` and
  `promote_finish0` at `(X, 0, sint.Z d)` returning `epochRec`); stop 2's texts and the record's mint
  (`kvInv_claimSpendRec`: `kvMainN` and `promoN` open together, the promote token refuting a record of `c`, the eo
  update, the record at `τp := max` of the registrations); `reachedBy_of_lbK`; `leasePromote`'s post; the cone with the
  temporary `sorry` at `lessor__Promote.lean:895`.
- No Lean edited; no `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom, no `sorry`.

## pg42 (2026-12-11, promise ghost session 42: S7c's rulings recorded; ruling 2's record shape applied; the Promote part stopped, its post)

- **Rulings** (coordinator-E, #84 7602833783), recorded in both pg41 ledger entries' decision lines: (1) `Promote.spec`'s
  and `lessorOk`'s pre `(lease.reachedBy X ∨ ⌜X ≤ 0⌝)`, posts as approved, `leasePromote` at `X := τp` (revocable) or
  `0`; (2) both lists tied by `srvEqv` in `promoInvK`, `register_mint`, `leaseFreshRead.spec`, `claimSpend`,
  `kv_claimPfx_on` and the new `kvInv_claimSpendRec`.
- **E's check (`claimSpend`'s unguarded `clockTieX γk`):** spends happen only in revocable mode, so it stays unguarded
  (ledger, ruling 2's decision line, with file:line: `srvLPEv`'s revocable arm is `claimSpend`'s only occurrence, its
  only producer `kvInv_claimSpend` takes `hlm`, called under `hrev` in `applyEntryNormal`, its only consumer
  `leasePromote` unfolds it from that arm).
- **Stop (ledger "2026-12-11 pg42 (S7c)", for E):** the approved post `∃ τs ms D, epochRec γl n τs ms D ∗ ⌜X ≤ τs⌝`
  is unprovable for a non-empty map: `lessorTimeMuP_finish` records the start only under `C := xS3 ∧ ¬
  leasesNoExpiry` (the histories' floor and growth, `xhists_startP`'s `hφ`, come from `promoteFacts`, vacuous outside
  `C`), and neither conjunct is provable in the lessor proof. Proposed (A): the record under `⌜xS3 ∧ ¬ leasesNoExpiry⌝
  -∗` in `Promote.spec`'s, `lessorOk`'s and `leasePromote.spec`'s posts (`promoRecK` outside it). No Lean edit of the
  Promote part, `reachedBy`, `lessorOk` or `leasePromote` (they wait for that decision).
- **Applied (ruling 2, the record's shape; WIP branch `lease-promise-ghost-s7c-wip/2026-12-11`):** `promoInvK`'s
  record `∃ P Pr, monoListLbOwn γk.rlog Pr ∗ srvRLogLb γs P ∗ ⌜srvEqv γs P Pr ∧ kvClaim γk P = c⌝`; `register_mint`'s
  post the same; `AppliedPrefix`'s `appliedPrefix_regs_choose` (the list's requested bounds `∃ Pr, monoListLbOwn …
  Pr ∗ ⌜srvEqv γr.raft P Pr⌝`), `appliedPrefixLb_of_regs`, `appliedPrefix_choose`; `leaseFreshRead.spec`'s post (`∃ P
  Pr, monoListLbOwn γr.kv.rlog Pr ∗ ⌜srvEqv γr.raft P Pr ∧ kvClaim γr.kv P = c⌝ ∗ appliedPrefixLb γr P`) and
  `leaseFreshRead_register`; `kv_claimPfx_on`'s post gains `srvEqv γ (A ++ [m]) Pc` (`applyEntryNormal` drops it).
  Not yet: `claimSpend`'s new post and `kvInv_claimSpendRec` (the record's mint), which change together.
- **Built:** green (VM: narrow first, `tmp/pg42/b1.log`; then the leaves of `etc/importers.py --git f584eb55df --leaves`, 100, with the temporary `sorry` at `lessor__Promote.lean:895`, off in the tree, `tmp/pg42/f1.log`). `etc/tier-check.py --check`: ok. The WIP branch fast-forwarded into `lease-promise-ghost/2026-12-10` and deleted.
- **Left (S7c):** on E's decision for the post: `lease.reachedBy` (`InvLessor.lean`), `Promote.spec`/`lessorOk`, the
  Promote proof (the first refresh's `Q τ' _ := ⌜n ≤ τ'⌝` after eliminating `reachedBy`'s instances as `xAnchor_
  realTime` does, `X ≤ sa.2` in both loops' started arm, `promote_finishQ` returning `lessorTimeMuP_finish`'s
  disjunction through `epochStart_rec`, `promote_finish0` at `(X, 0, sint.Z d)` returning `epochRec`), `lessorOk_of_
  lessorInv`, `leasePromote`; independent of it: `claimSpend`'s post and `kvInv_claimSpendRec` (`kvMainN` and `promoN`
  open together, the promote token refuting a record of `c`, the eo update, `τp := max` of the registrations,
  `realTimeLbK`), `reachedBy_of_lbK`; the cone with the temporary `sorry` at `lessor__Promote.lean:895`
  (`tmp/pg42/full.sh LOG REV`).
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom, no `sorry`.

## pg43 (2026-12-11, promise ghost session 43: S7c's unblocked part: the spend makes the record, green; E's ruling on pg42 recorded)

- **Ruling** (coordinator-E, #84 7603320159), recorded in pg42's ledger decision line: (A), the epoch record under
  `⌜xS3 ∧ ¬ leasesNoExpiry⌝ -∗` in the posts of `Promote.spec`, `lessorOk` and `leasePromote.spec`, `promoRecK` outside
  the guard. E asks for the places where a consumer needs `¬ leasesNoExpiry` from the case split (list below).
- **Applied (ruling 2, the record's mint):** `claimSpend`'s post (`LeaseTimeInv.lean`) `spRow γk mid γa c ∗ c ↪[γk.lt.eo]□
  (some γl) ∗ ∃ (k : w64) (τp : Rat), ⌜uint.nat k = c⌝ ∗ promoRecK γk k τp γl ∗ realTimeLbK γk τp ∗
  leasetiming.clockTieX γk`, unguarded. `kvInv_claimSpendRec` (`KVAuthModel.lean`, replacing `kvInv_claimSpend`): takes
  the committed `srvRLogLb γ P`, the requested `monoListLbOwn γk.rlog Pc`, `srvEqv γ P Pc`, `uint.nat (kvClaim γk Pc) = c`;
  opens `promoN` then `kvMainN` (at `⊤ \ ↑promoN`, `mask_ndot_ne'`), refutes a record of the claim with the promote token
  (`eoInvK_unspent`, new, `LeaseTimeInv.lean`), spends (`eoInvK_spend`), records at `k := kvClaim γk P` with `τp` the
  latest registration's (`realTimeLbK_maxL`, new: every registration precedes the record), and gives the mirror
  (`leaseTimeInvK`'s, under `hlm`). `applyEntryNormal` passes `A ++ [m]`, `Pc`, `hlast.1` and `kv_claimPfx_on`'s
  `srvEqv`. `lease.reachedBy` (`InvLessor.lean`, design §1.1 (e)'s text: needed by the next lemma; no spec uses it yet),
  `clockTieInv_lower` (`ClockMirror.lean`: a `realTimeLbK` bound is the extension's) and `reachedBy_of_lbK`
  (`LeaseTimeGhost.lean`, section `srvH` at a `HeapGS`, as `clockTieX_raiseH`: `clockTieX γk -∗ realTimeLbK γk X -∗
  |={E}=> lease.reachedBy X`, `↑clockTieN ⊆ E`). `leasePromote` drops the record for now (`⟨Hr, #He, -⟩`).
- **Built:** green (VM: narrow first, `tmp/pg43/b2.log`; then the leaves of `etc/importers.py --git 3f9d06e7a1 --leaves`, 230, with the temporary `sorry` at `lessor__Promote.lean:895`, off in the tree, `tmp/pg43/f1.log`). No remaining errors. `etc/tier-check.py --check`: ok.
- **¬leasesNoExpiry consumers** (for E's statement packet): none yet. pg43 wrote no consumer of the guarded record; the
  first will be S9's (the read path comparing a registration with the epoch's start), and `leasePromote` passes the guard
  through unchanged.
- **Left (S7c, the ruling's part):** `Promote.spec` (binder `X`, pre `(lease.reachedBy X ∨ ⌜X ≤ 0⌝)`, post `… ∗
  (⌜xS3 ∧ ¬ leasesNoExpiry⌝ -∗ ∃ τs ms D, lease.epochRec γl n τs ms D ∗ ⌜X ≤ τs⌝)`), `lessorOk`'s triple
  (`InvApplier.lean:802`) the same, `lessorOk_of_lessorInv` (`LessorOk.lean:79`), `leasePromote.spec`'s guarded post
  (`∃ τp, promoRecK γk index τp γl ∗ (⌜xS3 ∧ ¬ leasesNoExpiry⌝ -∗ ∃ τs ms D, epochRec … ∗ ⌜τp ≤ τs⌝)`). The Promote
  proof (`lessor__Promote.lean`): the started arm's `∃ sa` (lines 273, 344-363, 398, 688) gains `⌜X ≤ sa.2⌝`; the first
  reading (`Clock.readAU_true`, 326 and 785) with `Q τ' _ := ⌜n ≤ τ'⌝` after eliminating `reachedBy`'s instances (as
  `xAnchor_realTime`), the right arm `X ≤ 0 ≤ τ'`; the end (521-534, 944-947): `promote_finish0` at `(X, 0, sint.Z d)`
  in place of `(0, 0, 0)` returning `lessorTimeMuQ_finish0`'s `epochRec` (any premise), `promote_finishQ` returning
  `lessorTimeMuP_finish`'s disjunction (left arm `epochStart_rec`, right arm refutes the premise). `leasePromote`: in
  the revocable arm `X := τp` with `reachedBy_of_lbK` (`↑clockTieN ⊆ ⊤`) on the record's `realTimeLbK`/`clockTieX`,
  `k = index` by `uint.nat k = uint.nat index` (`word`); otherwise `X := 0`. The cone with the temporary `sorry` at
  `lessor__Promote.lean:895` (`tmp/pg43/full.sh LOG REV`).
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom, no `sorry`.

## pg44 (2026-12-11, promise ghost session 44: S7c's posts and the Promote proof written; WIP, red at one line)

- **Applied (rulings pg41 (1) and pg42 (A)):** `Promote.spec` (binder `X : Rat` after `L`; pre `… ∗ (reachedBy X ∨
  ⌜X ≤ 0⌝)`; post `… ∗ (⌜xS3 ∧ ¬ leasesNoExpiry⌝ -∗ ∃ τs ms D, epochRec γl n τs ms D ∗ ⌜X ≤ τs⌝)`; the spec now imports
  `LessorTimeTie`, a defs module, for `epochRec`); `lessorOk`'s `Promote` triple (`InvApplier.lean`) the same, with the
  `lease.` prefixes; `lessorOk_of_lessorInv` (`LessorOk.lean`) passes `X` and the record. `leasePromote.spec`'s guarded
  arm `… ∗ ∃ τp, promoRecK γk index τp γl ∗ (⌜lease.xS3 ∧ ¬ lease.leasesNoExpiry⌝ -∗ ∃ τs ms D, lease.epochRec γl
  (uint.nat index) τs ms D ∗ ⌜τp ≤ τs⌝)`; its proof: in the revocable arm the spend's record (`k = index` by `word`,
  `subst k`), `reachedBy_of_lbK` at `⊤` gives `X := τp`, else `X := 0`; the record goes into the guarded arm.
  `ApplyLeasePrimary` drops it (`⟨Hr, -⟩`, unchanged text).
- **The Promote proof** (`lessor__Promote.lean`): `lease.reachedBy_readAU` (new: `(reachedBy X ∨ ⌜X ≤ 0⌝) ⊢
  Clock.readAU r (fun τ' _ => ⌜X ≤ τ'⌝)`, the instances eliminated as `xAnchor_realTime`); the first loop's refresh
  takes that `Q` (`%HXa`); the loop invariant's started arm, `Hst` and the rebuilt `Htm` carry `⌜X ≤ (sa.2 : Rat)⌝`
  (`%HXs`); `promote_finishQ` takes `X`, `hX : X ≤ sa.2` and returns the guarded record (`epochStart_rec` in the class
  arm, the other arm refuted); `promote_finish0` takes `(τs, ms, D)` and returns `epochRec` (caller: `(X, 0, sint.Z d)`);
  both ends pass `Hrec` to `HΦ`. The second loop's reading is unchanged (its `sa` is fixed before it).
- **Built (VM, `tmp/pg44/b1.log`, with the temporary `sorry` in place of the r42 gap's `fail`, now at line 943, off in
  the tree; `tmp/pg44/b.sh` toggles it by its text, `tmp/pg44/toggle.py`):** `LessorOk`, `EtcdServer__leasePromote` and
  the specs green. **One error:** `lessor__Promote.lean:196:4` in `lease.reachedBy_readAU`: `ihave %hle :=
  realTimeLb_valid … $$ [Ho Hn]` opened the lemma's premise as a goal instead of consuming the two hypotheses (the
  `imodintro` then ran on it). Fix to try first: `$$ [$Ho $Hn]` (the pure conclusion keeps `Ho`, as `readAU_reading`'s
  `ownRealTime_lb τ' $$ Ho`), or `icombine Ho Hn gives %hle`-style. No other error in the file: the main proof
  elaborated past its uses. Not built: `ApplyLeasePrimary` and the cone (`etc/importers.py --git 3b41facbe1 --leaves`,
  with `tmp/pg44/b.sh`; do not use `tmp/pg43/full.sh`, whose `git checkout` of the file would revert the proof).
  `etc/tier-check.py --check`: not run.
- **¬leasesNoExpiry consumers** (for E's statement packet): still none. pg44 writes only producers and pass-throughs of
  the guarded record: `promote_finishQ` (the class arm of `lessorTimeMuP_finish`), `Promote.spec`, `lessorOk`,
  `lessorOk_of_lessorInv`, `leasePromote.spec` (pass-through), `ApplyLeasePrimary` (drops it). The first consumer stays
  S9's (the read path comparing a registration with the epoch's start).
- **Left (S7c):** the one-line fix above, then `ApplyLeasePrimary` and the cone, `etc/tier-check.py --check`, and the
  fast-forward of `lease-promise-ghost/2026-12-10` (WIP branch `lease-promise-ghost-s7c-wip/2026-12-11` then deleted).
  **S8a next** (`notes/lease-promise-ghost-s78.md` §5, pg37's ruling 3): `lease.xAnchorAt` and its addition to
  `confPtrOk`'s conjunct and `leaseFreshRead.spec`'s post.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no `sorry` in the tree.

## pg45 (2026-12-11, promise ghost session 45: S7c green and on `lease-promise-ghost/2026-12-10`; S8a stopped at `xAnchorAt`'s text)

- **S7c finished:** `lease.reachedBy_readAU` keeps `ownRealTime τ'` through `persistent_entails_left
  (realTimeLb_valid τ' n) $$ [Ho]` (as `ClockTie.lean`), `6775cb7677`. VM, with the temporary `sorry` at the r42 gap's
  `fail` (off in the tree; `tmp/pg44/b.sh` toggles it by text): `lessor__Promote` and `EtcdServer__ApplyLeasePrimary`
  green (`tmp/pg44/pg45-b1.log`), then the cone of the changes since `3b41facbe1` (`etc/importers.py --git
  3b41facbe1 --leaves`, 100 leaves, `tmp/pg45/cone.sh`, `tmp/pg44/pg45-cone1.log`) green; `etc/tier-check.py --check`
  ok. `lease-promise-ghost/2026-12-10` fast-forwarded to it and pushed; the WIP branch
  `lease-promise-ghost-s7c-wip/2026-12-11` deleted (local and remote).
- **S8a stopped (no Lean edited):** `lease.xAnchorAt` is approved in its two placements (`confPtrOk`'s conjunct,
  `leaseFreshRead.spec`'s post; #84 7597332174, pg37's ruling 3), its definition only as prose. The Lean text needs
  choices the prose does not make (the `Rat`/`Nat` cast, `startNano` and the `hasMono` implication, the `xS3` facts S8b's
  `time.Since(conf.at)` needs, the home): ledger "2026-12-11 pg45 (S8a)", proposal (A) exact, decision pending.
- **¬leasesNoExpiry consumers** (for E's statement packet): still none. pg45 adds none (S7c's producers and
  pass-throughs as pg44: `promote_finishQ`, `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`, `leasePromote.spec`,
  `ApplyLeasePrimary` drops it). The first consumer stays S9's (the read path comparing a registration with the
  epoch's start).
- **Next:** on E's ruling, S8a: `xAnchorAt` in `InvLessor.lean` after `xS3`, `leaseFreshRead`'s proof keeping
  `time.Now`'s `hasMono` facts and `s0` (`EtcdServer__leaseFreshRead.lean:109-111`), `confirmLeaseClaim` storing it,
  `confPtrOk`'s conjunct (cone of `InvLeasePrimary`, ~3000 modules). Then §5's S8a proper (the `validUntilK` swap), S8b.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no `sorry` in the tree.

## pg46 (2026-12-11, promise ghost session 46: S8a's `xAnchorAt` and its two placements; S8b stopped at its texts)

- **Ruling:** coordinator-E #84 7604177046: pg45's (A) approved, `lease.xAnchorAt` exactly as the ledger's text, in
  `InvLessor.lean` after `xS3`, with a `Persistent` instance; fpwalk at landing for the 4 `isServerReadM` axioms
  (ledger "2026-12-11 pg45 (S8a)", decision line).
- **Done (S8a, `xAnchorAt`):** `lease.xAnchorAt` and `xAnchorAt_persistent` at the head of `InvLessor.lean`'s `tieIris`
  section (after `xS3`); `confPtrOk γk`'s guarded conjunct `∃ τc, stampOkK γk c.claim' τc ∗ lease.xAnchorAt c.at' τc`;
  `leaseFreshRead.spec`'s post `monoListIdxOwn … ∗ lease.xAnchorAt t τc ∗ …`. Producer: `leaseFreshRead`'s proof keeps
  `time.Now.atomicSpec`'s `bootReading`, `startNano` `s0`, `hasMono` facts and the S3 conjunct (`hS3 _` at the
  instances in scope), packs `xAnchor (mono, τ')`; `confirmLeaseClaim` carries it with the stamp into the
  confirmation (`c.at'` is the reading `c`); `start`'s claim-`0` confirmation vacuous (unchanged proof),
  `LeasePrimaryOps` passes `confPtrOk` through (unchanged). VM, temporary `sorry` toggled by text (off in the tree):
  narrow (`leaseFreshRead`, `confirmLeaseClaim`, `start`, `LeasePrimaryOps`) red once at
  `EtcdServer__leaseFreshRead.lean:130:37` (`lease.xS3_iff` failed to synthesize `GooseSemantics`; replaced by
  `hS3 _`), then green (`tmp/pg44/pg46-b1.log`, `pg46-b2.log`); the cone since `1dd25e4550` (`tmp/pg45/cone.sh`,
  `tmp/pg44/pg46-cone1.log`): green (230 leaves). `etc/tier-check.py --check` ok.
- **Left:** §5's S8a proper (the `validUntilK` swap, `validUntilKP` folded, the `unfold` lists); S8b; S8c+5e.
- **S8b stopped (no Lean edited):** the approved renewal-mint texts (#84 7597332174) are fragments that do not
  elaborate: `realTimeLbX` has no definition text, `Renew`'s `lessorW` does not exist (`lessorWv γl k ids ε`),
  `promiseUntilK`'s `Rat` against `oτ0 : Option Nat` and its home (server side, not imported by the lease package),
  `waitLeaseAckWindow`'s unbound `E.γkv`/`γk`. Ledger "2026-12-11 pg46 (S8b)": exact texts (A), decision pending.
- **¬leasesNoExpiry consumers** (for E's statement packet): still none. pg46 adds none (`xAnchorAt` is produced by
  `leaseFreshRead`, carried by `confirmLeaseClaim`/`confPtrOk`; its first consumer is S8b's `waitLeaseAckWindow`). The
  pass-throughs of the guarded record stay pg44's: `promote_finishQ`, `Promote.spec`, `lessorOk`,
  `lessorOk_of_lessorInv`, `leasePromote.spec`, `ApplyLeasePrimary` (drops it). The first consumer stays S9's.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no `sorry` in the tree.

## pg47 (2026-12-11, promise ghost session 47: S8a proper, the `validUntilK` swap; S8b's texts approved)

- **Ruling recorded:** coordinator-E #84 7604536531 approved pg46's four S8b texts ((A): `realTimeLbX` as defined;
  `lessorWv γl k ids ε`, `k` existential; the `(τ0 : Rat)` cast and `promiseUntilK` **moved** into the lease package with
  the same text; `γr.kv` in `waitLeaseAckWindow`/`leaseRenewAsPrimary`), in pg46's ledger decision line.
- **Done (S8a, the swap; ledger "2026-12-11 pg47 (S8a)"):** `validUntilK γk id X := ∃ c, validUntilUnderK γk id c X`
  (`InvRequest.lean`); `validUntilUnderK`, `promiseWitK`, `PEv`, `pevOk` moved down to `InvRequest.lean` (names and
  statements unchanged); `validUntilKP`/`expiryEvKP` deleted; `expiryEvKP_of_commit` is now `expiryEvK_of_commit`
  (concludes `expiryEvK`; nothing calls it yet: its caller is 5e's commit arm). The `unfold` lists: `kvInv_congr`
  (+ `validUntilUnderK promiseWitK kvClaim`), `kvLeaseRight_kvCongr` (`LeaseReqOn.lean`: + the moved names, `kvClaim`,
  `kvLeases`, `kvFold` and the `c0`/`ch0`/`log0`/`rlog` equations), `NewServerAlloc`'s `kvInv` congruence, `NodeRight`'s
  `ltOwnEnt_timeless`. VM, temporary `sorry` toggled by text (off in the tree): narrow (`InvRequest`, `LeaseTimeInv`,
  `LeaseTimeGhost`, `LeaseReqOn`, `NewServerAlloc`, `NodeRight`) green first time (`tmp/pg44/pg47-b1.log`); the cone
  since `92f3c6ff71` (`tmp/pg45/cone.sh`, 104 leaves, `tmp/pg44/pg47-cone1.log`): green (104 leaves). `etc/tier-check.py
  --check` ok.
- **Left:** S8b (now unblocked: the four texts approved); S8c+5e.
- **¬leasesNoExpiry consumers** (for E's statement packet): still none. pg47 adds none (the swap changes what
  `expiryEvK` quantifies over; its producer, `expiryEvK_of_commit`, has no caller until 5e). The pass-throughs of the
  guarded record stay pg44's: `promote_finishQ`, `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`,
  `leasePromote.spec`, `ApplyLeasePrimary` (drops it). The first consumer stays S9's.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no `sorry` in the tree.

## pg48 (2026-12-11, promise ghost session 48: S8b's first piece, the lemmas; the Renew spec not yet edited)

- **Done (S8b, piece 1; WIP branch `lease-promise-ghost-s8-wip/2026-12-11`):** `lease.realTimeLbX` (pg46 (A)'s text,
  approved #84 7604536531) after `reachedBy` in `InvLessor.lean`, with `realTimeLbX_persistent`; `promiseUntilK` moved
  from `LeaseTimeInv.lean` to `InvLessor.lean` (same name `Perennial.EtcdGrove.promiseUntilK`, same text; between
  `namespace EtcdGrove` and `namespace lease`). In `LessorTimeTie.lean`: `lease.realTimeLbX_readAU` (the refresh's
  reading is at or after the caller's bound; as `reachedBy_readAU`, which stays in `lessor__Promote.lean`),
  `floorOk_of_shift`, `renewKeep_ok`, `lessorTimeMuT_renewKeepMint`.
- **Finding (proof gap, closed by a lemma, no text):** `Renew`'s nil arm under `xS3` must mint in all three frozen
  branches of the proof (`lessor__Renew.lean` ~:540-575), but `lessorTimeMuT_renewMint` covers only the two where
  `refreshKeepLater` replaces the record. In the third (a frozen record `e` without a monotonic reading, the refresh
  not `After` it: `lessorTimeMuF_unfreeze` today) no entry was appended, so no `renewTok`. `lessorTimeMuT_renewKeepMint`
  appends a `.renew` entry with the record kept: deadline `m ≥ y.m + tw·10⁹ + max(0, (tw − y.t)·10⁹)` past the last
  entry `y` (unreachable, `≥ 2^62`, the tie's no-mono arm), so it grows over `y` and keeps the floor whatever `y.t`
  (`floorOk_of_shift`), and `renewMint`'s bound holds (`a.mono < 2^62 ≤ y.m`). The record, `X` and `Es` unchanged.
- **Builds (VM):** narrow (`LessorTimeTie`, `LeaseTimeInv`) red once (`floorOk_of_shift`'s `exact_mod_cast` hit the
  recursion limit on the literal `1000000000`: generalized to `K`; the keep lemma's tie witness given explicitly),
  then green (`tmp/pg48-b1.log`, `pg48-b2.log`); the cone since `b755404195` (`tmp/pg45/cone.sh`,
  `tmp/pg44/pg48-cone1.log`): green (230 leaves). `etc/tier-check.py --check` ok.
- **Next (S8b, in order):**
  1. **`Renew`'s `lessorWv`** (the post's `lessorWv γl k ids ε ∗ ⌜id ∈ ids⌝`, with `ids = [id]`, `k ∈ {1, 2}`): the
     segment's first entry `x0` of `h1` (`segFirst h1 ε`, nonempty as `y ∈ segIn h1 ε`) is `.promote` (`xPayload =
     lessorWp γl id ε`) or `.grant` (`lessorWg`) by `segFirst_kind` from `epochFirstOk h1`, which only the time
     invariant holds (`xhistOk`). Plan: a lemma `xhist_firstOk` (open `lessorTimeN` as `lessorTimeMuT_freeze` does,
     `ghostMapAuth_agree_k`, `monoListAuthOwn_agree`, take `>%` of `xhistOk`'s pure part, close unchanged) called
     before `xhist_append_core` in `lessorTimeMuT_renew` and `lessorTimeMuT_renewKeepMint`; the payload of `x0` from
     `xhist_append_core`'s wand (`bigSepL_mem_acc`, as `y`'s); both lemmas' posts gain `∃ k, lessorWv γl k [id] ε`
     (`lessorTimeMuT_renew`'s only callers: `lessorTimeMuT_renewMint` and the Renew proof).
  2. **`Renew.spec`/proof** (pg46 (A)'s text): binders `(oτ0 : Option Nat) (c : Nat)`, pre `realTimeLbX oτ0 ∗ epochLb
     γl c`; `refreshKeepLater`'s `Q := fun τ' _ => ⌜∀ τ0, oτ0 = some τ0 → τ0 ≤ τ'⌝` (`realTimeLbX_readAU` in place of
     `Clock.readAU_true`); the three frozen branches: `lessorTimeMuT_renewMint` ×2 (with `c` and `epochLb` in place of
     `epochLb_zero`; `hnw` from `Hp3`'s first conjunct), `lessorTimeMuT_renewKeepMint` (in place of
     `lessorTimeMuF_unfreeze`); carry the mint to the post (`⌜xS3⌝ -∗` arm; `¬xS3`: vacuous). Callers of
     `Renew.spec`: `leaseRenewAsPrimary` (and whatever `etc/importers.py --uses lease.lessor.Renew.spec` lists).
  3. `waitLeaseAckWindow`, `leaseRenewAsPrimary` (`γr.kv`), `LeaseRenew`/`LeaseHandler` (`none`).
- **¬leasesNoExpiry consumers** (for E's statement packet): still none. pg48 adds none (`lessorTimeMuT_renewKeepMint`
  needs only `xS3`). The pass-throughs of the guarded record stay pg44's: `promote_finishQ`, `Promote.spec`,
  `lessorOk`, `lessorOk_of_lessorInv`, `leasePromote.spec`, `ApplyLeasePrimary` (drops it). The first consumer stays
  S9's.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no `sorry` in the tree.

## pg49 (2026-12-11, promise ghost session 49: S8b's lessor half done, `Renew.spec`'s approved text proved; the server half not started)

- **Done (S8b, steps 1-2; WIP branch `lease-promise-ghost-s8-wip/2026-12-11`, `08fdc815f3`):**
  - `LessorTimeTie.lean`: `xPayload_first` (a `.grant`/`.promote` entry's payload is `∃ k, lessorWv γl k [id] ε`) and
    `xhist_firstW` (pg48's draft `xhist_firstOk`, extended: opens `lessorTimeN`, reads `epochFirstOk` and the segment's
    first entry's payload through `bigSepL_mem_acc` under the invariant's later; returns `▷ ∃ k, lessorWv γl k [id] ε`).
    **Deviation from pg48's plan:** the payload is not timeless (`lessorWv` holds `□ Φ` of a saved predicate), so it
    cannot leave the invariant (or `xhist_append_core`'s wand) as a pure fact; the lemmas return it under `▷` and
    the Renew proof strips it with the re-check's credit (`Hlc1`, which the frozen branches did not use: `Hmode`'s
    right arm now carries `£ 1`). The lemma section stays generic in `hlc`.
  - `lessorTimeMuT_renew`, `lessorTimeMuT_renewMint`, `lessorTimeMuT_renewKeepMint`: posts gain
    `▷ (∃ k, lessorWv γl k [id] ε)`.
  - `lease.lessor.Renew.spec`: pg46 (A)'s approved text exactly (binders `oτ0 c`, pre `realTimeLbX oτ0 ∗ epochLb γl c`,
    the nil arm's `⌜xS3⌝ -∗ ∃ ε n k x ids, renewTok ∗ lessorWv γl k ids ε ∗ ⌜id ∈ ids ∧ c ≤ ε ∧ x.t = sint.Z ttl⌝ ∗
    ∀ τ0, … promiseUntilK (τ0 : Rat) ttl ≤ x.E`), docstring extended.
  - Its proof: `refreshKeepLater`'s `Q` from `realTimeLbX_readAU`; `hnw` from the refresh's second fact (`n.ext' + s =
    mono + ttlDurationZ t`, `ttlDurationZ t = t·10⁹`), with `e.ext' ≥ ne.ext'` when not `After`; the three frozen
    branches mint (`renewMint` ×2 with the caller's `c`/`epochLb`, `renewKeepMint` in place of the unfreeze); the
    local `renew_mintPost` (credit, `[id]`, `promiseUntilK`) turns each into the post; `¬xS3`: vacuous.
  - `leaseRenewAsPrimary`'s proof (spec unchanged) calls `Renew` with `none` and `0` (`lease.epochLb_zero`, importing
    `LessorTimeTie`) and drops the mint into `leaseRenewErr`.
- **Builds (VM):** narrow green first time (`tmp/pg44/pg49-b1.log` `LessorTimeTie`, `pg49-b2.log` `lessor__Renew`,
  `pg49-b3.log` `leaseRenewAsPrimary`); the cone since `ae02dfd83c` (`tmp/pg45/cone.sh`, 100 leaves,
  `tmp/pg44/pg49-cone1.log`): green (100 leaves; the `sorry` warnings are the pre-existing ones and the temporary toggle). `etc/tier-check.py --check`: ok.
- **Left (S8b step 3, not started):** `waitLeaseAckWindow.spec`/proof (binder `oτ0`, pre `lease.realTimeLbX oτ0`, the
  `γr.kv` post: on the success return, `confPtrOk`'s `∃ τc, stampOkK γk claim τc ∗ xAnchorAt at τc`, `time.Since`'s
  reading `≥ τ0` (`realTimeLbX_readAU`'s pattern), the drift law and `bootCfgOk`'s `δ` for `τ0 ≤ τc + D/(1+ρ)`);
  `leaseRenewAsPrimary.spec`/proof (binder `oτ0`, pass it to `waitLeaseAckWindow` and `Renew` with `c` the claim's
  epoch; `srvW` from `lessorWv` through the lessor's saved-predicate pin, `promiseWitK`, `ttlK`, `promiseOkK_renew`,
  `promiseK_mint` with a credit; `uint.nat ε` against `Renew`'s `ε : Nat`); callers `LeaseRenew` (`oτ0`) and
  `LeaseHandler` (`none`).
- **¬leasesNoExpiry consumers** (for E's statement packet): still none. pg49 adds none (`Renew`'s mint needs only
  `xS3`). The pass-throughs of the guarded record stay pg44's: `promote_finishQ`, `Promote.spec`, `lessorOk`,
  `lessorOk_of_lessorInv`, `leasePromote.spec`, `ApplyLeasePrimary` (drops it). The first consumer stays S9's.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no `sorry` in the tree.

## pg50 (2026-12-11, promise ghost session 50: S8b step 3 stopped before any Lean edit; three gaps, ledger pg50)

- **Read:** pg49's "Left", the ledger's pg46 (A) (approved #84 7604536531), #84 7597332174, the step-3 specs and proofs
  (`EtcdServer__waitLeaseAckWindow`, `EtcdServer__leaseRenewAsPrimary`), `promiseOkK_renew`/`promiseK_mint`
  (`LeaseTimeGhost.lean`), `ttlK` (`LeaseTimeInv.lean:119`), the server's pins (`InvApplier.lean:705`).
- **Stopped (ledger "2026-12-11 pg50 (S8b)", decision pending):**
  1. `leaseRenewAsPrimary`'s approved post needs `ttlK γr.kv id ttl` (through `promiseOkK_renew`'s (F)), and nothing in
     the tree produces a `ttlK`: `Renew`'s post gives `x.t = sint.Z ttl` (the lessor's `l.ttl`), the pins give
     `id ∈ (kvLeases γk P).ids`, not `ttl = grantTTL mt tr`. Design decision for E (route (A): a lessor-ghost TTL record
     returned by `Renew` and the pins `srvWp`/`srvWg` carrying the committed TTL; route (B): a server-side law).
  2. For `k = 2` (a lease granted after its epoch began) `Renew`'s `lessorWv` is the `Wg` pin, `True` until S8c+5e
     (`srvWlg`): the mint belongs after 5e. No text; an order.
  3. `waitLeaseAckWindow`'s approved post needs a reading with real time at `time.Since`; Perennial's `time.Since.spec`
     has none. Proposal: `time.Since.atomicSpec` (`Spec/time/SinceAtomic.lean`, the mirror of `time.Until.atomicSpec`,
     proved, linked in `ClockAtomicLinked.lean`; exact text in the ledger). The `D` tie (`config.leaseD` to
     `γr.kv.lt.D`) is `lease.minTTLCfg_D` (`LeaseCfgApi.lean`), the drift bound `Clock.readingDrift` against
     `xAnchorAt`, `LeaseLocalAckWindow.spec`'s `δ(1+ρ) ≤ D(1−ρ)`; `srvLeaseConf_wp_load`'s post must return
     `confPtrOk`'s guarded conjunct (eliminate the wand inside the invariant, keep a copy).
- **Not done:** no Lean file changed; `leaseRenewAsPrimary` still calls `Renew` with `none`/`0`; `LeaseRenew`,
  `LeaseHandler` unchanged (`LeaseHandler` passes `none` once the spec takes `oτ0`; `leasehttp.RenewHTTP.spec`, an
  axiom, is untouched and stays so in S8, design §2.3).
- **Next (once E rules):** (3) first, it is independent: `SinceAtomic` spec/proof/link, then `waitLeaseAckWindow.spec`
  (pg46 (A)'s text) and its proof. Then (1)'s route, then `leaseRenewAsPrimary` (with `oτ0`, `c := uint.nat claim`'s
  epoch, `ε` as the w64 `kvClaim γk P` of `srvWp`'s prefix), `LeaseRenew` (`oτ0`), `LeaseHandler` (`none`), after or
  with S8c+5e for `k = 2`.
- **S8c (with 5e) needs next:** the `gs`/`go` names and authorities in `kvInv`'s body, the grant commit's
  stamp/registration/mint/token (`register_mint`, `promiseOkK_grant`, `promiseK_mint`), `LeaseGrant.spec`'s
  approved text (§2.4), `grantedOnce` re-pointed (§2.2), pg22's texts 1-4 (§3), and `srvWPins`' `Wg` pin real
  (`srvWlg γk := if revocable then srvWg γk else True`): which also unblocks gap 2 above. `expiryEvK_of_commit` (pg47)
  is 5e's commit arm's.
- **¬leasesNoExpiry consumers** (for E's statement packet): still none. pg50 adds none. The pass-throughs of the
  guarded record stay pg44's: `promote_finishQ`, `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`,
  `leasePromote.spec`, `ApplyLeasePrimary` (drops it). The first consumer stays S9's.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no `sorry` in the tree.

## pg51 (2026-12-11, promise ghost session 51: S8b step 3's `time.Since` read and the confirmation's conjunct; `waitLeaseAckWindow.spec` stopped, ledger pg51)

- **Rulings recorded** (coordinator-E #84 7605693646, in the ledger's pg50 decision line): (1) route (A),
  `lease.ttlRec γl id t`, with S8c, not now; its restart arm is `lessor_rd_alloc` (`NewLessorGhost.lean`,
  `NewLessor`'s recovery of the snapshot `recSnap mt xs`: one `ttlRec γl p.1.1 (sint.Z (grantTTL mt p.1.2.1))` per
  recovered lease, from its `lsF go!"ttl" p.2 ↦□ grantTTL mt p.1.2.1`), the live arm `Grant`'s. (2)
  `leaseRenewAsPrimary`'s mint after S8c+5e. (3) `time.Since.atomicSpec` as written, with the one-line docstring
  exception note.
- **Done:**
  - `Spec/time/SinceAtomic.lean`: `time.Since.atomicSpec`, pg50's text exactly, docstring with E's line.
  - `Proof/time/SinceAtomic.lean`: `time.Since.atomic_wp_proof` (`Until`'s pattern: `runtimeIsBubbled`,
    `runtimeNano.atomicSpec`, `subMono`, `Now.atomicSpec`, `Time.Sub` through `Time.wp_ptr_Sub_of`); linked as
    `time.Since.wp_atomic` in `Proof/time/ClockAtomicLinked.lean`.
  - `waitLeaseAckWindow.wp_proof` takes `hSince : time.Since.atomicSpec` (with `Clock.readAU_true`, spec unchanged);
    `etc/link-lean-first-server.txt` passes `=_root_.Perennial.EtcdGrove.time.Since.wp_atomic`; `Link.lean`
    regenerated (`etc/gen-link.py --server`, `--check` ok).
  - `srvLeaseConf_wp_load`'s post returns `confPtrOk`'s guarded conjunct (`⌜γk.lm = .revocable⌝ -∗ (⌜c.claim' ≠ 0⌝ →
    ∃ τc, stampOkK γk c.claim' τc ∗ lease.xAnchorAt c.at' τc)`), a copy: the invariant keeps the other
    (`confStampGuard_dup`, `LeasePrimaryOps.lean`). `waitLeaseAckWindow`'s proof drops it for now.
- **Builds (VM):** narrow green (`tmp/pg44/pg51-b1.log`: `SinceAtomic`, `ClockAtomicLinked`, `LeasePrimaryOps`,
  `waitLeaseAckWindow`); the cone since `bb300b4a19` (`tmp/pg45/cone.sh`, 37 leaves, `tmp/pg44/pg51-cone1.log`) green.
  `etc/tier-check.py --check`: ok.
- **Stopped (ledger "2026-12-11 pg51 (S8b)", decision pending):** `waitLeaseAckWindow.spec`'s approved post is
  false at `claim = 0` (`start`'s confirmation of claim `0` has no stamp or anchor, `leaseClaimMine` starts at `0`, the
  function returns `nil` there); proposed a `⌜claim ≠ W64 0⌝ -∗` guard in the nil arm (A) or a `⌜claim ≠ W64 0⌝` pre
  (B), both callers check it first. And the `D` tie (`sint.Z (config.leaseD x) = γr.kv.lt.D` for the configuration's
  `LeasePromoteExtension` `x`) is in no server invariant: `srvLeaseClaimInv` has `x` with `leaseExtOk` only,
  `lease.minTTLCfg` stays a `NewServer` premise; proposed (A) `srvLeaseClaimInv s γcl D` with the tie, made in
  `NewServer` from `lease.minTTLCfg_D`, or (B) the tie in `srvLeaseConfInv γk s`, made in `start`.
- **Next (once E rules):** `waitLeaseAckWindow.spec` (binder `oτ0`, pre `lease.realTimeLbX oτ0`, the ruled post) and
  its proof: `srvLeaseConf_wp_load`'s conjunct at `conf.claim = claim ≠ 0` gives `stampOkK` and `xAnchorAt conf.at
  τc`; `hSince` with `Clock.readAU_reading` over `lease.realTimeLbX_readAU` gives the reading `(mono, τ')` with
  `τ0 ≤ τ'`, its `bootReading`; `Clock.readingDrift` against the anchor's (under `xS3`, `xS3_iff`) and
  `LeaseLocalAckWindow.spec`'s `δ(1+ρ) ≤ D(1−ρ)` with the `D` tie give `τ' ≤ τc + D/(1+ρ)`. Callers
  `leaseTimeToLiveAsPrimary` and `leaseRenewAsPrimary` pass `none` (later `oτ0`). Then S8c (with `ttlRec`) and 5e,
  then `leaseRenewAsPrimary`'s mint.
- **¬leasesNoExpiry consumers** (for E's statement packet): still none. pg51 adds none. The pass-throughs of the
  guarded record stay pg44's: `promote_finishQ`, `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`,
  `leasePromote.spec`, `ApplyLeasePrimary` (drops it). The first consumer stays S9's.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no `sorry` in the tree.

## pg52 (2026-12-11, promise ghost session 52: S8b step 3's `waitLeaseAckWindow` done, the `D` tie threaded)

- **Rulings recorded** (coordinator-E #84 7605950328, in the ledger's pg51 decision line, with "fpwalk at landing"):
  (1) (A), the nil arm guarded by `⌜claim ≠ W64 0⌝`; (2) (A), `srvLeaseClaimInv s γcl D` with the tie.
- **Done:**
  - `srvLeaseClaimInv (s) (γcl) (D : Int)`: the extension's conjunct `⌜config.leaseExtOk x ∧ sint.Z (config.leaseD x)
    = D⌝`, made in `NewServer`/`NewServerR` from `lease.minTTLCfg_D cfg Hmtc` at `ρ.rd.kv.lt.D`. Threaded: the
    fields (`srvFieldsAtM`, `srvFieldsAt` at `ρ.kv.lt.D`; `srvFieldsBuilt(NA)` at `γk.lt.D`; `srvReadFieldsAt(M)` at
    `γr.kv.lt.D`; `srvLeaseFacts` at `γk.lt.D`), `srvLrOwn_lend_core`, `isServer_leasePrimary`; the
    `LeasePrimaryOps` triples take a section `{D}`; specs `loadLeaseClaim`, `leasePromote`, `leaseDemote` at
    `γk.lt.D`, `revokeExpiredLease` at `ρ.kv.lt.D`, `LeaseClaimCurrent` with a new binder `(D : Int)` after `γcl` (its
    caller `srv_lpOk` has `srvLeaseFacts` at `γk`, unrelated to the applied invariant's `γr`). Proofs destructuring
    the conjunct take `.1` (`leasePromote`, `leasePrimaryLoop`).
  - `EtcdServer.waitLeaseAckWindow.spec`: binder `oτ0` after `claim`, pre `∗ lease.realTimeLbX oτ0`, post pg51 (1)
    (A)'s text exactly. Proof: the `Since` read with `Clock.readAU_reading` over `lease.realTimeLbX_readAU`; the
    `nil` return takes `srvLeaseConf_wp_load`'s conjunct (stamp, `xAnchorAt cf.at' τc`), `startNano` agreement,
    `lease.xAnchor_mono_lt`/`xAnchor_pairOk` and the pure `ackWindow_bound` (the `subMono` exact under S3, then
    the drift bound and `δ(1+ρ) ≤ D(1−ρ)`). The `<-ctx.Done()` arm now reads `Err()` with the `ContextClosed` the
    receive gives (`leaseCtx_wp_ErrDone`, `isContext_wp_ErrDone`, `LeasePrimaryCtx.lean`): non-nil, so the nil arm
    is vacuous on every other return. (The old `leaseCtx_wp_Err`, any error, would have made the nil arm false.)
  - Callers `leaseRenewAsPrimary`, `leaseTimeToLiveAsPrimary` pass `none` and drop the nil arm.
- **Builds (VM):** narrow green (`tmp/pg44/pg52-b2.log`); cone since `d6b51ed235` (`tmp/pg45/cone.sh`, 100 leaves):
  green (`tmp/pg44/pg52-cone2.log`; the first run, `pg52-cone1.log`, failed at `srv_lpOk`, fixed by
  `LeaseClaimCurrent`'s `D` binder). `etc/tier-check.py --check`: ok.
- **Next:** S8c (with `ttlRec`, pg50 ruling (1)) and 5e; then `leaseRenewAsPrimary`'s mint (passing `oτ0` to
  `waitLeaseAckWindow` and `Renew`), `LeaseRenew` (`oτ0`), `LeaseHandler` (`none`).
- **S8c (with 5e) needs next:** as pg50's list: the `gs`/`go` names and authorities in `kvInv`'s body, the grant
  commit's stamp/registration/mint/token (`register_mint`, `promiseOkK_grant`, `promiseK_mint`), `LeaseGrant.spec`'s
  approved text (§2.4), `grantedOnce` re-pointed (§2.2), pg22's texts 1-4 (§3), `srvWPins`' `Wg` pin real
  (`srvWlg γk := if revocable then srvWg γk else True`), `ttlRec` (live arm `Grant`, restart arm `lessor_rd_alloc`);
  `expiryEvK_of_commit` (pg47) is 5e's commit arm's.
- **¬leasesNoExpiry consumers** (for E's statement packet): still none. pg52 adds none. The pass-throughs of the
  guarded record stay pg44's: `promote_finishQ`, `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`,
  `leasePromote.spec`, `ApplyLeasePrimary` (drops it). The first consumer stays S9's.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no `sorry` in the tree.

## pg53 (2026-12-11, promise ghost session 53: S8c's texts; stopped before any Lean edit, ledger pg53)

- **Read:** pg50/pg52's "S8c (with 5e) needs next", `notes/lease-promise-ghost-s78.md` (§2.2, §2.4, §3),
  `notes/lease-promise-ghost-s5c.md`, the ledger's pg22/pg23 and pg50, #84 7597332174 (5e texts 1-4 approved exact:
  the design's §3 texts, text 4 in its existential-`Pc` form, `srvWlg` included) and #84 7605693646 (route (A)).
  Lean read: `srvW`/`srvWp`/`srvWg`/`srvWl`/`srvWlp` (`LeaseTimeGhost.lean`), `ttlK` (`LeaseTimeInv.lean`), the
  lessor's pins (`InvLessor.lean`: `lessorWv`, `lessorTimePins`), its request records (`leaseReqIs`, `grant_hist`,
  `LessorLemmas.lean`), `ttlTie`/`reqOk`/`lessorRdBody`, the recovery (`NewLessorGhost.lean`), `Grant.spec`,
  `LeaseGrant.spec`.
- **Phase 1, stopped (ledger "2026-12-11 pg53 (S8c)", decision pending):** the ruled tie (`∀ t, ttlRec γl id t -∗ ∃
  tr, …` in `srvWg`/`srvWp`) is unprovable for `Wg`: `srvWg` is built (text 4's `srvGrantEv`, at `applyEntryNormal`)
  before the lessor's `Grant` mints the record, and nothing the producer holds constrains a later mint. For `Wp` the
  server has no source of the live leases' TTLs (`ltHalf_agree` carries ids only), and an id-keyed record is not
  functional across `Recover` (which re-creates leases of known ids at the backend's TTL). Proposed (B): `ttlRec`
  carries the server's evidence through a fourth pinned predicate (`lessorTtlPin γl Wt`, server pin `srvWlt`, a
  carrier `GrantTtlEv`/`srvGrantTtlEv` beside text 3's `GrantEv`, `Grant`/`NewLessor`/`Recover` pres, `Renew`'s nil
  arm), no tie in `srvWp`/`srvWg`. Every route needs a restart tie (the recovered leases' TTLs against the applied
  prefix's requests at `NewServer`/`applySnapshot`), which pg53 found in no invariant. Also proposed exactly: `gsInvK`
  (the `gs`/`go` authorities and stamps in `kvInv`), `realTimeLbKO`, `LeaseGrant.spec`'s success arm.
- **Phase 2 not started.** `ttlRec` is not unambiguous from (A) (defects 1-3), so it waits for the ruling. 5e's texts
  1a, 1b and 2 do not depend on the ruling and can be done alone. Texts 3 and 4 cannot: text 4's producer needs the
  `gs` stamp in `kvInv` (`gsInvK`, pending), and the carrier needs the producer (pg19's lesson, design §5).
- **Next:** (once E rules) 5e texts 1a, 1b, 2 (independent of the ruling); `gsInvK` and the grant commit's
  stamp/registration/mint/token; texts 3, 4 and `srvWlg`; the ruled `ttlRec` route; then `leaseRenewAsPrimary`'s mint.
- **¬leasesNoExpiry consumers** (for E's statement packet): still none. pg53 adds none. The pass-throughs of the
  guarded record stay pg44's: `promote_finishQ`, `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`,
  `leasePromote.spec`, `ApplyLeasePrimary` (drops it). The first consumer stays S9's.
- No Lean file changed; no `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no
  `sorry` in the tree.

## pg54 (2026-12-11, promise ghost session 54: S8c's restart-tie check; 5e texts 1a and 1b; text 2 stopped)

- **Read:** pg53, ledger pg53, pg22/pg23, `notes/lease-promise-ghost-s5c.md`, design `notes/lease-promise-ghost-s78.md`
  §3. coordinator-E #84 7606540027: (B) for `ttlRec` and pg53's other S8c texts (`gsInvK`, `realTimeLbKO`,
  `LeaseGrant.spec`) approved, subject to the restart-tie check; recorded in ledger pg53's decision line.
- **Restart tie (ledger "2026-12-11 pg54 (S8c restart tie)", decision pending): missing.** Every invariant relating
  the `lease` bucket to the applied log has only `leaseTTLsGeReq` (`KVModelDefs.lean:412`: the request a lower bound,
  `maxLeaseTTL` an upper one): `srvRestAt` (`InvRest.lean:966-969`), `bkRestAtL` (`RestLeased.lean:28-31`),
  `bkRestAtNAL` (`InvImage.lean:195-198`), `imageLeasesAt`/`T` (`ImageLeases.lean:51-62`), `imageLeasesOn_recs`
  (`RestartLeasesOn.lean:73-81`); `membership.clusterImageOk` is the membership buckets only. Its producer, apply's
  `Grant` triple, forgets `grantTTL mt ttl` (`apply/Contracts.lean:465-466`); `lessor_rd_alloc`'s `hrq` and
  `Recover`'s `reqOf` take `≤` only. True of Go (`mt` cluster-wide, `l.ttl` written once). Smallest fact:
  `leaseTTLsMt mt T f := ∀ p ∈ T, f p.1 = lease.grantTTL mt p.2`, conjoined in those five places (an `AEnv.mt` for
  `srvRestAt`), produced by apply's `Grant` post `⌜t = lease.grantTTL mt ttl⌝`, consumed with `grantTTL_idem`.
- **5e text 1a** (`lease.lessor.Grant.spec`: the payload `□ (⌜id ≠ W64 0 ∧ sint.Z ttl ≤ 946080000 ∧ id ∉ L⌝ -∗
  lessorWg γl id ε)`) and **text 1b** (apply's `isApplyLessor` `Grant`: `□ (⌜grantIdsOk L id ttl⌝ -∗ …)`): applied
  exactly. Proofs: `lessor__Grant` applies the wand on the primary branch (`hid0`, `httl`, `hnot`);
  `applierV3backend__LeaseGrant` weakens `leLend`'s `∀ id, Wg` (`iintro -`); `LessorDerive` unchanged (passes it).
  Narrow build green (`tmp/pg44/pg54-n1.log`); the cone (`tmp/pg45/cone.sh` against `039e600ec9`, 106 leaves, with the
  temporary `sorry`) green on the VM (`tmp/pg44/pg54-c1.log`); `etc/tier-check.py --check` ok (191 known).
- **5e text 2 stopped (ledger pg54, decision pending):** its unguarded `epochRec` part has no source:
  `leasePromote.spec`'s post gives it only under `⌜lease.xS3 ∧ ¬ lease.leasesNoExpiry⌝ -∗` (S7c's ruled guard, later
  than the design's §3). Proposed text 2′, the post's own shape (the `eo` record unchanged).
- **E's condition on `LeaseGrant`'s success arm (no `xS3` guard):** by reading, none of `promiseOkK`, `stampOkK`,
  `ttlK`, `validUntilUnderK`, `register_mint`, `promiseOkK_grant`, `promiseK_mint` involves `xS3` or a clock read;
  no guard needed by the texts; to confirm when the commit step is proved (ledger pg54).
- **Next:** E's rulings on text 2′ and the restart tie's `leaseTTLsMt`; then text 2′; then (B) for `ttlRec` (approved:
  `lessorTtlPin`, `srvWlt`, `GrantTtlEv`, the `Grant`/`NewLessor`/`Recover` pres, `Renew`'s nil arm), `gsInvK` and the
  grant commit's stamp/registration/mint/token, `realTimeLbKO`, `LeaseGrant.spec`; texts 3, 4 and `srvWlg`; then
  `leaseRenewAsPrimary`'s mint. Not started here: (B), `gsInvK`.
- **¬leasesNoExpiry consumers** (for E's statement packet): still none. pg54 adds none. The pass-throughs of the
  guarded record stay pg44's (`promote_finishQ`, `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`,
  `leasePromote.spec`, `ApplyLeasePrimary` (drops it)); text 2′ would add `srvLessorEpoch`. The first consumer stays
  S9's.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no `sorry` in the tree (the
  temporary one at `lessor__Promote.lean` toggled by text for the builds, off).

## pg55 (2026-12-11, promise ghost session 55: S8c's `gsInvK` and `realTimeLbKO`; E's pg54 rulings; `bkRestAtNAL`'s walk)

- **Read:** pg53, pg54, ledger pg53 (approved, #84 7606540027) and pg54. coordinator-E #84 7606839405: both pg54 items
  approved (`leaseTTLsMt` as written; text 2′, `srvLessorEpoch`'s primary arm under the `xS3 ∧ ¬ leasesNoExpiry`
  guard); recorded in ledger pg54's decision line.
- **Done (approved texts, exact):** `LeaseTimeNames.go` (design §2.2; `SrvLink`'s countable instance follows);
  `gsInvK` (`LeaseTimeInv.lean`) the last conjunct of `kvMainN`'s body (`… ∗ eoInvK γk L ∗ gsInvK γk L`), allocated
  empty by `kvInvOn_alloc_boot`'s three callers (`gsInvK_init`; `kvInvOn_alloc` takes it as an argument);
  `gsInvK_snoc` (a fresh revocable grant id: its stamp at `τ0` and its grant-once token, handed out; a repeated id
  keeps its stamp), used at the thirteen commit sites through `eoGsInvK_snocK` (stamp `0`, token dropped, until the
  grant's commit step on `LeaseGrant`'s path); `realTimeLbKO` (`LeaseTimeInv.lean`, persistent).
- **Builds:** VM narrow green (`tmp/pg44/pg55-n5.log`); the cone against `2d566e38c1` (`tmp/pg44/pg55-c1.log`):
  green (104 leaves); `etc/tier-check.py --check` ok (191 known).
- **`leaseTTLsMt`'s walk** (asked by E before `bkRestAtNAL` is edited): 3 axioms, one claim-more row
  (`bootstrap.wp_proofRestart`, the contract), two premise rows (`NewPeerHandler_dist`, `Serve_dist`); ledger pg55,
  with the Go evidence (the fork's `lessor.go` line numbers still to cite).
- **Not started (budget):** `leaseTTLsMt` (now approved: the five places, `AEnv.mt`, apply's `Grant` post,
  `grantTTL_idem`); (B) for `ttlRec` (`LessorTimeNames.wt`, `lease.ttlRec`, `lessorTtlPin`, `srvWlt`, the three laws,
  `Grant`'s TTL wand, `Renew`'s nil arm, the `GrantTtlEv` carrier); text 2′; the grant commit step (real stamp, the
  token to `LeaseGrant`'s post), `LeaseGrant.spec`. Order for the next session: `leaseTTLsMt` first (it unblocks (B)'s
  restart arms: `ttlTie` gains `ttlRec` for every live lease, so `NewLessor`'s recovery needs the backend wand, which
  the server proves from it), then (B) whole, then text 2′.
- **¬leasesNoExpiry consumers** (for E's statement packet): the first is `srvLessorEpoch`'s primary arm (text 2′,
  approved #84 7606839405, not yet applied). The pass-throughs of the guarded record stay pg44's (`promote_finishQ`,
  `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`, `leasePromote.spec`, `ApplyLeasePrimary` (drops it)).
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no `sorry` in the tree (the
  temporary one at `lessor__Promote.lean` toggled by text for the builds, off).

## pg56 (2026-12-11, promise ghost session 56: S8c's Go evidence and text 2′; `leaseTTLsMt` stopped at the chain's posts)

- **Read:** pg55's "Not started" (the order: `leaseTTLsMt`, (B) whole, text 2′), ledger pg53 (approved: (B), `gsInvK`,
  `realTimeLbKO`, `LeaseGrant.spec`), pg54 (approved: `leaseTTLsMt`, text 2′; #84 7606839405), pg55 (the fpwalk rows).
- **Go evidence** for `bkRestAtNAL`'s claim-more row, in ledger pg55 (the fork's `e1c6e849a`, the etcd project's pin):
  `server/lease/lessor.go:188-190,219,250` (`minLeaseTTL`, set once from `LessorConfig.MinLeaseTTL`), its one source
  `server/etcdserver/server.go:326,354,358-359` (from the member's `TickMs` and `ElectionTicks`); `l.ttl` written by
  `NewLease` (`lease.go:42-45`), `Grant` (`lessor.go:311,320-321`, persisted `:330`, `lease.go:55-56`) and
  `initAndRecover` (`lessor.go:916-931`, via `Recover` `:708-717`), only read elsewhere (`:333,503,902`);
  `Checkpoint` (`:386-401`) writes `remainingTTL` only.
- **Text 2′ applied (approved, exact):** `srvLessorEpoch`'s primary arm (`InvApplier.lean`) holds `ε ↪[γk.lt.eo]□ some
  γl`, `∃ τp, promoRecK γk c τp γl ∗ (⌜xS3 ∧ ¬ leasesNoExpiry⌝ -∗ ∃ τs ms D, epochRec γl ε τs ms D ∗ ⌜τp ≤ τs⌝)`; its
  producer `ApplyLeasePrimary` keeps them from `leasePromote`'s post (dropped until now); the consumers
  (`SnapApplyWalk`, `NewUberApplier`) drop the arm as before.
- **`leaseTTLsMt` stopped before any edit (ledger "2026-12-11 pg56 (S8c)", decision pending):** the approved texts name
  its producer (apply's `Grant` post) and its consumer (`srvRestAt`), but the path between them goes through `grantPost`,
  `dispatch.spec` and `Apply.spec`, whose only TTL fact is `grantTTLOk rq t` (no `mt`, no outcome; a rejected grant's `t`
  is the request). Proposed: `apply.grantTTLMt E.mt rq v3 o t` (vacuous but at an applied v3 grant, where `t =
  grantTTL mt g.ttl`) conjoined in those three posts.
- **(B) for `ttlRec` not started:** its restart arms (`NewLessor`'s backend wand, proved by the server from
  `leaseTTLsMt` with `grantTTL_idem`) and `Renew`'s nil arm (through `ttlTie`'s `ttlRec` for every live lease, which
  the restart arms make) depend on `leaseTTLsMt`; its other pieces alone (`wt`, `lessorTtlPin` without a pin at
  `NewLessor`) would be unused.
- **Builds:** VM narrow green (`tmp/pg44/pg56-n1.log`); the cone against `e17abff508` (`tmp/pg44/pg56-c1.log`, 100 leaves, with the temporary `sorry`): green; `etc/tier-check.py --check` ok (191 known).
- **Next:** E's ruling on pg56; then `leaseTTLsMt` (the five places, `AEnv.mt`, apply's `Grant` post, the chain's
  `grantTTLMt`, `grantTTL_idem`); then (B) whole; then the grant commit step and `LeaseGrant.spec`; texts 3, 4,
  `srvWlg`; `leaseRenewAsPrimary`'s mint.
- **¬leasesNoExpiry consumers** (for E's statement packet): still none that discharges the guard. Text 2′ makes
  `srvLessorEpoch`'s primary arm a pass-through of the guarded record, beside pg44's (`promote_finishQ`,
  `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`, `leasePromote.spec`, `ApplyLeasePrimary` (now keeps it)). The
  first consumer stays S9's.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no `sorry` in the tree (the
  temporary one at `lessor__Promote.lean` toggled by text for the builds, off).

## pg57 (2026-12-11, promise ghost session 57: S8c's `leaseTTLsMt` pure pieces; the posts stopped, ledger pg57)

- **Read:** pg56, ledger pg53 ((B) approved), pg54 (`leaseTTLsMt` approved), pg55 (rows), pg56 (`grantTTLMt`'s path).
  coordinator-E #84 7607356144: pg56 approved (`grantTTLMt` as written, conjoined in `grantPost`, `dispatch.spec`,
  `Apply.spec`); recorded in ledger pg56's decision line.
- **Walk (before any edit; `tmp/fpwalk.py`, `tmp/fppath.py` on `tmp/pg24/tcb.json`), rows in ledger pg56:**
  `dispatch.spec`, `Apply.spec`: no axiom reaches them. `grantPost`: 4 axioms, all premise side (the post of the
  applier's `LeaseGrant` triple, inside `isServerReadM`/`srvPeerServeOk`/`memberUpL` in their pres): `EtcdServer.
  leaseTimeToLive`, `EtcdServer.rangeStream`, `etcd_dist.NewPeerHandler_dist`, `etcd_dist.Serve_dist` (text 1b's
  rows). No claim-more row.
- **Done (approved texts, exact):** `apply.grantTTLMt` (`apply/Chain.lean`, after `grantTTLOk_of`) with
  `grantTTLMt_kind`/`_rejected`/`_v2`/`_of`; `leaseTTLsMt` (`KVModelDefs.lean`, after `leaseTTLsGeReq_congr`) with
  `_nil`/`_of_ids_nil`/`_sub`/`_congr`; `lease.grantTTL_idem` (`lease/LeaseRecord.lean`); `AEnv.mt : w64 := W64 2`
  (last field). Nothing uses them yet.
- **Stopped (ledger "2026-12-11 pg57 (S8c)", decision pending):** before editing the three posts. The chain's producer
  (`applierV3backend.LeaseGrant`) needs `isApplyLessor`'s `mt` to be `E.mt`, and its producers (`snap_isApplyLessor`
  at `NewServer.lean:2017`, `NewServerR.lean:2153`, `SnapApplyOpts.lean:128`) need the lessor's cell `lF
  "minLeaseTTL" lp ↦□ E.mt`, which no server predicate carries (`NewLessor`'s post cell is dropped; `applySnapshot.spec`
  takes `lessorCfg lp` only; `lease.minTTLCfg_mt` unused; no server env sets `AEnv.mt`). Proposed: `isApplyLessor`'s
  `mt` (approved in substance), the cell as a premise of `isApplyLessor_of_lessorInv`/`snap_isApplyLessor`/
  `lessor_apply_contract` (an exported result of `Results.lean`), and, new, `srvLpFix`'s `E.mt = γk.lt.mt` with
  `applySnapshot.spec`'s pre (and its source) keeping the cell at `ρ.rd.kv.lt.mt`, produced at
  `NewServer`/`NewServerR` from `NewLessor`'s post, `cfg.MinLeaseTTL' = lease.minTTLSecsOf scfg` and `minTTLCfg_mt`.
- **Builds:** VM narrow green (`tmp/pg44/pg57-n2.log`); the cone against `f8be30a731` (`tmp/pg44/pg57-c1.log`, with
  the temporary `sorry`): green (106 leaves); `etc/tier-check.py --check`: ok (191 known).
- **Next:** E's ruling on pg57; then the three posts (`grantTTLMt`), `isApplyLessor`'s `mt` and its server source;
  the five places (`srvRestAt` at `E.mt`, `bkRestAtL`, `bkRestAtNAL`, `imageLeasesAt`/`T`), the restart consumers
  with `grantTTL_idem`; then (B) whole (`LessorTimeNames.wt`, `lease.ttlRec`, `lessorTtlPin`, `srvWlt`, the three
  laws, `Grant`'s TTL wand, `Renew`'s nil arm, `GrantTtlEv`, the `NewLessor`/`Recover` arms); the grant commit step
  and `LeaseGrant.spec`; texts 3, 4, `srvWlg`; `leaseRenewAsPrimary`'s mint.
- **¬leasesNoExpiry consumers** (for E's statement packet): still none that discharges the guard. The pass-throughs of
  the guarded record stay pg56's: `promote_finishQ`, `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`,
  `leasePromote.spec`, `ApplyLeasePrimary` (keeps it), `srvLessorEpoch`'s primary arm (text 2′). The first consumer
  stays S9's.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no `sorry` in the tree (the
  temporary one at `lessor__Promote.lean` toggled by text for the builds, off).

## pg58 (2026-12-11, promise ghost session 58: pg57 approved; its server source stopped, ledger pg58; (B)'s pins)

- **Read:** pg57, ledger pg53-pg57. coordinator-E #84 7607631604: pg57 approved (items 1-3) on two conditions, recorded
  in ledger pg57's decision line: (a) `etc/importers.py --uses lessor_apply_contract Results.lean`: `Results` only, no
  use to discharge (recorded in pg57); (b) the landing-table line, added to ledger pg57: "`lessor_apply_contract`
  (`Results.lean`): exported statement, new premise (the lessor's `minLeaseTTL` cell)".
- **Stopped (ledger "2026-12-11 pg58 (S8c)", decision pending)** before any edit of pg57's items 1-3: their source,
  `cfg.MinLeaseTTL' = lease.minTTLSecsOf scfg` at `NewServer`/`NewServerR`, is not provable. The lessor's minimum is
  `int64(math.Ceil(minTTL.Seconds()))`; the local `Seconds_ptr.spec` keeps three of Perennial's four conjuncts, and
  Perennial's fourth (needed by `float64Trunc_ceil_seconds_exact`) holds only below `2^53` ns, which neither
  `lease.minTTLCfg` (`≤ 946080000·10^9`) nor `bootCfg` gives. Proposed: `Seconds_ptr.spec` back to Perennial's exact
  post; `minTTLCfg` `+ sint.Z (minTTLOf cfg) < 2^53`; a law `lease.minTTLsecs_eq`. Fingerprint walk: `minTTLCfg`,
  `Seconds_ptr.spec`, `srvLpFix`, `applySnapshot.spec`, `lessor_apply_contract`: reached by no axiom. So items 2
  (the three posts' `grantTTLMt E.mt`) and 3 (the five places, `AEnv.mt` in `srvRestAt`, the restart consumers) wait
  too: the chain's producer needs `isApplyLessor` at `E.mt`, whose server producers need the cell at `E.mt`.
- **Done ((B), ledger pg53's approved texts, exact):** `LessorTimeNames.wt` (last field; allocated in
  `NewLessorAlloc` at the placeholder `fun _ => True` until `NewLessor.spec` takes `Wt`); `lease.ttlRec`,
  `lease.lessorTtlPin` (`InvLessor.lean`, after `lessorTimePins`) with `ttlRec_of_pin`, `ttlRec_pin` (after
  `lessorPinT_agree`); `srvWlt` and `ttlK_of_ttlRec` (`LeaseTimeGhost.lean`, after `srvWlp`). Nothing uses them yet. Also `srvWlt_elim` (its revocable arm, a helper of `ttlK_of_ttlRec`);
  `LessorTimeNames`' `countable`/`decEq` gain `wt`.
- **Builds:** VM narrow green (`tmp/pg44/pg58-n3.log`); the cone against `714694adbf` (`tmp/pg44/pg58-c1.log`, with
  the temporary `sorry`): green (230 leaves); `etc/tier-check.py --check`: ok (191 known).
- **Next:** E's ruling on pg58; then pg57's items 1-3 (`Seconds_ptr.spec`'s fourth conjunct, `minTTLCfg`'s `2^53`,
  `minTTLsecs_eq`, then `isApplyLessor`'s `mt`, the premises, `srvLpFix`, `applySnapshot.spec`'s cell), the three
  posts (`grantTTLMt`), the five places and the restart consumers (`grantTTL_idem`); then the rest of (B):
  `NewLessor.spec`'s `Wt` (the allocation's placeholder replaced; its pre needs the restart tie), `Grant`'s TTL wand,
  `Renew`'s nil arm, `Recover`'s pre, `ttlTie`'s record, `GrantTtlEv`; the grant commit step and `LeaseGrant.spec`;
  texts 3, 4, `srvWlg`; `leaseRenewAsPrimary`'s mint.
- **¬leasesNoExpiry consumers** (for E's statement packet): still none that discharges the guard. The pass-throughs of
  the guarded record stay pg56's: `promote_finishQ`, `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`,
  `leasePromote.spec`, `ApplyLeasePrimary` (keeps it), `srvLessorEpoch`'s primary arm (text 2′). The first consumer
  stays S9's.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no `sorry` in the tree (the
  temporary one at `lessor__Promote.lean` toggled by text for the builds, off).

## pg59 (2026-12-11, promise ghost session 59: pg58 approved and applied; pg57's items in WIP; `Apply.spec` stopped, ledger pg59)

- **Read:** pg58, ledger pg56-pg58. coordinator-E #84 7608011188: pg58 approved (1-3), recorded in ledger pg58's decision
  line.
- **The check (before any edit):** `lease.minTTLCfg` reaches no `Spec/**/TopLevelRobustness.lean` statement. Import
  closure (`tmp/pg59/closure.py`): the etcd/k8s statement files import `LeaseCfgApi` transitively, but `etc/theorem-tcb.py`
  on `etcd_restart_robust_single_process`, `k8s_safe_nocrash`, `k8s_robust_single_process`, `etcd_kv_safe_nocrash`
  (`tmp/pg59/tcb/`): `minTTLCfg` in no premise; only in comments of axiom vocabulary. `etcd_robust.spec`'s named
  definitions (`Deployment`, `BootFacts`, `EtcdEnv`, `ServerStart`, `etcdEnvAssumption`) mention it nowhere (grep:
  its only non-comment uses are the `NewServer*` specs' premises, `MemberDir.cfgOk` and the proofs' discharges
  `lease.minTTLCfg_of _ rfl rfl rfl …` at the deployments' 1.5·10^9 ns, which `decide` still proves).
- **Done (main branch, green):** pg58 1-3 exact: `time.Duration.Seconds_ptr.spec`'s post Perennial's again (fourth
  conjunct), its proof `exact Hf`; `lease.minTTLCfg` `∧ sint.Z (lease.minTTLOf cfg) < 2 ^ 53` (last), `minTTLCfg_mt`
  reprojected; `lease.minTTLsecs_eq` (`LeaseCfgApi.lean`, after `minTTLsecs_le`; not used yet); `NewServer`/`NewServerR`
  pass `minTTLsecs_le` the post's first four conjuncts.
- **WIP (`lease-promise-ghost-s8-wip/2026-12-11`, unbuilt, red):** pg57 (1) `isApplyLessor le γ mt …` (Grant post
  `t = grantTTL mt ttl`), `isApplyLessorAny` `∃ mt RO`, `backendOptsOk`/`authIs`/`newAuthApplierV3.spec`/`InvRead`/
  `InvBuild`/`InvStart`/`ReadOn` at `E.mt`, the `isApplyLessorAny_of` callers; (2) the cell premise in
  `isApplyLessor_of_lessorInv`, `snap_isApplyLessor` (implicit `mt`), `lessor_apply_contract`; (3) `srvLpFix`'s `E.mt =
  γk.lt.mt` with `srvLpFix.mt`, the literal environments' `mt := ρ.rd.kv.lt.mt` (`NewServer`, `NewServerR`),
  `snap_backendOptsOk`'s cell at `ρ.kv.lt.mt`; pg56: `grantPost`, `dispatch.spec` with `grantTTLMt E.mt`, proved in
  `applierV3backend__LeaseGrant.lean`.
- **Left:** the cell's source: `srvSnapRO` (at `E.mt`; `srvSnapRO_succ` keeps it by `beSucc`'s `onBe`),
  `applySnapshot.spec`'s pre at `ρ.kv.lt.mt` (from `srvSnapRO` by `srvLpFix.mt`), `SnapApplyWalk`/`SnapApplyPost`
  threading, `NewServer`/`NewServerR` from `NewLessor`'s dropped `-` cell (`NewServer.lean:883`, `NewServerR.lean:1007`)
  by `minTTLsecs_eq`, and the `snap_isApplyLessor` calls (`NewServer.lean:2018`, `NewServerR.lean:2154`) framing it; the
  `srvSnapRO` destructurings (`InvRun`, `StopShutdown`, `ApplyAllSnap`, `ApplyAllSnapLemmas`, `SnapRO`); `dispatch`'s
  proofs of `grantTTLMt`; `Apply.spec` (ledger pg59); pg54's five places, `AEnv.mt` in `srvRestAt`, restart consumers.
- **Stopped (ledger "2026-12-11 pg59 (S8c)", decision pending):** `Apply.spec`'s post binds `out : ApplyOut`, no `o`;
  proposed `∀ o skip, out = .dispatched o skip → grantTTLMt E.mt rq v3 o t`.
- **Builds:** VM narrow green (`tmp/pg44/pg59-n1.log`); the cone of the main commit against `94808f06d9`
  (`tmp/pg44/pg59-c1.log`, 101 leaves, with the temporary `sorry`): green; `etc/tier-check.py --check`: ok (191 known).
  The WIP is not built (no errors known yet).
- **¬leasesNoExpiry consumers:** unchanged from pg58 (none discharges the guard; pass-throughs `promote_finishQ`,
  `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`, `leasePromote.spec`, `ApplyLeasePrimary`, `srvLessorEpoch`'s
  primary arm). The first consumer stays S9's.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no `sorry` in the tree (the
  temporary one at `lessor__Promote.lean` toggled by text for the builds, off).

# pg60

## pg60 (2026-12-11, promise ghost session 60: S8c's cell source and `Apply.spec` written; WIP, red at three fixed lines, unbuilt since)

- **Read:** pg59, ledger pg56-pg59. coordinator-E #84 7608376907: pg59 approved (`Apply.spec`'s post gains `∀ o skip,
  out = .dispatched o skip → grantTTLMt E.mt rq v3 o t`), recorded in ledger pg59's decision line.
- **Done (WIP `lease-promise-ghost-s8-wip/2026-12-11`, on pg59's WIP):**
  - the cell's source: `srvSnapRO` gains `lease.lF go!"minLeaseTTL" lp ↦□ E.mt` (after `lessorCfg`); `srvSnapRO_succ`
    keeps it (`onBe`'s `mt`, `e10`); the destructurings (`SnapRO`, `ApplyAllSnapLemmas`' dash count, `ApplyAllSnap`'s
    `#HlpMt`; `InvRun`/`StopShutdown` end in `-` before it, unchanged);
  - `applySnapshot.specSnapM`'s pre gains `lease.lF go!"minLeaseTTL" lp ↦□ ρ.kv.lt.mt` (pg57 (3)); its proof's
    destructuring; `srvSnapApplied_of_walk`'s premise (`SnapApplyPost.lean`), passed to `snap_backendOptsOk` by `iframe #`;
    `ApplyAllSnap` gives it from `srvSnapRO`'s cell by `srvLpFix.mt` (`srvFieldsAtM`'s env, `%Henv0`);
  - `NewServer`/`NewServerR`: `Hmteq : minTTLsecs = ρ.rd.kv.lt.mt` by `lease.minTTLsecs_eq`; `NewLessor`'s cell kept
    (`#Hlmt0`), `#Hlmt` at `ρ.rd.kv.lt.mt`, framed into `snap_isApplyLessor` and the `srvSnapRO` construction;
  - `dispatch`'s proofs of `grantTTLMt` (the join's clause, `grant_same`'s `_v2`/`_kind`, the rejections, the
    non-grant arms; the grant arm keeps `grantPost`'s);
  - `Apply.spec` (approved text) and its proof (`apply.exPure_imp`); `ApplyRec`'s restated contract at the new post,
    weakened by `apply.exPure_and_left` (`Chain.lean`, both new pure-BI lemmas) for the package's `Apply.spec` (unchanged).
- **Builds:** VM narrow `tmp/pg44/pg60-n1.log`: red, four errors, all fixed in the tree after the build (unbuilt):
  `apply/LessorDerive.lean:344:30` (`mt0` gone after `subst Hmteq'`: now `mt`), `:345:6` (`iframe Ht`, a follow-on of
  `:344`; if it stays, `Ht`'s TTL is at the `Grant` post's `mtg`: frame by the agreed cell), `apply/applierV3Capped__LeaseGrant.lean:73:18`
  and `apply/applierV3Corrupt__LeaseGrant.lean:73:18` (`grantTTLMt_rejected` conjoined). Their importers (the server
  files above) were not reached. No cone run.
- **Left:** narrow build to green (then the server files' errors, if any: `ApplyAllSnap`'s `%Henv0` position,
  `NewServer*`'s `iExactEq Hlmt0`, `SnapApplyOpts`' `rw [srvLpFix.mt hfix]`, `uberApplier__Apply`'s `ihave` after `simp
  only`); the cone (`tmp/pg45/cone.sh` with base `05f48553fe`); `etc/tier-check.py --check`; fast-forward
  `lease-promise-ghost/2026-12-10`, delete the WIP branch. Then pg54's five places, `AEnv.mt` in `srvRestAt`, the
  restart consumers.
- **¬leasesNoExpiry consumers:** unchanged from pg58 (none discharges the guard; pass-throughs `promote_finishQ`,
  `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`, `leasePromote.spec`, `ApplyLeasePrimary`, `srvLessorEpoch`'s
  primary arm). The first consumer stays S9's.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no `sorry` in the tree (the
  temporary one at `lessor__Promote.lean` toggled by text for the build, off).

# pg61

## pg61 (2026-12-11, promise ghost session 61: S8c's cell source and `Apply.spec` green; fast-forwarded)

- **Read:** pg60, ledger pg56-pg59 (all approved).
- **Done:** `apply/LessorDerive.lean`'s last two `mt0`s (the `restGrantT` rewrite and `Hcl`'s record, `:351`, `:353`)
  now `mt` (gone after `subst Hmteq'`, as at `:344`). No other edit: pg60's other three fixes and the server files
  (`ApplyAllSnap`'s `%Henv0`, `NewServer*`'s `Hlmt0`, `SnapApplyOpts`' `rw [srvLpFix.mt hfix]`, `uberApplier__Apply`'s
  `ihave`) compiled as written.
- **Builds:** VM narrow (pg60's 18 targets) green (`tmp/pg44/pg61-n1.log`); the cone against `05f48553fe`
  (`tmp/pg44/pg61-c1.log`, 106 leaves, with the temporary `sorry`): green; `etc/tier-check.py --check`: ok (191 known).
  The `sorry` warnings in the logs are the temporary one (`lessor__Promote.lean:209`) and two already on the branch
  before S8c (`MemstorageApi.lean:92`, `EtcdServer__revokeExpiredLease.lean:210`, "KV-DEP: §10 expiry evidence").
- **Branches:** `lease-promise-ghost/2026-12-10` fast-forwarded to the WIP's head (pushed, no force); the WIP branch
  `lease-promise-ghost-s8-wip/2026-12-11` deleted (local and remote).
- **Plan for step 4 (all approved, pg54/pg55; not started):**
  1. `leaseTTLsMt mt T f` conjoined beside `leaseTTLsGeReq T f` in the five places: `srvRestAt` (`InvRest.lean:969`,
     at `E.mt`; `srvRestAt_open`/`srvRestB` (`:1169`, `:1224`, `:1239`) follow), `bkRestAtL` (`RestLeased.lean:30`),
     `bkRestAtNAL` (`InvImage.lean:197`, `:230`; the approved row), `imageLeasesAt`/`T` (`ImageLeases.lean:53`, `:61`),
     `imageLeasesOn_recs` (`RestartLeasesOn.lean`). The `nil` producers by `leaseTTLsMt_of_ids_nil` (`InvRest.lean:1331`,
     `InvImage.lean:108`, `ImageLeases.lean:94`); the transports by `leaseTTLsMt_sub`/`_congr`.
  2. The apply step (`InvRest.lean:1426-1470`, `srvRestB`'s snoc): its existential's `grantTTLOk rq t` gains
     `apply.grantTTLMt E.mt rq v3 o t` (from `Apply.spec`'s new post, at the dispatched outcome); a
     `dispatchTableA_mt` beside `dispatchTableA_ttls` gives `leaseTTLsMt E.mt` of the new table.
  3. The image's and the snapshot's copies (`SnapApplyPost`, `SnapApplyRest`, `SnapRecvOn`, `StopImage`, `ImageClass`,
     `AppliedTable`, `ApplyCmpArm`, `ApplyRDefs`, `KVModelM`, `SnapSendBranch`: the other `leaseTTLsGeReq` users)
     carry it unchanged, `mt` the cluster's `ρ.kv.lt.mt` (`srvLpFix.mt`).
  4. The restart consumers (`lessor_rd_alloc`'s `hrq`, `Recover`'s `reqOf`): the recovered record `grantTTL mt
     (grantTTL mt req) = grantTTL mt req` by `lease.grantTTL_idem`.
- **¬leasesNoExpiry consumers:** unchanged from pg58 (none discharges the guard; pass-throughs `promote_finishQ`,
  `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`, `leasePromote.spec`, `ApplyLeasePrimary`, `srvLessorEpoch`'s
  primary arm). The first consumer stays S9's.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no `sorry` in the tree (the
  temporary one at `lessor__Promote.lean` toggled by text for the builds, off).

# pg62

## pg62 (2026-12-11, promise ghost session 62: S8c step 4 started; stopped at the snapshot certificate's `mt`, ledger pg62)

- **Read:** pg61's plan, ledger pg54/pg55 (approved).
- **Done (WIP `lease-promise-ghost-s8-wip/2026-12-11`, on `a347547a75`, red):**
  - the five places: `srvRestAt` (`⌜leaseTTLsGeReq T f ∧ leaseTTLsMt E.mt T f⌝`), `srvRestAt_open`/`srvRestB_open`/
    `_close`, `srvRestB_init` (`leaseTTLsMt_of_ids_nil`); `bkRestAtL` (`γk.lt.mt`) and `bkRestAtL_of_rb`; `bkRestAtNAL
    mt T …` (the approved row, `mt` first) with `bkRestAtL_of_nil`, `imageRestAt` (`γk.lt.mt`), `imageRestAt_rest`,
    `imageAt_kv_congr` (a new premise `γk.lt.mt = γk'.lt.mt`; no caller); `imageLeasesAt`/`imageLeasesAtT`
    (`γr.kv.lt.mt`), `imageLeasesAt_of_nil`; `imageLeasesAtT_recs`/`imageLeasesAt_recs` gain a last conjunct, each
    record's TTL `grantTTL γr.kv.lt.mt` of its table entry; `imageRestAtOn` (`ImageOn.lean`) and `imageRestAtG`
    (`robust/ImageClass.lean`) at `γk.lt.mt`; `SnapRecvOn`'s `bkRestAtNAL_*` lemmas (an implicit `mt`;
    `imageLeasesAtT_of_NAL` at `γr.kv.lt.mt`); `restartNames_bkRestAtL`/`_bkRestAtNAL` (`kvCongr`'s `lt`),
    `srvRest_restart` (a premise `E.mt = γr.kv.lt.mt`), `srvRestM_restart` (`HbkR` at `E.mt`), `NewServerR`'s `HbkR`
    at `ρ.rd.kv.lt.mt`;
  - the snoc: `dispatchTable_mt`/`dispatchTableA_mt` (`AppliedTable.lean`); `srvRestB_applyG` and `srvRestT_applyG`
    take `Apply`'s record `⌜grantTTLOk rq t ∧ ∀ o skip, out = .dispatched o skip → grantTTLMt E.mt rq v3 o t⌝`;
    `apply.Apply.specRec` keeps that conjunct (no `exPure_and_left`; its skipped arm vacuous), and so does
    `Apply_specRec_win`;
  - the other users' hypotheses (`hfb`/`hf`) and opened pures conjoined (`ApplyCmpArm`, `RestOn`, `ApplyRDefs`,
    `KVModelM`, `SnapApplyPost`, `SnapApplyRest`, `SnapSendBranch`, `StopImage`); `revokeA_drop` both sides;
    `srvRest_applyP0` gives `grantTTLMt_kind`.
- **Stopped (ledger pg62, pending):** the snapshot receive (`SnapRecvOn.lean:622`, `ApplyAllSnapLemmas.lean:222`) needs
  the certificate's `mt` to be the receiver's; `srvImageOn`/`srvImage` pin the certificate's KV names on `c0`/`ch0`/
  `log0` only. Proposed: `SrvRaft.mt`, `srvImageOn`/`srvImage`'s `γk.lt.mt = γ.mt`, `kvInv`'s `γk.lt.mt = γ.raft.mt`
  (the `authOn` pattern). Also for E: step 4's restart consumers (`lessor_rd_alloc`'s `hrq`, `Recover.spec`'s
  `reqOf`) have no approved text stating the recovered equality.
- **Not done:** the sender's `bkRestAtM`/`mergedImgM`/`bkRestIf_of_rb` (need `E.mt = γr.kv.lt.mt`), the receive path,
  `RestartLeasesOn`'s `imageLeasesOn_recs` (its `obtain` of `imageLeasesAtT_recs` and its `bkRestAtNAL` at
  `γr.kv.lt.mt`), `EtcdServer__applySnapshot`'s and `NewServerR`'s `obtain`s of `imageLeasesAtT_recs` (one conjunct
  more), the crash path (`dist/crash/BackendImage.lean`'s `bkRestAtNAL_other`: implicit, likely fine).
- **Builds:** VM narrow `tmp/pg44/pg62-n1.log`: two errors (`ApplyRec.lean:259`, `InvRest.lean:1446`), fixed;
  `tmp/pg44/pg62-n2.log`: red at one error, `InvImage.lean:345` (`dbImage_kv_congr`: the certificate's names
  congruence on `c0`/`ch0`/`log0` cannot carry `bkRestAtNAL`'s `γk.lt.mt`, the same defect as ledger pg62), which
  stops every module above `InvImage` (none of the others was reached). No cone run; no tier check.
- **`revokeExpiredLease`'s committed `sorry`** (`EtcdServer__revokeExpiredLease.lean:210`, `ihave #HGe : expiryEvK
  ρ.kv lid`, "KV-DEP: §10 expiry evidence"; from `55f1cf0e3b0`, 2026-12-08, `kvDepInv`, not from `411b2edbfc`, which
  only shifted it): it needs the expiry evidence `expiryEvK ρ.kv lid` (`InvRequest.lean:1552`: `□ ∀ X, validUntilK
  γk lid X -∗ realTimeLbK γk X`, real time past every promise of the lease), which `revokeEvOwn_some` hands to the
  deposited revocation (`depositAU`'s `kvAu1G … (fun _ => expiryEvK γk id)`). The swap branch has none because its
  `57115e2940` (r55, "lean's revoke contract") dropped `expiryEvK` from `revokeEvOwn`'s some arm (£ 1 only),
  deferring it: "S9 restores it on `lease-promise-ghost`". The closing stage is **S9**: its source is
  `expiryEvK_of_commit` (`LeaseTimeGhost.lean:168`, proved) at the revocation's commit, which needs
  `promisesPastUpTo γk lid c` from `Expired`'s seal (`closeOkK_of_seal`, S9's close, and 5e's real `Wg` for leases
  granted in the sealed epoch) and `promiseClaim.law`; it cannot be closed in `revokeExpiredLease` itself before the
  commit (the evidence is a commit-time fact), so S9 either moves the `ihave` to the commit (the deposit's firing, with
  `expiryEvK_of_commit`) or gives `revokeEvOwn` the `promisesPastUpTo` it proves from. **Reached by exported
  results:** yes. `EtcdServer.wp_revokeExpiredLease` (server `Link.lean:4006`) is `wp_revokeExpiredLeases`' callee
  (`:4012`), which `srvRevokeOpen_intro` passes in the dist example (`dist/server/AdequacyMember.lean:107`), in
  authlease's and leaseexpiry's `MainLinked.lean`; `etc/tcb-baseline.txt` has no `sorry
  EtcdServer.revokeExpiredLease.wp_proof` line (this branch's baseline was not updated for it). It must go before the
  branch lands: **on the plan as S9's first item** (with R4, `xS3` at the server).
- **¬leasesNoExpiry consumers:** unchanged from pg58 (none discharges the guard; pass-throughs `promote_finishQ`,
  `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`, `leasePromote.spec`, `ApplyLeasePrimary`, `srvLessorEpoch`'s
  primary arm). The first consumer stays S9's.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed (`bkRestAtNAL`'s row is the approved one);
  no axiom; no new `sorry` (the temporary one at `lessor__Promote.lean` toggled by text for the builds, off).

# pg63

## pg63 (2026-12-11, promise ghost session 63: E's pg62 rulings recorded; `SrvRaft.mt`'s walk has a post-side row; stopped before editing, ledger pg63)

- **Read:** pg62, ledger pg62; coordinator-E's rulings (#84 7608895673), recorded in ledger pg62's decision line:
  (1) `SrvRaft.mt` on the `authOn` pattern, walk first, stop on a post-side row; (2) the restart consumers by (B)'s
  backend-record wand on `NewLessor`/`Recover`, discharged from `leaseTTLsMt` + `grantTTL_idem`, no new text, with (B)'s
  restart arms, after step 4 is green; (3) `revokeExpiredLease.lean:210`'s `sorry`: a landing blocker, S9's first item.
- **The walk** (`tmp/pg63-walk.sh`, `tmp/pg63-path.sh`; outputs `tmp/pg63/walk-*.txt`): `srvImageOn` 3 axioms
  (`bootstrap.wp_proofRestart`: **post**, the snapshot directory's handle `snapDirInvH … (srvImageM γ)` given back,
  a pass-through of the pre's invariant; `NewPeerHandler_dist`: pre, its storing side inside the pre's `trState`
  invariant at the network's own `img`; `Serve_dist`: pre); `srvImage`, `kvInvOff`: no axiom; `kvInv`: the 24 axioms
  of pg55's `gsInvK` row, premise side (`New_user_dist`'s post occurrence under `wgsGuard`'s antecedent: claims less);
  `SrvRaft`: 28, read only through those two. Rows in ledger pg63.
- **Stopped (ledger pg63, pending, for Frans with the cindex2 packet):** the post-side row of `bootstrap.wp_proofRestart`.
  No Lean edit this session: the WIP is pg62's tree (red at `InvImage.lean:345`, `dbImage_kv_congr`).
- **Next once pg63 is ruled:** `SrvRaft.mt` (`SrvRaftLog.lean:91`), the certificates' and `kvInv`/`kvInvOff`'s
  conjuncts, the allocators (`srvLogInv_alloc`, `NewServerAlloc`/`NewServerAllocOn`: `ρ.kv.lt.mt`); then pg62's
  leftovers: the receive path (`SnapRecvOn.lean:622`, `ApplyAllSnapLemmas.lean:222`, `dbImage_kv_congr`), the
  sender's `bkRestAtM`/`mergedImgM`/`bkRestIf_of_rb` (`E.mt = γr.kv.lt.mt` by `srvLpFix.mt`), the `obtain`s of
  `imageLeasesAtT_recs` (`RestartLeasesOn`, `EtcdServer__applySnapshot`, `NewServerR`); narrow, cone against
  `a347547a75`, tier check; fast-forward. Ruling (2) after that.
- **¬leasesNoExpiry consumers:** unchanged from pg58 (none discharges the guard; pass-throughs `promote_finishQ`,
  `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`, `leasePromote.spec`, `ApplyLeasePrimary`, `srvLessorEpoch`'s
  primary arm). The first consumer stays S9's.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no new `sorry` (the temporary
  one at `lessor__Promote.lean` off). `revokeExpiredLease`'s committed `sorry` stays S9's first item (ruling 3).

# pg64

## pg64 (2026-12-11, promise ghost session 64: `SrvRaft.mt` applied; S8c step 4 green)

- **Read:** pg62, pg63, ledger pg62/pg63; coordinator-E's ruling (#84 7609021012): proceed with `SrvRaft.mt`; the
  post-side row of `bootstrap.wp_proofRestart` (a pass-through) joins the Frans bundle; landing waits for Frans.
  Recorded in ledger pg63's decision line.
- **Done:**
  - `SrvRaft.mt : w64 := W64 2` (`SrvRaftLog.lean`); `srvLogInv_alloc` takes `mt` (post `γr.mt = mt`), its three callers
    (`NewServerAlloc`, `NewServerAllocOn` ×2) pass `lt.mt`.
  - The certificates: `srvImageOn` (`ImageOn.lean`) and `srvImage` (`InvImage.lean`) gain `∧ γk.lt.mt = γ.mt`;
    `dbImage_kv_congr`/`dbImageOn_kv_congr` take `γk.lt.mt = γk'.lt.mt`; `srvImage_of_dbImage`/`dbImage_of_srvImage`
    take `γk.lt.mt = γ.mt`.
  - `kvInv`/`kvInvOff`: `⌜γk.lt.mt = γ.raft.mt⌝`, placed **outside** the invariant, last (beside `kvDepInv`/
    `leaseTimeInvK`), not in the `kvMainN` body as `authOn`: the same text, but readable without opening the
    invariant (`kvInv_mt`, `kvInvOff_mt`) and breaking no opening's destructuring (26 `icases` patterns gained a
    trailing `-`). The allocators `kvInvOn_alloc`, `kvInv_alloc_boot`, `kvInvOn_alloc_boot` take `hmt`;
    `kvInv_congr` uses `kvCongr`'s `lt`.
  - Step 4's leftovers: the receive path (`SnapRecvOn.snapRecv_imageOn`, `ApplyAllSnapLemmas`: `bkRestAtNAL
    γr.kv.lt.mt`, the certificate's `mt` the member's by `kvInv_mt`); `NewServerR`'s `dbImageOn_kv_congr` (`h3` by
    `kvCongr`'s `lt` and `kvInv_mt`); the sender: `bkRestAtM mt …` (a parameter `mt`, first; `leaseTTLsMt` beside
    `leaseTTLsGeReq`), `mergedImgM` at `γr.kv.lt.mt`, `bkRestAtM_of_obs`/`bkRestIf_of_rb`/`stop_obs` take
    `E.mt = γr.kv.lt.mt`, from the new `isServerM_mt` (`AppliedOn.lean`, `srvEnvOk`'s `srvLpFix.mt`);
    `MergedImageOn` gives the certificate's conjunct by `kvInv_mt`; `RestartLeasesOn`'s `imageLeasesAtT_of_bkRestAtNAL`
    and `imageLeasesOn_recs` at `γr.kv.lt.mt`; the `obtain`s of `imageLeasesAtT_recs` (`EtcdServer__applySnapshot`,
    `NewServerR`) take the new conjunct; `applySnapshot`'s `hfT` at `E.mt` by `isServerM_mt`.
- **Builds:** VM narrow (`tmp/pg44/pg64-n1..n4.log`): n4 green (47 targets); the cone against `a347547a75`
  (`tmp/pg44/pg64-c1.log`, 105 leaves, with the temporary `sorry`): green; `etc/tier-check.py --check`: ok (191 known).
- **Fast-forwarded:** `lease-promise-ghost/2026-12-10` to this commit; the WIP branch deleted (local and remote).
- **Next:** ruling (2) of #84 7608895673, (B)'s restart arms: `NewLessor`/`Recover`'s backend-record wand,
  discharged by the server from `leaseTTLsMt` + `grantTTL_idem` (`imageLeasesAtT_recs`' new last conjunct gives the
  records' `grantTTL γr.kv.lt.mt`). Not started (budget). Landing waits for Frans (pg55's and pg63's rows) and S9
  (`revokeExpiredLease.lean:210`'s `sorry`, its first item).
- **¬leasesNoExpiry consumers:** unchanged from pg58 (none discharges the guard; pass-throughs `promote_finishQ`,
  `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`, `leasePromote.spec`, `ApplyLeasePrimary`, `srvLessorEpoch`'s
  primary arm). The first consumer stays S9's.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed beyond the approved rows (pg55
  `bkRestAtNAL`, pg63 `srvImageOn`); no axiom; no new `sorry` (the temporary one at `lessor__Promote.lean` off).

## pg65 (2026-12-11, promise ghost session 65: (B)'s restart arm for `NewLessor` green; `Recover`'s wand stopped, ledger pg65)

- **Read:** pg53, pg58, pg64; ledger pg53 ((B) approved), pg62 (ruling 2).
- **Walk (ledger pg65's table):** `NewLessor`/`newLessor`/`Recover`/`Grant`/`Renew` specs: no axiom; `isApplyLessor`,
  `grantPre`, `leLend`: pg53's 4 premise-side rows confirmed; `AEnv`: the 24, a new field read only through those;
  `ttlTie`/`lessorRdBody`: 21 axioms, all premise side (invariant content; `New_user_dist` under `wgsGuard`'s
  antecedent). No post-side row.
- **Done (branch `lease-promise-ghost/2026-12-10`, fast-forwarded; the WIP branch deleted):** `NewLessor.spec`/`specAt` and `newLessor.spec`/`specAt`: `Wt`,
  the backend-record wand (pre), `lessorTtlPin γl Wt` (post); `newLessor_alloc_at`/`newLessor_alloc` allocate the
  saved predicate at `Wt` (the `True` placeholder gone) and return the pin. The server: `NewServer` (`recs = []`) and
  `NewServerR` pass `srvWlt ρ.rd.kv`, the latter discharging the wand by `restart_ttlPin` (`NewServerRFacts.lean`, new:
  `srvReqLogLb_of_rlogLb`, `kvInv`'s `rlog` tie, `kvModel_eqv`, `imageLeasesAtT_recs`' last conjunct,
  `grantTTL_idem`); the pin is bound (`#HltPin`) and not yet kept. mvccfull's `runner.open`: `Wt := True`.
- **Stopped (ledger pg65, pending):** `Recover.spec`'s wand: no `Wt` and no minimum in its pre; proposed (R1) `Grant`'s
  shape (`∀ mt, lF "minLeaseTTL" lp ↦□ mt -∗ ttlRec γl id (grantTTL mt tr)`), (R2) `Wt` with the pin in the pre.
- **Builds:** VM narrow green (`tmp/pg44/pg65-n1.log`, 6 targets); the cone against `d93ca43b2f`
  (`tmp/pg44/pg65-c1.log`, with the temporary `sorry`): green (46 leaves); `etc/tier-check.py --check`: ok (191 known).
- **Next:** E's ruling on pg65; then `Recover`'s wand (and the server keeping `lessorTtlPin γl (srvWlt)`, discharging
  at `applySnapshot`), step 3 (`ttlTie γl` with the record: `lessorRdBody γl`, the readers' invariant allocated after
  the pin), `Renew`'s nil arm; `Grant`'s TTL wand and `GrantTtlEv` with text 4's `srvGrantEv` (not in the tree).
- **¬leasesNoExpiry consumers:** unchanged from pg58 (none discharges the guard; pass-throughs `promote_finishQ`,
  `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`, `leasePromote.spec`, `ApplyLeasePrimary`, `srvLessorEpoch`'s
  primary arm). The first consumer stays S9's.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no new `sorry` (the temporary
  one at `lessor__Promote.lean` off).

## pg66 (2026-12-11, promise ghost session 66: `Recover.spec`'s TTL-record wand (R1) green; `ttlTie` not started)

- **Read:** pg53, pg65; ledger pg53 ((B), `gsInvK`, `LeaseGrant.spec`, approved) and pg65, now approved as (R1)
  (coordinator-E #84 7609725506), recorded in ledger pg65's decision line with "re-check the 21 `ttlTie` rows against
  lean at landing".
- **Done (step 1, R1 exact):** `lease.lessor.Recover.spec`'s pre `+ □ (∀ (id tr : w64), ⌜(id, tr) ∈ recs.map (fun x =>
  (x.1, x.2.1))⌝ -∗ ∀ mt : w64, lease.lF go!"minLeaseTTL" lp ↦□ mt -∗ lease.ttlRec γl id (sint.Z (lease.grantTTL mt
  tr)))`, no new binder (the proof binds it, `#HTtl`; its reader is step 2's `ttlTie`). Plumbing: the server keeps
  `NewLessor`'s pin beside `lessorTimePins`, in `srvWPins` (`InvApplier.lean`: `lessorTimePins … ∗ lessorTtlPin γl
  (srvWlt γk)`; `srvWPins_revocable` restated, `srvWPins_wg`/`_wp` take the first half; `NewServer`/`NewServerR` build
  it from `#Hlpins` and `#HltPin`). `applySnapshot_walk`'s pre `+` the `minLeaseTTL` cell at `ρ.kv.lt.mt` and the
  records' `srvWlt` wand; the walk builds `Recover`'s wand from `srvWPins`' pin (`lessorEpoch`'s, `HpinsE`), the cell's
  agreement and `ttlRec_of_pin`. `applySnapshot` gives the wand by `restart_ttlPin` at the image's log `A'`
  (`imageLeasesAtT_recs`' last conjunct; `ρ.rd = γr` from `isServerM`), vacuously in the no-grant branch. mvccfull:
  `lessorEpochOff` keeps the pin at `Wt := True` (`runner.open` binds it; `runner.restore` builds the wand).
- **Fingerprint walk:** `lessorEpoch`, `srvSnapRO`, `lessorTtlPin` (and pg24's `srvWPins`): no axiom
  (`tmp/fpwalk.py` on `tmp/pg24/tcb.json`). `Recover.spec`: none (ledger pg65's table).
- **Builds:** VM narrow green (`tmp/pg44/pg66-n1..n4.log`); the cone against `b16f77649c` (`tmp/pg44/pg66-c1.log`, with
  the temporary `sorry`): green (100 leaves); `etc/tier-check.py --check`: ok (191 known).
- **Step 2 (`ttlTie γl` with the record) not started; found, for its order (no new text):**
  1. `ttlTie` holds a `ttlRec` of every live lease of every snapshot, so `Grant`'s snapshot (`ttlTie_insert`,
     `LessorLemmas.lean`) needs the new lease's record: `Grant.spec`'s TTL wand (ledger pg53's approved text) must come
     first, with its producers: apply's `Grant` triple's `GrantTtlEv` carrier (`AEnv`, `grantPre`, `leLend`,
     `srvLpFix`, `srvGrantTtlEv`), produced at `applyEntryNormal`'s grant arm with text 4's `srvGrantEv` (not in the
     tree), and `LessorDerive`; mvccfull's `Grant` from `lessorEpochOff`'s pin. pg65's "Next" missed this.
  2. `ttlRec` is not timeless (a saved predicate and `□ Φ …`), so `ttlTie` stops being timeless: the 12 openings of
     `lessorRdBody` that strip it (`#>Htie`: `InvLessor` ×2, `LessorHist` ×2, `LessorLemmas` ×5, `LessorRecoverLemmas`
     ×2, `LeasePrimaryOpsB`) keep it under `▷` (a timeless projection lemma to the old content, then strip).
  3. `ttlRec` and `lessorPinT` are declared after `ttlTie` in `InvLessor.lean`: `lessorPinT` moves to the first
     `defsHF` section (after `lessorPinR`), `ttlRec` before `ttlTie`; `lessorRdBody`/`lessorRdInv` take `γl`; the
     allocation order of `lessor_rd_alloc` (pg65) then.
- **Steps 3-4 not started** (`Renew`'s nil arm needs step 2's `ttlTie`; the grant commit step's `gsInvK` stamp at
  `τ0` and kept token: budget).
- **¬leasesNoExpiry consumers:** unchanged from pg58 (none discharges the guard; pass-throughs `promote_finishQ`,
  `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`, `leasePromote.spec`, `ApplyLeasePrimary`, `srvLessorEpoch`'s
  primary arm). The first consumer stays S9's.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed beyond the approved rows; no axiom; no new
  `sorry` (the temporary one at `lessor__Promote.lean` off).

## pg67 (2026-12-11, promise ghost session 67: S8c step 1, the grant commit step, stopped at its text; ledger pg67)

- **Read:** pg55, pg65, pg66; ledger pg22/pg23 (5e texts 1-4), pg53 ((B), `gsInvK`, `realTimeLbKO`, `LeaseGrant.spec`,
  approved); `notes/lease-promise-ghost-s5c.md`, `notes/lease-promise-ghost-s78.md` §2.2, §2.4, §3.
- **Stopped (ledger pg67, decision pending), before any Lean edit:** step 1 (the grant's commit step on `LeaseGrant`'s
  path: stamp at the client's `τ0`, the grant-once token kept for `LeaseGrant`'s post) has no approved text. §2.4
  gives it in prose; the commit (`kv_prop_auW_off`/`kv_prop_au_on`'s grant arms, `KVPropOff.lean:250,335`,
  `ProposeOn.lean:933,1014`) returns only its `Qr L`, which `reqPropOkL`'s client arm (off) and `reqPropOkOn`'s second
  arm (on) fix to the client's `kvRes`/`grantedRes`, and `raftRequest.spec` returns persistently (`□ Qh hm L`); no `τ0`
  reaches the commit; and `promiseOkK_grant`'s `stampOkK` at the grant's claim needs `register_mint` inside the commit
  (a registration before proposing is not ordered before the commit's log). Proposed: a new `grantOutK γk rq τ0 γg L`
  (the stamp, `stampOkK`/`promiseWitK`/`ttlK` at `kvClaim γk L`, the token left at `γg` by `kvRes`) conjoined to
  both arms' `Qr`, with binders `γg τ0` and the guarded bound `⌜rqRevGrantId … ≠ none⌝ → realTimeLbK γk τ0`
  (`stampOkK`, `ttlK` moved down to `InvRequest.lean`). fpwalk: `reqPropOkL`, `grantedRes` reached by 1 axiom,
  `monitorClusterVersions.wp_proof`, premise side (its proposals take the first arm).
- **Not started (the order):** steps 2-4. Steps 2-3 (text 4's `srvGrantEv`, text 3's `GrantEv`, `srvWlg`; (B)'s
  `GrantTtlEv`, `Grant.spec`'s TTL wand) do not depend on pg67 (their stamp is `gsInvK`'s `∃ τ0`) and could go first if
  E reorders; step 4 (`LeaseGrant.spec`'s success arm) needs pg67.
- **Builds:** none (no Lean edit). The tree is `ba0b78e7d6`'s (green per pg66).
- **¬leasesNoExpiry consumers:** unchanged from pg58 (none discharges the guard; pass-throughs `promote_finishQ`,
  `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`, `leasePromote.spec`, `ApplyLeasePrimary`, `srvLessorEpoch`'s
  primary arm). The first consumer stays S9's.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no `sorry` (the temporary one
  at `lessor__Promote.lean` off).

## pg68 (2026-12-11, promise ghost session 68: S8c steps 2-3 stopped at text 3's `leLend`; ledger pg68)

- **Read:** pg66, pg67; ledger pg22/pg23 (5e texts 1-4), pg53 ((B)), pg67; `notes/lease-promise-ghost-s78.md` §2.4,
  §3. Lean read: `AEnv`, `lpEv`, `grantPre`, `leLend` (`apply/Chain.lean`), `isApplyLessor` (`apply/Contracts.lean:444`),
  `applierV3backend__LeaseGrant.lean` (the lend's consumer), `srvLessorEpoch`, `srvLpFix`, `srvLeLend`, `srvWPins`
  (`InvApplier.lean`), `srvWp`/`srvWg`/`srvWlt` (`LeaseTimeGhost.lean`), `Grant.spec`.
- **Stopped (ledger pg68, decision pending), before any Lean edit:**
  1. Text 3's `leLend` right arm `⌜ε = uint.nat c⌝ ∗ □ (∀ id, E.GrantEv id ε -∗ lessorWg id ε)` cannot be given by
     `srvLeLend` outside `.revocable`: `srvLessorEpoch` (`E.LE` in every mode, `srvLpFix`) has `epochEnded ∨ ε = c`
     only under `⌜γk.lm = .revocable⌝ -∗`, else only `ε ≤ c`. Proposed 3′: the right arm `□ (∀ id, E.GrantEv id
     (uint.nat c) -∗ lessorWg id ε)` (the server rewrites `ε = c` in its revocable primary arm; `srvWlg = True` else).
  2. (B)'s `GrantTtlEv` "in `leLend`'s right arm" would leave a grant at an ended epoch without `Grant.spec`'s
     (unconditional) TTL wand, and its `∀ mt, cell ↦□ mt` has no cell in scope in the apply package (pg57's
     `isApplyLessor … mt`/`AEnv.mt` now there). Proposed (B′): a separate conjunct of `leLend`, `□ (∀ id ttl,
     E.GrantTtlEv id ttl -∗ ttlRec (mvccLeases E.γ) id (sint.Z (grantTTL E.mt ttl)))`, and apply's triple's wand at
     its `mt`.
  fpwalk (`tmp/pg24/tcb.json`): `apply.leLend`, `grantPre`, `isApplyLessor`: text 1b's 4 rows, premise side.
- **Not started:** steps 2-3 (both go through `leLend`); step 3 (pg66's step 2, `ttlTie γl` with the record) needs
  `Grant.spec`'s TTL wand, hence the carrier. Order once E rules: `AEnv.GrantEv`/`GrantTtlEv`, `grantEv`, `grantPre`,
  `leLend` (3′/B′), `dispatch.spec`/`Apply.spec`/`Apply.specRec` (`grantEv` beside `lpEv`), the four `LeaseGrant`
  appliers, `srvGrantEv`/`srvGrantTtlEv`, `srvLpFix` (6-tuple: `LR, LE, LPEv, GrantEv, GrantTtlEv, mt`, its projection
  lemmas) and the literal environments, `srvLeLend`, `srvWlg` in `srvWPins` (`srvWPins_wg` replaced), the producer at
  `applyEntryNormal`'s grant arm; then `Grant.spec`'s TTL wand, `LessorDerive`, mvccfull's `Grant`.
- **pg67 approved** (coordinator-E #84 7610259163, recorded in ledger pg67's decision line): `grantOutK` on both arms'
  `Qr`, `γg τ0`, the guarded `realTimeLbK`, `stampOkK`/`ttlK` moved down unchanged, `eoGsInvK_snocK_grant` at the four
  grant sites; fpwalk at landing. Not implemented this session (steps 2-3 not green). **Next:** pg67's step 1 (the
  grant commit step, independent of pg68), then steps 2-3 once E rules on pg68, then step 4 (`LeaseGrant.spec`'s
  success arm).
- **Builds:** none (no Lean edit). The tree is `ba0b78e7d6`'s (green per pg66).
- **¬leasesNoExpiry consumers:** unchanged from pg58 (none discharges the guard; pass-throughs `promote_finishQ`,
  `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`, `leasePromote.spec`, `ApplyLeasePrimary`, `srvLessorEpoch`'s
  primary arm). The first consumer stays S9's.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no `sorry` (the temporary one
  at `lessor__Promote.lean` off).

## pg69 (2026-12-11, promise ghost session 69: pg67 applied, stopped at `grantOutK`'s lease facts; ledger pg69)

- **Read:** pg67, pg68; ledger pg67 (approved, #84 7610259163), pg68 (pending, not implemented). Lean read:
  `stampOkK`/`ttlK`/`promiseOkK`/`gsInvK`/`gsInvK_snoc`/`eoGsInvK_snocK` (`LeaseTimeInv.lean`), `register_mint`,
  `promiseOkK_grant`, `promiseK_mint` (`LeaseTimeGhost.lean`), `promiseWitK`, `kvRes*`, `reqPropOkL`, `rqRevGrantId`,
  `kvClaim_*` (`InvRequest.lean`), `kv_prop_au_leaseC_off`, `kv_prop_au_off` (`KVPropOff.lean`), `kv_prop_au_on`'s
  write arm, `reqPropOkOn_qinv` (`ProposeOn.lean`), `reqPropOk_shape`/`reqPropOk_qinv` (`KVLemmas.lean`),
  `kvClaim_eqv`, `kvInv_claimSpendRec` (`KVAuthModel.lean`), `leaseGrantOk`/`kvOpStep` (`KVModelDefs.lean`),
  `grantKindOk`/`rqOk` (`apply/Chain.lean`).
- **Stopped (ledger pg69, decision pending), before any Lean edit:** `grantOutK`'s `promiseWitK`/`ttlK` need the
  lease in a committed prefix's table, but a revocable grant the proposal admits (`grantKindOk`: only `id ≠ 0`) is
  rejected at apply when `g.ttl > maxLeaseTTL` (`leaseGrantOk`, the lessor's `ErrLeaseTTLTooLarge`): committed and
  stamped, never in the table. Proposed: those two conjuncts under `⌜sint.Z g.ttl ≤ apply.maxLeaseTTL⌝ →` (the stamp,
  `stampOkK` and the token unconditional); `LeaseGrant` discharges it from the apply answer's success
  (`apply/Contracts.lean:470`).
- **pg67's sites corrected (ledger pg69):** the grant commits are `KVPropOff.lean:513` (`kv_prop_au_leaseC_off`) and
  `ProposeOn.lean:985` (granted); `:1016` (refused) sees no grant (`grantOutK` `True`); `KVPropOff.lean:257,342` are
  plain writes. Proof side: `reqPropOk_shape` and the three `qinv` lemmas gain `kvClaim γk L` in the shape
  (`kvClaim_eqv`); `eoGsInvK_snocK_grant` in `LeaseTimeGhost.lean`.
- **Not started:** pg67 (all of it waits on the text, but the move of `stampOkK`/`ttlK`, left for the same build);
  pg68's steps 2-3 (pending); step 4.
- **Builds:** none (no Lean edit). The tree is `ba0b78e7d6`'s Lean (green per pg66).
- **¬leasesNoExpiry consumers:** unchanged from pg58 (none discharges the guard; pass-throughs `promote_finishQ`,
  `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`, `leasePromote.spec`, `ApplyLeasePrimary`, `srvLessorEpoch`'s
  primary arm). The first consumer stays S9's.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no `sorry` (the temporary one
  at `lessor__Promote.lean` off).

## pg70 (2026-12-11, promise ghost session 70: pg68 approved; S8c steps 2-3 stopped at text 4's `srvGrantEv`; ledger pg70)

- **Read:** pg66, pg68, pg69; ledger pg22/pg23 (5e texts 3/4), pg53 ((B)), pg68 (3′ and (B′), approved by coordinator-E
  #84 7610365747, recorded in ledger pg68's decision line), pg69 (pending, not implemented). Lean read: `AEnv`,
  `lpEv`, `grantPre`, `leLend`, `backendOptsOk` (`apply/Chain.lean`), `isApplyLessor` (`apply/Contracts.lean:444`),
  `Grant.spec`, `srvWPins`/`srvWPins_wg`/`srvLessorEpoch`/`srvLpFix`/`srvLeLend` (`InvApplier.lean`), `srvW`/`srvWp`/
  `srvWg`/`srvLPEv`/`srvWlt`/`srv_wvLawT` (`LeaseTimeGhost.lean`), `applyEntryNormal`'s grant and lease-primary arms,
  `kv_claimPfx_on`, `kvInv_grantIds_nodup` (`KVAuthModel.lean`), `kv_entry_grantFresh_on` (`RestOn.lean`), `gsInvK`,
  `kvClaim`, `grantKindOk`, `snap_backendOptsOk`.
- **Stopped (ledger pg70, decision pending), before any Lean edit:** text 4's `srvGrantEv` is unprovable at a grant
  applied before any claim: the producer (`applyEntryNormal`'s grant arm, `cl = kvClaim γk A`, `0` before the first
  claim entry; nothing orders a claim before a grant) must give `srvGrantEv γk id 0`, whose revocable arm asks
  `lastIsClaim γk Pc 0` (`kvClaim P' + 1 = 0`): false. Proposed text 4′: the revocable arm under `γk.lm = .revocable ∧
  ε ≠ 0` (the consumer, `srvLeLend`'s primary arm, has `ε ≠ 0` from its own `lastIsClaim`).
- **For E with it (readings, no text change):** (1) `grantEv` carries `E.GrantTtlEv g.id g.ttl` beside `E.GrantEv`
  (pg53 says "carried as text 3's", text 3's `grantEv` names only `GrantEv`); (2) (B′)'s conjunct is outside `E.LE c
  -∗`, so `srvLeLend`/`srvLpFix.leLend` take the lessor's TTL pin as a premise: `NewServer.lean:3096`,
  `NewServerR.lean:2988` (`HltPin`), `snap_backendOptsOk` a new hypothesis from `SnapApplyPost.lean:236`'s `srvWPins`.
- **The order once E rules (unchanged from pg68 but for the above):** `AEnv.GrantEv`/`GrantTtlEv`, `grantEv`,
  `grantPre`, `leLend` (3′/B′), `dispatch.spec`/`Apply.spec`/`Apply.specRec`, the four `LeaseGrant` appliers (decide
  `grantIdsOk`, then the wands), `isApplyLessor`'s (B′) wand, `Grant.spec`'s TTL wand, `LessorDerive`, mvccfull's
  `Grant` (`lessorEpochOff`'s pin); server: `srvGrantEv` (4′), `srvGrantTtlEv`, `srvWlg`, `srvWPins` (`srvWPins_wg`
  → `srvWPins ∗ srvWlg ⊢ lessorWg`, `srv_wvLawT` restated at `srvWlg`), `srvLpFix` 6-tuple and its projections, the
  literal environments, `srvLeLend` with the pin; the producer: a new `kv_grantPfx_on` (`kv_claimPfx_on`'s pattern
  for a grant entry: `P` through it with `kvLeases γk P = kvLeases γk (A ++ [m])` and `kvClaim γk P = kvClaim γk A`,
  `Pc` the claim prefix below it), the stamp from `gsInvK`, `Nodup` by `kvInv_grantIds_nodup`; `grantEv_nonGrant` at
  the other arms (`applyEntryNormal.lean:1089,2195,2356,2618`). Then pg66's step 2 (`ttlTie γl`), `Renew`'s nil arm.
- **Builds:** none (no Lean edit). The tree is `ba0b78e7d6`'s Lean (green per pg66).
- **¬leasesNoExpiry consumers:** unchanged from pg58 (none discharges the guard; pass-throughs `promote_finishQ`,
  `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`, `leasePromote.spec`, `ApplyLeasePrimary`, `srvLessorEpoch`'s
  primary arm). The first consumer stays S9's.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no `sorry` (the temporary one
  at `lessor__Promote.lean` off).

## pg71 (2026-12-11, promise ghost session 71: pg67 with pg69's guard applied; the sites green, the producers red; WIP)

- **Read:** pg67, pg69, pg70 (pending, not implemented); ledger pg67 (approved), pg69 (approved by coordinator-E #84
  7610467926, recorded in its decision line).
- **Done (WIP `lease-promise-ghost-s8-wip/2026-12-11`, red):** `stampOkK`/`ttlK` moved down to `InvRequest.lean`
  (unchanged; in the `kvDepHF` section, as `promiseWitK`); `grantOutK` beside `reqPropOkL` with pg69's guard (the text
  writes `apply.maxLeaseTTL`; the constant is `EtcdGrove.maxLeaseTTL`, outside `apply`, the same `946080000`:
  naming only); both arms' `Qr` with `γg τ0` and the guarded `realTimeLbK`. Proof side: `kvClaim_eqv` (and
  `claimAfter_ops`) moved down to `KVLemmas.lean`; `reqPropOk_shape` (shape `fun L => Q (kvModelSt γk L) (kvClaim γk
  L)`, through `grantOutKAt`/`grantOutK_at`), `kv_qinvC`, `kvOn_qinvC`, `reqPropOk_qinv`/`_qinvOn`/`reqPropOkOn_qinv`;
  `reqPropOk_wire` (`rqRevGrantId_withHeader`, `grantOutK_withHeader`); the unused `kv_prop_au` (over `kvInvOff`, no
  caller) removed. `eoGsInvK_snocK_grant` in `LeaseTimeGhost.lean` (with `regs_le_claim`, `kvClaim_snoc_grant`,
  `promoN_sub_kv`/`_main`; `register_mint` and these `omit package_sem`), its pure premises from `grant_lease_in`
  and `kvLeases_grant_fresh` (`GrantFresh.lean`). Sites: `kv_prop_au_leaseC_off` (keeps `leaseTimeInvK`, takes the
  bound) and `kv_prop_au_on`'s granted branch call it at `(⊤ \ srvRaftN) \ kvMainN`; the refused branch has
  `grantOutK = True` (`grantedAt_grant`).
- **Builds:** VM narrow green: `InvRequest`, `KVLemmas`, `LeaseTimeInv`, `LeaseTimeGhost`, `GrantFresh`, `ProposeOn`,
  `KVPropOff`. Cone (104 leaves, base `d40b9b5bcc`): red at `ReqOn.lean:854,884` (the generic write producers of
  `reqPropOkOn`'s second arm: `Qr` is now `fun L => grantedRes … L ∗ grantOutK … τ0 γg L`), which blocks its importers.
- **Next (no new text: pg67's "every other proposer of this arm picks `γg` free and `τ0 := 0`"):** the producers'
  result predicates carry the conjunct: `ReqOn`'s `putQhOn`/`delQhOn`/`txnQhOn` and the generic lemmas at `:843,873`
  (`τ0 := 0`, any `γg`, the bound vacuous by `rqRevGrantId … = none`), `LeaseReqOn`'s `grantQhOn`/revoke (pg67's proof
  side: `γg τ0`, `leaseGrantPermit_reqPropOk` the `realTimeLbK`), `reqPropOkL`'s client producers
  (`EtcdServer__LeaseGrant.lean:274`, `EtcdServer__LeaseRevoke.lean:212`), `MonitorsOn`, `AuthnOn`, `AdminOn`,
  `KVReadOn`; the consumers that `iunfold grantedRes at HQq` (`EtcdServer__Put`/`Txn`/`DeleteRange`/`LeaseGrant`/
  `LeaseRevoke`) split the conjunct off first. Then the cone, `etc/tier-check.py --check`, fast-forward. Then step 4
  (`LeaseGrant.spec`'s success arm, the guard from `apply/Contracts.lean:470`).
- **¬leasesNoExpiry consumers:** unchanged from pg58 (none discharges the guard; pass-throughs `promote_finishQ`,
  `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`, `leasePromote.spec`, `ApplyLeasePrimary`, `srvLessorEpoch`'s
  primary arm). The first consumer stays S9's.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no `sorry` (the temporary one
  at `lessor__Promote.lean` off).

## pg72 (2026-12-11, promise ghost session 72: `grantOutK`'s consumers; S8c step 1 green, fast-forwarded)

- **Read:** pg71, ledger pg67, pg69, pg70; pg70 approved by coordinator-E (#84 7610566420: text 4′, the guard
  `γk.lm = .revocable ∧ ε ≠ 0`; readings 1 (the TTL evidence rides in `grantEv`) and 2 (the TTL pin a premise of
  `srvLeLend`/`srvLpFix.leLend`/`snap_backendOptsOk`) confirmed), recorded in ledger pg70's decision line.
- **Done (no new text: pg67's "every other proposer of this arm picks `γg` free and `τ0 := 0`"):**
  - `InvRequest.lean`: `rqRevGrantId_of_kind` (another kind than a grant: `none`), `realTimeLbK_zero` (`⊢ |==>
    realTimeLbK γk 0`, from `monoNatLbOwn_0`), `rtLbImpl_of_kind` (the guarded bound vacuous for another kind).
  - `ReqOn.lean`: `reqPropOkM_true_write`/`_writeL` take `γg τ0` and `(⌜rqRevGrantId γk.lm rq ≠ none⌝ → realTimeLbK
    γk τ0)`, their result `fun hm L => grantedRes … L ∗ grantOutK γk (withHeader rq hm) τ0 γg L`; `putQhOn`,
    `deleteQhOn`, `txnQhOn` carry `grantOutK … 0 γc L` (`True`: not a grant); `putQhOn_res`/`txnQhOn_res` through
    `sep_elim_left`, `_disp` drop the conjunct.
  - `LeaseReqOn.lean`: `grantQhOn γk id ttl γc γg τ0 Q` with the conjunct; `leaseGrantPermit_reqPropOk` takes `γg τ0`
    and the bound; `revokeQhOn` as the plain writes.
  - `EtcdServer__LeaseGrant.lean` (both modes) and `EtcdServer__LeaseRevoke.lean` (`reqPropOkL`'s client arm off,
    `revokeQhOn` on): `γg := γc`, `τ0 := 0` (the grant's bound by `realTimeLbK_zero`); the consumers split the
    conjunct off before `kvRes_take`. `EtcdServer__DeleteRange.lean` likewise. `MonitorsOn`, `AuthnOn`, `AdminOn`,
    `KVReadOn`, `claimLeasePrimary`, `Compact`: unaffected (other arms).
  - **For step 4 (`LeaseGrant.spec`'s success arm):** `LeaseGrant`'s proof still passes `γg := γc` and `τ0 := 0`;
    step 4 allocates a fresh `γg` (`kvResTok_alloc`), passes `τ0 := oτ0.getD 0` with its `realTimeLbKO` (at `none`,
    `realTimeLbK_zero`), and takes the token (pg67's proof plan).
- **Builds:** VM narrow green (8 targets); cone green (104 leaves, base `d40b9b5bcc`, the temporary `sorry` toggled
  on for the build and off after); `etc/tier-check.py --check` ok. Fast-forwarded `lease-promise-ghost/2026-12-10`;
  the WIP `lease-promise-ghost-s8-wip/2026-12-11` deleted (local and remote).
- **Next:** pg70's order: 3′ (`leLend`), `srvGrantEv` (4′) with `kv_grantPfx_on`, the real `srvWlg`, (B′) with the
  TTL evidence riding in `grantEv`, the TTL pin as a premise of `srvLeLend`/`srvLpFix.leLend`/`snap_backendOptsOk`,
  `Grant.spec`'s TTL wand; then step 4.
- **¬leasesNoExpiry consumers:** unchanged from pg58 (none discharges the guard; pass-throughs `promote_finishQ`,
  `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`, `leasePromote.spec`, `ApplyLeasePrimary`, `srvLessorEpoch`'s
  primary arm). The first consumer stays S9's.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no `sorry` (the temporary one
  at `lessor__Promote.lean` off).

## pg73 (2026-12-11, promise ghost session 73: pg70's order, steps 1 and 2's definitions; WIP, red at the grant arm's producer)

- **Read:** pg70, pg72; ledger pg22/pg23 (5e texts 3/4), pg53 ((B)), pg68 (3′, (B′)), pg70 (4′; readings 1 and 2), all
  approved. No new text needed (no ledger entry).
- **Done (WIP `lease-promise-ghost-s8-wip/2026-12-11`):**
  - `apply/Chain.lean`: `AEnv.GrantEv` (default `True`), `AEnv.GrantTtlEv` (default `True`); `grantEv` beside `lpEv`
    (reading 1: `E.GrantEv g.id (uint.nat cl) ∗ E.GrantTtlEv g.id g.ttl` under `⌜grantIdsOk T g.id g.ttl⌝`), with
    `grantEv_nonGrant`, `grantEv_v2`; `grantPre` gains `(⌜grantIdsOk T g.id g.ttl⌝ -∗ E.GrantEv g.id (uint.nat cl) ∗
    E.GrantTtlEv g.id g.ttl)`; `leLend` 3′ (the right arm `□ (∀ id, E.GrantEv id (uint.nat c) -∗ lessorWg id ε)`) and
    (B′)'s separate conjunct `□ (∀ id ttl, E.GrantTtlEv id ttl -∗ ttlRec … (sint.Z (grantTTL E.mt ttl)))`.
  - `dispatch.spec`, `uberApplier.Apply.spec`, `Apply.specRec` (and `Apply_specRec_win`): `grantEv` beside `lpEv`;
    `dispatch`'s grant arm feeds it to `grantPre`. The four grant appliers and `newAuthApplierV3`'s promoted grant
    thread the new conjunct; the backend's applier builds `Grant`'s payload from 3′'s arms, `grantIdsOk` decided first.
  - `LeaseTimeGhost.lean`: `srvGrantEv` (4′, guard `γk.lm = .revocable ∧ ε ≠ 0`), `srvGrantTtlEv` (pg53 (B)),
    `ttlRec_of_grantTtlEv` (the TTL pin `srvWlt` gives the record).
  - `InvApplier.lean`: `srvLpFix` a 6-tuple (`… E.GrantEv, E.GrantTtlEv, E.mt`), `srvLpFix.gev`/`.gtev` (and `.mt`
    re-indexed); `srvLeLend` takes the TTL pin (reading 2), gives the primary arm (`Wg` still trivial: `srvWlg` is step
    3) and the TTL conjunct; `srvLpFix.leLend` from the pin; `srvLessorEpoch_ttlPin`, `srvLpFix.ttlPin` (the pin out of
    `E.LE`). The pin supplied at `NewServer`/`NewServerR` (`HltPin`) and, through a new `snap_backendOptsOk` premise, at
    `SnapApplyPost` (from the old environment's `E.LE`, `srvLpFix.ttlPin`). The 40 literal environments gain
    `GrantEv := srvGrantEv ρ.rd.kv, GrantTtlEv := srvGrantTtlEv ρ.rd.kv`.
  - `applyEntryNormal`: `grantEv` at the v2 arm (`grantEv_v2`) and the three non-grant v3 arms (`grantEv_nonGrant`).
- **Not done (next, in order):** the grant arm's producer (`EtcdServer__applyEntryNormal.lean`, the `ihave Hle` of the
  grant arm, ~line 1874: `Hge` is passed but not built): `kv_grantPfx_on` (the requested prefix `L₀` of
  `srvReqLogLb_of_rlogLb` through the grant, split as `kv_claimPfx_on` does with `opsOf_split_last` into `Pg ++ [e]`;
  `kvLeases`/`kvClaim` across `srvEqv` by `kvModel_eqv`/`kvClaim_eqv`), a pure lemma "a log whose claim is `ε ≠ 0` has a
  prefix `Pc` with `lastIsClaim γk Pc ε`" (reverse induction with `claimStep_cases`; no length bound needed: `ε ≠ 0`
  excludes the wrap), `id ∉ (kvLeases Pc).ids` by `kvLeases_grant_fresh` from `Nodup (logRevGrantIds (Pg ++ [e]))`
  (`kvInv_grantIds_nodup`), `(id, ttl) ∈ kvLeases (A ++ [m])` by `grant_lease_in`-style reasoning from `grantIdsOk`,
  the stamp from `gsInvK`. Then steps 3-5 of pg70's order (real `srvWlg`, `Grant.spec`'s TTL wand, `isApplyLessor`'s
  wand, `LessorDerive`, mvccfull's `Grant`).
- **Builds:** VM narrow (10 targets): red at the first module, `apply/Chain.lean:3056` (`leLend`'s (B′) conjunct: the binder `∀ id ttl : w64,` inside `iprop` elaborated as a `Prop`); rewritten to `∀ (id : w64) (ttl : w64),` there and in `srvLeLend`, not rebuilt. Nothing downstream of `Chain` was checked. Cone not run. Tier check not run (red).
- **¬leasesNoExpiry consumers:** unchanged from pg58 (none discharges the guard; pass-throughs `promote_finishQ`,
  `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`, `leasePromote.spec`, `ApplyLeasePrimary`, `srvLessorEpoch`'s
  primary arm). The first consumer stays S9's.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no `sorry` (the temporary one
  at `lessor__Promote.lean` off).


## pg74 (2026-12-11, promise ghost session 74: pg70's steps 1-2 green; the grant arm's producer)

- **Read:** pg73; ledger pg68, pg70 (approved). No new text needed (no ledger entry): the producer proves 3′/4′/(B′)
  and readings 1-2 as approved. (Checked on the way: `grantEv`'s premise is only `grantIdsOk`, not the chain's
  `grantGoes`; the server's chain is `alarmChain true false false` (`kv_applied_step_on_ns`'s `Hch`), which lets every
  grant through, so the table after the entry holds it.)
- **Done:**
  - `apply/Chain.lean:3061`, `InvApplier.lean:1014`: (B′)'s binder `∀ id : w64, ∀ ttl : w64,` (a binder group inside
    `iprop` falls back to the term-level `∀`). `Chain` green.
  - `SnapApplyOpts.lean:153`: `simp only [snapE_γ]` before the TTL pin (`snapE`'s `γ` is `E.γ` by `rfl`).
  - `GrantFresh.lean`: `entries_snoc_ind`; `lastIsClaim_pfx` (a log at claim `ε ≠ 0` has a prefix with `lastIsClaim
    γk Pc ε`; reverse induction with `claimStep_cases`, the move to `ε ≠ 0` does not wrap); `gsInvK_stamp` (a revocable
    grant id's stamp out of `gsInvK`, kept); `kv_grantPfx_on` (`kv_claimPfx_on`'s split at the grant's entry: the
    committed prefix `P` at the claim `kvClaim γk A` (`kvClaim_snoc_grant`, `kvClaim_eqv`), `kvLeases γk P = kvLeases
    γk (A ++ [m])` (`kvModel_eqv`), `Nodup`, and at `ε ≠ 0` the claim's prefix `Pc` with `id ∉ (kvLeases γk Pc).ids`
    (`kvLeases_grant_fresh`, from the grant ids distinct); the stamp); `kv_grantEvs_on` (`srvGrantEv` at `kvClaim γk A`
    and `srvGrantTtlEv`, given the table after `m` holds `(g.id, g.ttl)` in a revocable deployment).
  - `EtcdServer__applyEntryNormal.lean` (grant arm): `Hge` from `kv_grantEvs_on` (`srvLpFix.gev`/`.gtev`), the table's
    membership by `hTt0` (`dispatchTable` → `chainTable_grant`, `grantGoes` of the server's chain, `leaseGrantOk_iff`
    from `grantIdsOk` at `srvIds_lg`).
- **Builds:** VM narrow green (Chain and its 10 dependents; then GrantFresh, SnapApplyOpts, SnapApplyPost,
  EtcdServer__applyEntryNormal). Cone (106 leaves, base `a8d72eba1c`) red once at `NewServer.lean:3096`, `NewServerR.lean:2988` (the TTL pin at `γl`, `rw [Hγl]` added), then green. `etc/tier-check.py --check` ok
- **Next:** pg70's steps 3-5 (real `srvWlg`, `Grant.spec`'s TTL wand, `isApplyLessor`'s wand, `LessorDerive`, mvccfull's
  `Grant`), per pg73.
- **¬leasesNoExpiry consumers:** unchanged from pg58 (none discharges the guard; pass-throughs `promote_finishQ`,
  `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`, `leasePromote.spec`, `ApplyLeasePrimary`, `srvLessorEpoch`'s
  primary arm). The first consumer stays S9's.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no `sorry` (the temporary one
  at `lessor__Promote.lean` off).

## pg75 (2026-12-11, promise ghost session 75: pg70's steps 3-4: the real `srvWlg`, the TTL wands)

- **Read:** pg73, pg74; ledger pg22/pg23 (text 4), pg53 ((B)), pg68 ((B′)), pg70 (4′), all approved. No new text needed
  (no ledger entry).
- **Found:** pg74's commit (`3d0d731024`) had truncated this file to its pg74 section (4560 lines deleted); restored
  from `eb589b2095` with pg74 appended.
- **Done:**
  - `LeaseTimeGhost.lean`: `srvWlg γk := if γk.lm = .revocable then srvWg γk else True` (beside `srvWlp`),
    `srvWlg_nonRev`, `srvWlg_of_grantEv` (`eo` record ∗ `srvGrantEv γk id ε` at `ε ≠ 0` is `srvWlg`: the two bodies
    agree after the `if`s); `srv_wvLawT` at `srvWlg`.
  - `InvApplier.lean`: `srvWPins` pins `srvWlg` (the grant slot no longer `True`); `srvWPins_revocable` gives `srvWg`;
    `srvWPins_wg` takes `srvWlg γk γl id ε`. `srvLeLend`: in a revocable deployment the arm from `srvLessorEpoch`'s
    revocable conjunct (the ended arm, or the primary arm, `ε = c` and its `eo` record, `ε ≠ 0` from `lastIsClaim`,
    then `srvWlg_of_grantEv`); otherwise the right arm with `srvWlg` trivial. `NewServer`/`NewServerR` pass
    `srvWlg ρ.rd.kv` to `NewLessor`.
  - `lease.lessor.Grant.spec`: pre `+ □ (⌜id ≠ W64 0 ∧ sint.Z ttl ≤ 946080000 ∧ id ∉ L⌝ -∗ ∀ mt : w64,
    lease.lF go!"minLeaseTTL" lp ↦□ mt -∗ lease.ttlRec γl id (sint.Z (lease.grantTTL mt ttl)))` (pg53 (B), exact); its
    proof binds it (`#HttlW`, unused until `ttlTie`'s step).
  - `apply.isApplyLessor`'s `Grant` triple: pre `+ □ (⌜grantIdsOk L id ttl⌝ -∗ lease.ttlRec (mvccLeases γ) id
    (sint.Z (lease.grantTTL mt ttl)))` ((B′), at the triple's `mt`). `LessorDerive` converts it to `Grant.spec`'s cell
    form (the cell agrees with its `mt`); the backend applier gives it from `leLend`'s (B′) conjunct and `grantEv`'s
    `GrantTtlEv` (`grantIdsOk` decided first, as for the payload); mvccfull's `Grant` from `lessorEpochOff`'s pin
    (`Wt := True`, `ttlRec_of_pin`).
- **Builds:** VM narrow green (`tmp/pg44/n4.log`; red on the way at `LeaseTimeGhost.lean:787` (`rw` closes `srvWlg_of_grantEv` by `rfl`) and `InvApplier.lean:1088` (`srvWlg_nonRev`'s premise left a metavariable)); cone against `3d0d731024`: green (106 leaves, `tmp/pg44/c75.log`, the temporary `sorry` toggled on for the build and off after). Tier check: `etc/tier-check.py --check` ok (191 known).
- **Next:** pg66's step 2 (`ttlTie γl` with the record: `lessorPinT` to the first `defsHF` section, `ttlRec` before
  `ttlTie`, `lessorRdBody`/`lessorRdInv` take `γl`, `lessor_rd_alloc`'s order, a timeless projection for the 12
  `#>Htie` openings, `Grant`'s step inserts the record from `#HttlW`), then `Renew`'s nil arm `ttlRec`.
- **¬leasesNoExpiry consumers:** unchanged from pg58 (none discharges the guard; pass-throughs `promote_finishQ`,
  `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`, `leasePromote.spec`, `ApplyLeasePrimary`, `srvLessorEpoch`'s
  primary arm). The first consumer stays S9's.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no `sorry` (the temporary one
  at `lessor__Promote.lean` off).

## pg76 (2026-12-11, promise ghost session 76: S8c's `ttlTie γl` step and `Renew`'s record)

- **Read:** pg53, pg65, pg66, pg75; ledger pg53 ((B), approved). No new text needed (no ledger entry).
- **Done (pg53 (B), exact):**
  - `InvLessor.lean`: `lessorPinT` moved to the first `defsHF` section; `ttlRec` before `ttlTie`; `ttlTie γl σ`'s
    per-lease conjunct `∃ t, ⌜σ.2.2.lookup id = some t⌝ ∗ lsF go!"ttl" l ↦□ t ∗ ttlRec γl id (sint.Z t)`;
    `lessorRdBody γl γr` (`lessorRdInv` unchanged in its arguments). `ttlTie` is no longer timeless: `ttlTieH` (the old
    content, timeless), `ttlTie_heap`, `ttlTies_heap` (`▷` ties to `▷` heap parts) for the openings that read the
    `ttl` fields (`leaseLiveFrom_ttl`, `lessorAt_empty`, `LessorHist`'s `leaseTTLAt_ge_req`, `LeasePrimaryOpsB`'s
    `leaseLiveFrom_ttlPts`); the pass-through openings keep the ties under the later (`#Htie`, closed by `inext`).
    `ttlTie_sub`/`_dom`/`_insert` take `γl` (`_insert` the record).
  - `LessorLemmas.lean`: `ties_last`/`ties_snoc` under the later, `ttlTie_insertL`; `grant_hist`/`closers_grant` take
    the new lease's `ttlRec`; `lessor_ttlRec` (a lease of the current map has its record, under the readers' later).
  - `Grant`: the record from `#HttlW` (`⟨hid0, httl, hnot⟩` and the `minLeaseTTL` cell).
  - `NewLessor`: `lessor_rd_alloc` returns the readers' invariant as a wand `∀ γl E, □ [∗list] ttlRec … -∗ |={E}=> inv
    lessorRdN (lessorRdBody γl γr)`; `newLessor_alloc_at`/`newLessor_alloc` take `NewLessor.spec`'s `Wt` wand and
    apply it after `γl`'s key pins `γr` (inside the slot, mask `⊤ \ ↑lessorSlotN`), the records by `ttlRec_of_pin`;
    `recSnap_ttlTie`/`recSnap_rdBody` take `γl` and the records.
  - `Recover`: `closers_recover` takes `□ (∀ p, ⌜p ∈ xs⌝ -∗ ttlRec γl p.1.1 (sint.Z (grantTTL mt p.1.2.1)))`, which
    `lessor__Recover` builds from `#HTtl` and the cell; `recover_hist` takes `ttlTie γl σ'`.
  - `lease.lessor.Renew.spec`'s nil arm: `+ lease.ttlRec γl id (sint.Z ttl)` inside `⌜xS3⌝ -∗ ∃ …` (pg53 (B), exact);
    the proof takes `▷ ttlRec` from `lessor_ttlRec` and strips it with `renew_mintPost`'s credit. Its consumer
    (`leaseRenewAsPrimary`) drops the arm as before.
- **Builds:** VM narrow green (`tmp/pg44/pg76-n6.log`; red on the way: `bigSepL_mono`'s implicit binders,
  `sep_mono_right`, `HttlRs`'s `∀ p`, `bigSepL_sep_eqv`'s framing, the slot's mask); the cone against `eb6fcbd715`
  (`tmp/pg44/pg76-c1.log`, 230 leaves, the temporary `sorry` toggled on for the build and off after): green;
  `etc/tier-check.py --check` ok (191 known).
- **Next:** the grant commit step (`gsInvK`'s stamp at `τ0`, the token to `LeaseGrant`'s post), `LeaseGrant.spec`;
  `leaseRenewAsPrimary`'s mint. Re-check the 21 `ttlTie` rows against lean at landing (ledger pg65).
- **¬leasesNoExpiry consumers:** unchanged from pg58 (none discharges the guard; pass-throughs `promote_finishQ`,
  `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`, `leasePromote.spec`, `ApplyLeasePrimary`, `srvLessorEpoch`'s
  primary arm). The first consumer stays S9's.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no `sorry` (the temporary one
  at `lessor__Promote.lean` off).

## pg77 (2026-12-11, promise ghost session 77: S8c step 4, `LeaseGrant.spec`'s success arm, stopped at its facts; ledger pg77)

- **Read:** pg53, pg67, pg69, pg72, pg76; ledger pg53 (`LeaseGrant.spec`'s success arm, `realTimeLbKO`, approved),
  pg67/pg69 (`grantOutK`, approved); design `notes/lease-promise-ghost-s78.md` §2.4 (`grantedOnceK`'s definition).
  pg76's "Next" (the grant commit step) was stale: done in pg72.
- **Stopped (ledger pg77, decision pending), before any Lean edit:** the mint the success arm promises needs three
  facts no hypothesis of `LeaseGrant`'s proof carries:
  1. the TTL guard (`sint.Z ttl ≤ maxLeaseTTL`, for `grantOutK`'s `promiseWitK`/`ttlK`) and the answered TTL `t =
     grantTTL mt ttl`: the success answer (`grantRespIs`, `apply/Chain.lean:1993`) has `∃ t, TTL ↦□ t` (any value);
     `Contracts.lean:470`'s facts are the lessor's to the backend applier, whose `l.TTL()` contract (`leaseTTLIs`,
     `Contracts.lean:352`) returns any value;
  2. `E.mt = ρ.kv.lt.mt` (`srvLpFix` is not in the request view);
  3. `0 ≤ ρ.kv.lt.D` (`promiseOkK_grant`'s `hD`; nothing states it).
  Proposed: (a) `leaseTTLIs`'s getter returns `lsF go!"ttl" l ↦□ t`; (b) `grantRespIs`'s TTL with `sint.Z g.ttl ≤
  sint.Z t ∧ sint.Z t ≤ maxLeaseTTL ∧ t = grantTTL E.mt g.ttl`; (c) `isServerReqM`'s pure conjunct `E.mt =
  ρ.kv.lt.mt`; (d) `kvInv`'s pg64 conjunct with `0 ≤ γk.lt.D` (from `lease.minTTLCfg`, a new law). fpwalk: (a) text
  1b's 4 rows, (b)/(c) 7 rows (the four, `monitorClusterVersions`, `monitorStorageVersion`, `etcd_noRefusal`), (d)
  `kvInv`'s 24, all premise side; `LeaseGrant.spec` 0.
- **Not started:** step 4 (no Lean edit); `leaseRenewAsPrimary`'s mint (S8b; `promiseOkK_renew` needs no `hD`, but
  `ttlK` from `Renew`'s `ttlRec` and the `E.mt` tie are to check there too).
- **Builds:** none (no Lean edit). The tree is `f7d1040f85`'s Lean (green per pg76).
- **¬leasesNoExpiry consumers:** unchanged from pg58 (none discharges the guard; pass-throughs `promote_finishQ`,
  `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`, `leasePromote.spec`, `ApplyLeasePrimary`, `srvLessorEpoch`'s
  primary arm). The first consumer stays S9's.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no `sorry` (the temporary one
  at `lessor__Promote.lean` off).

## pg78 (2026-12-11, promise ghost session 78: `leaseRenewAsPrimary`'s mint stopped at the lessor's pins; ledger pg78)

- **Read:** pg77; ledger pg46, pg50, pg51, pg53 (the renewal mint's approved texts), pg77; design
  `notes/lease-promise-ghost-s78.md` §2.3. pg77's (a)-(d) approved by E (#84 7613089422; condition: `lease.minTTLCfg_D_pos`
  proved, not assumed), recorded in ledger pg77's decision line.
- **Stopped (ledger pg78, decision pending), before any Lean edit:** the mint (`promiseOkK_renew`, `promiseK_mint`)
  needs `srvWPins γr.kv γl` to read `Renew`'s `lessorWv γl k ids ε` as `srvW`/`srvWp`/`srvWg` (the `eo` record,
  `promiseWitK`) and its `ttlRec` as `ttlK` (`ttlK_of_ttlRec`). The pins are only in the apply thread's
  `lessorEpoch` (`E.LE`), never in the reader's view (`isServerReadM`, `srvLessorRd`). Proposed (A): `claimMineTie γk s
  m`'s right arm `+ srvWPins γk γl` (produced by `leasePromote`, which holds them), `srvLeaseClaimInv s γcl γk` in
  place of `D` (`D := γk.lt.D`), `srvWPins` moved down to `LeaseTimeGhost.lean`; the proof calls `Renew` at the tie's
  `lp, γl` with `c := claim` (as `revokeExpiredLease`). fpwalk: `claimMineTie`, `srvLeaseClaimInv` 4 rows each
  (`leaseTimeToLive`, `rangeStream`, `NewPeerHandler_dist`, `Serve_dist`), premise side; the specs 0.
- **pg77's items here:** neither (c) (`E.mt`: `srvWlt` is at `γr.kv.lt.mt`) nor (d) (`promiseOkK_renew` has no
  `hD`) is needed by the renewal mint; pg78 is a different item. `minTTLCfg_D_pos` checked provable from
  `minTTLCfg`'s text (`leaseD` positive by its `if`). (a)-(d) not implemented (E: next session).
- **Not done:** the approved `leaseRenewAsPrimary.spec` text (its post is unprovable without the pins), `oτ0` to
  `waitLeaseAckWindow`, `LeaseRenew`.
- **Builds:** none (no Lean edit). The tree is `aa541aa3b6`'s Lean (green per pg76).
- **¬leasesNoExpiry consumers:** unchanged from pg58 (none discharges the guard; pass-throughs `promote_finishQ`,
  `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`, `leasePromote.spec`, `ApplyLeasePrimary`, `srvLessorEpoch`'s
  primary arm). The first consumer stays S9's.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no `sorry` (the temporary one
  at `lessor__Promote.lean` off).

## pg79 (2026-12-11, promise ghost session 79: pg77 (a)-(d) and `LeaseGrant.spec`'s success arm green; ledger pg79)

- **Read:** pg77, pg78; ledger pg53 (`LeaseGrant.spec`'s success arm, `realTimeLbKO`), pg77 ((a)-(d), approved #84
  7613089422), pg78 (pending, not implemented).
- **Done (pg77, exact):**
  - (a) `apply.leaseTTLIs`'s `TTL()` returns `lease.lsF go!"ttl" l ↦□ t` (`LessorDerive` from `Lease.TTL.spec`).
  - (b) `apply.grantRespIs`'s TTL carries `sint.Z g.ttl ≤ sint.Z t ∧ sint.Z t ≤ maxLeaseTTL ∧ t = lease.grantTTL E.mt
    g.ttl` (the backend applier joins the getter's field with `Grant`'s by agreement; `grantRespIs_lent` keeps it).
  - (c) `isServerReqM`'s pure conjunct `ρ.kv.au = au ∧ E.mt = ρ.kv.lt.mt` (`isServerReqM_mt`; `start` from
    `srvEnvOk_mt`, new beside `srvEnvOk_nxT`; `processInternalRaftRequestOnce` passes it through).
  - (d) `kvInv`'s last conjunct `γk.lt.mt = γ.raft.mt ∧ 0 ≤ γk.lt.D` (`kvInv_D`); `lease.minTTLCfg_D_pos` proved
    (`LeaseCfgApi.lean`). Its producers: `kvInvOn_alloc_boot`/`kvInvOn_alloc` take `hD`, and the cluster allocations
    (`srvClusterBoot_allocGW`/`_alloc`, `srvClusterBootOn_alloc`/`_allocG`, `etcdstart.clusterAllocNC`) take
    `(hD : 0 ≤ lt.D := by decide)` last (`clusterStartDCK` from its `Hltd`): the allocation has no configuration, so
    `minTTLCfg` cannot give it there (ledger pg79, decision pending on this route).
- **Done (pg53, exact):** `EtcdServer.LeaseGrant.spec`: binder `oτ0`, pre `+ realTimeLbKO ρ.kv oτ0`, success arm `+
  (⌜ρ.kv.lm = .revocable⌝ -∗ ∃ gid t c, ID ↦□ gid ∗ TTL ↦□ t ∗ grantedOnceK ρ.kv gid ∗ ∀ τ0, ⌜oτ0 = some τ0⌝ -∗
  validUntilUnderK ρ.kv gid c (promiseUntilK τ0 t))`; `grantedOnceK` (design §2.4) beside `grantOutK`. Proof: a fresh
  `γg`, `τ0 := oτ0.getD 0` (`realTimeLbKO_getD`), `grantOutK` from `raftRequest`'s result in both modes, then
  `grantOut_mint` (in the proof file: `kvRes_take`, `promiseOkK_grant` with `kvInv_D`, `promiseK_mint`; three later
  credits). Caller `ServerLeaseGrant` passes `none` and drops the arm.
- **Builds:** VM narrow green (`tmp/pg44/pg79-n3.log`; red on the way: the TTL agreement's `subst` direction,
  `processInternalRaftRequestOnce`'s `HauOn`, `getD` under `iexact`); cone against `ff408237eb` green (106 leaves,
  `tmp/pg44/pg79-c1.log`, the temporary `sorry` toggled on for the build and off after); `etc/tier-check.py --check` ok
  (191 known).
- **Not done:** pg78 (pending): `leaseRenewAsPrimary`'s mint; `LeaseGrant`'s dist-layer callers pass `none` (until
  `grantPromise.law`'s proof).
- **¬leasesNoExpiry consumers:** unchanged from pg58 (none discharges the guard; pass-throughs `promote_finishQ`,
  `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`, `leasePromote.spec`, `ApplyLeasePrimary`, `srvLessorEpoch`'s
  primary arm). The first consumer stays S9's.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no `sorry` (the temporary one
  at `lessor__Promote.lean` off).

## pg80 (2026-12-11, promise ghost session 80: pg78 (A) green; the renewal mint stopped at `Renew`'s `ids`; ledger pg80)

- **Read:** pg78, pg79; ledger pg78 ((A) approved, coordinator-E #84 7613216017: recorded in its decision line), pg46
  (A) (the S8b texts); design `notes/lease-promise-ghost-s78.md` §2.3. pg79 pending E's confirmation, left as is.
- **Walk (fpwalk, `tmp/pg24/tcb.json`):** `claimMineTie`, `srvLeaseClaimInv`: 4 rows each
  (`leaseTimeToLive.wp_proof`, `rangeStream.wp_proof`, `NewPeerHandler_dist.wp_proof`, `Serve_dist.wp_proof`),
  premise side (pg78); the specs `LeaseClaimCurrent`, `leasePromote`, `leaseDemote`, `loadLeaseClaim`,
  `revokeExpiredLease`, `leaseRenewAsPrimary`, `LeaseRenew`, `LeaseHandler`: 0 rows. No post-side row.
- **Done (pg78 (A), exact):** `claimMineTie γk s m`'s right arm `∗ srvWPins γk γl` (`leasePromote` frames
  `lessorEpoch`'s pins; `revokeExpiredLease` drops it); `srvLeaseClaimInv s γcl γk` (the conjunct `= γk.lt.D`; every
  use `X.lt.D` → `X`; `LeasePrimaryOps`'s section variable `{γkc : KVNames}`); `srvWPins`, `srvWPins_revocable` moved
  down to `LeaseTimeGhost.lean` (no cycle: `LeaseTimeGhost`'s imports do not reach `InvLeasePrimary`, which now
  imports it); `LeaseClaimCurrent.spec`'s binder `γk : KVNames` (callers pass `_`); `lease.lessorWv_pin`
  (`InvLessor.lean`, after `ttlRec_pin`). For the mint, proved: `srvWv_claimPrefix` (the three server predicates of
  `[id]` at `ε`: owner record, prefix of claim `ε` with `id` live) and `renewWit_of_pins` (pins + `lessorWv γl k [id]
  ε` + `ttlRec` ⊢ ▷ (claim `e`, `eo`, prefix, `ttlK`)), both `LeaseTimeGhost.lean`.
- **Stopped (ledger pg80, decision pending):** `Renew.spec`'s nil arm gives `lessorWv γl k ids ε ∗ ⌜id ∈ ids⌝`, `k`,
  `ids` existential; at `k = 1`/`2` the pinned predicate is of `ids.headD 0` only, so `promiseWitK γr.kv id ε` is not
  derivable. Proposed (A): the arm at `[id]` (`Renew`'s proof already uses `[id]`). So `leaseRenewAsPrimary.spec`'s
  approved text, `oτ0` to `waitLeaseAckWindow`, `LeaseRenew`, `LeaseHandler` not started (the post needs the mint).
- **Builds:** VM narrow green (`tmp/pg44/pg80-n1.log`, 22 targets; `pg80-n2.log`, `LeaseTimeGhost` after the mint lemmas' fix: `unfold` before `iintro`); cone against `937d73d93b` green (230 leaves, `tmp/pg44/pg80-c2.log`; `pg80-c1.log` red only at those lemmas), the temporary `sorry` toggled on for the build and off after;
  `etc/tier-check.py --check` ok (191 known). pg79 confirmed by E (#84 7613701154), recorded in ledger pg79.
- **¬leasesNoExpiry consumers:** unchanged from pg58 (none discharges the guard; pass-throughs `promote_finishQ`,
  `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`, `leasePromote.spec`, `ApplyLeasePrimary`, `srvLessorEpoch`'s
  primary arm). The first consumer stays S9's.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no `sorry` (the temporary one
  at `lessor__Promote.lean` off).

## pg81 (2026-12-11, promise ghost session 81: `Renew`'s singleton arm and `leaseRenewAsPrimary`'s mint green; ledger pg81)

- **Read:** pg78, pg80; ledger pg80 ((A) approved, coordinator-E #84 7614186216: recorded in its decision line), pg46
  (A) (the S8b texts); design `notes/lease-promise-ghost-s78.md` §2.3.
- **Walk (fpwalk, `tmp/pg24/tcb.json`):** `lease.lessor.Renew.spec`, `EtcdServer.leaseRenewAsPrimary.spec`,
  `EtcdServer.waitLeaseAckWindow.spec`, `EtcdServer.LeaseRenew.spec`, `EtcdServer.LeaseHandler.spec`: 0 rows each. No
  post-side row.
- **Done (pg80 (A), exact):** `lease.lessor.Renew.spec`'s nil arm `∃ (ε n k : Nat) (x : XEntry), renewTok γl id ε n x
  ∗ lessorWv γl k [id] ε ∗ ⌜c ≤ ε ∧ x.t = sint.Z ttl⌝ ∗ …` (`ids`, `id ∈ ids` dropped); `renew_mintPost` and the
  proof's local likewise.
- **Done (pg46 (A), exact):** `EtcdServer.leaseRenewAsPrimary.spec`: binder `oτ0` after `id`, pre `+
  lease.realTimeLbX oτ0`, nil arm `⌜err = nil⌝ ∗ (⌜γr.kv.lm = .revocable⌝ -∗ ⌜lease.xS3⌝ -∗ ∀ τ0, ⌜oτ0 = some τ0⌝ -∗
  ∃ e, validUntilUnderK γr.kv id e (promiseUntilK τ0 ttl))`. Proof (route pg78 (A)): the claim tie
  (`claimMineTie γr.kv s claim`, from `srvLeaseClaimInv`) gives the lessor `lp` (agreeing with `srvLessorRd`'s by the
  field), its name `γlT`, pool, `epochLb γlT claim` and `srvWPins γr.kv γlT`; both `Renew`s at `lp γlT id oτ0
  (uint.nat claim)` (`renew_split`: the error persistent, the mint kept); `waitLeaseAckWindow` at `oτ0`; on `nil`
  `renewAsPrimary_mint` (in the proof file: `renewWit_of_pins`, a later credit, `kvInv_grantIds_nodup` from the
  reader view's `srvKVInvsU` → `srvKVCore`, `promiseOkK_renew`, `promiseK_mint` with the second credit; the credits
  from `wp_auto_lc 2` before the window's call). The pool handle `lessorRdPoolB γl` gives only the thread bound now.
- **Callers:** `LeaseHandler` passes `none` (design §2.3); `LeaseRenew` passes `none` too, its spec unchanged.
- **Stopped (ledger pg81, decision pending):** `LeaseRenew.spec`'s "`oτ0` for its local-primary path only" has no exact
  post: its nil arm is also the forwarded path's (`RenewHTTP`, an axiom with no promise). Proposed (A): defer until
  `RenewHTTP` carries `oτ0` (`keepAliveOnce.law`); (B) a disjunction with a forwarded marker (a text to write).
- **Builds:** VM narrow green (`tmp/pg44/pg81-n2.log`; `pg81-n1.log` red only at `swap`, not a tactic here:
  `rotate_left`); cone against `e822ee19f2` green (36 leaves, `tmp/pg44/pg81-c1.log`), the temporary `sorry` toggled on
  for the build and off after; `etc/tier-check.py --check` ok (191 known).
- **¬leasesNoExpiry consumers:** unchanged from pg58 (none discharges the guard; pass-throughs `promote_finishQ`,
  `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`, `leasePromote.spec`, `ApplyLeasePrimary`, `srvLessorEpoch`'s
  primary arm). The first consumer stays S9's.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no `sorry` (the temporary one
  at `lessor__Promote.lean` off).

## pg82 (2026-12-11, promise ghost session 82: S9's first item planned; stopped before editing, ledger pg82)

- **Read:** `notes/lease-promise-ghost-s78.md` (§0 finding 1, §4's "What it needs from S7-S9"), `tmp/s23-plan.md` §4-§5
  (S9's row), pg62's note on the `sorry`, the ledger's 2026-12-08 expiry-evidence entry (Form OK, revisions 1-2) and the
  deposited-revocation entry (`revokeEvOwn`'s implemented text, `£ 1 ∗ expiryEvK`), pg81 (pending, `LeaseRenew`).
- **The plan** (ledger pg82): T1 `revokeEvOwn`'s arm → `£ 1 ∗ promisesPastUpTo γk id rq.leaseRevokeClaim` (approved form);
  at proposal `Expired`'s seal → `closeOkK_of_seal` → `promisesPastUpTo_mint` (a third later credit); at the commit
  (`KVLemmas.lean:1405`, `KVPropOff.lean:619`) `expiryEvK_of_commit` with `promiseClaim_law_holds`, `hmono`, `hgone`.
- **Stopped (ledger pg82, decision pending):** (1) R4: `Expired`'s `⌜¬ xS3⌝` arm has no seal and the server has no S3;
  proposed (A) `expiryEvK` and T1's arm guarded by `⌜lease.xS3⌝` (24 rows, premise side; the cache discharges it from
  S3), or (B) `revokeExpiredLease{,s}.spec` take `xS3` (needs Upamanyu's S3 ruling); (2) the older epoch's promotion
  record with `τp ≤ τs` has no persistent carrier the revoke goroutine reaches for `Expired`'s `ε` (`srvLessorEpoch`
  is the apply thread's, current epoch only): `promoStartK` and `closeOkK_of_seal`'s τp arm written, the carrier (the
  `Wp` pin, or a new `KVNames.lt` map written by `Promote`'s reading check) for E; (3) `hinc`/`hgr`/TTL lemmas missing,
  `hgr` possibly a `Grant.spec`/`srvWg` text (the grant entry's reading `≥ τ0`).
- **Walk:** `tmp/s9-walk.sh` (outputs `tmp/s9-walk/`): `revokeEvOwn` 1, `reqPropOk{,L}` 1, `expiryEvK` 24, `depositAU`
  24, `lease.xS3` 21, `promisesPastUpTo`/`closeOkK_of_seal`/`revokeExpiredLease{,s}.spec` 0.
- **Builds:** none (no Lean edit). The tree is `71fb2bc906`'s Lean (green).
- **¬leasesNoExpiry consumers:** S9's close is the first that discharges the guard (`Expired`'s `b = true → ¬
  leasesNoExpiry` with its sealed arm's `xS3`, against the promotion-start record's `⌜xS3 ∧ ¬ leasesNoExpiry⌝`, T2).
  Pass-throughs unchanged from pg58 (`promote_finishQ`, `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`,
  `leasePromote.spec`, `ApplyLeasePrimary`, `srvLessorEpoch`'s primary arm).
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no new `sorry` (the committed one
  at `revokeExpiredLease.lean:210` stays; the temporary one at `lessor__Promote.lean` off).

## pg83 (2026-12-11, promise ghost session 83: S9, pg82's rulings (1) and (2)'s `τp` arm applied; stopped at `promoStartK`'s write site, ledger pg83)

- **Rulings** (coordinator-E, #84 7614652907), recorded in pg82's ledger decision line: (1) (A), `expiryEvK` guarded by
  `⌜lease.xS3⌝`, T1's arm likewise; (2) `promoStartK` in a new persistent per-epoch `KVNames.lt` map written at
  `Promote`'s reading check, `closeOkK_of_seal`'s older arm in the `τp` form; (3) `hgr` needing a `Grant.spec`/`srvWg`
  text is pg83's to bring.
- **Applied (green):**
  - `expiryEvK γk id := □ (⌜lease.xS3⌝ -∗ ∀ X, validUntilK γk id X -∗ realTimeLbK γk X)` (`InvRequest.lean`; `lease.xS3`
    is already in its cone through `lease.InvLessor`);
  - its consumers: `ClockTie.ltNode_cachedRead` takes `hS3 : ClockStepSat ReadingCond` (its one caller,
    `CacheRead.cachedRead_readAU`, passes its own), `cache__put` discharges the guard with `lease.xS3.intro hS3`;
    `NodeInv` (`ltOwn_expire`), `OwnOps`, `NodeRight` and the `kvCongr` lemmas (`kvInv_congr`, `NewServerAlloc`,
    `LeaseReqOn`) carry or unfold it unchanged;
  - `expiryEvK_of_commit` takes `(⌜lease.xS3⌝ -∗ promisesPastUpTo γk id c)` (a case split on `xS3`: vacuous without);
  - `closeOkK_of_seal`'s older arm: `∃ cε τp τs γl', ⌜uint.nat cε = ε ∧ floorOk τs γk.lt.D xs ∧ τp ≤ τs⌝ ∗ promoRecK γk
    cε τp γl' ∗ …` (`stampOkK_rec` at `τp`, then `τp ≤ τs` into `late_le_floor`).
- **Stopped (ledger pg83, decision pending):** the write site of ruling (2). `Promote.spec` runs no caller's update at
  its reading check; a ghost write in `leasePromote` after `Promote` returns races with `Expired` (the revoke goroutine
  does not take `leasePrimaryMu`; `Expired` can see the new epoch after `Promote`'s unlock), and nothing from
  `Expired`'s post leads to the map's entry. Options for E: (P1) `Promote.spec` runs the server's update at the reading
  check, with a lessor "epoch not started" ghost the map's invariant holds until the start; (P2) the lessor records
  `X` with the epoch's start (pg82's (a) family, which (2) set aside).
- **Not started:** the `ps` field and its invariant (wait on the write site), T1 (`revokeEvOwn`'s arm,
  `promisesPastUpTo` moved down), `promisesPastUpTo_mint` at proposal, `expiryEvK_of_commit` at the commits
  (`KVLemmas.lean:1405`, `KVPropOff.lean:619`), `hinc`/`hgr`, `Expired`'s `D = γk.lt.D`, the close.
- **Steps (of S9's five):** step 1 done; step 2 partly (the `τp` arm done, the map stopped at its write site); steps
  3-5 not started. No errors (green). **Next:** E's decision on ledger pg83; meanwhile step 3 (T1 and the commits'
  `expiryEvK_of_commit`) does not depend on it.
- **Walk:** `tmp/s9/walk.sh` (outputs `tmp/s9/walk/`): `ltNode_cachedRead` 0, `expiryEvK_of_commit` 0 (lemmas),
  `LeaseTimeNames` 25, `promoInvK` 24, `leaseTimeInvK` 24 (not edited); `Promote.spec`/`leasePromote.spec` not found
  under those names (re-walk by full name before an edit).
- **Builds:** VM narrow green (`tmp/s9/n1.log`, `n2.log`); cone against `4a72ce45c8` green (104 leaves, `tmp/pg44/pg83-c1.log`), the
  temporary `sorry` toggled on for the build and off after; `etc/tier-check.py --check` ok (191 known).
- **¬leasesNoExpiry consumers:** unchanged: S9's close is the first that discharges the guard (`Expired`'s `b = true →
  ¬ leasesNoExpiry` with its sealed arm's `xS3`, against `promoStartK`'s `⌜xS3 ∧ ¬ leasesNoExpiry⌝`). Pass-throughs
  unchanged from pg58 (`promote_finishQ`, `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`, `leasePromote.spec`,
  `ApplyLeasePrimary`, `srvLessorEpoch`'s primary arm).
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no new `sorry` (the committed one
  at `revokeExpiredLease.lean:210` stays; the temporary one at `lessor__Promote.lean` off).

## pg84 (2026-12-11, promise ghost session 84: S9 step 3, T1 and the commit's `expiryEvK_of_commit`, written; WIP, red; branch `lease-promise-ghost-s9-wip/2026-12-11`)

- **Read:** pg82, pg83, the ledger's 2026-12-08 expiry-evidence entry (approved form) and pg82's decision ((1) (A)).
- **Ruling on pg83** (coordinator-E, #84 7615818946, recorded in ledger pg83's decision line): **(P1)**, `Promote.spec` takes the
  server's update at its reading check; its exact text is to be drafted for E before any edit (not drafted here).
- **T1 applied (pg82 (A), approved text):** `revokeEvOwn γk rq`'s `some id` arm is `£ 1 ∗ (⌜lease.xS3⌝ -∗ promisesPastUpTo γk id
  rq.leaseRevokeClaim)`, `revokeEvOwn_some` likewise (`InvRequest.lean`); `promisesPastUpTo` (and its `Persistent` instance)
  moved down from `LeaseTimeGhost.lean` to `InvRequest.lean`, beside `revokeEvOwn`, text unchanged. `reqPropOk`/`reqPropOkL`
  name `revokeEvOwn` only: their texts unchanged; their producers/consumers unchanged but for the two below.
- **The commit (step 2 of pg82's plan):** `kv_prop_au_expiry_off` (`KVPropOff.lean`) finishes the evidence with
  `expiryEvK_of_commit γk _ lid rq.leaseRevokeClaim L e (promiseClaim_law_holds γk) hc hmono hgone`: `hc` (`kvClaim γk L =
  rq.leaseRevokeClaim`) because the revocation is not skipped (a skipped one keeps the table, but the live lease left it);
  `hmono` by `kvClaim_mono_prefix` (`kvLogSmall`); `hgone` by the new `GrantFresh.kvLeases_revoked_gone` (with
  `kvRaftOfOn_ids_out`, `kvOpStep_revoke_out`: the revoked lease's grant is in the log before `e`,
  `kvLeases_grant_fresh`, so distinct grant ids keep it out of every later table); the log lower bound from `srvRLog` by
  `monoListLbOwn_get` and `γk.rlog = γ.raft.log`.
- **Deleted:** `KVLemmas.kv_prop_au_expiry` (the `kvInvOff` form): no user in the repository, and `KVLemmas` cannot see
  `GrantFresh`/`LeaseTimeGhost` (`GrantFresh` imports `KVLemmas`), so it could not be finished there.
- **The producer (step 3):** the committed `sorry` stays at `EtcdServer__revokeExpiredLease.lean:210` (`KV-DEP: §10 expiry
  evidence`), now for the proposal's half only: after `iintro %hS3`, the goal `promisesPastUpTo ρ.kv lid
  rq.leaseRevokeClaim` (was `expiryEvK ρ.kv lid`, unprovable at the proposal). What it needs: `Expired`'s sealed arm →
  `closeOkK_of_seal` (`hinc`, `hgr`, `D = γk.lt.D`, the older arm's `promoStartK` = pg83's map) → `promisesPastUpTo_mint`.
  The current-epoch case of the mint was not attempted (budget): it needs `hinc`/`hgr` too, which are not written.
- **Not started:** `promisesPastUpTo_mint` at proposal, `hinc`/`hgr`, `Expired`'s `D = γk.lt.D`, the map (pg83, pending).
- **Build:** VM narrow (`tmp/pg44/s9b-n1.log`, targets `GrantFresh`, `KVLemmas`, `LeaseTimeGhost`, `KVPropOff`,
  `EtcdServer__revokeExpiredLease`): **red**, the first errors are all in the new `kvLeases_revoked_gone`:
  `GrantFresh.lean:358:5` unknown tactic (`by_contra`: no Mathlib), `GrantFresh.lean:356:8` failed to synthesize
  `GooseSemantics` (`kvModelSt` needs it; the lemma is in GrantFresh's `section pure`, which has only `[GooseExts]`),
  `GrantFresh.lean:353:88` unsolved goals. `KVPropOff`/`revokeExpiredLease` are not checked yet (they wait on GrantFresh);
  `KVPropOff`'s `hc` also uses `by_contra`. `InvRequest`, `KVLemmas`, `LeaseTimeGhost` compiled. Tier check not run (red).
- **Next:** move `kvLeases_revoked_gone` into GrantFresh's `section defs` (or give it the semantics variables), replace
  both `by_contra`s with `Classical.byContradiction fun hn => …`, rebuild narrow, then the cone (`tmp/pg45/cone.sh`, base
  `6c46ad092b`), `etc/tier-check.py --check`, fast-forward `lease-promise-ghost/2026-12-10`, delete the WIP. Then draft
  (P1)'s `Promote.spec` text for E (pg83), then `hinc`/`hgr`, `Expired`'s `D = γk.lt.D`, and the mint at the producer.
- **¬leasesNoExpiry consumers:** unchanged from pg83 (S9's close is the first that discharges the guard; pass-throughs from
  pg58).
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no new `sorry` (the committed one
  moved within `revokeExpiredLease.lean`, now under `iintro %hS3`); the temporary one at `lessor__Promote.lean` off.

## pg85 (2026-12-11, promise ghost session 85: S9 step 3 green (the commit's half of the expiry evidence); `hgr` stopped at a `Grant.spec`/`srvWg` text, ledger pg85)

- **Read:** pg84.
- **The red build fixed** (pg84's next step): `GrantFresh.kvLeases_revoked_gone` moved into `section defs` (it needs
  `GooseSemantics`, through `kvModelSt`); its `by_contra` and `KVPropOff`'s `hc`'s replaced by
  `Classical.byContradiction fun hn => …`; three more errors behind them: `KVPropOff`'s log lower bound from `srvRLog`
  (an explicit `show srvRLog γ (L ++ [e]) ⊢ monoListLbOwn …` around `monoListLbOwn_get`: `IntoWand` does not unfold
  `srvRLog`); `promiseClaim.law`, `promiseClaim_law_holds`, `expiryEvK_of_commit` moved to a section of their own,
  `srvK`, without the lessor's `Assumptions` (`KVPropOff` has none; texts unchanged, they never used it);
  `revokeExpiredLease`'s `ihave Hev … $$ [Hlc2 HGe]` (`HGe` was not passed in).
- **Builds:** VM narrow green (`tmp/pg44/pg85-n4.log`; n1-n3 the errors above); cone against `6c46ad092b` green (104
  leaves, `tmp/pg44/pg85-c1.log`), the temporary `sorry` toggled on for the build and off after; `etc/tier-check.py
  --check` ok (191 known).
- **Branches:** `lease-promise-ghost/2026-12-10` fast-forwarded to the WIP's head; the WIP branch
  `lease-promise-ghost-s9-wip/2026-12-11` deleted (local and remote).
- **Item 3 (pg82):** `hgr` stopped (ledger pg85, decision pending): `Expired`'s grant arm gives `⌜x0.kind = .grant⌝ ∗ □
  lessorWg γl id ε` and nothing relates the grant stamp `τ0` (`srvWg`'s `∃ τ0, id ↪[γk.lt.gs]□ τ0`) to `Grant`'s
  reading: `Grant.spec` takes no real-time lower bound (unlike `Promote.spec`'s `reachedBy X`). Options (G1) `Grant.spec`
  takes `realTimeLb τ0` and its `Wg` payload names the bound, (G2) a server ghost at `Grant`'s call with a post naming the
  appended entry; both `Grant.spec` texts. `hinc` (no second segment of `id` in `ε`: the KV's distinct grant ids, no
  text carries them to the lessor's segment index) and `Expired`'s `D = γk.lt.D` noted, not attempted.
- **Not started:** `promisesPastUpTo_mint` at the proposal (the committed `sorry` at `revokeExpiredLease.lean:213`,
  `KV-DEP: §10 expiry evidence`), the `promoStartK` map (E's (P1), its `Promote.spec` text drafted by another session).
- **¬leasesNoExpiry consumers:** unchanged from pg83 (S9's close is the first that discharges the guard; pass-throughs from
  pg58: `promote_finishQ`, `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`, `leasePromote.spec`, `ApplyLeasePrimary`,
  `srvLessorEpoch`'s primary arm).
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no new `sorry` (the committed one
  at `revokeExpiredLease.lean`, under `iintro %hS3`, stays); the temporary one at `lessor__Promote.lean` off.

## pg86 (2026-12-11, promise ghost session 86: S9, W4 (the lessor's start pin `Ws`) written; WIP, red; branch `lease-promise-ghost-s9-wip/2026-12-11`)

- **Rulings recorded:** E's W4 (#84 7616100597) in ledger pg83's decision line; E's G1 on pg85 (#84 7616416261: `Grant.spec`
  takes `realTimeLb τ0`, the `Wg` payload names it) in ledger pg85's decision line (not applied).
- **Walk** (`tmp/pg86/walk.sh`, `tmp/pg24/tcb.json`, by full name): `lease.lessorTimePins` 0, `lease.NewLessor.spec` 0,
  `lease.newLessor.spec` 0, `srvWPins` 0, `lease.wvPred` 0, `lease.lessorTtlPin` 0; `lease.lessorTimeInv` 21,
  `lease.LessorTimeNames` 24, all premise side (through `inv lessorTimeN` in `lessorRdInv`, from pres: `srvLessorRd`,
  `isServerReadM`, `mvcc.isStore`, `kvInv`/`isServerReqM`; `etcd_noRefusal`'s `isServerReqM` left of its `⊢`). Clean.
- **Texts:** ledger pg86 (approved subject to the walk). A pin of its own (`LessorTimeNames.ws`, the `Wt` pattern), not a
  fourth `wvPred` index: `Renew.spec`'s `lessorWv γl k [id] ε` at an existential `k` and `renewWit_of_pins` would break
  at `k = 3`.
- **Written (all of step 3's list):** `LessorTimeNames.ws` (+ instances); `lessorWs`, `lessorStartPin`, `lessorWs_of_pin`,
  `lessorWs_pin` (`InvLessor.lean`); `lessorTimeInv`'s last conjunct `[∗map] ε ↦ _S ∈ Es, lessorWs γl ε`, threaded through
  every opening (`Hwss`) in `LessorTimeTie`/`LessorTimeAppend`; the three `Es` inserts (`lessorTimeMuP_finish`,
  `lessorTimeMuQ_finish0` with `epochRec … -∗ lessorWs`, `lessorTimeMu_start` with `epochStart … -∗ lessorWs`: it has no
  `epochRec` in scope, an unused lemma); `epochRec_ws`, `epochStart_ws`; `promote_finishQ`/`promote_finish0` and
  `Promote.spec`'s pre `□ (∀ τs ms D, epochRec γl n τs ms D -∗ ⌜X ≤ τs⌝ -∗ lessorWs γl n)`; `lessorOk` the same,
  `LessorOk.lean` forwards; `NewLessor.spec`/`specAt`, `newLessor.spec`/`specAt` binder `Ws`, post `lessorStartPin γl Ws`,
  `NewLessorAlloc` allocates it; `promoStartK`, `srvWls`, `srvWPins`' last conjunct (`LeaseTimeGhost.lean`),
  `srvWPins_promoStart` (`InvApplier.lean`); `leasePromote` gives it from the spend's `promoRecK` (`Hsp` gains `⌜¬ rev⌝ ∨
  promoRecK`); `NewServer`/`NewServerR` pass `srvWls`, bind `#HlsPin`; destructurings fixed in `renewWit_of_pins`,
  `InvApplier.lean:1133`, `SnapApplyWalk.lean:827`; mvccfull `Ws := True`.
- **Build:** VM narrow (`tmp/pg44/pg86-n1.log`): **red**, first errors in `LessorTimeTie.lean` (the rest not checked):
  `LessorTimeTie.lean:2089:64` `icases: invalid hypothesis Hwss` (in the new `epochRec_ws`: after
  `ihave Hwss := Hwacc $$ []` there is no `Hwss`; give the accessor its element, `Hwacc $$ [Hw1]` or `$$ Hw1`, as
  `LessorTimeTie.lean:1322`'s pattern does for a non-persistent one); `LessorTimeTie.lean:2321:6` `iapply: cannot apply
  [∗map] … Std.insert Sl …` (the `Sl.insert` site, ~2265 before the edit: the goal's tail is now `Sl-map ∗ Ws-map`, so
  `isplitr`/`isplitl [Hwss]` before the `iapply (BigSepM.bigSepM_insert …)` for the seals, `iframe Hwss` after). Cone and
  tier check not run (red).
- **Next:** fix the two errors, rebuild narrow (`tmp/pg44/b.sh` with the targets of `pg86-n1.log`), then the cone
  (`tmp/pg45/cone.sh`, base `04803af753`), `etc/tier-check.py --check`, fast-forward `lease-promise-ghost/2026-12-10`,
  delete the WIP. Then the revoke path (`Expired`'s `epochStart` → `epochStart_ws` → `lessorWs_pin` at `srvWPins` →
  `promoStartK` → `closeOkK_of_seal`'s older arm), G1 for `hgr`, `hinc`, `D = γk.lt.D`, the mint at the proposal.
- **¬leasesNoExpiry consumers:** unchanged from pg83 (S9's close is the first that discharges the guard; pass-throughs from
  pg58: `promote_finishQ`, `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`, `leasePromote.spec`, `ApplyLeasePrimary`,
  `srvLessorEpoch`'s primary arm); `promoStartK`'s guard is pg82's T2 text, no consumer yet.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no new `sorry` (the committed one
  at `revokeExpiredLease.lean:213` stays); the temporary one at `lessor__Promote.lean` off.

## pg87 (2026-12-11, promise ghost session 87: W4 green; `lease-promise-ghost/2026-12-10` fast-forwarded to `2a4259a433`, WIP deleted; G1 not started, planned below)

- **Read:** pg85, pg86; ledger pg85 (G1, approved by E #84 7616416261), pg86 (W4).
- **pg86's two errors fixed** (`LessorTimeTie.lean`): `epochRec_ws`'s `ihave Hwss := Hwacc $$ []` leaves the accessor's
  premise as the first goal (the next tactic ran there, hence `invalid hypothesis Hwss`): `· iexact Hw1` after it, as
  `:1322`'s pattern; at the seal mint (`Sl.insert`), `isplitr [Hwss]` before the `iapply (BigSepM.bigSepM_insert …)`
  for the seals (now a bullet), `iexact Hwss` for the `Ws` map after.
- **Builds:** VM narrow green (`tmp/pg44/pg87-n1.log`, pg86-n1's 14 targets, `tmp/pg87/n.sh`); cone against `04803af753`
  green (230 leaves, `tmp/pg44/pg87-c1.log`), the temporary `sorry` toggled on for the builds and off after;
  `etc/tier-check.py --check` ok (191 known).
- **Branches:** `lease-promise-ghost/2026-12-10` fast-forwarded to `2a4259a433` and pushed; the WIP branch
  `lease-promise-ghost-s9-wip/2026-12-11` deleted (local and remote).
- **G1 (pg85, approved) not started** (budget). The plan, as read this session (no text beyond the approved one found
  yet; a text the list below does not cover goes to a ledger entry first):
  1. *Vocabulary* (`InvLessor.lean:1020-1060`): `Wg` takes the bound, `lessorWg γl id ε τ0` (`WArg` gains a `Rat`, used
     by `Wg` only; `wvPred`'s `Wg : GName → w64 → Nat → Rat → IProp GF`; `wvLaw`, `lessorWv`, `lessorTimePins` follow).
     Users of `WArg`/`wvPred`/`lessorWv`: `InvLessor` (17), `LessorTimeTie` (6), `NewLessorAlloc` (1), `lessor__Renew`
     (3, and its spec 2), `InvApplier` (6), `LeaseTimeGhost` (5), `leaseRenewAsPrimary` (3).
  2. *The entry carries it*: `xPayload`'s `.grant` arm `∃ τ0, ⌜τ0 ≤ (x.a.2 : Rat)⌝ ∗ lessorWg γl id x.ep τ0` (`x.a.2` the
     reading's real time); `lessorTimeMuT_grant` (`LessorTimeTie.lean:1150`) takes `⌜τ0 ≤ a.τ⌝`; `:1128`'s
     `xPayload … = lessorWg …` and `:3474` adjust.
  3. *`Grant.spec`* (`Spec/.../lessor__Grant.lean:57`): binder `τ0 : Rat`, pre `reachedBy τ0 ∨ ⌜τ0 ≤ 0⌝` (as `Promote.spec`;
     `realTimeLb` takes a `Nat`, the stamp is a `Rat`), payload `… -∗ lessorWg γl id ε τ0`. Its proof
     (`lessor__Grant.lean:209`): `hRefresh`'s reading AU `fun τ' _ => ⌜τ0 ≤ τ'⌝` from `lease.reachedBy_readAU`
     (`lessor__Promote.lean:198`) in place of `Clock.readAU_true`, the fact carried in `wp_join`'s `oa = some a` arm to
     `lessorTimeMuT_grant` (`:313`).
  4. *`Expired.spec`'s grant arm* (`Spec/.../lessor__Expired.lean:74`, proof `LessorTimeTie.lean:3442`): `∃ τ0, ⌜x0.kind =
     .grant ∧ τ0 ≤ (x0.a.2 : Rat)⌝ ∗ □ lessorWg γl id ε τ0` (ledger pg85's G1: "`Expired`'s grant arm gives it").
  5. *Server*: `srvWg γk γl id ε τ0` names the stamp (`id ↪[γk.lt.gs]□ τ0`, no `∃`), `srvWlg`, `srv_wvLaw`,
     `srvWPins_wg` (`InvApplier.lean:699`); the applier's `Wg` supply (`srvLeLend`, `InvApplier.lean:1030`;
     `apply/Contracts.lean:460`, `apply/Chain.lean:3061`, `applierV3backend__LeaseGrant.lean:64`) passes `τ0` and the
     bound: the stamp's `realTimeLbK` (`gsInvK`/`grantOutK`, `LeaseTimeInv.lean:58-60`) turned into `reachedBy τ0`; in a
     non-revocable deployment `τ0 = 0` (`⌜τ0 ≤ 0⌝`).
  6. *`hgr`* (`closeOkK_of_seal`, `LeaseTimeGhost.lean`): from the arm, `promiseUntilK τ0 t ≤ x0.E` (`x0.E` from the reading
     `x0.a.2` and the TTL, `ttlRec` at `x0.t`), then `x0.E ≤ xs.E` (not checked yet: `epochMonoS` is per started epoch).
  Rows to walk by full name before the edit: `lease.lessor.Grant.spec`, `lease.lessor.Expired.spec`, `lease.lessorWg`,
  `lease.wvPred`, `lease.NewLessor.spec`, `srvWg`.
- **Not started:** `hinc`, `D = γk.lt.D`, the mint at the proposal (`revokeExpiredLease.lean:213`), the revoke path's
  `Ws` use (`Expired`'s `epochStart` → `epochStart_ws` → `lessorWs_pin` → `promoStartK` → `closeOkK_of_seal`'s older arm).
- **¬leasesNoExpiry consumers:** unchanged from pg83 (S9's close is the first that discharges the guard; pass-throughs from
  pg58: `promote_finishQ`, `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`, `leasePromote.spec`, `ApplyLeasePrimary`,
  `srvLessorEpoch`'s primary arm); `promoStartK`'s guard is pg82's T2 text, no consumer yet.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no new `sorry` (the committed one
  at `revokeExpiredLease.lean:213` stays); the temporary one at `lessor__Promote.lean` off.

## pg88 (2026-12-11, promise ghost session 88: G1 stopped before any edit at its server half, ledger pg88 (pending))

- **Read:** pg85, pg86, pg87; ledger pg85, pg86. Recorded E's confirmation of pg86's readings (#84 7616793370) in ledger
  pg86's decision line.
- **Walk** (`tmp/pg88/walk.sh`, `tmp/pg24/tcb.json`, by full name; paths `tmp/pg88/walk/path-*.txt`): `lease.WArg`,
  `lease.lessorWv`, `lease.xPayload`, `lease.lessorWg` 21 each (= `lessorTimeInv`'s 21, premise side: `xhistOk` ←
  `lessorTimeInv` ← `lessorRdInv`, or `apply.isApplyLessor` ← `srvReadFieldsAtM` ← `isServerReadM`); `lease.wvPred`,
  `lease.lessor.Grant.spec`, `lease.lessor.Expired.spec`, `srvWg`, `srvWlg` 0. No post-side row.
- **Stopped (ledger pg88, decision pending):** `Grant.spec`'s new pre `reachedBy τ0 ∨ ⌜τ0 ≤ 0⌝` has no supplier on the
  apply thread: the stamp in `gsInvK`/`srvGrantEv`/`srvWg` has no real-time bound (the commit has `realTimeLbK γk τ0`,
  `eoGsInvK_snocK_grant`, and drops it), and `realTimeLbK` → `reachedBy` is an update where `leLend`'s wand is pure.
  Texts proposed: T1 `gsInvK`'s stamp with `realTimeLbK`, T2 `srvGrantEv`'s, T3 `srvWg … τ0` (the approved), T4
  `leLend`'s arm an update giving `∃ τ0, (reachedBy τ0 ∨ ⌜τ0 ≤ 0⌝) ∗ □ lessorWg … τ0`, T5 `isApplyLessor`'s `Grant`
  triple with `τ0` and its pre. Lessor half (pg87 items 1-4) designed: `lessorWvAt … τ` under `lessorWv := ∃ τ, …`
  keeps `Renew.spec`'s text; `NewLessor`'s `Wlg` type gains a `Rat`.
- **`hgr`** not reached (`x0.E ≤ xs.E` not checked).
- **Branches:** no Lean edit; the WIP branch was created and deleted locally at the pg87 head (never pushed);
  `lease-promise-ghost/2026-12-10` gains this notes commit only.
- **Next:** on E's decision on pg88, G1 in one pass (pg87's list plus T1-T5), then `hgr`, `hinc`, `D = γk.lt.D`, the mint
  at the proposal (`revokeExpiredLease.lean:213`), the revoke path's `Ws` use.
- **¬leasesNoExpiry consumers:** unchanged from pg83 (S9's close is the first that discharges the guard; pass-throughs from
  pg58: `promote_finishQ`, `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`, `leasePromote.spec`, `ApplyLeasePrimary`,
  `srvLessorEpoch`'s primary arm); `promoStartK`'s guard is pg82's T2 text, no consumer yet.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no new `sorry` (the committed one
  at `revokeExpiredLease.lean:213` stays); the temporary one at `lessor__Promote.lean` off.

## pg89 (2026-12-11, promise ghost session 89: G1 with T1-T5 green; `lease-promise-ghost/2026-12-10` fast-forwarded, WIP deleted)

- **Read:** pg87, pg88; ledger pg85 (G1), pg88 (T1-T5). Recorded E's approval of pg88 (#84 7617283391) in ledger pg88's
  decision line.
- **Lessor half** (pg87 items 1-4, pg88's design): `WArg := Nat × GName × List w64 × Nat × Rat`; `wvPred`'s `Wg` at four
  arguments; `wvLaw` at `τ := 0`; `lessorWvAt γl k ids ε τ` (the saved-predicate witness), `lessorWv := ∃ τ, lessorWvAt …`
  (so `Renew.spec` reads unchanged); `lessorW`/`lessorWp` at `0`, `lessorWg γl id ε τ0`; `lessorWvAt_pin` and
  `lessorWv_pin` (now `∃ τ, ▷ □ wvPred …`); `xPayload`'s `.grant` arm `∃ τ0, ⌜τ0 ≤ (x.a.2 : Rat)⌝ ∗ lessorWg γl id x.ep τ0`;
  `lessorTimeMuT_grant`/`_grantMint` take `τ0 ≤ a.τ`; `Grant.spec` binder `τ0 : Rat`, pre `(lease.reachedBy τ0 ∨ ⌜τ0 ≤
  0⌝)` after `epochHalf`, payload `lessorWg γl id ε τ0`; its proof reads the refresh with `reachedBy_readAU` (moved from
  `lessor__Promote.lean`, a proof module, down to `LessorTimeTie.lean`) and carries `τ0 ≤ a.τ` in its `wp_join`;
  `Expired.spec`'s grant arm `∃ τ0 : Rat, ⌜x0.kind = .grant ∧ τ0 ≤ (x0.a.2 : Rat)⌝ ∗ □ lessorWg γl id ε τ0` (and
  `lessorTimeMuT_sealP`'s); `NewLessor`/`newLessor`/`newLessor_alloc_at`'s `Wlg : GName → w64 → Nat → Rat → IProp GF`.
- **Server half** (T1-T5 as approved): `gsInvK`'s element `∃ τ0, id ↪[γk.lt.gs]□ τ0 ∗ realTimeLbK γk τ0`;
  `gsInvK_snoc` takes `(⌜γk.lm = .revocable ∧ entryRevGrantId γk.lm m ≠ none⌝ → realTimeLbK γk τ0)` (`eoGsInvK_snocK`
  at `0` from `realTimeLbK_zero`, `eoGsInvK_snocK_grant` from its premise); `realTimeLbK_timeless` (new instance);
  `gsInvK_stamp`, `kv_grantPfx_on` carry the bound; `srvGrantEv`'s stamp with it (T2); `srvWg`/`srvWlg … τ0` (T3);
  `srvWlg_of_grantEv` gives `∃ τ0, realTimeLbK γk τ0 ∗ srvWlg … τ0`; `apply.leLend`'s primary arm `□ (∀ id : w64,
  E.GrantEv id (uint.nat c) ={⊤}=∗ ∃ τ0 : Rat, (lease.reachedBy τ0 ∨ ⌜τ0 ≤ 0⌝) ∗ □ lease.lessorWg (mvccLeases E.γ) id ε
  τ0)` (T4); `srvLeLend` and `srvLpFix.leLend` take `(⌜γk.lm = .revocable⌝ -∗ leasetiming.clockTieX γk)` (the form the KV
  invariant has it in: `kvInv_clockTieX`, new in `KVAuthModel.lean`; `isServerM_clockTieX`, new in `SnapApplyOpts.lean`),
  `reachedBy_of_lbK` in the revocable arm, `τ0 := 0` outside; `isApplyLessor`'s `Grant` triple binder `τ0`, pre
  `(lease.reachedBy τ0 ∨ ⌜τ0 ≤ 0⌝)`, payload at `τ0` (T5). Followers: `applierV3backend__LeaseGrant` (the payload an
  update, `τ0` from it or `0`), `LessorDerive`, `NewServer`/`NewServerR` (from `Hkvinv`), `SnapApplyOpts`,
  `NewServerAlloc`'s `kvInv_congr` (`realTimeLbK` unfolded after `gsInvK`), mvccfull (`runner__apply` at `τ0 := 0`,
  `runner__open`'s `Wlg`).
- **Builds:** VM narrow green (`tmp/pg44/pg89-n4.log`, `tmp/pg89/n.sh`; n1-n3 the errors fixed above); cone against
  `d4e00e6243` green (230 leaves, `tmp/pg44/pg89-c2.log`; c1's two errors, `kvInv_congr` and `runner__open`, fixed), the
  temporary `sorry` toggled on for the builds and off after; `etc/tier-check.py --check` ok (191 known).
- **Not started:** `hgr` (`x0.E ≤ xs.E` not checked; from `Expired`'s grant arm now `τ0 ≤ x0.a.2`), `hinc`, `D = γk.lt.D`,
  the mint at the proposal (`revokeExpiredLease.lean:213`), the revoke path's `Ws` use.
- **No pg89 ledger entry:** no text beyond the approved was needed (the clock-mirror premise of `srvLeLend` is T4's
  "takes `clockTieX γk`", in the KV invariant's guarded form).
- **¬leasesNoExpiry consumers:** unchanged from pg83 (S9's close is the first that discharges the guard; pass-throughs from
  pg58: `promote_finishQ`, `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`, `leasePromote.spec`, `ApplyLeasePrimary`,
  `srvLessorEpoch`'s primary arm); `promoStartK`'s guard is pg82's T2 text, no consumer yet.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no new `sorry` (the committed one
  at `revokeExpiredLease.lean:213` stays); the temporary one at `lessor__Promote.lean` off.

## pg90 (2026-12-11, promise ghost session 90: S9's close stopped before any Lean edit; `hgr`, `hinc`, the older arm's `D` and TTL need texts, ledger pg90 (pending))

- **Read:** pg82-pg89; ledger 2026-12-08 "expiry evidence in two halves", pg82-pg88 (approved).
- **Checked (items 1-4 of the brief):** `x0.E ≤ xs.E` needs no `epochMonoS`: the grant arm's `x0` is a `renewTok` of the
  sealed segment, so `renewTok_le_seal` bounds it. Everything else `closeOkK_of_seal` needs at the seal stops at a text:
  (1) `hgr`'s `sint.Z x0.a.1 + t·10⁹ ≤ x0.m` (`Grant`'s `hnw`) is not kept in the history; (2) no entry's `x.t` is tied
  to the lessor's TTL record (`hgr`'s `t`, the older arm's `Httl`); (3) `promoStartK`'s `D` is existential, so
  `floorOk τs γk.lt.D xs` has no source (`Promote.spec`'s pre quantifies `D`); (4) `hinc`'s grant/grant pair (two
  `.grant` segments of `ε`, both satisfied by one KV grant) needs an exclusive per-id fact in the lessor's history. The
  promote/grant pair of `hinc` is derivable (comparable `lastIsClaim` prefixes are equal; a KV lemma).
- **Ledger pg90 (pending):** U1 `xhistOk`'s per-entry `ttlRec γl id x.t` and `xPayload`'s grant arm with `xS3 → sint.Z
  x.a.1 + x.t * 1000000000 ≤ x.m`; U2 `Expired.spec`'s sealed arm gives `ttlRec` of `x` and `x0` and the grant arm's
  deadline; U3 `Promote.spec`'s pre at `epochRec … (sint.Z d)` and `promoStartK` at `D := γk.lt.D`; U4 (a) an exclusive
  fifth pin `Wo` (grant once) held per `.grant` entry, or (b) `Expired` returns every segment's seal.
- **Walk:** `tmp/pg90/walk.sh` (outputs `tmp/pg90/walk/`): `xhistOk`, `xPayload`, `lessorTimeInv` 21 rows each (premise
  side, as pg86/pg88); `Expired.spec`, `Promote.spec`, `promoStartK`, `srvWls`, `ttlRec`, `srvWg`, `lessorStartPin` 0.
- **Not started (all wait on pg90):** `hgr`, `hinc`, `D = γk.lt.D`, the revoke path's `Ws` use, the mint at the proposal
  (`revokeExpiredLease.lean:213`). Independent pieces that could be written without a text (left for the session that
  applies pg90, as they are only useful with it): `renewTok` of a `.grant` `segFirst`, the KV lemma "comparable
  `lastIsClaim` prefixes are equal", the `srvWlt`/`ttlK` agreement (one lease's TTL at two comparable prefixes).
- **Builds:** none (no Lean edit); the tree is `786a4981ce`'s Lean (green). No WIP branch created.
- **¬leasesNoExpiry consumers:** unchanged from pg83 (S9's close is the first that discharges the guard; pass-throughs from
  pg58: `promote_finishQ`, `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`, `leasePromote.spec`, `ApplyLeasePrimary`,
  `srvLessorEpoch`'s primary arm); `promoStartK`'s guard is pg82's T2 text (U3 keeps it), no consumer yet.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no new `sorry` (the committed one
  at `revokeExpiredLease.lean:213` stays); the temporary one at `lessor__Promote.lean` off.

## pg91 (2026-12-11, promise ghost session 91: ledger pg90's U1-U3 green; U4 and the close not started)

- **Read:** pg89, pg90; ledger pg90. Recorded E's approval (#84 7618348204: U1-U4, U4 = (a), the exclusive "grant once"
  pin `Wo`) in ledger pg90's decision line.
- **U1:** `xhistOk`'s per-entry list `⌜entryOk x⌝ ∗ xAnchor x.a ∗ xPayload γl id x ∗ ttlRec γl id x.t`; `xPayload`'s grant
  arm `∃ τ0, ⌜τ0 ≤ x.a.2 ∧ (xS3 → sint.Z x.a.1 + x.t * 1000000000 ≤ x.m)⌝ ∗ lessorWg γl id x.ep τ0` (`xS3`'s definition
  moved up in `InvLessor.lean`, before `xPayload`). The append cores (`xhist_append_core(R)`) take `▷ ttlRec γl id x.t`
  (stripped by the close's `inext`); `lessorTimeMuT_grant`/`_grantMint`, `_renew`/`_renewMint`/`_renewKeepMint`,
  `lessorTimeMuQ_promote`/`_repromote` take `▷ ttlRec γl id (sint.Z tw)`, `lessorTimeMuT_grant` also `hnw`. Suppliers:
  `Grant` (`hnw` from the refresh's post, carried in its `wp_join`'s fact; `ttlRec` from its spec's TTL wand, moved
  before the append), `Renew` (its `lessor_ttlRec` record), `Promote` (new `lessor_ttlRecs`, `LessorLemmas.lean`: every
  lease of the current map, from the last snapshot's `ttlTie`, read once before the loops).
- **U2:** `Expired.spec`'s sealed arm `⌜x.E ≤ τn⌝ ∗ ttlRec γl id x.t ∗ …`, its grant arm `∃ τ0, ⌜x0.kind = .grant ∧ τ0 ≤
  x0.a.2 ∧ (xS3 → sint.Z x0.a.1 + x0.t * 1000000000 ≤ x0.m)⌝ ∗ □ lessorWg γl id ε τ0 ∗ ttlRec γl id x0.t` (and
  `lessorTimeMuT_sealP`'s, `xhist_entry_read` returns both entries' `ttlRec`).
- **U3:** `Promote.spec`'s, `lessorOk`'s, `promote_finishQ`'s and `promote_finish0`'s pin pre at `epochRec … (sint.Z d)`
  (resp. the lemma's `D`); `promoStartK` at `γk.lt.D`; `srvWPins_promoStart` at `γk.lt.D`; `leasePromote` converts with
  `srvLeaseClaimInv`'s `sint.Z (config.leaseD x) = γk.lt.D`.
- **Builds:** VM narrow green (`tmp/pg44/pg91-n5.log`, `tmp/pg91/n2.sh`; n1-n4 the errors fixed: `iframe` of a `ttlRec`
  instantiating the post's `∃ x0`, a paren, `Grant`'s TTL bounds in scope only at the append, `0 ≤ 0`); cone against
  `01178052fe`: green (230 leaves, `tmp/pg44/pg91-c1.log`), the temporary `sorry` toggled on for the builds and off after. `etc/tier-check.py --check` ok (191 known).
- **Not started:** U4 (a) (`Wo`: `LessorTimeNames.wo`, `lessorOncePin`/`lessorWo`, the list's `(if x.kind = .grant then
  lessorWo γl id else True)`, `Grant.spec`'s pre, `NewLessor`/`newLessor`, `srvWPins`, `NewServer(R)`, `KVNames.lt`'s new
  field map minted at the revocable grant's commit, the applier, mvccfull `True`); then pg90's small pieces, `hgr`,
  `hinc`, `D`, the revoke path and `promisesPastUpTo_mint`. The `sorry` at `revokeExpiredLease.lean:213` stays.
- **No pg91 ledger entry:** no text beyond the approved (the `▷` on the append lemmas' `ttlRec` premise and
  `lessor_ttlRecs` are internal to the lease package's defs).
- **¬leasesNoExpiry consumers:** unchanged from pg83 (S9's close is the first that discharges the guard; pass-throughs from
  pg58: `promote_finishQ`, `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`, `leasePromote.spec`, `ApplyLeasePrimary`,
  `srvLessorEpoch`'s primary arm); `promoStartK`'s guard is pg82's T2 text (U3 keeps it), no consumer yet.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no new `sorry`; the temporary one
  at `lessor__Promote.lean` off.

## pg92 (2026-12-11, promise ghost session 92: U4 (a) stopped before any Lean edit; the server cannot supply one `Wo` per lessor, ledger pg92 (pending))

- **Read:** pg90, pg91; ledger pg90 (approved, U4 = (a)).
- **Stopped:** U4 (a) as approved mints the server's `Wo` once per id at the cluster's commit (`eoGsInvK_snocK_grant`, at the
  proposal: `KVPropOff.lean:528`, `ProposeOn.lean:1003`; `KVNames.lt` is the cluster's), but `Grant.spec`'s pre takes it on
  every `Grant`, and every member's apply thread (each with its own lessor) grants every revocable grant entry, as does a
  restarted member's new lessor above its consistent index: the second lessor's `Grant` has no token. Primary-only (`Wo`
  in the pre's primary arm) does not fix it (two members or boots can each be primary at the same entry's apply). Also
  `γk.lt.go` is taken (the client's `grantedOnceK`), and the law premise contradicts mvccfull's `Wo := True`.
- **Ledger pg92 (pending):** (c, recommended) no pin: a revocable lessor is only asked to grant ids it never had
  (`Grant.spec`'s `lessorModeIs γl true ∨ ⌜id ∉ U⌝`, `leaseEver`, which the applier already proves); an internal tie under
  `le.mu` ("every id with a `.grant` history entry is in `U`") gives at most one `.grant` per history in a revocable lessor,
  exported as a lease law for `hinc` (two segments of `ε` with tokens: one starts with a `.promote`); (a′) `Wo` per
  (lessor, id), minted by the apply thread at the grant's apply from an apply-side authority.
- **Not started (all wait on pg92):** U4, pg90's small pieces, `hgr`, `hinc`, `D`, the revoke path, `promisesPastUpTo_mint`.
  The `sorry` at `revokeExpiredLease.lean:213` stays.
- **Builds:** none (no Lean edit); the tree is `f472ce78ad`'s Lean (green: pg91's narrow and cone). No WIP branch created.
- **¬leasesNoExpiry consumers:** unchanged from pg83 (S9's close is the first that discharges the guard; pass-throughs from
  pg58: `promote_finishQ`, `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`, `leasePromote.spec`, `ApplyLeasePrimary`,
  `srvLessorEpoch`'s primary arm); `promoStartK`'s guard is pg82's T2 text (U3 keeps it), no consumer yet.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no new `sorry`; the temporary one
  at `lessor__Promote.lean` off.

## pg93 (2026-12-11, promise ghost session 93: (c) stopped at its first check; the revoke path has no lessor mode, ledger pg93 (pending))

- **Read:** pg90-pg92; ledger pg90, pg92. Recorded E's ruling on pg92 (#84 7619087354: (c), no new pin) in ledger pg92's
  decision line, and U4 (a) withdrawn in ledger pg90's.
- **Stopped (the brief's first check):** the revoke path does not see the pinned mode. `srvGrantable`'s `lessorModeIs`
  (`InvRest.lean:890-892`), `srvSnapRO`'s and `LeaseApi.lean:150`'s are at `mvccLeases E.γ`, on the apply side;
  `revokeExpiredLease`'s pre and the claim tie (`claimMineTie`: `lessorInv`, `lessorRdPool`, `epochLb`, `srvWPins` at the
  tie's own `γl`) name none, and `srvRevokesLeases` is the KV names' mode. So the law as pg92 sketched it (premise
  `lessorRevocable γl`) has no supplier at the close.
- **Ledger pg93 (pending):** (c′, recommended) the same clause and law without the mode: a `.grant` is appended only in
  `Grant`'s success branch (`id` not in the map), and `histOnce` (unconditional) refutes a second one (or "in `U`" at both
  modes: `id ∉ U` revocable, `ever_live_mono` monotone); law `lessorRdInv γl ∗ renewTok … x ∗ renewTok … x' ∗ ⌜both
  .grant⌝ ⊢ |={E}=> ⌜same entry⌝`. (c″) `claimMineTie` carries the mode (needs the tie's `γl` = `mvccLeases E.γ`).
- **Not started (all wait on pg93):** the clause and law, pg90's small pieces, `hgr`, `hinc`, `D`, the revoke path,
  `promisesPastUpTo_mint`. The `sorry` at `revokeExpiredLease.lean:213` stays.
- **Builds:** none (no Lean edit); the tree is `c70f69aefb`'s Lean (green). No WIP branch created.
- **¬leasesNoExpiry consumers:** unchanged from pg83 (S9's close is the first that discharges the guard; pass-throughs from
  pg58: `promote_finishQ`, `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`, `leasePromote.spec`, `ApplyLeasePrimary`,
  `srvLessorEpoch`'s primary arm); `promoStartK`'s guard is pg82's T2 text (U3 keeps it), no consumer yet.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no new `sorry`; the temporary one
  at `lessor__Promote.lean` off.

## pg94 (2026-12-11, promise ghost session 94: (c′) recorded; the law's pure core built; the clause needs a stored count and a pre-append refutation, planned)

- **Read:** pg90-pg93; ledger pg90, pg93. Recorded E's ruling on pg93 (#84 7619233366: **(c′)**, the same clause and law
  as (c) with no mode premise; (c″) rejected) in ledger pg93's decision line.
- **Built:** `Proof/go_etcd_io/etcd/server/v3/lease/LessorGrantOnce.lean` (new, defs tier, imported by nothing yet): the
  law's pure core. `segOfAux_grant_mem` (a grant entry of segment `n` after `k` grants: `k < n ≤ k + grants`),
  `segOfAux_mem`/`segAt_mem`, `countP_entriesIn_le`, `segAt_grant_idx` (at most one grant: a grant entry is in segment
  `1`), `grant_unique`, and `grant_tokens_eq` (two `renewTok`s' grant entries, read at two prefixes of one history with at
  most one grant: `ε = ε' ∧ n = n' ∧ x = x'`). VM narrow green (`tmp/pg94/n1.log`, the second run; the first stopped at `List.mem_of_mem_filter`, not in this core); nothing imports it, so the cone is
  itself.
- **Finding (why the clause alone is not enough; no new text):** a *persistent* per-entry witness (pg93's `lessorAt γl i σ`
  with `id` live, or "the id is in `U`") cannot be checked at the grant append. `Grant` appends the reader snapshot
  (`closers_grant`, `lessor__Grant.lean:252`, which also moves `U` to `U ++ [id]`) before the time append
  (`lessorTimeMuT_grant`, `:335`, which needs the new entry's witness, `closers_grant`'s `Hlive`); after the reader append
  an older grant entry witnessed at the new index `n` (or by `id ∈ U ++ [id]`) is consistent with every invariant: a
  persistent witness does not say it was made before. So (as (c)'s text had it) the count is stored, `h.countP (·.kind =
  .grant) ≤ 1` in `xhistOk`'s pure part (no mode), and the append's "no grant yet" is derived before the reader append
  and carried, under `le.mu`, to the time append:
  - before `closers_grant`, every reader snapshot lacks `id` (revocable: `Grant.spec`'s `id ∉ U` with `histIn`; monotone:
    the last snapshot `(M, I, T)`, `M !! id = none`, with `histMono`); a grant entry's witness `lessorAt γl i σ` (live)
    has `i < |hs|` against `le.mu`'s quarter of the reader history (`Hhist`), so `id`'s time history has no grant;
  - carried by a variant of `le.mu`'s time share, `lessorTimeMuNG γl M dc id` (`lessorTimeMuT` with `id`'s history at
    count `0`), as `Renew` carries its re-check in `lessorTimeMuF`; `lessorTimeMuT_grant` takes it.
- **Plan for the next session (all internal to the lease package's defs; no pre or post changed):**
  1. `InvLessor.lean`: `lessorAt` (and its instance) moved up into the `defsHF` section before `section defs` (`:1010`);
     `xPayload`'s grant arm adds `∗ ∃ (i : Nat) (σ : LSnap), lessorAt γl i σ ∗ ⌜(σ.1.lookup id).isSome⌝`; `xhistOk`'s
     pure part adds `∧ h.countP (fun x => x.kind = .grant) ≤ 1`.
  2. `xhist_append_coreR`/`xhist_append_core` (`LessorTimeAppend.lean:361`, `:493`): hypothesis `x.kind = .grant →
     h1.countP (fun x => x.kind = .grant) = 0`; the renew/promote callers (`LessorTimeTie.lean:1740`, `:1984`, `:2681`,
     `:3277`) pass `fun hk => absurd …`.
  3. `lessor_fresh_absent` (the mode split above), `lessorTimeMuNG`, `lessorTimeMuT_noGrant` (`lessorRdInv ∗
     lessorTimeMuT γl M dc 1 ∗ Hhist ∗ ⌜∀ σ ∈ hs, σ.1.lookup id = none⌝ ⊢ |={E}=> lessorTimeMuNG …`, opening
     `lessorTimeN`; `lessorTimeMuT_hist` first, so `id` has a history), `lessorTimeMuNG_weak` (to `lessorTimeMuT`, for
     `Grant`'s non-primary arm); `lessorTimeMuT_grant` (`:1153`) and `lessorTimeMuT_grantMint` (`:1867`) take
     `lessorTimeMuNG` and the new entry's witness.
  4. `lessor__Grant.lean`: the two calls before `closers_grant`; the witness from `Hlive`.
  5. The law, in the lease package beside `renewTok_le_seal` (`LessorTimeTie.lean:2377`), over `grant_tokens_eq`
     (`LessorGrantOnce` then imported there), and listed in `etc/api/lease.txt` if its module is not.
  6. Then pg90's small pieces, `hgr`, `hinc`, `D`, the revoke path, `promisesPastUpTo_mint` (unchanged plan).
- **No pg94 ledger entry:** the count and the witness are (c)/(c′)'s approved texts; `lessorTimeMuNG` is proof plumbing
  (as `lessorTimeMuF`).
- **¬leasesNoExpiry consumers:** unchanged from pg83 (S9's close is the first that discharges the guard; pass-throughs from
  pg58: `promote_finishQ`, `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`, `leasePromote.spec`, `ApplyLeasePrimary`,
  `srvLessorEpoch`'s primary arm); `promoStartK`'s guard is pg82's T2 text (U3 keeps it), no consumer yet.
- The `sorry` at `revokeExpiredLease.lean:213` stays. No `TopLevelRobustness` statement, `Link` hypothesis or axiom text
  changed; no axiom; no new `sorry`; the temporary one at `lessor__Promote.lean` off.

## pg95 (2026-12-11, promise ghost session 95: pg94's items 1-5 green, (c′)'s clause and the law `renewTok_grant_once`; the close (item 6) not started)

- **Read:** pg90-pg94; ledger pg93. Recorded E's confirmation (#84 7619676516) in ledger pg93's decision line: the count
  `h.countP (·.kind = .grant) ≤ 1` in `xhistOk`'s pure part (no mode), the per-entry `∃ i σ, lessorAt γl i σ ∗
  ⌜(σ.1.lookup id).isSome⌝` in `xPayload`'s grant arm, `lessorTimeMuNG` as plumbing; the law's statement, `Grant.spec`
  and every pre and post unchanged.
- **Done (pg94's items 1-5, all in the lease package's defs and `Grant`'s proof):**
  1. `InvLessor.lean`: `lessorAt` (and its instance) moved up before `epochHalf`; `xPayload`'s grant arm `(∃ τ0, …) ∗ ∃ (i
     : Nat) (σ : LSnap), lessorAt γl i σ ∗ ⌜(σ.1.lookup id).isSome⌝`; `xhistOk`'s pure part `… ∧ epochFirstOk h ∧ h.countP
     (fun x => x.kind = .grant) ≤ 1`.
  2. `LessorTimeAppend.lean`: `xhist_append_coreR`/`_core` take `hgo : x.kind = .grant → h1.countP … = 0` (last
     argument); the renew/promote callers pass the kind's refutation; `xhistOk_nil` the count `0`.
  3. `LessorTimeTie.lean`: `lessorTimeMuNG` (as `lessorTimeMuT … 1` with `id`'s history's property also "no `.grant`"
     and `id` in `H`), `lessorTimeMuNG_weak`, `xPayload_grant_wit`, `xhist_noGrant_core` (induction: a grant entry's
     `lessorAt` found in the reader history's authority contradicts `¬ everIn hs id`), `xhist_noGrant` (under the time
     invariant), `lessorTimeMuT_noGrant` (`lessorRdInv ∗ lessorTimeMuT … 1 ∗ lessorPinR γl γr ∗ monoListAuthOwn γr.1 q hs
     ∗ ⌜¬ everIn hs id⌝ ⊢ |={E}=> lessorTimeMuNG … ∗ …`); `lessorTimeMuT_grant`/`_grantMint` take `lessorTimeMuNG` and
     the witness. `LessorLemmas.lean`: `lessor_fresh_absent` (the mode split: `histMono` with the last snapshot, or
     `histIn` with `id ∉ U`; under the reader invariant).
  4. `lessor__Grant.lean`: before `closers_grant`, `lessor_fresh_absent` then `lessorTimeMuT_noGrant` on `Hhist`'s
     quarter; the non-primary and ended arms weaken (`lessorTimeMuNG_weak`); the witness from `closers_grant`'s `Hlive`.
  5. The law, `LessorTimeTie.lean` beside `renewTok_le_seal` (imports `LessorGrantOnce`): `renewTok_grant_once γl id ε
     ε' n n' x x' E hE : lessorRdInv γl ∗ renewTok γl id ε n x ∗ renewTok γl id ε' n' x' ∗ ⌜x.kind = .grant ∧ x'.kind =
     .grant⌝ ⊢ |={E}=> ⌜ε = ε' ∧ n = n' ∧ x = x'⌝` (E's text), over `grant_tokens_eq`. No `etc/api/lease.txt` exists.
- **Builds:** VM narrow green (`tmp/pg44/pg95-n3.log`; n1 `hcnt` before the history's `subst`, n2 `seal_facts`' three-part
  premise); cone against `d948b35080`: cone green (230 leaves, `tmp/pg44/pg95-c1.log`), the temporary `sorry` toggled on for
  the builds and off after.
- **Not started (item 6, unchanged plan):** pg90's small pieces, `hgr`, `hinc` (its grant/grant pair now
  `renewTok_grant_once`; the promote/grant pair the KV lemma), `D`, the revoke path (`epochStart_ws`, `lessorWs_pin`,
  `promoStartK`, `closeOkK_of_seal`), `promisesPastUpTo_mint`. Note for it: `revokeExpiredLease.lean:107` drops
  `Expired`'s post (`⟨Hrd, Hloan, -, -⟩`); the close needs its sealed arm (`sealed γl id ε (segIdx h ε) x`, `x.E ≤ τn`,
  `realTimeLb τn`, the first entry's arm) kept. The `sorry` at `revokeExpiredLease.lean:213` stays.
- **No pg95 ledger entry:** no text beyond the approved.
- **¬leasesNoExpiry consumers:** unchanged from pg83 (S9's close is the first that discharges the guard; pass-throughs from
  pg58: `promote_finishQ`, `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`, `leasePromote.spec`, `ApplyLeasePrimary`,
  `srvLessorEpoch`'s primary arm); `promoStartK`'s guard is pg82's T2 text (U3 keeps it), no consumer yet.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no new `sorry`; the temporary one
  at `lessor__Promote.lean` off.

## pg96 (2026-12-11, promise ghost session 96: S9's close, item 6: `hinc`'s lemmas and pg90's first small pieces green; the revoke path and the mint not started)

- **Read:** pg90, pg95; ledger "expiry evidence in two halves", pg82, pg83, pg90, pg93.
- **Done (lemmas only; no spec, statement or invariant text changed):**
  1. `LessorGrantOnce.lean` (pure): `segOfAux_ne_nil_le`, `segOfAux_lt`, `segAt_ep`, `segFirst_mem`,
     `segAt_zero_promote` (a non-empty segment `0` begins with the epoch's first entry, a `.promote` by
     `epochFirstOk`), `segAt_pos_grant`, and **`segAt_two`**: in a history with at most one grant, two distinct
     non-empty segments of `ε` are `0` and `1`, so `ε` began with a `.promote` and has a `.grant`.
  2. `LessorTimeTie.lean` (after `xPayload_promote`): **`renewTok_segFirst_grant`** (pg90's "`renewTok` of a `.grant`
     `segFirst`": `xhistLb γl id h ⊢ renewTok γl id ε (segIdx h ε) x0` for `segFirst h ε = some x0`, `x0.kind =
     .grant`), and **`renewTok_other_seg`**: `lessorRdInv γl ∗ xhistLb γl id h ∗ renewTok γl id ε n' x ⊢ |={E}=> ▷ ∃ τ0,
     lessorWp γl id ε ∗ lessorWg γl id ε τ0` for `xs ∈ segAt h ε n`, `n ≠ n'` (`segAt_two` on the invariant's history,
     the two entries' payloads read under the invariant's later; no credit, so the result is under `▷`).
  3. `LeaseTimeGhost.lean` (after `srvWg_persistent`): **`lastIsClaim_prefix_eq`** (pg90's "comparable `lastIsClaim`
     prefixes are equal", the longer one shorter than `2^64`, by `kvClaim_mono_prefix`) and **`srvWp_srvWg_false`**
     (`srvWp γk γl id ε ∗ srvWg γk γl' id ε τ0 ∗ □ (∀ P, monoListLbOwn γk.rlog P -∗ ⌜P.length < 2^64⌝) ⊢ False`).
- **`hinc` is now one argument for both arms** (no `renewTok_grant_once` needed): a token of a segment `n' ≠ n` gives
  (`renewTok_other_seg`) `▷ (Wp ∗ Wg)` at `ε`; at the server's pins (revocable: `srvWPins_revocable`,
  `lessorWvAt_pin`) `▷ ▷ (srvWp ∗ srvWg)`, refuted by `srvWp_srvWg_false`; the goal `False` is timeless, so the two
  laters go by `imod` under `hinc`'s update (`|={⊤ \ promiseN}=>`, which contains `lessorTimeN`).
- **Open for the close (what the next session meets, in order):**
  - (a) *The log-length premise of `srvWp_srvWg_false`*: `□ ∀ P, monoListLbOwn γk.rlog P -∗ ⌜P.length < 2^64⌝` has no
    supplier found yet (`γk.rlog` is the cluster's requested raft log, `= γ.raft.log`; look in `SrvRaftLog.lean` /
    the raft log's invariant for an index bound). Without it, `lastIsClaim_prefix_eq` cannot exclude a claim that wraps.
  - (b) *`hgr`'s promote arm*: `hgr` is asked in both of `Expired`'s arms (the (S) arm's grant promise names no
    epoch). In the grant arm it is pg90's plan (`τ0` from `srvWg`'s `gs` element, the TTL from `ttlRec γl id x0.t` against
    `ttlK` — the `srvWlt`/`ttlK` agreement, not written —, `entryOk x0` read credit-free as `renewTok_le_seal` reads
    `sealOk`, `promise_le_reach`, then `renewTok_le_seal` at `renewTok_segFirst_grant`). In the promote arm no argument
    is written: pg82's sketch ("refuted by `Wp` against the stamp's grant", §4) needs a tie of a grant promise's claim
    to its grant's prefix that `promiseOkK` does not state; check before writing whether it needs a text (if so, a
    ledger entry, decision pending).
  - (c) The revoke path (`epochStart_ws` → `lessorWs_pin` → `promoStartK`, with `D = γk.lt.D` from the `Es` element
    agreement against `Expired`'s `epochStart` — no agreement lemma `epochStart`/`epochRec` exists yet), keeping
    `Expired`'s post at `revokeExpiredLease.lean:107` (not yet edited: it still discards it), then `closeOkK_of_seal`
    and `promisesPastUpTo_mint`.
- **Builds:** VM narrow green (`tmp/pg44/pg96-n2.log`: `LessorGrantOnce`, `LessorTimeTie`, `LeaseTimeGhost`; n1 `by_contra`
  without Mathlib); cone against `867d207437` (`tmp/pg44/pg96-c1.log`), the temporary `sorry` toggled on for the builds
  and off after. `etc/tier-check.py --check` run.
- **No pg96 ledger entry:** no text beyond the approved was written; (b)'s promote arm is flagged to check first.
- **¬leasesNoExpiry consumers:** unchanged from pg83 (S9's close is the first that discharges the guard, not reached;
  pass-throughs from pg58: `promote_finishQ`, `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`, `leasePromote.spec`,
  `ApplyLeasePrimary`, `srvLessorEpoch`'s primary arm); `promoStartK`'s guard is pg82's T2 text (U3 keeps it), no
  consumer yet.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no new `sorry` (the committed one
  at `revokeExpiredLease.lean:213` stays); the temporary one at `lessor__Promote.lean` off.

## pg97 (2026-12-11, promise ghost session 97: (a) closed without a text; (b) `hgr`'s promote arm needs a `promiseOkK` text, ledger pg97 (pending))

- **Read:** pg95, pg96; ledger pg82, pg90, pg93.
- **(a) Done** (no spec, statement or invariant text changed): `KVAuthModel.lean`, after `kvInv_grantIds_nodup`:
  **`kvInv_rlogLb_len`** (`⊢ kvInv γ γk -∗ monoListLbOwn γk.rlog P ={E}=∗ ⌜P.length < 2^64⌝`, `↑kvN ⊆ E`: `P` a prefix
  of the invariant's `L`, `γk.rlog = γ.raft.log`, `srvIdxOkW γ.ai0 L` makes `ai0 + |L|` a word). `LeaseTimeGhost.lean`:
  **`srvWp_srvWg_false`** takes the mask `E` and the premise under an update (`□ ∀ P, monoListLbOwn γk.rlog P -∗ |={E}=>
  ⌜P.length < 2^64⌝ ⊢ |={E}=> False`). Supplier at the close: `kvInv ρ.raft ρ.kv` from `isServerReqM` →
  `srvReqFieldsAtM` (`ReqOn.lean:600`); `kvN` and `promiseN` are disjoint, so `hinc`'s `|={⊤ \ promiseN}=>` contains it.
- **(b) Stopped (ledger pg97):** `hgr` is used on a same-epoch promise's grant disjunct; `promiseOkK` (`LeaseTimeInv.lean:
  111`) does not say the grant was in the promise's epoch (its (W) and (F) parts do not either: `stampOkK` allows `c ∈
  S`), and neither `gsInvK` (T1: `realTimeLbK τ0`, a lower bound) nor `promoInvK` (records vs `rg` only) orders a grant
  stamp before a promotion reading. So in the promote arm (`id` live at ε's start) `promiseUntilK τ0 t ≤ xs.E` has no
  argument. Proposed T-pg97a-c: the grant disjunct, `hgr` and `promiseOkK_grant` carry `□ ∀ Pc, monoListLbOwn γk.rlog Pc
  -∗ ⌜lastIsClaim γk Pc c → id ∉ (kvLeases γk Pc).ids⌝` (`lastIsClaim` moved down); the promote arm is then `srvWp`'s
  prefix against it, the mint's from the commit's log (grant ids distinct). Walk: `promiseOkK` 24 rows
  (`tmp/pg24/walk-promiseOkK.txt`), `closeOkK_of_seal` 0.
- **Not started:** the grant arm of `hgr` (pg90's plan), (c) the revoke path (`Expired`'s post at
  `revokeExpiredLease.lean:107`, `epochStart_ws` → `lessorWs_pin` → `promoStartK`, the `epochStart`/`epochRec`
  agreement for `D`, `closeOkK_of_seal`, `promisesPastUpTo_mint`): held for the pg97 decision, which changes
  `closeOkK_of_seal`'s `hgr`.
- **Builds:** VM narrow green (`tmp/pg44/pg97-n1.log`: `KVAuthModel`, `LeaseTimeGhost`); cone against `ec58cb0d6f`
  (100 leaves, `tmp/pg44/pg97-c1.log`), the temporary `sorry` toggled on for the build and off after.
  `etc/tier-check.py --check` run.
- **¬leasesNoExpiry consumers:** unchanged from pg83 (S9's close is the first that discharges the guard, not reached;
  pass-throughs from pg58: `promote_finishQ`, `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`, `leasePromote.spec`,
  `ApplyLeasePrimary`, `srvLessorEpoch`'s primary arm); `promoStartK`'s guard is pg82's T2 text (U3 keeps it), no
  consumer yet.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no new `sorry` (the committed one
  at `revokeExpiredLease.lean:213` stays); the temporary one at `lessor__Promote.lean` off.

## pg98 (2026-12-11, promise ghost session 98: T-pg97a/b written (WIP, red only at `LeaseGrant`); T-pg97c's supply needs a `grantOutK` text, ledger pg98 (pending))

- **Read:** pg96, pg97; ledger pg97 (APPROVED, E #84 7620909924: recorded in its decision line).
- **Written (WIP branch `lease-promise-ghost-s9-wip/2026-12-11`):**
  - `lastIsClaim` moved, unchanged, from `LeaseTimeGhost.lean` to `LeaseTimeInv.lean` (before `section srv`).
  - T-pg97a: `promiseOkK`'s grant disjunct carries `□ (∀ Pc, monoListLbOwn γk.rlog Pc -∗ ⌜lastIsClaim γk Pc (uint.nat c)
    → id ∉ (kvLeases γk Pc).ids⌝)`.
  - T-pg97b: `closeOkK_of_seal`'s `hgr` takes the same at `ε`; its grant case opens the disjunct with `#Hnl`
    (`subst hεc` first, so the premise is at `uint.nat c'`).
  - T-pg97c: `promiseOkK_grant` takes it (`#Hnl`, framed into the disjunct).
  - The other opener (`promiseK_mint`) drops the disjunct whole: unchanged.
- **Builds:** VM narrow `LeaseTimeGhost` + `EtcdServer__LeaseGrant` (`tmp/pg44/pg98-n1.log`): `LeaseTimeInv`,
  `LeaseTimeGhost` and their importers up to `LeaseGrant` green; the one error is `EtcdServer__LeaseGrant.lean:73`
  (`promiseOkK_grant`'s new premise, not supplied). No cone, no tier check (red).
- **Stopped (ledger pg98, pending):** `grantOut_mint` cannot supply the premise. Its `L` is `raftRequest`'s raft-level
  lower bound *before* the grant's entry, and `grantOutK`'s witness `promiseWitK` (a prefix at claim `c`, `id` live) does
  not place the grant after `c`'s claim entry (a lease granted in an older epoch and still live satisfies it). At the
  commit, `eoGsInvK_snocK_grant` holds `srvRLog γ (L ++ [m])` and `(logRevGrantIds γk.lm (L ++ [m])).Nodup`, where the
  premise follows (a lower bound ending at `c`'s claim entry is a prefix of `L`, and `id` is not granted in `L`).
  Proposed: T-pg98a, the conjunct in `grantOutK`'s revocable arm (and `grantOutKAt`); T-pg98b, `lastIsClaim` down to
  `InvRequest.lean`.
- **Next (once pg98 is decided):** T-pg98a/b; the lemma at `eoGsInvK_snocK_grant` (prefix argument: `lastIsClaim_prefix_eq`'s
  ingredients, `kvClaim_snoc_grant`, `kvClaim_mono_prefix`, `kvLogSmall`); `grantOut_mint`; narrow, cone against
  `f6aeb10039`, tier check; fast-forward. Then pg97's (b) promote arm (`srvWp`'s prefix against `Hnl`), the grant arm
  (pg90's plan), and (c) the revoke path, as in pg96/pg97's lists.
- **¬leasesNoExpiry consumers:** unchanged from pg83 (S9's close is the first that discharges the guard, not reached;
  pass-throughs from pg58: `promote_finishQ`, `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`, `leasePromote.spec`,
  `ApplyLeasePrimary`, `srvLessorEpoch`'s primary arm); `promoStartK`'s guard is pg82's T2 text (U3 keeps it), no
  consumer yet.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no new `sorry` (the committed one
  at `revokeExpiredLease.lean:213` stays); the temporary one at `lessor__Promote.lean` off.

## pg99 (2026-12-11, promise ghost session 99: ledger pg98 approved and walked; T-pg98a/b written (WIP, red); the mint's conjunct needs a length bound, ledger pg99 (pending))

- **Read:** pg97, pg98; ledger pg97, pg98.
- **Condition (E #84 7621163876):** walk of `Perennial.EtcdGrove.grantOutK` and `Perennial.EtcdGrove.grantOutKAt` by full
  name (`tmp/fpwalk.py` on `tmp/pg24/tcb.json`, `tmp/pg24/walk-grantOutK.txt`): 0 rows (neither is in the pg24 graph), so
  all premise side. Recorded in ledger pg98's decision line (APPROVED).
- **Written (WIP branch `lease-promise-ghost-s9-wip/2026-12-11`):**
  - T-pg98b: `lastIsClaim` moved, unchanged, from `LeaseTimeInv.lean` to `InvRequest.lean` (section `kvPure`, after
    `kvLeases`).
  - T-pg98a: the conjunct in `grantOutK`'s revocable arm (before `kvRes`) and in `grantOutKAt` (at `c`).
  - `grantOut_mint` opens it (`#Hnl`) and passes it to `promiseOkK_grant` (`EtcdServer__LeaseGrant.lean:73`'s error
    should be gone); `eoGsInvK_snocK_grant`'s `have e` restated with the conjunct.
- **Stopped (ledger pg99, pending):** the conjunct is not provable in `eoGsInvK_snocK_grant`. Under `□` with a pure
  conclusion and no update, only the lower bound of `L ++ [m]` is available (not the authority, not `kvInv`). A lower
  bound `Pc` with `L ++ [m] <+: Pc` and `lastIsClaim γk Pc (kvClaim γk L)` means the `w64` claim wrapped between
  `L ++ [m]` and `Pc`'s last entry: excluding it needs `Pc.length < 2^64`, which only `kvInv_rlogLb_len` gives (under
  an update). Proposed T-pg99a: in all four texts (T-pg97a/b/c, T-pg98a) `⌜Pc.length < 2 ^ 64 → lastIsClaim … → id ∉
  …⌝`; `hgr`'s promote arm supplies the length of `srvWp`'s prefix by `kvInv_rlogLb_len`; `eoGsInvK_snocK_grant` takes
  a pure `hfr` (`kvLeases_grant_fresh`, from its callers, which hold `LogNoLease γk.log0`).
- **Expected red (no build this session):** `eoGsInvK_snocK_grant` (the new conjunct not framed: the `iframe` after
  `imodintro` leaves it), so `LeaseTimeGhost` and everything above it.
- **Next (once pg99 is decided):** T-pg99a in the four texts; `eoGsInvK_snocK_grant`'s proof (both comparability cases,
  `hfr`) and its two callers (`KVPropOff.lean:528`, `ProposeOn.lean:1003`); narrow, cone against `f6aeb10039`, tier
  check; fast-forward. Then `hgr` (promote arm: `srvWp`'s prefix, its length by `kvInv_rlogLb_len`, against `Hnl`;
  grant arm: pg90's plan) and the revoke path (pg96/pg97's list), closing `revokeExpiredLease.lean:213`.
- **¬leasesNoExpiry consumers:** unchanged from pg83 (S9's close is the first that discharges the guard, not reached;
  pass-throughs from pg58: `promote_finishQ`, `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`, `leasePromote.spec`,
  `ApplyLeasePrimary`, `srvLessorEpoch`'s primary arm); `promoStartK`'s guard is pg82's T2 text (U3 keeps it), no
  consumer yet.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no new `sorry` (the committed one
  at `revokeExpiredLease.lean:213` stays); the temporary one at `lessor__Promote.lean` off.

## pg100 (2026-12-11, promise ghost session 100: T-pg99a green (ledger pg99 approved); `hgr`'s promote arm lemma; the grant arm and the revoke path not started)

- **Read:** pg98, pg99; ledger pg98, pg99. Ledger pg99 APPROVED (E #84 7621328583), recorded in its decision line; the
  walk stays OPEN until a fresh-graph re-walk (`grantOutK`, `grantOutKAt`, `promiseOkK`, by full name), done once just
  before the mint is done (not done here).
- **Written (green):**
  - T-pg99a: `⌜Pc.length < 2 ^ 64 → lastIsClaim … → id ∉ …⌝` in `promiseOkK`'s grant disjunct (`LeaseTimeInv.lean`),
    `closeOkK_of_seal`'s `hgr`, `promiseOkK_grant` (`LeaseTimeGhost.lean`), `grantOutK` (`InvRequest.lean`) and
    `grantOutKAt` (`KVLemmas.lean`).
  - `LeaseTimeGhost.lean`: pure **`grant_lastIsClaim_fresh`** (a prefix comparable with `L ++ [m]`, ending with `L`'s
    claim entry and shorter than `2^64`, is a prefix of `L`, where `id` was never granted); `eoGsInvK_snocK_grant` takes
    the pure `hfr` and proves the conjunct (its `□` part from `mono_list_lb_valid` against the log's lower bound);
    the callers (`KVPropOff.lean:528`, `ProposeOn.lean:1003`) pass `kvLeases_grant_fresh γk P Hok.2.2.2.2.2.1.2`.
  - **`srvWp_grantNl_false`** (`hgr`'s promote arm): `srvWp γk γl id ε ∗ □ (the conjunct at ε) ∗ □ (∀ P, lb P -∗
    |={E}=> ⌜P.length < 2^64⌝) ⊢ |={E}=> False` (the length from `kvInv_rlogLb_len` at the use).
  - `NewServerAlloc.lean`'s `kvInvOn_congr` unfolds `lastIsClaim` (new in `promiseOkK` since pg98).
- **Builds:** VM narrow (`tmp/pg44/pg100-n2.log`; n1 `Nat.le_or_lt` unknown), cone against `f6aeb10039` (104 leaves,
  `tmp/pg44/pg100-c2.log`; c1 stopped at `kvInvOn_congr`), the temporary `sorry` toggled on for the builds and off after;
  `etc/tier-check.py --check` ok.
- **Next:** `hgr`'s grant arm (pg90's plan): `τ0` from `srvWg`'s `gs` element (`lessorWvAt_pin` at the server's pins,
  `ghostMapElem_agree`); the TTL: `ttlRec γl id x0.t` gives `ttlK γk id x0.t'` (`ttlK_of_ttlRec`), and two `ttlK` of one
  id must agree: **no lemma yet** (a lease's TTL in `kvLeases` is the same at two comparable prefixes, given the grant
  ids `Nodup`: a pure lemma over `kvFold`, likely through `histLeasesIn`); `entryOk x0` read credit-free (as
  `renewTok_le_seal` reads `sealOk`), `promise_le_reach`, `renewTok_le_seal` at `renewTok_segFirst_grant`. Then the
  revoke path (pg96/pg97's list: `Expired`'s post at `revokeExpiredLease.lean:107`, `epochStart_ws` → `lessorWs_pin` →
  `promoStartK`, the `D` agreement, `closeOkK_of_seal`, `promisesPastUpTo_mint`), closing `revokeExpiredLease.lean:213`.
- **¬leasesNoExpiry consumers:** unchanged from pg83 (S9's close is the first that discharges the guard, not reached;
  pass-throughs from pg58: `promote_finishQ`, `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`, `leasePromote.spec`,
  `ApplyLeasePrimary`, `srvLessorEpoch`'s primary arm); `promoStartK`'s guard is pg82's T2 text (U3 keeps it), no
  consumer yet.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no new `sorry` (the committed one
  at `revokeExpiredLease.lean:213` stays); the temporary one at `lessor__Promote.lean` off.

## pg101 (2026-12-11, promise ghost session 101: the close's lemmas green; the older arm stopped at a `closeOkK_of_seal` text, ledger pg101 (pending))

- **Read:** pg90, pg96, pg97, pg100; ledger pg90-pg99.
- **Written (green; no spec, statement or invariant text changed):**
  - New `etcdserver/LeaseCloseLemmas.lean` (defs; imports `LeaseTimeGhost`, `ImageLeasesOn`, `GrantFresh`; no importer
    yet): pure **`kvLeases_ttl_agree`** (a lease's TTL is one at two comparable prefixes, given the longer one's grant
    ids `Nodup` and `LogNoLease γk.log0`: `kvRaftOfOn_table_mem` past the shorter prefix, `kvLeases_grant_fresh`,
    `kvRaftOfOn_table_nodup`, `table_eq_of_id`); **`ttlRec_ttlK_agree`** (`kvInv ∗ lessorTtlPin γl (srvWlt γk) ∗
    ttlRec γl id T ∗ ttlK γk id t ⊢ |={E}=> ⌜T = sint.Z t⌝`, `kvN ⊆ E`, revocable, `h0 : LogNoLease`: the pin's
    later stripped by the update, the longer prefix's `Nodup` by `kvInv_grantIds_nodup`); **`hgr_grantArm`** (pg90's
    plan, `closeOkK_of_seal`'s `hgr` exactly, from `Expired`'s grant arm: `Wg`'s stamp by `gs` agreement through
    `lessorWvAt_pin`, the TTL by `ttlRec_ttlK_agree`, `promise_le_reach` at `xhistLb_entryOk`, `renewTok_le_seal` at
    `renewTok_segFirst_grant`; takes `hS3`, `h0`, `kvInv`, `srvWPins`); `kvN_sub_promise`, `lessorTimeN_sub_promise`.
  - `lease/LessorTimeTie.lean`: **`xhistLb_entryOk`** (an entry of a history lower bound is `entryOk`, credit-free
    under an update at `lessorTimeN`), **`epochStart_rec_agree`** (`epochStart γl ε τs ms D ∗ epochRec γl ε τs' ms' D'
    ⊢ ⌜τs = τs' ∧ ms = ms' ∧ D = D'⌝`, the revoke path's `D = γk.lt.D`).
- **Stopped (ledger pg101, pending):** `closeOkK_of_seal`'s older-epoch premise `Hold` has both disjuncts as pure wands
  with no update, and neither is suppliable: (left, the promote arm) `Httl` needs the TTL agreement, whose `Nodup` is of
  the LONGER of the TTL record's and the promise's `ttlK` prefixes, the latter any later prefix (only `kvInv` gives it),
  and the TTL pin's `srvWlt` comes under a later; (right, the grant arm) `Hno` (a witness of `c' < ε` against `Wg`)
  needs, when the witness's prefix extends `Wg`'s claim prefix, the claim not to have wrapped, i.e. the witness prefix's
  length `< 2^64` (as pg97/pg99 for `hgr`), only from `kvInv_rlogLb_len`. Proposed T-pg101a/b: both under
  `|={(⊤ : CoPset) \ ↑promiseN}=>` (the close's own mask; `closeOkK_of_seal`'s proof changes two `ihave`s to `imod`).
- **Not started (wait on pg101):** the revoke path (`Expired`'s post at `revokeExpiredLease.lean:107`, `epochStart_ws` →
  `lessorWs_pin` → `promoStartK`, `epochStart_rec_agree` for `D`, `closeOkK_of_seal`, `promisesPastUpTo_mint`). Plan
  for it once pg101 is decided: the supplier needs `kvInv ρ.raft ρ.kv` (`isServerReqM` → `srvReqFieldsAtM`,
  `ReqOn.lean:600`), `LogNoLease γk.log0` at `⊤` (`kvInvOn_log0`, before the close), the server's pins `srvWPins`
  (`claimMineTie`'s last conjunct, dropped by the `-` at `revokeExpiredLease.lean:78`), `inv promoN`, and a fourth
  later credit for `promisesPastUpTo_mint` (`wp_auto_lc 3` → `4`). `hgr`: `hgr_grantArm` in the grant arm,
  `srvWp_grantNl_false` (length by `kvInv_rlogLb_len`) in the promote arm. `hinc`: pg96's argument (`renewTok_other_seg`,
  `srvWp_srvWg_false`). `Hold`: left in the promote arm (`promoStartK` via `epochStart_ws`/`lessorWs_pin`,
  `epochStart_rec_agree`, `Httl` by `ttlRec_ttlK_agree`), right in the grant arm (`Hno`: the pure argument plus
  `kvInv_rlogLb_len`). `¬leasesNoExpiry` from `Expired`'s `b → ¬leasesNoExpiry` (for `promoStartK`'s guard).
- **Builds:** VM narrow green (`tmp/pg44/pg101-n1.log`: `LessorTimeTie`, `LeaseCloseLemmas`); cone green against `96ff94c176`
  (101 leaves, `tmp/pg44/pg101-c1.log`), the temporary `sorry` toggled on for the build and off after. `etc/tier-check.py --check`
  run.
- **¬leasesNoExpiry consumers:** unchanged from pg83 (S9's close is the first that discharges the guard, not reached;
  pass-throughs from pg58: `promote_finishQ`, `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`, `leasePromote.spec`,
  `ApplyLeasePrimary`, `srvLessorEpoch`'s primary arm); `promoStartK`'s guard is pg82's T2 text (U3 keeps it), no
  consumer yet.
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no new `sorry` (the committed one
  at `revokeExpiredLease.lean:213` stays); the temporary one at `lessor__Promote.lean` off.

## pg102 (2026-12-11, promise ghost session 102: the close wired; `Hinc` stopped at ledger pg102 (pending))

- **Read:** pg100, pg101; ledger pg101. E's approval of T-pg101a/b (#84 7622127586) recorded in ledger pg101's decision line
  (the walk stays OPEN until the fresh-graph re-walk, not done).
- **Written (VM narrow green, `tmp/pg44/pg102-n3.log`):**
  - T-pg101a/b: `closeOkK_of_seal`'s `Hold` disjuncts end in `|={(⊤ : CoPset) \ ↑promiseN}=>`; its two `ihave`s are `imod`s.
  - `LeaseCloseLemmas.lean`: pure `kvLeases_regrant_false` and `promiseWit_grant_false` (T-pg101b's `Hno` against `Wg`);
    `srvWp_timeless`, `srvWg_timeless`, `promoRecK_timeless`; **`promisesPast_of_seal`**: from `Expired`'s seal (its
    payload as in the spec), `kvInv`, `srvWPins`, `lessorRdInv`, two credits and `realTimeLbK`, `closeOkK_of_seal` then
    `promisesPastUpTo_mint`, with `Hseg` (`renewTok_le_seal`), `Hgr` (promote: `srvWp_grantNl_false`; grant:
    `hgr_grantArm`), `Hold` (promote: `epochStart_ws`, a credit, `lessorWs_pin`, `promoStartK`, `epochStart_rec_agree`,
    `ttlRec_ttlK_agree`; grant: `promiseWit_grant_false`, `kvInv_rlogLb_len`). **`Hinc` is its premise** (below).
  - `revokeExpiredLease.lean`: `Expired`'s post kept (`%Hnle`, `Hpost`), the tie's pins kept, `kvInv` by
    `isServerReqM_kvInv`, `LogNoLease` by `kvInvOn_log0`, `realTimeLbK` by `kvInv_clockTieX` and
    `leasetiming.clockTieX_raiseH`, `wp_auto_lc 5` (not 4: the promote arm's start pin read is two laters, one stripped by
    a credit, one by timelessness); `HGe` from `promisesPast_of_seal` (the `¬ xS3` case trivial).
- **Stopped (ledger pg102, pending):** `Hinc` (a token of another segment of the sealed epoch) needs two laters inside
  `closeOkK`'s credit-free update: `renewTok_other_seg`'s payloads are under the time invariant's `▷`, and each meets its
  pin under a second `▷` (saved-predicate agreement); `▷ ▷ T` gives no `◇ T`. Proposed T-pg102a (`promiseOkK`'s same-epoch
  renew arm carries its segment's `srvWp`/`srvWg`, read at the renew's mint with a credit) and T-pg102b (`xhistOk`'s pure
  part excludes a `.grant` of an epoch begun with a `.promote`, established at `Grant`'s append).
- **The `sorry`:** the committed one of `revokeExpiredLease.wp_proof` narrowed to `Hinc` (`revokeExpiredLease.lean:230`,
  inside `HGe0`); none other new. No first errors (narrow green).
- **Not run:** the cone (`tmp/pg45/cone.sh` against `79ea179473`), `etc/tier-check.py --check` (the revoke proof now imports
  the defs module `LeaseCloseLemmas`: proof → defs, allowed), `m4-post.sh`.
- **Next:** E's decision on pg102; then `Hinc` by the approved text, the cone, tier-check, and the walk.
- **¬leasesNoExpiry consumers:** S9's close now discharges `promoStartK`'s guard (`promisesPast_of_seal`'s `hnle`, from
  `Expired`'s `b → ¬leasesNoExpiry` at `revokeExpiredLease`); pass-throughs from pg58 unchanged (`promote_finishQ`,
  `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`, `leasePromote.spec`, `ApplyLeasePrimary`, `srvLessorEpoch`'s
  primary arm).
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; the temporary `sorry` at
  `lessor__Promote.lean` off.

## pg103 (2026-12-11, promise ghost session 103: T-pg102b approved and recorded; its establishment at `Grant`'s append stopped at ledger pg103 (pending); no Lean edit)

- **Read:** pg94, pg95, pg96, pg102; ledger pg102. E's approval of T-pg102b (#84 7622517426; T-pg102a not taken) recorded in
  ledger pg102's decision line.
- **Stopped before any Lean edit (ledger pg103, pending):** the clause (no `.grant` in an epoch whose first entry is a
  `.promote`) needs, at `Grant`'s append to `h1`, no `.promote` of `ε` in `h1`. pg95's `lessorTimeMuNG` carries only "no
  `.grant`", which `xhist_noGrant_core` derives from `¬ everIn hs id` through the grant payload's `lessorAt` witness; a
  `.promote` entry's payload is `lessorWp γl id ε` alone (abstract: the server's `srvWp`), and nothing else in the lessor's
  time invariant ties a `.promote` entry, or a history in `H`, to the reader history (`xTieAt` is silent at `X.lookup id =
  none`). Proposed T-pg103a: `xPayload`'s `.promote` arm gains the grant arm's witness `∃ i σ, lessorAt γl i σ ∗
  ⌜(σ.1.lookup id).isSome⌝`, supplied by `Promote`'s appends (`lessorTimeMuQ_promote`/`_repromote`, from
  `lessor__Promote.lean:291`'s last snapshot); then `xhist_noGrant_core` gives no `.grant`/`.promote` entry, so `h1 = []`
  (`epochFirstOk`), `lessorTimeMuNG`'s property `i = id → h = []`, the clause at `Grant`'s append holds of `[g]`, the
  other appends keep it by kind, and `Hinc` is `segAt_two` plus the clause.
- **Plan once pg103 is decided (T-pg103a):** (1) `InvLessor.lean`: `xPayload`'s promote arm; the clause in `xhistOk`
  (e.g. `∀ ε p, firstInEpoch h ε = some p → p.kind = .promote → ∀ g ∈ entriesIn h ε, g.kind ≠ .grant`); `xhistOk_nil`.
  (2) `LessorTimeAppend.lean`: `xhist_append_coreR`'s `hgo` becomes `x.kind = .grant → h1 = []` (or carries `entriesIn h1
  x.ep = []`), the clause proved for `h1 ++ [x]` by kind. (3) `LessorTimeTie.lean`: `xhist_noGrant_core` to "no grant, no
  promote" (then `h1 = []` by `epochFirstOk`), `lessorTimeMuNG`'s property, `lessorTimeMuQ_promote`/`_repromote` take the
  witness; every `xPayload` promote read (`rw [xPayload]`/`unfold xPayload` at a promote: grep, about 56 mentions in
  `lease/` and `etcdserver/`). (4) `lessor__Promote.lean`: the last index's `lessorAt` per appended id. (5)
  `renewTok_other_seg` (or a new lemma) ends in `False` from the history's pure part; `Hinc` at
  `revokeExpiredLease.lean:230`. Then narrow, the cone against `79ea179473`, tier-check, `m4-post.sh`.
- **Builds:** none (no Lean edit). **The `sorry`:** the committed one at `revokeExpiredLease.lean:230` (`Hinc`) stays.
- **¬leasesNoExpiry consumers:** unchanged from pg102: S9's close discharges `promoStartK`'s guard
  (`promisesPast_of_seal`'s `hnle`, from `Expired`'s `b → ¬leasesNoExpiry` at `revokeExpiredLease`); pass-throughs from
  pg58 (`promote_finishQ`, `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`, `leasePromote.spec`, `ApplyLeasePrimary`,
  `srvLessorEpoch`'s primary arm).
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no new `sorry`; the temporary one at
  `lessor__Promote.lean` off.

## pg104 (2026-12-11, promise ghost session 104: T-pg103a and T-pg102b written; `Hinc` closed, `revokeExpiredLease` has no `sorry`)

- **Read:** pg95, pg102, pg103; ledger pg102, pg103. E's approval of T-pg103a (#84 7622687404) recorded in ledger pg103's
  decision line.
- **Written (the approved texts only):**
  1. T-pg103a, `InvLessor.lean`: `xPayload`'s `.promote` arm `lessorWp γl id x.ep ∗ ∃ (i : Nat) (σ : LSnap), lessorAt γl
     i σ ∗ ⌜(σ.1.lookup id).isSome⌝`. `LessorTimeTie.lean`: `xPayload_promote` restated, `xPayload_promote_wp` (the `Wp`
     half; the readers `xPayload_first`, the old `renewTok_other_seg`, the seal post), `xPayload_wit` (grant or promote);
     `lessorTimeMuQ_promote`/`_repromote` take the witness. `lessor__Promote.lean`: the last snapshot's `lessorAt` (index
     `hsh.length - 1`, map `M`) made once after `lessor_ttlRecs`, each loop's `Hwitk` from it (`Ho`, `hM`).
  2. `xhist_noGrant_core` gives `∀ y ∈ h, y.kind = .renew`; `xhist_noGrant` turns it into `h1 = []` with `epochFirstOk`
     (new pure `epochFirstOk_allRenew_nil`, `LessorTime.lean`); `lessorTimeMuNG`'s property `i = id → h = []`.
  3. T-pg102b: `promoNoGrant h` (`LessorTime.lean`: `∀ ε p, firstInEpoch h ε = some p → p.kind = .promote → ∀ g ∈
     entriesIn h ε, g.kind ≠ .grant`) in `xhistOk`'s pure part (fifth conjunct); `promoNoGrant_nil`, `promoNoGrant_snoc`
     (a grant appended only to an epoch with no entries). The append core's `hgo` is `x.kind = .grant → h1 = []` (the
     renew/promote callers unchanged, `Grant` from `lessorTimeMuNG`).
  4. `Hinc`: `segAt_two_false` (`LessorGrantOnce.lean`, `segAt_two` against `promoNoGrant`); `renewTok_other_seg`
     (unused) replaced by `renewTok_other_seg_false` (`lessorRdInv ∗ xhistLb γl id h ∗ renewTok γl id ε n' x ⊢ |={E}=>
     False` for `xs ∈ segAt h ε n`, `n ≠ n'`; pure, no later, as `renewTok_le_seal`); at `revokeExpiredLease.lean`, the
     seal in the current segment by `segAt_cur` and `lastInEpoch_mem_segIn`. `LeaseCloseLemmas.lean`'s docstring updated.
- **Builds:** VM narrow green (`tmp/pg44/pg104-n2.log`; n1: the pure goal's order after `iapply`); cone green against `79ea179473` (230 leaves, `tmp/pg44/pg104-c1.log`); `etc/tier-check.py
  --check` ok (191 known). The temporary `sorry` at `lessor__Promote.lean` toggled on for the builds and off after.
- **The `sorry`:** `grep -n sorry` on `EtcdServer__revokeExpiredLease.lean` finds none; no other new. `m4-post.sh` not run (it runs in the `wt-s4lease` worktree and needs a whole-tree build).
- **No pg104 ledger entry:** no text beyond the approved.
- **¬leasesNoExpiry consumers:** unchanged from pg102: S9's close discharges `promoStartK`'s guard
  (`promisesPast_of_seal`'s `hnle`, from `Expired`'s `b → ¬leasesNoExpiry` at `revokeExpiredLease`); pass-throughs from
  pg58 (`promote_finishQ`, `Promote.spec`, `lessorOk`, `lessorOk_of_lessorInv`, `leasePromote.spec`, `ApplyLeasePrimary`,
  `srvLessorEpoch`'s primary arm).
- No `TopLevelRobustness` statement, `Link` hypothesis or axiom text changed; no axiom; no new `sorry`; the temporary one at
  `lessor__Promote.lean` off.

## r55 (2026-12-10, s4lease session 25: the landing per coordinator-E #84 7585141191, (1) + (2b); does NOT build yet, one error)

r55 (on `lease-s4lease-swap2-wip/2026-12-09`): **kind 11 off the landing, and lean's revoke contract.** Kind 11's wiring, the
workload's Lean proofs and translation, and the revoke evidence (`expiryEvK` in `revokeEvOwn`/`depositAU`/`kvRevokeDep`)
live on `lease-promise-ghost/2026-12-10`.

(1) **Kind 11 reverted.**
- The Go deployment and driver are lean's (`examples/etcd/dist/{client/client.go,client/nodes.go,deploy.go,
  deployment/deployment.go,dist_test.go}`). `client/authlease.go` keeps lease-fix12's `lease.MaxLeaseTTL`.
- The translations were regenerated (`goose.py --project putget-dist`): `deployment` is lean's, and `client` differs only
  by authlease.
- These are lean's versions: `DeploymentClass`, `DeploymentDefs`, `DeploymentLit`, `TopLevelDefs`, `client/{Base,
  DispatchLinked,NodeMain,NodeDeployment}`, `Spec/.../client/{NodeMain,NodeDeployment}` (the Session 17 clock instances
  gone) and `deployment/*`.
- `client/RunLeaseTimingSvc` (Proof and Spec) is deleted.
- `Shares` and `MainReady` are lean's plus the Grant ripple's grant half (`leaseGrantShare`).
- `Start` keeps the grant half (`lease_arm`'s right, Ls's `kvHalfInv`, `hlease7`). It loses class T, `Htie`,
  `clusterStartDC_tie` and the clock variables.
- `StartAuth` and `EtcdBootCOff` lose the clock pieces.
- `server/ClusterStartD`'s `clusterStartDCK` stays, unused.
- The generated `client/{Init,InitLinked,PkgTable}`, k8s/dist `PkgTable` and SpecPlan `PkgInit` were rerun.
- The leasetiming package's Lean (`Proof/` and `Spec/.../dist/leasetiming/`) and its translation (`./leasetiming` dropped
  from `goose.py`) are removed, because (2b) breaks its `NodeRight`. Its Go code stays, and nothing links it. Its
  bounds-allow lines are gone.

(2b) **Lean's revoke contract** (ledger 2026-12-10 r55).
- `revokeEvOwn`'s `some` arm is now `£ 1`.
- `depositAU` and `kvRevokeDep` are now `kvAu1`, which is told nothing.
- The commit arms in `KVLemmas` and `KVPropOff` fire the deposit without evidence.
- `revokeExpiredLease` no longer has a `sorry`.
- `kvInv_congr`'s `unfold` lists were adjusted in `InvRequest` and `NewServerAlloc`.

**Check so far.**
- `goose.py --check` passes (`tmp/s25-goose-check.log`).
- The full VM build with the temporary `:887` sorry (`tmp/s25-full.sh`, log `tmp/s25-full1.log`) fails in one place only:
  `LeaseReqOn.lean:125`, `kvLeaseRight_kvCongr`. Its `simp only` leaves a goal because the deposit no longer mentions
  `lp`/`clk`. Every module that imports `LeaseReqOn` is unchecked behind it.
- Next: read the goal at :125 and close it (probably fold back to `kvAu1`, or a `congr` on `hst`/`hlm`), then rebuild.

**Left.**
- The build.
- `tcb-report --check` (output to `tmp/s25-tcb.txt`).
- `--roots` for `etcd_safe_nocrash`, `etcd_kv_safe_nocrash`, `k8s_safe_nocrash` and the `*BootNC*_holds` (output to
  `tmp/s25-roots.txt`; the template is `tmp/s24-roots.sh`).
- The source gates.
- The dist Go tests, one at a time.
- lean is 27 commits ahead and not merged.

No axiom, and no committed `sorry` (`:887` stays a `fail` in the committed tree).

## r56 (2026-12-10, s4lease session 26: the landing branch builds; lean merged; roots, tcb and gates run)

r56 (on `lease-s4lease-swap2-wip/2026-12-09`): **r55's landing builds, with `origin/lean` merged.**

**The build's fixes** (`ae214845e5`). They are proof fixes only, and no spec text changed.
- `LeaseReqOn.kvLeaseRight_kvCongr`: the `simp only` now unfolds `kvAu1`. The deposit is `kvAu1` and no longer mentions
  `lp`/`clk`.
- `PremiseWitness` (`pwDeployment`, `witnessDeployment`) and `kvremote/TopLevelWitness` (`kvDeployment`): back to lean's
  three-field workloads. Kind 11's two extra fields were left over.
- `crash/robust/ThmA.etcdBootCOff_R`: the `etcd_start_stable` call is lean's again, without kind 11's clock-mirror argument
  `[]`. Its KV goal is now a plain `iexact Hetcd`, because `Start`'s KV premise is unconditional (the Grant ripple's grant
  half, r55).

**The merge** (`0df1330ed3`): `origin/lean` (27 commits) merged with no conflict.
- STATUS: the merge driver kept one copy of every entry (checked against both sides), with ten on the line. lean's seven new
  entries went to the end of `status-history.md`.
- The ledger keeps both sides (every line of lean's is present).
- `git diff origin/lean -- examples/etcd/dist` is `client/authlease.go` (lease-fix12's `lease.MaxLeaseTTL`) and the unlinked
  `leasetiming/` Go package. There is no kind 11 in the deployment or the driver.

**Build.** The full VM build is green (75507 jobs, `tmp/s26-full1.log`), with `lessor__Promote:887` a temporary, uncommitted
`sorry`. The same holds before the merge (`tmp/s25-full3.log`).

**Checks.** They ran on the VM with the same temporary `sorry`, which was reverted afterwards (`tmp/s26/vm.sh`, log
`tmp/s26-vm.log`).
- **Roots** (`tmp/s25-roots.txt`), from `--roots etcd_safe_nocrash etcd_kv_safe_nocrash k8s_safe_nocrash 'BootNC.*_holds'`.
  - 11 roots match.
  - The only `sorry` they reach is `lease.lessor.Promote.wp_proof` (the temporary one), reached by 8:
    - `etcd_safe_nocrash`;
    - `etcd_kv_safe_nocrash`;
    - `k8s_safe_nocrash`;
    - `etcdAuthBootNC_holds`;
    - `etcdAuthLeaseBootNC_holds`;
    - `etcdBootNCOffAuth_holds`;
    - `etcdBootNCOff_holds`;
    - `etcdKvBootNC_holds`.
  - The three `_of_*` reductions reach none.
- **tcb `--check`** (`tmp/s25-tcb.txt`, not updated) exits 1.
  - 71 CHANGED fingerprints (the dist and server axioms, as in r50).
  - NEW axioms: `http.MaxBytesReader_ok`, `http.ReqBodyClose_ok` and `http.ReqContext_isContext_interim`.
  - NEW opaques: `http.srvHandedRaw` and `http.srvReqCtxRaw`.
  - NEW `sorry`: `lease.lessor.Promote.wp_proof` only. r50's `EtcdServer.revokeExpiredLease` and `leasetiming.Node` are gone.
  - `lease.leasesNoExpiryUntil.wp_proof` has no fingerprint.
  - Nothing is REMOVED.
- **Collections**: 60 match and 27 differ, as in r50 (`tmp/s26-coll.txt`).
- **Source gates** (local, `tmp/s26-src-gates.log`): tier, bounds, links, gen-init, mode, issues, dist-axiom-diff and its
  selftest, featuregate, ufwrite and its selftest, log-new, cachedsize, iris-premise, the merge-status selftest, exit,
  errdesc, lease-order and recursive groups are all ok.
- **VM gates**: axiom-tok ok (306 walked, 256 pass, 50 by an entry or pair) and reader-slot ok. In `etc/gates.sh` on the VM,
  every generator and check that does not need git is ok (goose, gomodels, gen-raft-tla, copy-part, api, import-all, ...).
  The ones that need git, and premisefix and the k8s Go tests (`go: creating work dir: mkdir /shared/...: permission
  denied`), fail for the VM's environment, as in session 19.
- **`etc/goose.py --check`** (local): every project is up to date, rc 0 (`tmp/s26-goose-check.log`).
- **`examples/etcd/dist` Go tests**, run one at a time (`tmp/s26-go-*.log`), all pass:
  - `go vet`;
  - the unit tests;
  - `leasetiming`;
  - `client`;
  - `TestDist` with `DIST_RUN=1`, `-short`, for `DIST_WANT=authLease`, `leaseCatchup` and `leaseExpiry`, and one random round.

**Left.**
- `:887` (S3's floor, Upamanyu's question (1)).
- The tcb and collection `--update`s (approval).
- The land request with the roots check.

No axiom, and no committed `sorry`.

## D3 (2026-12-11): `grantPromise.law` was unsound; `revokeTok`/`grantedOnce` moved to the KV level

**Where.** `grantPromise.law` (`Proof/.../examples/etcd/dist/leasetiming/ClientLaws.lean`), through its vocabulary in
`dist/LeaseValidUntil.lean`: `revokeTok Γ L g := token (Γ.rt L g)`, and its success post minted `revokeTok Γ m.id 0`.

**Why it was unsound.** Every start sets the view's `Γ.rt` to a constant (`ClusterNames.view`, `dist/ClusterStart.lean`:
`fun _ _ => 0`; `DistViewDef.lean`, "the starts set it to a constant"). So every successful grant minted the same
`token 0`, and two grants give `token 0 ∗ token 0 ⊢ False` (`token_exclusive`): the law's post is unsatisfiable after a
second grant, by any server, and a workload proof assuming the law could derive `False` after two `Grant`s. Not
reachable before D3 only because the law was a hypothesis, never discharged; discharging it as stated was impossible.
`grantedOnce` had a milder defect: it was a token at `Γ.kv.lp`'s element, a map S8 never mints into (S8 mints the
grant-once token at `γk.lt.go`, `grantedOnceK`).

**The fix (coordinator-E #84 7637848599; ledger 2026-12-11, "D3").** `revokeTok Γ L _ := revokeTokK Γ.kv L` (the KV
level's ghost map `γk.rt`, element owned whole) and `grantedOnce Γ L` the text of `grantedOnceK Γ.kv L`
(`grantedOnce_eq_K`, `revokeTok_eq_K`). The server mints the right at the grant's commit: `gsInvK` holds the `rt`
authority over exactly the log's revocable grant ids (beside `go`'s), `gsInvK_snoc` inserts `id ↦ ()` at a fresh id,
`grantOutK`'s token payload carries `revokeTokK γk id`, and `EtcdServer.LeaseGrant.spec`'s revocable post gives
`revokeTokK ρ.kv gid` beside `grantedOnceK`. The three starts allocate the `rt` authority empty (`NewServerAlloc`,
`NewServerAllocOn` twice; `kvInvOn_alloc_boot`, `gsInvK_init`). Since at `.revocable` the log's grant ids are distinct
(`kvGrantIds_nodup`), each grant mints a different id's right, so the two-grant contradiction is gone.
`grantPromise.law`'s pre also gains `clockTieInv Γ.kv` (to raise its `realTimeLbO oτ` to the KV level's).
