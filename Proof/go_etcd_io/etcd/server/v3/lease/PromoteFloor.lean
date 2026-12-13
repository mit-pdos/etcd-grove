/-
**`Promote`'s floor, conditional on the lessor's class** (lease timing stage B step 4, r13; #90, coordinator-E #84
7534433047 (r11 (a)) and 7534776374 (the floor under `lessorCfg`'s `minLeaseTTL ≤ MaxLeaseTTL` meanwhile);
`notes/lease-stage-b.md` r13). Pure: no ghost state. Lean-first.

- **The class** `xClass mt rr D T Rm`: the lessor's `minLeaseTTL` `mt` in `[0, MaxLeaseTTL]` (the `lessorCfg` fact
  the server discharges after (β)), its revoke rate `rr` with a target `3·rr/4` in `[1, 10^9]` (`lessorCfg`'s
  `rr = 1000`, M5), the promotion's extension `D` in `[0, promoteDMax]` (the server's `leaseD`), and every live
  lease's added TTL (`addedTTL`: its `remainingTTL` in `Rm` when positive, else its TTL in `T`, `xTtlTie`'s map)
  in `[0, MaxLeaseTTL]` (r16: so H4 is not needed for the floor). The floor is stated under it
  (`xClass → floorOk`, as the tie is under `xS3`): `Promote` records its epoch's start only in class.
- **Bookkeeping** that reduces `xClass` to the configuration facts: `Grant`'s clamp keeps a TTL in
  `[mt, max MaxLeaseTTL mt]` (`grant_ttl_bound`); `xClass_of_cfg`. `Recover`'s TTLs are recorded as they are; their
  bound is `Recover`'s premise to come (the open piece, with the server's discharge).
- **The in-class arithmetic**: an in-class refresh's sum is exact (`inclass_sum`), its expiry's key `a + D + t·10^9`;
  `Remaining()`'s exact value is the key less the reading (`inclass_rem`), in `(−2^62, promoteDMax + cap·10^9]`
  (`inclass_rem_bounds`).
- **The words**: `sint_add_cases` (a 64-bit sum is exact or wrapped by `2^64`), `sint_add_exact`, `sint_sub_exact`.
- **The pile-up window's steps over words** (`Promote`'s second loop): a new window (`pile_newwin`, `nextWindow =
  remaining + 1s` exact), a lease within the target (`pileWin_count`), a piled lease (`pile_next_word`: `nextWindow
  = baseWindow + delay` as a word, a wrap lowering it below `baseWindow + 1s`, the window's first arm).
- **The floor per lease**: a piled lease's entry (`promote_floor_piled`) and an unpiled one's, the first loop's
  (`promote_floor_first`), meet `floorOk` at the epoch's start.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.LessorTime
public import Proof.sort.NearOrder

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace lease

open Clock

/-! ### The class -/

/-- fix12's `MaxLeaseTTL` (`lessor.go`), 30 years of 365 days, in seconds. -/
def maxLeaseTTLZ : Int := 946080000

/-- **The TTL a refresh adds** (`Lease.refresh`: the lease's `remainingTTL` when positive, else its `ttl`), in
seconds (`Lease.refresh.spec`'s `if 0 < r then r else t`). -/
def addedTTL (r t : Int) : Int := if 0 < r then r else t

/-- `Lease.refresh.spec`'s added TTL, over words, is `addedTTL`'s. -/
theorem addedTTL_sint (r t : w64) :
    sint.Z (if 0 < sint.Z r then r else t) = addedTTL (sint.Z r) (sint.Z t) := by
  unfold addedTTL; split <;> rfl

/-- **The floor's class** (#90 r13; r16: per lease, the TTL the refresh adds): the lessor's `minLeaseTTL` `mt` in
`[0, MaxLeaseTTL]`, its revoke rate `rr` in `[2, 1333333333]` (so `Promote`'s target `3·rr/4` is in `[1, 10^9]` and
`3·rr` does not wrap), the promotion's extension `D` (nanoseconds) in `[0, promoteDMax]`, and for every live lease,
its stored TTL in `T` and its `remainingTTL` in `Rm` (seconds), the TTL the refresh adds (`addedTTL`: the remaining
TTL when positive) in `[0, MaxLeaseTTL]`. (r16: H4, `remainingTTL ↦ 0` in `leaseMeta`, is not needed for the floor:
the class bounds the added TTL, which is what `Lease.refresh.spec`'s post is stated over.) Under S3 an in-class
lessor's leases all keep a monotonic reading through `Promote` (`inclass_keeps_mono`), so its sort orders them by
their expiries' monotonic values, and the floor holds. -/
def xClass (mt rr D : Int) (T Rm : w64 → Option Int) : Prop :=
  (0 ≤ mt ∧ mt ≤ maxLeaseTTLZ) ∧ (2 ≤ rr ∧ rr ≤ 1333333333) ∧ (0 ≤ D ∧ D ≤ promoteDMax) ∧
    ∀ (id : w64) (t r : Int), T id = some t → Rm id = some r →
      0 ≤ addedTTL r t ∧ addedTTL r t ≤ maxLeaseTTLZ

/-- **`Grant`'s stored TTL** (`grantTTL`: the request raised to `minLeaseTTL`), the request within the cap
(`Grant`'s check, fix12): in `[mt, max MaxLeaseTTL mt]`. -/
theorem grant_ttl_bound {mt ttl : Int} (ht : ttl ≤ maxLeaseTTLZ) :
    mt ≤ (if ttl < mt then mt else ttl) ∧ (if ttl < mt then mt else ttl) ≤ max maxLeaseTTLZ mt := by
  split <;> omega

/-- **The class from the configuration**: with `mt`, `rr`, `D` in range, every TTL kept by the clamps (`Grant`'s,
`grant_ttl_bound`; `Recover`'s, under its premise to come) and every remaining TTL at most the cap (H4's
`remainingTTL = 0`, or `Checkpoint`'s bound), every lease is in class. -/
theorem xClass_of_cfg {mt rr D : Int} {T Rm : w64 → Option Int}
    (hm : 0 ≤ mt ∧ mt ≤ maxLeaseTTLZ) (hr : 2 ≤ rr ∧ rr ≤ 1333333333) (hD : 0 ≤ D ∧ D ≤ promoteDMax)
    (hT : ∀ (id : w64) (t : Int), T id = some t → mt ≤ t ∧ t ≤ max maxLeaseTTLZ mt)
    (hR : ∀ (id : w64) (r : Int), Rm id = some r → r ≤ maxLeaseTTLZ) : xClass mt rr D T Rm := by
  refine ⟨hm, hr, hD, fun id t r h hr' => ?_⟩
  have := hT id t h
  have := hR id r hr'
  have hmx : max maxLeaseTTLZ mt = maxLeaseTTLZ := by simp only [maxLeaseTTLZ] at *; omega
  unfold addedTTL
  split <;> omega

/-- `Promote`'s target `3·rr/4` (Go's `int` division) of an in-class rate is in `[1, 10^9]`. -/
theorem class_target {rr : Int} (hr : 2 ≤ rr ∧ rr ≤ 1333333333) :
    1 ≤ (3 * rr).tdiv 4 ∧ (3 * rr).tdiv 4 ≤ 1000000000 ∧ 3 * rr ≤ maxI64 := by
  have h := tdiv_bounds_pos (3 * rr) 4 (by omega)
  simp only [maxI64]
  omega

/-- **`Promote`'s target over words** (`targetExpiresPerSecond := (3 * le.leaseRevokeRate) / 4`, Go's `int`
division), of an in-class rate: in `[1, 10^9]`. -/
theorem target_word {rr : w64} (h1 : 2 ≤ sint.Z rr) (h2 : sint.Z rr ≤ 1333333333) :
    1 ≤ sint.Z (BitVec.sdiv (W64 3 * rr) (W64 4)) ∧ sint.Z (BitVec.sdiv (W64 3 * rr) (W64 4)) ≤ 1000000000 := by
  have hm : sint.Z (W64 3 * rr) = 3 * sint.Z rr := by word
  have h4 : sint.Z (W64 4) = 4 := by decide
  rw [sint_sdiv_nonneg _ _ (by omega) (by omega), hm, h4]
  omega

/-! ### The in-class arithmetic -/

/-- **An in-class refresh adds exactly** `D + t·10^9` (no saturation). -/
theorem inclass_sum {D t : Int} (hD0 : 0 ≤ D) (hD : D ≤ promoteDMax) (ht0 : 0 ≤ t) (ht : t ≤ maxLeaseTTLZ) :
    addDurationSatZ D (ttlDurationZ t) = D + t * 1000000000 := by
  have hT : ttlDurationZ t = t * 1000000000 := by
    simp only [ttlDurationZ, clampI64, maxI64, minI64, maxLeaseTTLZ] at *; omega
  rw [hT]
  have h1 := addDurationSatZ_cases D (t * 1000000000)
  simp only [promoteDMax, maxI64, minI64, maxLeaseTTLZ] at *
  omega

/-- **`Remaining()`'s exact value of an in-class expiry** (`remainingAt`'s `max (ext + s − mono) MinInt64`): the key
`K = ext + s` (positive: the refresh's reading plus a non-negative sum) less the reading `mono < 2^62`, unsaturated. -/
theorem inclass_rem {K mono d : Int} (hK : 0 < K) (hm : mono < 2 ^ 62) (hd : d = max (K - mono) minI64) :
    d = K - mono := by
  rw [hd]; simp only [minI64]; omega

/-- **The range of an in-class `Remaining()`**: the key `a + D + t·10^9` of a refresh read at `0 < a`, less a later
reading `τ < 2^62`, is in `(−2^62, promoteDMax + MaxLeaseTTL·10^9]`. -/
theorem inclass_rem_bounds {a τ D t : Int} (ha : 0 < a) (haτ : a ≤ τ) (hτ : τ < 2 ^ 62) (hD0 : 0 ≤ D)
    (hD : D ≤ promoteDMax) (ht0 : 0 ≤ t) (ht : t ≤ maxLeaseTTLZ) :
    -(2 ^ 62) < a + D + t * 1000000000 - τ ∧
      a + D + t * 1000000000 - τ ≤ promoteDMax + maxLeaseTTLZ * 1000000000 := by
  simp only [promoteDMax, maxLeaseTTLZ] at *
  omega

/-- The bound of an in-class `Remaining()` above (`inclass_rem_bounds`). -/
def pileB : Int := promoteDMax + maxLeaseTTLZ * 1000000000

/-- **An in-class lease's key** (its first-loop refresh, `Lease.refresh.spec`'s monotonic equation: `ext' + s =
a + addDurationSatZ D (ttlDurationZ t)`): `a + D + t·10^9`, in `(0, T0 + pileB]` for a reading `0 < a ≤ T0`. -/
theorem inclass_key {a T0 D t K : Int} (ha : 0 < a) (haT : a ≤ T0) (hD0 : 0 ≤ D) (hD : D ≤ promoteDMax)
    (ht0 : 0 ≤ t) (ht : t ≤ maxLeaseTTLZ) (hK : K = a + addDurationSatZ D (ttlDurationZ t)) :
    K = a + D + t * 1000000000 ∧ 0 < K ∧ K ≤ T0 + pileB := by
  rw [inclass_sum hD0 hD ht0 ht] at hK
  simp only [pileB]
  refine ⟨by omega, by omega, ?_⟩
  rw [hK]
  have : D + t * 1000000000 ≤ promoteDMax + maxLeaseTTLZ * 1000000000 := by
    simp only [promoteDMax, maxLeaseTTLZ] at *; omega
  omega

/-- **`leasesByExpiry.Less`'s answer over the keys** (`Remaining()` of `a` read at `u`, then of `b` at `v ≥ u`, each
the key less its reading, `inclass_rem`): `true` (`rem_a < rem_b`) orders the keys, `false` within `v − u` (the
premise `sorterGapSpec … (some g)` takes). -/
theorem less_keys {Ka Kb u v : Int} (huv : u ≤ v) :
    (Ka - u < Kb - v → Ka ≤ Kb) ∧ (¬ (Ka - u < Kb - v) → Kb ≤ Ka + (v - u)) := by
  constructor <;> intro h <;> omega

/-! ### Words -/

theorem sint_range64 (x : w64) : -9223372036854775808 ≤ sint.Z x ∧ sint.Z x ≤ 9223372036854775807 := by
  constructor <;> word

/-- **A 64-bit sum is exact or wrapped by `2^64`.** -/
theorem sint_add_cases (x y : w64) :
    sint.Z (x + y) = sint.Z x + sint.Z y ∨
    (maxI64 < sint.Z x + sint.Z y ∧ sint.Z (x + y) = sint.Z x + sint.Z y - 18446744073709551616) ∨
    (sint.Z x + sint.Z y < minI64 ∧ sint.Z (x + y) = sint.Z x + sint.Z y + 18446744073709551616) := by
  have hx := sint_range64 x
  have hy := sint_range64 y
  have hadd : sint.Z (x + y) = (sint.Z x + sint.Z y).bmod (2 ^ 64) := BitVec.toInt_add x y
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  rw [h64] at hadd
  rw [hadd]
  unfold Int.bmod
  simp only [maxI64, minI64] at *
  split <;> omega

theorem sint_add_exact {x y : w64} (h : minI64 ≤ sint.Z x + sint.Z y ∧ sint.Z x + sint.Z y ≤ maxI64) :
    sint.Z (x + y) = sint.Z x + sint.Z y := by
  rcases sint_add_cases x y with h1 | ⟨h2, -⟩ | ⟨h3, -⟩
  · exact h1
  · omega
  · omega

theorem sint_sub_exact {x y : w64} (h : minI64 ≤ sint.Z x - sint.Z y ∧ sint.Z x - sint.Z y ≤ maxI64) :
    sint.Z (x - y) = sint.Z x - sint.Z y := by
  have hx := sint_range64 x
  have hy := sint_range64 y
  have hsub : sint.Z (x - y) = (sint.Z x - sint.Z y).bmod (2 ^ 64) := BitVec.toInt_sub
  have h64 : (2 : Nat) ^ 64 = 18446744073709551616 := by decide
  rw [h64] at hsub
  rw [hsub]
  unfold Int.bmod
  simp only [maxI64, minI64] at *
  split <;> omega

/-! ### The pile-up window over words (`Promote`'s second loop) -/

/-- `pileWin` at a later reading. -/
theorem pileWin_later {s τ τ' bw nw ex tgt : Int} (hτ : τ ≤ τ') (hw : pileWin s τ bw nw ex tgt) :
    pileWin s τ' bw nw ex tgt := by
  unfold pileWin at *; omega

/-- **A new window** (`remaining > nextWindow`: `baseWindow = remaining`, `nextWindow = baseWindow + 1s`, `expires =
1`): `nextWindow`'s word is exact below `MaxInt64 − 1s`, and the window is a fresh one (`pileWin`'s first arm). -/
theorem pile_newwin {s τ tgt : Int} {rem : w64} (hr : sint.Z rem ≤ maxI64 - 1000000000) :
    sint.Z (rem + W64 1000000000) = sint.Z rem + 1000000000 ∧
      pileWin s τ (sint.Z rem) (sint.Z (rem + W64 1000000000)) 1 tgt := by
  have hx := sint_range64 rem
  have h1 : sint.Z (W64 1000000000) = 1000000000 := by decide
  have he : sint.Z (rem + W64 1000000000) = sint.Z rem + 1000000000 := by
    rw [sint_add_exact (by rw [h1]; simp only [maxI64, minI64] at *; omega), h1]
  refine ⟨he, ?_⟩
  unfold pileWin; left; omega

/-- **A piled lease's step over words** (`delay := promoteDelay(expires, target, remaining − baseWindow)`,
`nextWindow = baseWindow + delay`, `ls:587-588`): from the window before it (`pileWin` at the reading `τ`, the lease
within it, `rem ≤ nw`, past the target), its gap at least `s − τ_l` (`pile_gap`), the reading `τ ≤ τ_l`, and the
range `MinInt64 < bw − 1 − (τ_l − s)` (in class: `bw > −2^62`, `0 ≤ τ_l − s < 2^62`), the next window is `l`'s:
exact (`pile_next`), or wrapped above `MaxInt64`, which lowers it below `bw + 1s` (the first arm). It never wraps
below `MinInt64`. -/
theorem pile_next_word {s τ τl nw ex tgt rem : Int} {bw dl : w64} (htg : 1 ≤ tgt) (hpile : tgt ≤ ex + 1)
    (hsτ : s ≤ τl) (hw : pileWin s τ (sint.Z bw) nw ex tgt) (hrem : rem ≤ nw) (hτ : τ ≤ τl)
    (hdl : sint.Z dl = promoteDelayZ (ex + 1) tgt (rem - sint.Z bw))
    (hgap : s - τl ≤ rem - sint.Z bw) (hlo : minI64 < sint.Z bw - 1 - (τl - s)) :
    pileWin s τl (sint.Z bw) (sint.Z (bw + dl)) (ex + 1) tgt := by
  have hm := rate_mono_Z (k := ex) (k' := ex + 1) htg (by omega)
  have hm' : ex / tgt ≤ (ex + 1) / tgt := Int.ediv_le_ediv (by omega) (by omega)
  have hdlr := sint_range64 dl
  have hge := rate_ge_Z htg hpile
  rcases sint_add_cases bw dl with h | ⟨h1, h2⟩ | ⟨h1, -⟩
  · rw [h, hdl]; exact pile_next htg hgap
  · unfold pileWin; left; rw [h2]; simp only [maxI64] at *; omega
  · exfalso
    unfold pileWin at hw
    rcases promoteDelayZ_bounds (ex + 1) tgt (rem - sint.Z bw) htg with ⟨-, hs⟩ | ⟨hn, -, hs | hs⟩
    · rw [hdl, hs] at h1; simp only [maxI64, minI64] at *; omega
    · rw [hdl, hs] at h1; simp only [maxI64, minI64] at *; omega
    · rw [← hdl] at hs
      simp only [maxI64, minI64] at *
      omega

/-! ### The floor per lease -/

/-- **A piled lease's entry meets the floor** (`promote_entry_floor` at `pile_floor`'s delay): the epoch's start `s`
(`epochStart`'s `(ms, τs)`), the entry `x` of the pile-up's refresh (its anchor the refresh's reading, within the
drift bound of the start; its monotonic value the reading plus the unsaturated sum `addDurationSat(delay, D)` plus the
TTL), the window (`pileWin` at a reading `τ` before the refresh), the lease within it and past the target. -/
theorem promote_floor_piled {s : w64 × Nat} {D : Int} {x : XEntry} {τ bw nw ex tgt rem : Int}
    (hd : driftOk s x.a) (hok : entryOk x)
    (hm : x.m = sint.Z x.a.1 +
      addDurationSatZ (addDurationSatZ (promoteDelayZ (ex + 1) tgt (rem - bw)) D) (ttlDurationZ x.t))
    (hns : addDurationSatZ (addDurationSatZ (promoteDelayZ (ex + 1) tgt (rem - bw)) D) (ttlDurationZ x.t) < maxI64)
    (htg : 1 ≤ tgt) (htgS : tgt ≤ 1000000000) (hpile : tgt ≤ ex + 1)
    (hw : pileWin (sint.Z s.1) τ bw nw ex tgt) (hrem : rem ≤ nw) (hτt : τ ≤ sint.Z x.a.1)
    (hst : sint.Z s.1 ≤ sint.Z x.a.1) :
    floorOk (s.2 : Rat) D x :=
  promote_entry_floor hd hok hm hns (pile_floor htg htgS hpile hw hrem hτt hst)

/-- **An unpiled lease's entry meets the floor** (the first loop's `refresh(extend)`, `delay = 0`): its reading at or
after the epoch's start. -/
theorem promote_floor_first {s : w64 × Nat} {D : Int} {x : XEntry} (hD0 : 0 ≤ D) (hDm : D ≤ maxI64)
    (hd : driftOk s x.a) (hok : entryOk x)
    (hm : x.m = sint.Z x.a.1 + addDurationSatZ D (ttlDurationZ x.t))
    (hns : addDurationSatZ D (ttlDurationZ x.t) < maxI64) (hst : sint.Z s.1 ≤ sint.Z x.a.1) :
    floorOk (s.2 : Rat) D x := by
  have h0 := addDurationSatZ_zero_left hD0 hDm
  have h0' : addDurationSatZ (addDurationSatZ 0 D) (ttlDurationZ x.t) = addDurationSatZ D (ttlDurationZ x.t) :=
    congrFun h0 _
  refine promote_entry_floor (delay := 0) hd hok (by rw [h0']; exact hm) (by rw [h0']; exact hns) ?_
  right; omega

/-- **A lease's gap to the window's base, in class** (`pile_gap` over `Remaining()`'s exact values): the base `b`
before `l` in the sort's output (near-sorted within `T1 − T0` by the keys, `wp_gapLess`), both read after the sort
(`T1 ≤ τ_b ≤ τ_l`), the sort begun after the epoch's start (`s ≤ T0`): `remaining − baseWindow ≥ s − τ_l`, and the
gap's word is exact. -/
theorem inclass_gap {s T0 T1 τb τl Kb Kl : Int} {rb rl : w64}
    (hb : sint.Z rb = Kb - τb) (hl : sint.Z rl = Kl - τl)
    (hnear : Kb ≤ Kl + (T1 - T0)) (hT1 : T1 ≤ τb) (hs : s ≤ T0)
    (hbr : -(2 ^ 62) < sint.Z rb ∧ sint.Z rb ≤ promoteDMax + maxLeaseTTLZ * 1000000000)
    (hlr : -(2 ^ 62) < sint.Z rl ∧ sint.Z rl ≤ promoteDMax + maxLeaseTTLZ * 1000000000) :
    s - τl ≤ sint.Z rl - sint.Z rb ∧ sint.Z (rl - rb) = sint.Z rl - sint.Z rb := by
  refine ⟨by rw [hb, hl]; exact pile_gap hnear hT1 hs, ?_⟩
  apply sint_sub_exact
  simp only [promoteDMax, maxLeaseTTLZ, maxI64, minI64] at *
  omega


/-! ### The second loop's invariant (`Promote`, `ls:573-593`), in class

Over the sorted leases `l` (keys `K`: each lease's expiry's monotonic value, `a + D + t·10^9` of its first-loop
refresh), the sort begun at the clock bound `T0` (after every first-loop reading) and ended at `T1`, the output
near-sorted within `T1 − T0` (`wp_gapLess`), the epoch's start `s`. After `n` leases, at the clock bound `τ`: the
window's base `bw` is the `Remaining()` of a lease `b ≤ n` read at `τ_b ∈ [T1, τ]`, the window is `pileWin`, and
`0 ≤ expires ≤ n`. -/

/-- **The loop's ranges, in class**: the epoch's start `1 ≤ s ≤ T0`, every key in `(0, T0 + pileB]` (a first-loop
reading at most `T0` plus an in-class sum). -/
def pileRange {E : Type} (K : E → Int) (l : List E) (s T0 : Int) : Prop :=
  1 ≤ s ∧ s ≤ T0 ∧ ∀ x, x ∈ l → 0 < K x ∧ K x ≤ T0 + pileB

/-- **The second loop's invariant** after `n` leases, at the clock bound `τ`. -/
def pileInv {E : Type} (K : E → Int) (l : List E) (s T1 tgt : Int) (n : Nat) (τ : Int) (bw nw ex : w64) :
    Prop :=
  (∃ (b : Nat) (xb : E) (τb : Int), b ≤ n ∧ l[b]? = some xb ∧ T1 ≤ τb ∧ τb ≤ τ ∧ sint.Z bw = K xb - τb) ∧
  pileWin s τ (sint.Z bw) (sint.Z nw) (sint.Z ex) tgt ∧ 0 ≤ sint.Z ex ∧ sint.Z ex ≤ n

/-- `pileInv` at a later clock bound (#90 r17: the piled refresh's reading). -/
theorem pileInv_later {E : Type} {K : E → Int} {l : List E} {s T1 tgt : Int} {n : Nat} {τ τ' : Int}
    {bw nw ex : w64} (h : τ ≤ τ') (hi : pileInv K l s T1 tgt n τ bw nw ex) :
    pileInv K l s T1 tgt n τ' bw nw ex := by
  obtain ⟨⟨b, xb, τb, h1, h2, h3, h4, h5⟩, hw, he⟩ := hi
  exact ⟨⟨b, xb, τb, h1, h2, h3, Int.le_trans h4 h, h5⟩, pileWin_later h hw, he⟩

theorem sint_W64_small (z : Int) (h0 : 0 ≤ z) (h1 : z < 4611686018427387904) : sint.Z (W64 z) = z := by
  simp only [sint.Z, W64, BitVec.toInt_ofInt]
  rw [Int.bmod_eq_of_le] <;> omega

/-- **Before the loop** (`baseWindow := leases[0].Remaining()`, `nextWindow := baseWindow + 1s`, `expires := 0`). -/
theorem pileInv_init {E : Type} {K : E → Int} {l : List E} {s T0 T1 tgt τ0 : Int} {x0 : E} {bw : w64}
    (hx0 : l[0]? = some x0) (hr : pileRange K l s T0) (hT : T0 ≤ T1) (hT1 : T1 ≤ τ0)
    (hbw : sint.Z bw = K x0 - τ0) :
    pileInv K l s T1 tgt 0 τ0 bw (bw + W64 1000000000) (W64 0) := by
  have hK := hr.2.2 x0 (List.mem_of_getElem? hx0)
  have hb : sint.Z bw ≤ maxI64 - 1000000000 := by
    rw [hbw]; simp only [pileB, promoteDMax, maxLeaseTTLZ, maxI64] at *; omega
  have he := (pile_newwin (s := s) (τ := τ0) (tgt := tgt) hb).1
  have h0 : sint.Z (W64 0) = 0 := sint_W64_small 0 (by omega) (by omega)
  refine ⟨⟨0, x0, τ0, Nat.le_refl _, hx0, hT1, Int.le_refl _, hbw⟩, ?_, ?_, ?_⟩
  · unfold pileWin; left; rw [he]; omega
  · rw [h0]; omega
  · rw [h0]; omega

/-- **A new window** (`remaining > nextWindow`). -/
theorem pileInv_newwin {E : Type} {K : E → Int} {l : List E} {s T0 T1 tgt τ τl : Int} {n : Nat}
    {bw nw ex rem : w64} {xl : E}
    (hinv : pileInv K l s T1 tgt n τ bw nw ex) (hxl : l[n]? = some xl) (hr : pileRange K l s T0)
    (hT : T0 ≤ T1) (hτl : τ ≤ τl) (hrem : sint.Z rem = K xl - τl) :
    pileInv K l s T1 tgt (n + 1) τl rem (rem + W64 1000000000) (W64 1) := by
  obtain ⟨⟨b, xb, τb, hbn, hxb, hT1b, hτb, hbw⟩, -, -, -⟩ := hinv
  have hK := hr.2.2 xl (List.mem_of_getElem? hxl)
  have hb : sint.Z rem ≤ maxI64 - 1000000000 := by
    rw [hrem]; simp only [pileB, promoteDMax, maxLeaseTTLZ, maxI64] at *; omega
  have he := (pile_newwin (s := s) (τ := τl) (tgt := tgt) hb).1
  have h1 : sint.Z (W64 1) = 1 := sint_W64_small 1 (by omega) (by omega)
  refine ⟨⟨n, xl, τl, Nat.le_succ _, hxl, Int.le_trans hT1b (Int.le_trans hτb hτl), Int.le_refl _, hrem⟩, ?_, ?_, ?_⟩
  · unfold pileWin; left; rw [he]; omega
  · rw [h1]; omega
  · rw [h1]; omega

/-- **A lease within the window's target** (`expires++`, `expires ≤ target`). -/
theorem pileInv_count {E : Type} {K : E → Int} {l : List E} {s T1 tgt τ τl : Int} {n : Nat} {bw nw ex : w64}
    (hinv : pileInv K l s T1 tgt n τ bw nw ex) (htg : 1 ≤ tgt) (hτl : τ ≤ τl) (hn : (n : Int) < 2 ^ 62) :
    sint.Z (ex + W64 1) = sint.Z ex + 1 ∧ pileInv K l s T1 tgt (n + 1) τl bw nw (ex + W64 1) := by
  obtain ⟨⟨b, xb, τb, hbn, hxb, hT1b, hτb, hbw⟩, hw, he0, hen⟩ := hinv
  have h1 : sint.Z (W64 1) = 1 := sint_W64_small 1 (by omega) (by omega)
  have hx : sint.Z (ex + W64 1) = sint.Z ex + 1 := by
    rw [sint_add_exact (by rw [h1]; simp only [maxI64, minI64]; omega), h1]
  refine ⟨hx, ⟨b, xb, τb, Nat.le_succ_of_le hbn, hxb, hT1b, Int.le_trans hτb hτl, hbw⟩, ?_, ?_, ?_⟩
  · rw [hx]; exact pileWin_count htg hτl hw
  · omega
  · push_cast; omega

/-- **A piled lease** (`expires++` past the target: `delay := promoteDelay(expires, target, remaining −
baseWindow)`, `nextWindow = baseWindow + delay`, the refresh by `addDurationSat(delay, extend)`): its delay is
saturated or at least `s − t` for every refresh reading `t ≥ τ_l` (`promote_floor_piled`'s window fact, what the
`.promote` append needs with `promote_entry_floor`), and the invariant goes on with the window `l`'s. The gap's word
`remaining − baseWindow` is exact, `nextWindow`'s may wrap (`pile_next_word`). -/
theorem pileInv_pile {E : Type} {K : E → Int} {l : List E} {s T0 T1 tgt τ τl : Int} {n : Nat}
    {bw nw ex rem dl : w64} {xl : E}
    (hinv : pileInv K l s T1 tgt n τ bw nw ex) (hxl : l[n]? = some xl)
    (hnear : sortGap.nearSorted K (T1 - T0) l) (hr : pileRange K l s T0) (hT : T0 ≤ T1)
    (hτl : τ ≤ τl) (hτl2 : τl < 2 ^ 62) (hn : (n : Int) < 2 ^ 62)
    (hrem : sint.Z rem = K xl - τl) (hwin : sint.Z rem ≤ sint.Z nw)
    (htg : 1 ≤ tgt) (htgS : tgt ≤ 1000000000) (hpile : tgt ≤ sint.Z ex + 1)
    (hdl : sint.Z dl = promoteDelayZ (sint.Z ex + 1) tgt (sint.Z (rem - bw))) :
    sint.Z (rem - bw) = sint.Z rem - sint.Z bw ∧
    (∀ t : Int, τl ≤ t → sint.Z dl = maxI64 ∨ s ≤ t + sint.Z dl) ∧
    sint.Z (ex + W64 1) = sint.Z ex + 1 ∧
    pileInv K l s T1 tgt (n + 1) τl bw (bw + dl) (ex + W64 1) := by
  obtain ⟨⟨b, xb, τb, hbn, hxb, hT1b, hτb, hbw⟩, hw, he0, hen⟩ := hinv
  obtain ⟨hs1, hsT0, hK⟩ := hr
  have hKl := hK xl (List.mem_of_getElem? hxl)
  have hKb := hK xb (List.mem_of_getElem? hxb)
  have hnear' : K xb ≤ K xl + (T1 - T0) := by
    rcases Nat.lt_or_eq_of_le hbn with hlt | heq
    · exact hnear b n xb xl hlt trivial hxb hxl
    · subst heq; rw [hxb] at hxl; cases hxl; omega
  have hbr : -(2 ^ 62) < sint.Z bw ∧ sint.Z bw ≤ promoteDMax + maxLeaseTTLZ * 1000000000 := by
    rw [hbw]; simp only [pileB] at hKb; omega
  have hlr : -(2 ^ 62) < sint.Z rem ∧ sint.Z rem ≤ promoteDMax + maxLeaseTTLZ * 1000000000 := by
    rw [hrem]; simp only [pileB] at hKl; omega
  obtain ⟨hgap, hsub⟩ := inclass_gap (s := s) (T0 := T0) (T1 := T1) hbw hrem hnear' hT1b hsT0 hbr hlr
  rw [hsub] at hdl
  have h1 : sint.Z (W64 1) = 1 := sint_W64_small 1 (by omega) (by omega)
  have hx : sint.Z (ex + W64 1) = sint.Z ex + 1 := by
    rw [sint_add_exact (by rw [h1]; simp only [maxI64, minI64]; omega), h1]
  have hwτ : τ ≤ τl := hτl
  refine ⟨hsub, fun t ht => ?_, hx, ⟨b, xb, τb, Nat.le_succ_of_le hbn, hxb, hT1b, Int.le_trans hτb hτl, hbw⟩,
    ?_, ?_, ?_⟩
  · rw [hdl]
    exact pile_floor htg htgS hpile hw hwin (by omega) (by omega)
  · rw [hx]
    refine pile_next_word htg hpile (by omega) hw hwin hτl hdl hgap ?_
    simp only [promoteDMax, maxLeaseTTLZ, minI64] at *
    omega
  · omega
  · push_cast; omega

/-! ### `Promote`'s entries and their floor, per refresh (#90 r18) -/

/-- (#90 r18) **`Promote`'s `.promote` entry** of a refreshed lease: of the epoch `ε`, at the monotonic value `m` (the
new expiry's `ext' + s`), anchored at the refresh's reading `a`, with the TTL `t` the refresh added. What the
`.promote` append records (as `grantEntry`, `LessorTimeTie.lean`). -/
abbrev promoteEntry (ε : Nat) (a : w64 × Nat) (m t : Int) : XEntry :=
  { ep := ε, kind := .promote, m := m, E := Clock.reachBound a m, a := a, t := t }

/-- **The drift bound from the start, in the monotonic order** (#90 r18): two readings of a boot within the drift
bound of each other (`clockPairOk`), the second's monotonic value at least the first's, are in that real-time order
too (`ρ < 1`), so the bound runs from the first (`driftOk_of_pair`). No real-time bound of the second is needed. -/
theorem driftOk_of_pair_mono {x y : w64 × Nat} (hm : sint.Z x.1 ≤ sint.Z y.1) (hp : clockPairOk x y) :
    driftOk x y := by
  rcases hp with ⟨-, hd⟩ | ⟨hτ, hd⟩
  · exact hd
  · refine driftOk_of_pair ?_ (Or.inr ⟨hτ, hd⟩)
    apply Classical.byContradiction
    intro hlt
    have hlt' : ((y.2 : Nat) : Rat) < ((x.2 : Nat) : Rat) := by exact_mod_cast Nat.lt_of_not_le hlt
    have hle : ((sint.Z x.1 - sint.Z y.1 : Int) : Rat) ≤ 0 := by
      have : sint.Z x.1 - sint.Z y.1 ≤ 0 := by omega
      exact_mod_cast this
    have h1 := hd.1
    unfold rho at h1
    grind

/-- `addDurationSatZ`'s value is a word's. -/
theorem sint_W64_addDurationSatZ (a b : Int) : sint.Z (W64 (addDurationSatZ a b)) = addDurationSatZ a b := by
  have h := addDurationSatZ_cases a b
  simp only [sint.Z, W64, BitVec.toInt_ofInt]
  simp only [maxI64, minI64] at h
  rw [Int.bmod_eq_of_le] <;> omega

/-- **An unpiled lease's entry meets the floor** (#90 r18; `promote_floor_first` at `promoteEntry`): the epoch's
start `s` and the first loop's refresh reading `a` within the drift bound (`clockPairOk`, `Clock.readingDrift`),
`a` at or after `s`; the entry's monotonic value the reading plus the unsaturated sum (`Lease.refresh.spec`'s S3
post). -/
theorem promote_floor_first_at {s a : w64 × Nat} {ε : Nat} {D m t : Int} (hD0 : 0 ≤ D) (hDm : D ≤ maxI64)
    (hp : clockPairOk s a) (hsa : sint.Z s.1 ≤ sint.Z a.1)
    (hm : m = sint.Z a.1 + addDurationSatZ D (ttlDurationZ t)) (hns : addDurationSatZ D (ttlDurationZ t) < maxI64) :
    floorOk (s.2 : Rat) D (promoteEntry ε a m t) :=
  promote_floor_first hD0 hDm (driftOk_of_pair_mono hsa hp) rfl hm hns hsa

/-- **A piled lease's entry meets the floor** (#90 r18; `promote_entry_floor` at `promoteEntry`): as
`promote_floor_first_at`, with the pile-up's delay saturated or reaching the start (`pileInv_pile`'s delay fact). -/
theorem promote_floor_piled_at {s a : w64 × Nat} {ε : Nat} {D m t delay : Int}
    (hp : clockPairOk s a) (hsa : sint.Z s.1 ≤ sint.Z a.1)
    (hm : m = sint.Z a.1 + addDurationSatZ (addDurationSatZ delay D) (ttlDurationZ t))
    (hns : addDurationSatZ (addDurationSatZ delay D) (ttlDurationZ t) < maxI64)
    (hdel : delay = maxI64 ∨ sint.Z s.1 ≤ sint.Z a.1 + delay) :
    floorOk (s.2 : Rat) D (promoteEntry ε a m t) :=
  promote_entry_floor (driftOk_of_pair_mono hsa hp) rfl hm hns hdel

/-! ### No refresh of `Promote` overflows its monotonic sum (#90 r28, gap (b) option (ii)) -/

/-- **The server's rate gives a target of at least 746** (`targetExpiresPerSecond := 3·rr/4`, Go's `int` division):
`rr ≥ 995` (the server's `rr = 1000`). -/
theorem target_ge_746 {rr : Int} (hr : 995 ≤ rr) : 746 ≤ (3 * rr).tdiv 4 := by
  have h := tdiv_bounds_pos (3 * rr) 4 (by omega)
  omega

/-- **A first-loop refresh's monotonic sum fits** (`refresh(extend)`: `a.mono − a.s + addDurationSat(D, ttl)`), the
reading below `2^60` (S3, `readingCond_eq`), `startNano` non-negative, `D` and the TTL in class. -/
theorem promote_no_overflow_first {mono s0 D t : Int} (hm : mono < 2 ^ 60) (hs0 : 0 ≤ s0) (hD0 : 0 ≤ D)
    (hD : D ≤ promoteDMax) (ht0 : 0 ≤ t) (ht : t ≤ maxLeaseTTLZ) :
    mono - s0 + addDurationSatZ D (ttlDurationZ t) < 2 ^ 63 := by
  rw [inclass_sum hD0 hD ht0 ht]
  simp only [promoteDMax, maxLeaseTTLZ] at *
  omega

/-- **A piled refresh's monotonic sum fits** (`refresh(addDurationSat(delay, D))` with `delay = promoteDelay(e,
target, g)`, `ls:587-589`): with fewer than `2^42` leases counted (`e`; the receipt bound `64·|M| < receiptBound ≤
2^48`), a target of at least 746 (`rr ≥ 995`, `target_ge_746`), the gap's negation below `2^60` (`−g ≤ τ_l − s`, the
elapsed time since the start, `pile_gap`, under S3), the reading below `2^60`, `startNano` non-negative, `D` and the
TTL in class: `a.mono − a.s + sum < 2^63`. The worst case at the target 746 is `2·(2^60 − 1) + 10^9·(2^42 − 1)/746 +
promoteDMax + MaxLeaseTTL·10^9 = 9217427715786080008`, a margin of `5944321068695800` ns (about 69 days); at the
server's 750 the margin is `37387012837081858` ns (1.18 years). The delay never saturates (`e/target ≤ 5895504706`). -/
theorem promote_no_overflow_piled {mono s0 e tgt g D t : Int} (hm : mono < 2 ^ 60) (hs0 : 0 ≤ s0) (he0 : 0 ≤ e)
    (he : e < 2 ^ 42) (htg : 746 ≤ tgt) (hg : -g < 2 ^ 60) (hD0 : 0 ≤ D) (hD : D ≤ promoteDMax) (ht0 : 0 ≤ t)
    (ht : t ≤ maxLeaseTTLZ) :
    mono - s0 + addDurationSatZ (addDurationSatZ (promoteDelayZ e tgt g) D) (ttlDurationZ t) < 2 ^ 63 := by
  have hT : ttlDurationZ t = t * 1000000000 := by
    simp only [ttlDurationZ, clampI64, maxI64, minI64, maxLeaseTTLZ] at *; omega
  rw [hT]
  -- the rate term: `q = 10^9·e / tgt`, `q·746 ≤ q·tgt ≤ 10^9·e`
  have hq0 : 0 ≤ 1000000000 * e / tgt := Int.ediv_nonneg (by omega) (by omega)
  have hq1 : 1000000000 * e / tgt * tgt ≤ 1000000000 * e := Int.ediv_mul_le _ (by omega)
  have hq2 : 1000000000 * e / tgt * 746 ≤ 1000000000 * e / tgt * tgt := Int.mul_le_mul_of_nonneg_left htg hq0
  have hr0 : 0 ≤ e / tgt := Int.ediv_nonneg (by omega) (by omega)
  have hr1 : e / tgt * tgt ≤ e := Int.ediv_mul_le _ (by omega)
  have hr2 : e / tgt * 746 ≤ e / tgt * tgt := Int.mul_le_mul_of_nonneg_left htg hr0
  have hd := promoteDelayZ_bounds e tgt g (by omega)
  have hdu : promoteDelayZ e tgt g ≤ 1000000000 * e / tgt - g + 1 := by
    rcases hd with ⟨h1, -⟩ | ⟨-, h2, -⟩
    · simp only [maxI64] at h1; omega
    · exact h2
  have h1 := addDurationSatZ_cases (promoteDelayZ e tgt g) D
  have h2 := addDurationSatZ_cases (addDurationSatZ (promoteDelayZ e tgt g) D) (t * 1000000000)
  simp only [promoteDMax, maxLeaseTTLZ, maxI64, minI64] at *
  omega

/-- (#90 r41) **A piled refresh's sum fits by itself** (`promote_no_overflow_piled` at the reading `1`, `startNano` `0`):
below `maxI64`, unsaturated; what the floor of a piled entry without a monotonic reading takes (`promote_floor_piled_at`'s
`hns`). -/
theorem promote_sum_piled_lt {e tgt g D t : Int} (he0 : 0 ≤ e) (he : e < 2 ^ 42) (htg : 746 ≤ tgt)
    (hg : -g < 2 ^ 60) (hD0 : 0 ≤ D) (hD : D ≤ promoteDMax) (ht0 : 0 ≤ t) (ht : t ≤ maxLeaseTTLZ) :
    addDurationSatZ (addDurationSatZ (promoteDelayZ e tgt g) D) (ttlDurationZ t) < maxI64 := by
  have h := promote_no_overflow_piled (mono := 1) (s0 := 0) (by decide) (Int.le_refl 0) he0 he htg hg hD0 hD ht0 ht
  simp only [maxI64]
  omega

/-- (#90 r57) **A piled refresh's extension is at least `−2^60`** (`addDurationSat(delay, D)`): the delay saturated or
at least `−2^60` (`promoteLoop_delay_piled`: at least the epoch's start minus the refresh's reading, both in `[1, 2^60)`),
`D` not negative. What `Lease.refresh.spec`'s wall post asks (S3's 1970 floor keeps a stripped expiry in Go's window). -/
theorem promote_ext_piled_ge {dl D : Int} (hdl : dl = maxI64 ∨ -(2 ^ 60) ≤ dl) (hD0 : 0 ≤ D) :
    -(2 ^ 60) ≤ addDurationSatZ dl D := by
  have h1 := addDurationSatZ_cases dl D
  have hmx : maxI64 = 9223372036854775807 := rfl
  have hmn : minI64 = -9223372036854775808 := rfl
  rcases h1 with ⟨h, -⟩ | ⟨h, -, -⟩ | ⟨h, h'⟩ <;> rw [h] <;> omega

/-- (#90 Session 62, `extend ≥ 0`) **A refresh by a non-negative extension sets the deadline at least the TTL past its
reading**: `addDurationSat(D, ttlDuration(t)) ≥ t·10⁹` for `0 ≤ D` and `t` in fix12's cap (saturated, it is
`maxI64`, past the cap's `946080000·10⁹`). `Promote`'s first loop (`refresh(extend)`, `D` its `extend`). -/
theorem promote_ext_ge {D t : Int} (hD0 : 0 ≤ D) (ht0 : 0 ≤ t) (ht : t ≤ 946080000) :
    t * 1000000000 ≤ addDurationSatZ D (ttlDurationZ t) := by
  have hT : ttlDurationZ t = t * 1000000000 := by
    simp only [ttlDurationZ, clampI64, maxI64, minI64]; omega
  rw [hT]
  have h1 := addDurationSatZ_cases D (t * 1000000000)
  have hmx : maxI64 = 9223372036854775807 := rfl
  have hmn : minI64 = -9223372036854775808 := rfl
  rcases h1 with ⟨h, -⟩ | ⟨h, -, -⟩ | ⟨h, h'⟩ <;> rw [h] <;> omega

/-- (#90 r41) **`floorOk` of a `.promote` entry at a larger monotonic value** (`reachBound` grows with it): a piled
refresh without a monotonic reading records its entry at a value raised past `2^62` (the tie's unreachable form), whose
floor follows from the unraised one's. -/
theorem floorOk_promoteEntry_mono {τs : Rat} {D : Int} {ε : Nat} {a : w64 × Nat} {m m' t : Int}
    (h : floorOk τs D (promoteEntry ε a m t)) (hm : m ≤ m') : floorOk τs D (promoteEntry ε a m' t) := by
  unfold floorOk at *
  simp only at *
  unfold reachBound at *
  have h1 : ((m - sint.Z a.1 : Int) : Rat) ≤ ((m' - sint.Z a.1 : Int) : Rat) := by
    have : m - sint.Z a.1 ≤ m' - sint.Z a.1 := by omega
    exact_mod_cast this
  unfold rho at *
  grind

end lease
end EtcdGrove
end Perennial
