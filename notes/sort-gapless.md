# `sort.Sort` with a clock-reading `Less`: what `Promote` needs, and its proof (#90)

Written for**Proved (2026-12-08):** `sort.«Sort».wp_gapLess : sort.«Sort».gapLessSpec`
(`Proof/sort/SortAnyLessLinked.lean`, exported in `Proof/sort/Results.lean`, trust base
`etc/tcb-collections/sort-gap.txt`: Lean's three axioms only), over the translation of Go's `sort.Sort`
(pdqsort). The spec is the one `sort.Sort` spec, generalized in place in `Spec/sort/SortAnyLess.lean` (§3's
text; `anyLessSpec` is *defined* as its `none` instance, and `sort.«Sort».wp_anyLess` is `wp_gapLess` at
`none`). No axiom, no `sorry`. The lease proof's pile-up floor uses it at `some g`. Generalized in place
(2026-12-08) to a `true` answer right up to ties, for the lessor's two classes of key: §6. The proof's design (the
accounting, the global invariant over unsorted ranges, each helper) is `notes/sort-gap-proof.md`; §5 below
lists the files.

Written for Upamanyu (coordinator-E, #90 7507124252, 2026-12-08; no approval needed, #90 7507606374), before
the proof, as the property to prove and the plan; kept as the readable account.
ons are to the etcd fork `upamanyus/etcd` at `84bbc6b` (`server/lease/`); upstream's `Promote`
(`lessor.go:480-531` at `ea8b59433`) has the same code.

## 1. What `Promote`'s pile-up loop needs from the sort, and why

`Promote(extend)` (`lessor.go:521-570`), with `D = extend`:

1. `:522` takes `le.mu`. Call this instant `s`. Every write of a lease's `expiry` (`lessor.go:311, 313, 483,
   529, 568, 581`) is under `le.mu`, so no expiry changes until `Promote` returns.
2. `:528-533` refreshes every lease `l` at some `s_l ≥ s`: expiry `e_l = s_l + D + TTL_l` (`refresh`,
   `lease.go:84-89`; `TTL_l` is the remaining TTL).
3. `:535`: with fewer than `leaseRevokeRate` (1000) leases it returns. Otherwise:
4. `:541-542` sorts the leases with `leasesByExpiry.Less` (`lease.go:150`), which reads the clock (§2). The
   sort's clock reads lie in `[T0, T1]`, with `s ≤ T0`.
5. `:544` reads the base window `rem_b = leases[0].Remaining()` at `τ_b ≥ T1`.
6. `:550-569`: for each lease `l`, in sorted order, it reads `rem_l = e_l − τ_l` (`:551`). Once a window has
   more than `target = 750` leases (`:549`), it calls `l.refresh(delay_l + D)` at some `t ≥ τ_l` (`:568`), with
   `delay_l = k_l/target − (rem_l − rem_b)` (`:562-566`; `k_l` is `l`'s count in the window). If a later
   lease has `rem > nextWindow` (`:552`), it becomes the new base `b` (read at `:551`, so again after the sort).

**The floor.** The lease proof (L1 and (iii) of the ledger's revision 3) needs every lease to leave `Promote`
with expiry at least `s + D + TTL_l`: the extension `D` covers the renewals the previous primary
acknowledged, so the new primary must not revoke a lease earlier than `D + TTL` after it took over.
The first loop gives this (`s_l ≥ s`). The question is the second loop's `refresh`, which can move an expiry
**earlier**, because `delay_l` can be negative.

**The inequality.** `l`'s new expiry is `t + delay_l + D + TTL_l`, so the floor holds iff
`(t − s) + delay_l ≥ 0`.

- *Case 1:* `nextWindow = rem_b + 1s` (`:545`, `:554`; always the case for a window's first refreshed lease).
  Then `rem_l ≤ nextWindow` gives `delay_l ≥ k_l/target − 1s > 0`, since `k_l > target`.
- *Case 2:* `nextWindow = rem_b + delay_p` (`:567`), set by the lease `p` just before `l`, with `k_p = k_l − 1`.
  Then `rem_l ≤ rem_b + delay_p` gives
  `delay_l ≥ 1/target + rem_p − rem_b = 1/target + (e_p − e_b) − (τ_p − τ_b)`. With `t ≥ τ_l ≥ τ_p`:

  `(t − s) + delay_l ≥ 1/target + (τ_b − s) − (e_b − e_p)`.

  Here `b` precedes `p` in the sort's output. **If the output is near-sorted within the sort's duration**,
  then `e_b − e_p ≤ T1 − T0 ≤ τ_b − s`, and the right side is at least `1/target` (1.33 ms) `> 0`. The float
  conversions at `:562` and `:566` round within nanoseconds, well inside that slack.

**A negative `delay` that keeps the floor.** Take `s = 0`, the sort instantaneous (`T0 = T1 = τ_b = 0`),
the sorted output `b` and 749 leases with expiry `E`, then `p` with expiry `E`, read after a 10 ms pause
(`τ_p = 0.010`), then `l`, whose TTL is 1 s longer and which the first loop refreshed 21.33 ms after `b`. Then `rem_p = E − 0.010`, so `delay_p = 751/750 − (rem_p − rem_b) = 1.00133 + 0.010 = 1.01133 s`
and `nextWindow = E + 1.01133`. Next, `l`, with expiry `E + 1.02133`, read at `τ_l = 0.010`: `rem_l = E + 1.01133 ≤
nextWindow`, so `delay_l = 752/750 − 1.01133 = −0.00867 s`. Its new expiry is
`t − 0.00867 + D + TTL_l ≥ 0.010 − 0.00867 + D + TTL_l = 0.00133 + D + TTL_l`. That is above `s + D + TTL_l`:
the pause that made `delay` negative was spent after `s`, and `t − s` pays for it.

**Why a permutation is not enough** (the reviewer's case, #90 7506565320 point 1). Over a mere permutation
(`sort.Sort.anyLessSpec`, all that is proved today) the inequality fails when TTLs differ. Take at least
1000 leases, all refreshed at `≈ 0` (`s = 0`), rate 1000, target 750, and let the sort output begin
`b` (TTL 10), 749 leases of TTL 10, `p` (TTL 5), `l` (TTL 14):

- `b` is the base: `rem_b = D + 10`, `nextWindow = D + 11`. The 749 make `k = 750`: no refresh.
- `p`: `rem_p = D + 5 ≤ nextWindow`, `k = 751`. `delay_p = 751/750 − (5 − 10) = 6.00133`. New expiry
  `D + 11.00133` (above its floor `D + 5`). `nextWindow = D + 16.00133`.
- `l`: `rem_l = D + 14 ≤ nextWindow`, `k = 752`. `delay_l = 752/750 − (14 − 10) = −2.99733`. New expiry
  **`D + 11.00267 < D + 14`**: below `l`'s floor by about 3 s.

In the inequality, `e_b − e_p = 5 s`, while `τ_b − s ≈ 0`. A true sort never outputs `b` (expiry `D + 10`)
before `p` (`D + 5`) by more than its duration; an arbitrary permutation may. The workload draws TTLs from
`[1, maxTTL]` and does not bound the live leases (the ledger's revision 3, "(a)"), so the branch is reachable
and the near-order is needed.

## 2. The comparator premise in plain words

`Less(i, j)` is `le[i].Remaining() < le[j].Remaining()` (`lease.go:150`), and `Remaining()` (`lease.go:133-140`)
is `time.Until(l.expiry)`, `l.expiry.Sub(time.Now())`:

- `expiry` was set by `time.Now().Add(...)` (`refresh`), which keeps `Now`'s monotonic reading unless the
  addition overflows `int64` (Go's `Time.Add`; not with etcd's TTLs). `Sub` of two times that both carry a
  monotonic reading subtracts the readings (`subMono`; it saturates only past about 292 years). So
  `Remaining() = e − m`, with `e` the expiry's monotonic value and `m` the monotonic reading `Now` took.
- `expiry` is never zero here (the `MaxInt64` branch, `:136-138`, is the `forever` of a non-primary; the
  first loop refreshed every lease), and no expiry changes during the sort (§1, `le.mu`).
- Go evaluates the operands of `<` left to right (function calls in lexical order), so `a = le[i]` is read
  first, at `u`, and `b = le[j]` second, at `v`. The monotonic clock does not go back within a boot (the
  clock extension's model: a machine's readings in one boot are non-decreasing), so **`u ≤ v`**, and the
  next call's reads are at or after this call's `v`.

`Less` answers `r = (e_a − u < e_b − v)`. Then:

- `r = true`: `e_a < e_b − (v − u) ≤ e_b`. **A true answer is right.**
- `r = false`: `e_a − u ≥ e_b − v`, so `e_b ≤ e_a + (v − u)`. **A false answer is wrong by at most that call's
  gap `v − u`.**

All the quantities are on the one monotonic clock (`s`, `τ_b`, the sort's reads, the expiries' readings), so
the property needs no drift bound between the clock and real time.

## 3. The sort property, exactly

**The Lean statement**, as it is in `Spec/sort/SortAnyLess.lean` (drafted here first; it landed with its
proof, with one change: `anyLessSpec` is defined as the `none` instance, `∀ E x R l, gapLessSpecAt E x R l
none`, instead of keeping its text beside an `anyLessSpec_eq_none` lemma, coordinator-E #90 7506927603
point 1). The key and the clock are `Int` (monotonic nanoseconds), as in the proof
track's `Proof/sort/NearOrder.lean`, whose `sortGap.nearSorted f d l` is
`∀ p q x y, p < q → l[p]? = some x → l[q]? = some y → f x ≤ f y + d`. A `Rat` version of this text, with
the `rfl` below, compiled on the VM (2026-12-08).

```lean
/-- The optional premise: the clock (`clk t`: it has reached `t`; for the lease, the machine's monotonic
clock), the key `Less` compares up to the gap (the lease's expiry), and `T0`, the caller's bound at the start. -/
structure sort.GapLess (GF : BundledGFunctors) (E : Type) where
  clk : Int → IProp GF
  key : E → Int
  T0 : Int

/-- The sorter. `none`: `sorterAnySpec` (`Less` answers anything). `some g`: `Len`, `Swap` as there, and
`Less(i, j)` on `a`, `b`, given `g.clk t`, reads the clock at `t ≤ u ≤ v`, returns `g.clk v`, and is right
when true, wrong by at most `v − u` when false. -/
def sorterGapSpec {E : Type} (x : GoInterfaceOk) (R : List E → IProp GF) :
    Option (sort.GapLess GF E) → IProp GF
  | none => sorterAnySpec x R
  | some g => iprop(
      □ (∀ l : List E, {{ R l }} (App (Val #(methods x.ty go!"Len" x.v)) (Val #()))
          {{ RET #(W64 l.length); R l }}) ∗
      □ (∀ (l : List E) (i j : w64) (a b : E) (t : Int),
          ⌜0 ≤ sint.Z i ∧ 0 ≤ sint.Z j ∧ l[sint.nat i]? = some a ∧ l[sint.nat j]? = some b⌝ -∗
          {{ R l ∗ g.clk t }} (App (App (Val #(methods x.ty go!"Less" x.v)) (Val #i)) (Val #j))
          {{ (r : Bool), RET #r; R l ∗ ∃ u v : Int, g.clk v ∗
              ⌜t ≤ u ∧ u ≤ v ∧ (r = true → g.key a < g.key b) ∧
                (r = false → g.key b ≤ g.key a + (v - u))⌝ }}) ∗
      □ (∀ (l : List E) (i j : w64) (a b : E),
          ⌜0 ≤ sint.Z i ∧ 0 ≤ sint.Z j ∧ l[sint.nat i]? = some a ∧ l[sint.nat j]? = some b⌝ -∗
          {{ R l }} (App (App (Val #(methods x.ty go!"Swap" x.v)) (Val #i)) (Val #j))
          {{ RET #(); R ((l.set (sint.nat i) b).set (sint.nat j) a) }}))

def sortGapStart {E : Type} : Option (sort.GapLess GF E) → List E → IProp GF
  | none, l => iprop(⌜l.length ≤ 2 ^ 62⌝)
  | some g, l => iprop(⌜l.length ≤ 2 ^ 62⌝ ∗ g.clk g.T0)

def sortGapOut {E : Type} : Option (sort.GapLess GF E) → List E → List E → IProp GF
  | none, l, l' => iprop(⌜l.Perm l'⌝)
  | some g, l, l' => iprop(⌜l.Perm l'⌝ ∗
      ∃ T1 : Int, g.clk T1 ∗ ⌜g.T0 ≤ T1 ∧ sortGap.nearSorted g.key (T1 - g.T0) l'⌝)

abbrev sort.«Sort».gapLessSpecAt (E : Type) (x : GoInterfaceOk) (R : List E → IProp GF) (l : List E)
    (G : Option (sort.GapLess GF E)) : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.sort ∗ sorterGapSpec x R G ∗ R l ∗ sortGapStart G l }}
    (App (Val (@! sort.«Sort»)) (Val #(GoInterface.ok x)))
  {{ (l' : List E), RET #(); R l' ∗ sortGapOut G l l' }}

/-- The one spec. -/
abbrev sort.«Sort».gapLessSpec : Prop :=
  ∀ (E : Type) (x : GoInterfaceOk) (R : List E → IProp GF) (l : List E)
    (G : Option (sort.GapLess GF E)), sort.«Sort».gapLessSpecAt E x R l G

/-- `anyLessSpec` is its instance without the premise. -/
theorem sort.«Sort».anyLessSpec_eq_none :
    sort.«Sort».anyLessSpec (GF := GF) (hG := hG) =
      ∀ (E : Type) (x : GoInterfaceOk) (R : List E → IProp GF) (l : List E),
        sort.«Sort».gapLessSpecAt E x R l none := rfl
```

`anyLessSpec`'s callers (the lessor's `Leases` and `Promote`, bbolt's `Tx.write`, ...) are unchanged: it is
the same triple, now stated as `gapLessSpecAt … none`, and `wp_anyLess` is `wp_gapLess` at `none`.

**In English.** `sort.Sort` on at most `2^62` elements leaves a permutation. If moreover each `Less` call
reads a clock twice, at `u ≤ v`, after the bound the sort holds (so the calls' intervals are disjoint and in
`[T0, T1]`), and a true answer means `key a < key b` while a false one means `key b ≤ key a + (v − u)`, then
in the output no element's key exceeds a later element's key by more than `T1 − T0`, where `T0` is the
clock bound at the start and `T1` the one the sort returns (the last call's `v`). The sort itself threads the
clock bound from call to call; that is what makes the intervals disjoint.

**Why the slack is a sum over a chain of calls, not one call's gap.** A misplacement is decided by several
comparisons, each possibly wrong by its own gap. The smallest case is insertion sort (pdqsort uses it below
13 elements) on keys `[2, 1, 0]`: `Less(1, 0)` compares 1 with 2 and answers false with gap 1 (`2 ≤ 1 + 1`);
`Less(2, 1)` compares 0 with 1 and answers false with gap 1. Nothing moves, and the output misorders the
first and last elements by `2 = g₁ + g₂`, twice the largest gap. Chains through pivots and heap paths are
longer: the evidence saw a misorder of 7.4× the largest single gap through the whole sort and 9× in
`heapSort` alone. The bound that holds is the sum of the gaps along a chain of **distinct** calls, which the
disjoint intervals bound by `T1 − T0`; the evidence's ratio misorder/`(T1 − T0)` reaches 1.0000 and never
exceeds it, so `T1 − T0` cannot be lowered either.

## 4. The evidence so far (evidence, not proof)

`examples/lib/sortgap/` (the doc comment in `doc.go` has the details). From `examples/`:
`go test -v ./lib/sortgap/` is the full run (about 95 s); `go test -short ./lib/sortgap/` runs every test
with a hundredth of the seeds (about 2 s).

- It runs Go 1.27.3's real `sort.Sort` with `Less(i, j) = e_i − u < e_j − v` and adversarial pauses, which
  covers the premise (a true answer under the premise is the model's at gap 0, a false one the model's at
  gap `v − u`). Every run checks the permutation and measures `max_{p<q} e_out[p] − e_out[q]` against `T1 − T0`.
- Full run, 2026-12-08: **6,067,196 runs, no violation, misorder/(T1 − T0) at most 1.0000** (reached).
  Sizes 1 to 5000; ten key distributions; random, bursty, targeted, greedy, budgeted, hill-climbing and
  exhaustive single (n ≤ 100) and double (n ≤ 20) lies.
- pdqsort's heap fallback: an instrumented copy of 1.27.3's `zsortinterface.go` steers the adversary into
  bad pivots; each run's gaps are replayed by call index on the real `sort.Sort` (same calls, same output).
  **31,680 runs reach `heapSort`**, 140,505 `breakPatterns`. Every pdqsort helper is exercised.
- The upstream question (`Less` is not a strict weak ordering, against `sort.Interface`'s contract) is
  `nonissues/etcd-lease-promote-sort-clock-less.md` (`blocks-proof: no`: the property is proved,
  `wp_gapLess`).
- Now that the property is proved, the test stays as evidence that the premise models Go's comparator
  (non-vacuity-style: the premise is met by `Remaining()`-style comparisons with real pauses).

## 5. The proof (done; the plan as it was follows)

The design note is `notes/sort-gap-proof.md`. About 3,600 lines, all in `Proof/sort/` but the spec:

- pure: `NearOrder.lean` (the swap lemma `nearW_swapAdj`, `SwapsOn`, the global invariant `undoneW` and
  `nearW_undone_swapAdj`, the helpers' invariants `insInv`, `gpart`, `gpeq`, `pisG`, `pdqsort`'s steps
  `pdq_range`, `pdq_done`, `pdq_split`, `nearW_undone_peq`), `HeapNear.lean` (`heapOn`, `siftDown`, the
  read-out);
- the clock-reading sorter `GapSorter.lean` (`sorterGap`, `sorterGap_any`) and the helpers' specs
  `GapSpecs.lean`;
- proofs: `insertionSortGap`, `partitionGap`, `partitionEqualGap`, `siftDownGap`, `heapSortGap`,
  `partialInsertionSortGap`, `pdqsortGap`, `reverseRangeRange`, `breakPatternsRange`, `SortGapLess`;
- linked in `SortAnyLessLinked.lean`, exported in `Results.lean`.

Where the plan below changed: phase 5's invariant is not a separator at `a − 1` but `pdqsort`'s global one
(every pair outside one unsorted range within `t − T0`; any strictly inverted adjacent swap keeps it), and
phase 6's predecessor is read off that invariant, so `partitionEqual`'s step sums three disjoint stretches of
the clock (`notes/sort-gap-proof.md`).

The plan as written before the proof: the proof track's design note is `notes/sort-gap-proof.md` (branch
`sort-gap-proof/2026-12-08`, `d0812f05e6`). It extends the order-free proofs `Proof/sort/*AnyLess.lean`
(about 1,730 lines). **Estimate: 2,500-4,000 new lines.**

**Accounting.** One running ghost slack `S`: the gaps of all `Less` calls so far, with `S ≤ t − T0` at clock
cursor `t` (`gapStep`), so `S ≤ T1 − T0` at the end. Every invariant is "within the current `S`"; `S` only
grows. The one rule: never chain two stored relations (that would give `2S`). A relation may be chained with
strict facts and with the gaps of calls made after its snapshot `S₀` (`S₀ + g ≤ S`).

**Phases:**

1. **Done: the adjacent-swap lemma** and the slack lemmas, `Proof/sort/NearOrder.lean` on the track's branch
   (pure, imports only Lean's core). `nearW_swapAdj`: swapping a strictly inverted adjacent pair never
   increases the misorder, for any selection of pairs that does not tell the two positions apart. Also
   `insertionSort`'s inner-loop invariant (`insInv_*`) and the slack sums (`gapSum_le`, `gapSum_sublist`,
   `gapStep`).
2. **What carries over unchanged:** `breakPatterns`, `reverseRange`, `choosePivot`, `median`,
   `medianAdjacent`, `order2` (about 400 lines). They only permute within their range; their specs are
   strengthened to "permutes `[a, b)`, the rest unchanged", with a pure lemma that cross relations survive
   such a permutation. Their `Less` calls only add to `S`.
3. **`insertionSort`** (moderate): outer invariant `nearOn f S a i`, inner `insInv`; the Iris proof follows
   `insertionSortAnyLess.lean`'s loop shapes.
4. **`partition`** (moderate): left part strictly below the pivot (true answers), right part within `S`
   above it (false answers). **`heapSort`/`siftDown`** (self-contained, tedious): every descendant within `S`
   below every ancestor, so nothing is chained at read-out; `siftDown`'s sibling choice chains a stored
   relation with a fresh gap (allowed, with a snapshot).
5. **`partialInsertionSort`** (hard): its swaps are of strictly inverted adjacent pairs (the swap lemma
   applies), but its shift-left loop runs to `j ≥ 1`, **crossing below `a`** into the neighbouring range. The
   candidate invariant: the element at `a − 1` is a separator (the last pivot), and the selection of pairs is
   by a ghost block map the crossing updates. Its `true` return also needs `nearOn f S a b`, which the scan's
   adjacent relations alone do not give. Settled on paper before coding.
6. **`partitionEqual` and `pdqsort`'s loop** (hard): the range slack. The loop's invariant over the active
   range: everything to its left within `S` below it, everything to its right within `S` above it, and the
   predecessor `L[a−1]` within a recorded snapshot `S₀` below the range. The `!Less(a−1, pivot)` branch then
   `partitionEqual` give `f x ≤ f pred + g₀ + gᵢ` with `g₀ + gᵢ ≤ S − S₀`. Then `Sort` (`T0`, `T1` from the
   first and last calls). Then `sort.Sort.wp_gapLess` is a theorem, `Spec/sort/SortAnyLess.lean` gets the
   statement of §3, and the lease `Link` passes it for the pile-up floor's open hypothesis.

**If a phase cannot establish its invariant.** First search for a counterexample to that helper with the
evidence's instrumented copy (`pdqcopy_test.go`), aimed at the failing case. If the property is false:
the floor's inequality (§1) is not proved, the nonissue flips to `blocks-proof: yes`, and it becomes an
`issues/` question about upstream's `Promote`: whether a misorder larger than `T1 − T0` brings a lease's
expiry below `s + D + TTL` on real Go (a Go test at upstream `ea8b59433`), for Upamanyu to report. Until
either outcome, the lease results stay conditional on the named open hypothesis on the lease branches; landing
them in that form is Upamanyu's decision (#90 7507205933).

## 6. Generalized: a `true` answer right up to ties (2026-12-08, #90 7515839447)

**Why.** `Promote`'s keys come in two classes (`notes/lease-stage-b.md` §6 point 5, N4). `Remaining()` is
`time.Until(expiry)`, and `Sub`/`Until` (go1.27.3 `time.go:1198-1212, 1237-1243`) use the monotonic readings only when
both times carry one, else the wall clocks. A lease whose expiry kept its reading (class M) answers `e − u` on the
monotonic clock, as in §2. One whose expiry lost it (class N: wall seconds past Go's 2157 window, `addSec`) answers
its wall expiry minus a wall reading below 2125, at least `W ≈ 1.0·10^18` ns, while fix12's TTL cap keeps every
class-M remaining time below `W`. So `Less(M, N)` is always `true`, `Less(N, M)` always `false`, and `Less(N, N)` is
arbitrary: two wall readings, and the wall clock may step. No key satisfies §3's `true → key a < key b` on `N, N`.

**The change** (in place, the ledger's entry of 2026-12-08): `sorterGapSpec`'s `some g` arm says
`r = true → g.key a ≤ g.key b` (was `<`). Nothing else moves: `sortGapStart`, `sortGapOut`, the `none` arm
(`anyLessSpec`) and its callers. The proof carried `<` only into bounds of the form `f x ≤ f y + d` with `d ≥ 0`, which a
non-strict step keeps: the change to `Proof/sort/` is `<` → `≤` on the facts a `true` answer gives (the swap lemma's
inverted pair, `partition`'s and `partitionEqual`'s sides of the pivot, `siftDown`'s child), with no proof step changed.
The strict text is kept as an instance, `sort.«Sort».gapLessStrictSpec` (with the sorter `sorterGapStrictSpec`), from
`gapLessSpec` by `sort.«Sort».gapLessStrictSpec_of` (`sorterGapStrictSpec_gap`: a strict sorter is one).

**The lease's instance.** `key l := e_l` for class M and `key l := K` for class N, one constant above every class-M key
plus the clock's range (`K > e + (T1 − T0)` for every class-M `e`; `2^64` does). Then `Less(N, N)`: `true → K ≤ K`,
`false → K ≤ K + (v − u)`; `Less(M, N) = true`: `e ≤ K`; `Less(N, M) = false`: `e ≤ K + (v − u)`. From the output's
`nearSorted key (T1 − T0)`: the class-M leases are near-sorted within `T1 − T0` as before, and an N before an M would
give `K ≤ e + (T1 − T0)`, so every class-N lease comes after every class-M one. The floor's case 2 (§1) then has `b`,
`p` both in class M (near-order) or `p` in class N (`rem_p ≥ W > rem_b` directly); `b` in N and `p` in M is excluded.
