# `sort.Sort` near-sorted under a clock-reading `Less`: the proof track (#90)

Opened 2026-12-08 (branch `sort-gap-proof/2026-12-08`), by coordinator-E's rulings on #90
(7506927603 point 5; evidence and per-helper analysis 7506884395). **No interim axiom**: Upamanyu wants
the property proved (#90 7507124252); this proof gates the lease proof's pile-up floor. The spec it
proves is drafted in `notes/sort-gapless.md` on `lease-sortax/2026-12-08` (`gapLessSpec`, an optional
clock `Option (sort.GapLess GF E)`, `none` = `anyLessSpec`), pending Upamanyu's approval.

**The target.** For output positions `p < q`, `key out[p] ≤ key out[q] + (T1 − T0)`. Premise: each
`Less` reads the clock at `t ≤ u ≤ v` (from the cursor `t`); `true` implies `key a < key b`, `false`
implies `key b ≤ key a + (v − u)`.

**Estimate: 2,500-4,000 new lines**; done so far about 1,500 (pure 900, Iris 600).

## The accounting (decided)

The clock is the slack cursor: every invariant holds "within `t − T`", `t` the clock now, `T` a base
(`T0` for the whole sort; a helper's own start `t0` in its local spec). `sorterGap`'s `Less` from
cursor `t` ends at `v ≥ t` and a `false` answer is wrong by at most `v − t` (`wp_gap_Less`), so a
relation stored within `t − T` chained with the gaps of later calls stays within `t' − T`. The one
rule: never chain two stored relations; chain one stored relation with strict facts and later gaps.

## The global invariant (decided 2026-12-08; the paper design of `partialInsertionSort`)

`nearW key (undoneW U) (t − T0) L`, `U` the list of position ranges not yet sorted (pairwise disjoint,
`UDisjoint`): **every pair of positions except those inside one unsorted range is within the slack.**
Sorted ranges, pivots and everything across range boundaries are constrained; an unsorted range's
internal pairs are not.

**`nearW_undone_swapAdj` (proved, `NearOrder.lean`)**: any swap of a strictly inverted adjacent
pair keeps it, wherever it is: inside a range (the plain swap lemma; disjointness makes the selection
blind to `k`/`k+1`), across a range boundary or in the sorted part (direct: with `z` at `k+1` below
`w` at `k`, every pair through `k` or `k+1` follows from an old pair through the other position, one
stored relation and the strict `z < w`).

So `partialInsertionSort`'s crossing below `a` needs no separator or block-map argument: its swaps
are all of strictly inverted adjacent pairs (`Swap(i, i-1)` after `Less(i, i-1)` true; the shift
loops swap only after `true`), so the global invariant survives them, including the crossing. Its
other obligations:

- **Its spec is global** (the only helper whose is): pre `nearW key (undoneW (U ++ [(a, b)])) (t0 −
  T0) l`, `UDisjoint`; post `SwapsOn 0 b l l'` (it never touches `[b, n)`), the same invariant at
  `t1`, and, if it returns `true`, also `nearOn key (t1 − T0) a b l'` (so `[a, b)` leaves `U`).
- **The scan** `for i < b && !Less(i, i-1) { i++ }`: invariant `nearOn key (t − T0) a i L`; a `false`
  answer extends it by one (`L[i-1] ≤ L[i] + g`, the stored prefix chained with one fresh gap: the
  `insInv_stop` step). `i == b` returns `true` with `nearOn … a b`.
- **The swap and the left shift** (`Swap(i, i-1)`, then `for j := i-1; j >= 1 && Less(j, j-1)`): the
  smaller element `s` is inserted into `[a, i-1]` with `insInv` (from `insInv_init` on the prefix
  `[a, i-1)`), as `insertionSort`'s inner loop. If it stops at `j ≥ a`: `insInv_stop` gives `nearOn
  [a, i)`. If it crosses (`Less(a, a-1)` true): the element `w0` from `a-1` enters at `a`; the pairs
  `(a, q)`, `q ∈ (a, i)`, hold by the old global pairs `(a-1, q)` (across the range boundary); the
  prefix is `nearOn [a, i)` again; the swaps below `a` keep the global invariant
  (`nearW_undone_swapAdj`) and touch no position of `[a, i)`.
- The greater element `g'` at `i` is within the slack above `[a, i)` (it was the prefix's last, or
  `w0` across the boundary, or above `s` strictly): `nearOn [a, i+1)`; the right shift (`for j :=
  i+1; j < b && Less(j, j-1)`) then only touches `[i, b)`, keeping `nearOn [a, i)`, which is the
  scan's invariant at the next round (the scan restarts at the same `i`).
- `return false` (after 5 rounds, or `b − a < 50`): the global invariant, `[a, b)` still in `U`.

**`pdqsort`'s loop**, from this invariant (to write): pre `nearW (undoneW (U ++ [(a, b)])) (t0 −
T0)`, post `nearW (undoneW U) (t1 − T0)` and `SwapsOn 0 b` (crossings go left only; `[b, n)` is
untouched). Its local helpers compose through two lemmas still to prove: (i) a `SwapsOn a b`
permutation keeps the global invariant when `[a, b) ∈ U` (every pair with one end in the range is
selected, and `SwapsOn.nearW_cross` applies; disjointness makes the range's positions alike); (ii)
the local post of `insertionSort`/`heapSort` (`nearOn`) removes `[a, b)` from `U`; `partition`'s
(`gapSpec`: pivot `P` at `mid`, `[a, mid)` strictly below, `(mid, b)` within the slack above)
replaces `[a, b)` by `[a, mid)` and `[mid+1, b)`.

**`partitionEqual`** (the "range slack"): `!Less(a-1, pivot)` gives `P ≤ pred + g0`; the global
invariant at the iteration's start gives `pred ≤ y + (t_h − T0)` for `y ∈ [a, b)` (`a − 1` is outside
the range: a selected pair); `partitionEqual`'s left part has `x ≤ P + gₓ` (its `false` answers),
its right part `P < y` (`true`). So inside `[a, mid)`: `x ≤ y + (t_h − T0) + g0 + gₓ ≤ y + (t − T0)`
(one stored relation, then gaps of later calls): `[a, mid)` leaves `U` sorted; across `mid`:
`x ≤ P + gₓ < y + gₓ`. Its local spec: post `∀ q ∈ [a, mid), key ≤ key P + (t1 − t0)` and `∀ q ∈
[mid, b), key P < key`, with `P = l[pivot]`.

**`Sort`**: `pdqsort(0, n)` from `U = [(0, n)]` to `U = []`, which is `nearSorted key (T1 − T0)`.

No invariant failed; no counterexample is suggested (the evidence: misorder/(T1 − T0) ≤ 1.0000 over
6.1M runs).

## Done (2026-12-08)

Pure, `Proof/sort/NearOrder.lean` and `Proof/sort/HeapNear.lean` (namespace `sortGap`):
- `nearW`/`nearOn`/`nearSorted`, the swap lemma `nearW_swapAdj` and instances, `swapAdj_perm`;
  `nearW_undone_swapAdj` (above).
- `SwapsOn a b l l'` (swaps inside `[a, b)`, the sorter's form): `trans`, `mono`, `perm`, `length`,
  `outside`, `mem`, `forall`, `nearW_cross`.
- `insertionSort`: `insInv`, `insInv_init`/`_swap`/`_stop`/`_mono`; `partition`: `gpart`,
  `gpart_adv_i`/`_adv_j`/`_swap`/`_finish`/`_mono`; heaps: `Desc`, `heapOn` (ancestor-descendant
  pairs), `sift_leaf`/`sift_stop`/`sift_swap`, `heapOn_leaves`/`_lower`, read-out `extState_*`.
- Slack: `gapSum_le`, `gapSum_sublist`, `gapStep`.

Iris (`Proof/sort/`, the specs in `GapSpecs.lean`, defs tier, to move to `Spec/sort/` when the whole
proof lands; `Spec/sort/` unchanged):
- `GapSorter.lean`: `sorterGap x R clk key` (the draft's `some g` arm), `wp_gap_Len/Less/Swap`,
  `sorterGap_any` (it is a `sorterAnySpec` sorter with `withClk R clk t0`: the order-free proofs
  apply).
- `reverseRange.rangeSpec`, `breakPatterns.rangeSpec` (`*Range.lean`): they permute `[a, b)`.
- `insertionSort.gapSpec` (`insertionSortGap.lean`), `partition.gapSpec` (`partitionGap.lean`),
  `siftDown.gapSpec` (with a base `T`: heap within `t − T` but for the root, `siftDownGap.lean`),
  `heapSort.gapSpec` (`heapSortGap.lean`): proved.

## Next, in order

Design approved by coordinator-E (2026-12-08). Done since: the composition lemmas
(`NearOrder.lean`: `nearW_undone_swapsOn` (i), `nearW_undone_done` and `nearW_undone_split` (ii),
`nearW_undone_mono`; `U`'s ranges consed at the front), `partitionEqual.gapSpec`
(`partitionEqualGap.lean`, with `gpeq`), and the pivot helpers: `choosePivot`, `median`,
`medianAdjacent`, `order2`'s `anyLessSpec`s return `R l` unchanged, so they are used as they are
through `sorterGap_any` (`withClk R clk t`: the clock comes back at some `t' ≥ t`).

4. `partialInsertionSort` with the global spec (design above; approved): pure lemmas first (the
   crossing step: after `Swap(a, a-1)` with the prefix's insertion at `a`, `nearOn [a, i)` from the
   global pairs `(a-1, q)`), then the Iris proof from `partialInsertionSortAnyLess.lean`.
5. `pdqsort`'s loop (Löb induction as `pdqsortAnyLess.lean`, `anyHide` for the hypothesis), then
   `Sort`, then the generalized spec in `Spec/sort/SortAnyLess.lean` (`notes/sort-gapless.md` §3),
   `none` through `sorterGap_any`-free `anyLessSpec`.

## Handoff

Build: `vmlake build Proof.sort.partitionEqualGap Proof.sort.heapSortGap Proof.sort.partitionGap Proof.sort.insertionSortGap
Proof.sort.reverseRangeRange Proof.sort.breakPatternsRange` (green at the last commit). Pure files
check standalone (`lean Proof/sort/NearOrder.lean`); the Iris ones with `etc/lean-check.py` after
`vmlake --fetch build` of the `*AnyLess` modules (PATH needs `~/.elan/bin`). Notes from the proofs:
in a `macro`, `$$ [$Hs …]` is an antiquotation: frame `Hs` in the side goal (`· iframe; iexact Hs`);
`false = true → …` closes by `fun h => by simp at h`; a loop's `Hif` may come as `#(decide P) =
#true`: `simp at Hif` gives `P`; `lean-check` reports a spurious `(kernel) application type
mismatch` on omega's auxiliary proofs (STATUS, "`etc/lean-check.py`: a spurious kernel error"): the
VM build is the check.
