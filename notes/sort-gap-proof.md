# `sort.Sort` near-sorted under a clock-reading `Less`: the proof track (#90)

Opened 2026-12-08 (branch `sort-gap-proof/2026-12-08`), by coordinator-E's ruling on #90
(comment 7506927603, point 5; the evidence and per-helper analysis: 7506884395). The lease proof
lands first on an interim named axiom stating the generalized `sort.Sort` spec (branch
`lease-sortax/2026-12-08`); this track proves that statement, then the axiom goes and the callers
move to the one spec. It does not gate the lease landing.

**The target.** One `sort.Sort` spec: a permutation and, when `Less` meets the gap premise,
near-sorted: for output positions `p < q`, `f out[p] ≤ f out[q] + (T1 − T0)`. The premise: each
`Less` call reads a clock at `u ≤ v`; a `true` answer implies `f a < f b`, a `false` one
`f b ≤ f a + (v − u)`; the calls are disjoint within `[T0, T1]`. `anyLessSpec` is its instance with
no premise used.

**Estimate: 2,500-4,000 new lines** over the order-free proofs (`Proof/sort/*AnyLess.lean`,
about 1,730 lines).

## Done (2026-12-08)

`Proof/sort/NearOrder.lean` (defs tier, pure, imports only Lean's core; namespace
`Perennial.EtcdGrove.sortGap`):

- `nearW f W d l`: the pairs `p < q` that `W` selects hold `f l[p] ≤ f l[q] + d`; `nearOn f d a b`
  (pairs in `[a, b)`), `nearSorted f d` (all pairs: the misorder is `≤ d`). Stating results "for
  every `d`" is the misorder-does-not-increase form; no `max` is defined. Monotonicity
  (`nearW_mono`, `nearOn_mono`), `nearSorted_nearOn`, `nearOn_nearSorted`, `nearOn_short`.
- `IsSwapAdj l l' k x y`: `l'` is `l` with positions `k`, `k+1` (holding `x`, `y`) exchanged;
  `isSwapAdj_set` (`(l.set k y).set (k+1) x`), `isSwapAdj_set'` (`(l.set (k+1) x).set k y`, the
  sorter's `Swap(k+1, k)` as `sorterAnySpec` states it), `swapAdj_perm`.
- **The swap lemma** `nearW_swapAdj`: with `f y < f x`, `nearW f W d l → nearW f W d l'` for every
  `W` that does not tell `k` from `k+1` seen from a third position (`∀ p < k, W p k ↔ W p (k+1)`,
  `∀ q > k+1, W k q ↔ W (k+1) q`). Instances: `nearSorted_swapAdj` (whole list), `nearOn_swapAdj`
  (any range containing both positions), `nearW_cross_swapAdj` (the pairs `p < a ≤ q < b`, for a
  swap inside `[a, b)` or wholly below `a`).
- `insertionSort`'s inner loop: `insInv f D a i j L` (pairs of `[a, i]` not involving `j` within
  `D`; the inserted element, at `j`, within `D` of everything after it), `insInv_init` (from
  `nearOn f D a i`), `insInv_swap` (a `true` answer, `0 ≤ D`: no slack spent), `insInv_stop` (at
  `j = a`, or a `false` answer with gap `g`: `nearOn f (D + g) a (i+1)`).
- Slack: `gapChain T0 T1 cs` (`T0 ≤ u₁ ≤ v₁ ≤ u₂ ≤ … ≤ vₙ ≤ T1`), `gapSum`, `gapSum_le`
  (`gapSum cs ≤ T1 − T0`), `gapSum_nonneg`, `gapChain_mem_le`, `gapSum_sublist` (a chain of
  distinct calls spends at most all the calls' gaps), `gapStep` (the cursor form: `S ≤ t − T0`,
  a call at `t ≤ u ≤ v` keeps `S + (v − u) ≤ v − T0`).

## The accounting scheme (the design decision)

Use **one running slack**, not per-chain sums: a ghost `S` = the gaps of all `Less` calls so far
(the cursor form `gapStep`: `S ≤ t − T0` at clock cursor `t`, so at the end `S ≤ T1 − T0`). Every
invariant states its relations within the *current* `S`; they survive calls since `nearW` is
monotone in `d` and `S` only grows. The one rule a proof must keep: **never chain two stored
relations** (`f x ≤ f y + S` and `f y ≤ f z + S` give `2S`). A derivation may chain one stored
relation (within the slack `S₀` at the time) with strict facts (`true` answers) and with gaps of
calls made **after** `S₀` was read (`S₀ + g₁ + g₂ ≤ S_now`). Where a proof needs that, the
invariant records the snapshot `S₀` beside the relation (the "range slack" below). The evidence's
"misorder up to 9× the largest single gap" is this: the bound is the sum along a chain of distinct
calls, and every such sum is `≤ S` (`gapSum_sublist`).

The spec's ghost vocabulary is the other agent's (branch `lease-sortax/2026-12-08`); adapt
`gapStep`/`gapChain` to it (the calls' `(u, v)` as a ghost list, or a cursor and `S`).

## The invariants, per helper

`f` the key, `L` the sorter's list, `S` the running slack.

- **Order-free helpers** (`breakPatterns`, `reverseRange`, `choosePivot`, `median*`, `order2`;
  ~400 lines, unchanged): they only permute within `[a, b)` and leave the rest unchanged. Needed:
  their specs must say so (today: `l.Perm l'` globally, too weak for cross relations), and a pure
  lemma that a relation "every element of `X` against every element of `[a, b)`" survives a
  permutation of `[a, b)` that keeps the rest. Their `Less` calls only add to `S`.
- **`insertionSort`** (moderate; pure part done): outer invariant `nearOn f S a i L`, the range
  permuted within itself; inner `insInv` (above). A `false` answer's gap is added once per outer
  step. Next to do: the Iris proof over the translated code, from `insertionSortAnyLess.lean`
  (the loop shapes are the same: add `nearOn`/`insInv` and the ghost `S` to `HI1`/`HI2`).
- **`partition`** (moderate): after `Swap(a, pivot)`, pivot `P` at `a`; invariant over
  `i`, `j`: elements in `[a+1, i)` strictly below `P` (`true` answers of `Less(i, a)`), elements in
  `(j, b)` with `f P ≤ f x + S` (`false` answers of `Less(j, a)`, or swapped in from the `i` side
  after `Less(i, a)` answered `false`). Post at `mid`: `[a, mid)` strictly below `L[mid] = P`, `P`
  within `S` below every element of `(mid, b)`; so left vs right within `S` (one strict link, one
  stored: allowed). Note the first scan's exit `i > j` path and the final `Swap(j, a)`.
- **`partitionEqual` and `pdqsort`'s range slack** (hard): `pdqsort`'s loop invariant over the
  active range `[a, b)` of the enclosing call `[a₀, b₀)`: everything in `[a₀, a)` is within `S`
  below everything in `[a, b)`, and `[a, b)` below `[b, b₀)`; the parts already finished are
  `nearOn` within `S`; and, when `a > 0`, the predecessor `pred = L[a-1]` holds
  `f pred ≤ f y + S₀` for every `y ∈ [a, b)` with a recorded snapshot `S₀`. The branch
  `!Less(a-1, pivot)` (`f P ≤ f pred + g₀`) then `partitionEqual`: its left part `[a, mid)` has
  `!Less(a, i)` (`f x ≤ f P + gᵢ`), so `f x ≤ f pred + g₀ + gᵢ` with `g₀ + gᵢ ≤ S − S₀` (calls after
  the snapshot): within `[a, mid)`, `f x ≤ f pred + (S − S₀) ≤ f y + S`. This is why the
  snapshot is needed (it is the evidence's "range slack and the predecessor check"). Its right
  part has `Less(a, j)` true: strictly above `P`, so left vs right within one gap. The recursive
  call's pre/post: the same invariant on the sub-range, the pivot `mid` between; the outer `a`/`b`
  update re-establishes the predecessor relation from the partition's post (the pivot at `mid` is
  `pred` for `[mid+1, b)`, with `S₀ := S` at the end of `partition`).
- **`partialInsertionSort`** (hard): its swaps are of strictly inverted adjacent pairs (`Swap(i,
  i-1)` after `Less(i, i-1)` answered `true`; the shift loops swap only after `true`), so the swap
  lemma applies to any selection `W` it satisfies; the `false`-answer scans (`!Less(i, i-1)`, the
  loops' `break`) give adjacent relations within one gap. The difficulty: the shift-left loop runs
  `j >= 1`, **crossing below `a`** into the neighbouring range, and `nearW_swapAdj` needs `W` blind
  to the `k`/`k+1` distinction, which a range boundary at `a` breaks (`k = a-1`). Candidate (to
  check first): what lies at `a-1` is a "separator" (the last pivot: `≥` everything left of it
  within `S`, `≤` everything right of it within `S`, both from `partition`'s strict/one-gap
  facts); an element crossing it is strictly below it. A crossing swap keeps the separator
  property for the separator (now at `a`) and the crossing element carries the cross relation it
  had as a member of `[a, b)`; a second crossing (past `a-2`) needs the prefix `[a₀', a-1)` to be
  relatable to `[a, b)`, which it is by the block order. Write the invariant as one `nearW` with
  `W p q := p < q ∧ (block p < block q)` for a ghost block map that the crossing updates, and
  prove the update lemma beside `nearW_swapAdj`. If that fails, fall back to the global form:
  every swap anywhere is of a strictly inverted pair, so the whole-list measure restricted to
  "cross-block pairs and pairs inside finished blocks" never increases, with blocks merged as
  the crossing proceeds. The partialInsertionSort `true` return also needs `nearOn f S a b`: the
  scan reached `b` with every adjacent pair within one gap, which is **not** enough by itself
  (adjacent gaps chain): the scan's relations must be combined with the prior shifts' (the
  evidence's measured tightness 1.0000 says the bound holds; the proof has to find the chain).
  Settle this helper's invariant on paper before coding it.
- **`heapSort`/`siftDown`** (self-contained, tedious): heap invariant on `[first, first+hi)`:
  every descendant within `S` below every ancestor (ancestor-descendant pairs, not parent-child
  only, so nothing is chained at read-out). `siftDown`'s `Less(child, child+1)` choice
  (`false`: sibling within one gap below the chosen child) chains the sibling subtree's stored
  relation with that fresh gap (`S₀ + g ≤ S`: allowed, record `S₀`); `!Less(root, child)` stops
  with the root within one fresh gap. Read-out: each `Swap(first, first+i)` moves the root,
  within `S` above everything left in the heap, to the end, so the sorted suffix is near-sorted
  and above the heap within `S`.
- **`pdqsort`'s top** and **`Sort`**: `limit` cases (`insertionSort` at length ≤ 12, `heapSort`
  at `limit == 0`) each give `nearOn` of the range; `Sort` calls `pdqsort(0, n, bits.Len(n))`,
  with `T0`/`T1` the first/last call's clock bounds.

## Order of the work

1. (done) the swap lemma, `insInv`, the slack lemmas.
2. A pure lemma: a range permutation keeping the rest preserves cross relations; strengthen the
   order-free helpers' specs to "permutes within `[a, b)`, rest unchanged" (their proofs already
   go through `Swap` only inside the range).
3. `insertionSort` over the translated code (template `insertionSortAnyLess.lean`), once the
   spec's ghost vocabulary is fixed (branch `lease-sortax/2026-12-08`).
4. `partition`, then `heapSort`/`siftDown`.
5. Settle `partialInsertionSort`'s invariant on paper, then prove it.
6. `partitionEqual` and `pdqsort`'s loop with the range slack, then `Sort`; replace the interim
   axiom by the proof (same statement), move the callers to the one spec, delete the axiom from
   the baselines (`etc/tcb-report.py --check --update`, the lease collection).

## Handoff

Pick up at step 2 (or 3 if the spec branch has landed). `NearOrder.lean` checks standalone with
`lean Proof/sort/NearOrder.lean` (no Lake packages needed).
