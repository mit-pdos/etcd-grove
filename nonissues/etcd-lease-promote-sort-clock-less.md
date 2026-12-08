---
upstream: none
checked: 2026-12-08
links: []
blocks-proof: no
---

# lease: `Promote` sorts leases with a `Less` that reads the clock, breaking `sort.Interface`'s contract

When a newly promoted lessor holds at least `leaseRevokeRate` (1000) leases, `Promote` sorts them by
`Remaining()` to spread their expiries (`server/lease/lessor.go:500-501` at etcd-io/etcd@ea8b59433). The
sort's `Less` (`lease.go:134`, `le[i].Remaining() < le[j].Remaining()`) reads the clock separately for each
side, so two calls can disagree about the same pair. That is not the transitive ordering `sort.Interface`
documents ("Less must describe a transitive ordering"). A goroutine pause inside the sort can leave
leases out of order by up to the pause's length.

**Why not an issue:** found by code reading, with no test. Whatever the sort's order, the pile-up loop
never sets a lease's expiry below the one the first loop gave it, as long as the sort is misordered by
at most its own duration (the argument under Notes). Pauses shorter than that only make the spreading
less even, which is not a guarantee etcd makes.

## Proof

no: the property holds. But the proof needs (b), not (a). (a) is a bound from the workload that keeps
the pile-up branch unreachable, and it does not exist: the lease-timing workload can hold 1000 leases
or more. (b) is a spec of `sort.Sort` for a comparator that is exact except within each call's
clock-read gap, giving output misordered by at most the sort's duration. `sort.Sort.anyLessSpec`
(`Spec/sort/SortAnyLess.lean`) gives only a permutation, too weak for the expiry floor at the fork's
`lessor.go:568`. The ledger's 2026-12-08 entry (item 1, revision 3) has the argument and the draft
spec. (b) is now proved: `sort.«Sort».wp_gapLess : sort.«Sort».gapLessSpec`
(`Proof/sort/SortAnyLessLinked.lean`, exported in `Proof/sort/Results.lean`; the spec in
`Spec/sort/SortAnyLess.lean`, `anyLessSpec` its `none` instance), with only Lean's axioms
(`notes/sort-gapless.md`).

## Notes

- **What the comparator gives.** Let `Less(i, j)` read `Remaining()` of i at `u`, then of j at `v ≥ u`,
  with expiries `e_i` and `e_j`.
  - When it answers true, `e_i < e_j`, exactly.
  - When it answers false, it can be wrong only if `e_j − e_i ≤ v − u`, the call's read gap.
  - The calls run one after another inside the sort, so their gaps are disjoint and sum to at most the
    sort's duration `T1 − T0`.
- **The floor.** A lease refreshed in the pile-up loop gets `t + delay + extend + ttl`. That is at least
  `s + extend + ttl`, with `s` the time `Promote` took the lock (before the sort), whenever every
  misorder is below `1/target + (T1 − T0)`. Here `target` is `targetExpiresPerSecond` (750 at the
  default rate, `lessor.go:508`).
- **Whether a Go test could show more.** A test can show a misorder, by pausing inside `Less` with 1000
  or more leases. It cannot break an expiry unless pdqsort's misorder exceeds the sort's duration. That
  is what (b) excludes, now proved (`wp_gapLess`); the same test, over many seeds and sizes
  (`examples/lib/sortgap`), stays as evidence that (b)'s premise models Go's comparator. The contract
  point stays true of upstream's code, so this stays here.
- The same code is in our lease-timing fork (`lessor.go:521-573` at `upamanyus/etcd`@`84bbc6b`, with
  `LeasePromoteExtension` in place of `extend`).
