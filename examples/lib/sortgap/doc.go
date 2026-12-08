// Package sortgap is the Go evidence for the property of sort.Sort that notes/sort-gapless.md
// states (etcd-grove#90): sort.Sort (pdqsort) with a Less that reads a clock, as etcd's
// lease.leasesByExpiry.Less does, leaves its slice near-sorted within the sort's duration.
// lessor.Promote's pile-up loop relies on it.
//
// The property is now proved, over the translation of Go's sort.Sort, with only Lean's axioms:
// sort.«Sort».wp_gapLess : sort.«Sort».gapLessSpec (Proof/sort/SortAnyLessLinked.lean, exported in
// Proof/sort/Results.lean; the spec in Spec/sort/SortAnyLess.lean). These tests stay as evidence
// that the theorem's premise models Go's comparator: Remaining()-style comparisons with real
// pauses meet it, and the bound T1 - T0 is reached, so it cannot be lowered.
//
// The model. Less(i, j) reads the clock at u, then at v >= u, and answers
// (e_i - u) < (e_j - v), that is e_i < e_j - g with g = v - u: a true answer is always
// right, a false one wrong by at most g. An adversary picks each call's pause before u and gap g.
// It covers the theorem's premise (true => key a < key b, false => key b <= key a + (v - u)): a
// true answer is the model's at gap 0, a false one the model's at gap g. The property checked on
// every run: the output is a permutation, and for output positions p < q,
// e[p] <= e[q] + (T1 - T0), T0 the first call's u and T1 the last call's v.
//
// The tests (all in _test.go files):
//   - TestRandomStrategies: sizes 1 to 5000, ten key distributions (all equal, ranges 3 and 10 and
//     n, very wide, TTL [1,10] s with jitter, sorted, reversed, nearly sorted, sawtooth), eight
//     adversaries (none, random, Pareto bursts, one huge pause, targeted at one element, greedy lies
//     on close keys, a budgeted liar, lies at k random calls);
//   - TestExhaustiveLies: every single lie (n <= 100) and every pair of lies (n <= 20);
//   - TestLieSearch: each call lies with probability 0.01 to 1;
//   - TestHillClimb: hill-climbing over lie sets to maximise misorder - sum(gaps);
//   - TestHeapFallback: pdqsort's heapSort fallback. pdqcopy_test.go is Go 1.27.3's
//     sort/zsortinterface.go copied by hand, the helpers renamed with a "c" prefix and
//     instrumented (call counters, a phase name the adversary reads), logic unchanged. An
//     adversary lies on partition calls against the pivot and steers the median toward the maximum,
//     staying honest on the predecessor check; each run's gaps are then replayed by call index on
//     the real sort.Sort, which must make the same calls and give the same output;
//   - TestHeapSortAlone: the copied heapSort alone, random and hill-climbed lies.
//
// The results, Go 1.27.3 (go1.27.3 linux/amd64, 2026-12-08), full run: 6,067,196 runs, no
// violation; misorder / (T1 - T0) at most 1.0000, reached and never exceeded.
//
//	TestRandomStrategies   4,344,000 runs   misorder/max single gap up to 7.37
//	TestHeapSortAlone        738,000 runs   up to 9.0
//	TestHillClimb            396,000 runs
//	TestExhaustiveLies       350,796 runs
//	TestHeapFallback         198,000 runs   31,680 reach heapSort, 140,505 breakPatterns
//	TestLieSearch             40,400 runs
//
// Every pdqsort helper is covered: partition, partitionEqual, partialInsertionSort, breakPatterns,
// choosePivot and insertionSort by the plain adversaries, heapSort and siftDown by the fallback
// tests. The misorder reaches 9x the largest single gap: the slack is the sum of a chain of calls'
// gaps, which T1 - T0 bounds.
//
// Running it, from examples/: `go test ./lib/sortgap/` is the full run (about 95 s on one core,
// the counts above; -v prints them); `go test -short ./lib/sortgap/` runs every test with a
// hundredth of the seeds (about 2 s; it still reaches heapSort).
package sortgap
