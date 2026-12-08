package sortgap

import (
	"fmt"
	"math/rand"
	"sort"
	"testing"
)

// runCopyThenReal runs the instrumented copy with a phase-aware adversary,
// records each call's gap, replays the gaps (by call index) on the real
// sort.Sort over the same keys, and checks both make the same calls and give
// the same order. The returned result is the real sort.Sort's.
func runCopyThenReal(t *testing.T, keys []int64, adv func(ph string, call int, ei, ej int64) int64) (result, map[string]int) {
	var log []int64
	s := &sim{a: make([]elem, len(keys)), first: true, clock: 1000}
	for i, k := range keys {
		s.a[i] = elem{k, i}
	}
	s.adv = func(call int, ei, ej int64, _, _ int) (int64, int64) {
		g := adv(phase, call, ei, ej)
		log = append(log, g)
		return 0, g
	}
	cSort(s)
	counts := map[string]int{}
	for k, v := range cnt {
		counts[k] = v
	}
	copyOut := append([]elem(nil), s.a...)
	replay := func(call int, _, _ int64, _, _ int) (int64, int64) {
		if call >= len(log) {
			t.Fatalf("real sort made more calls than the copy")
		}
		return 0, log[call]
	}
	res := run(keys, replay)
	if res.calls != len(log) {
		t.Fatalf("call counts differ: copy %d real %d", len(log), res.calls)
	}
	s2 := &sim{a: make([]elem, len(keys)), first: true, clock: 1000, adv: replay}
	for i, k := range keys {
		s2.a[i] = elem{k, i}
	}
	sort.Sort(s2)
	for i := range copyOut {
		if copyOut[i] != s2.a[i] {
			t.Fatalf("copy and sort.Sort outputs differ at %d", i)
		}
	}
	return res, counts
}

func TestHeapFallback(t *testing.T) {
	var all, heap stats
	heapRuns, breakRuns := 0, 0
	byN := map[int]int{}
	for _, n := range []int{13, 17, 20, 25, 31, 32, 40, 49, 50, 64, 100, 200, 500, 1000, 2000, 5000} {
		seeds := scaled(1500)
		if n >= 1000 {
			seeds = scaled(100)
		}
		for _, kg := range keyGens {
			for seed := 0; seed < seeds; seed++ {
				r := rand.New(rand.NewSource(int64(seed*977 + n)))
				keys := kg.gen(r, n)
				pPart := []float64{1, 1, 0.98, 0.9}[seed%4]
				qPiv := []float64{0, 0.5, 1}[seed%3]
				pOther := []float64{0, 0, 0.1}[(seed/3)%3]
				pHeap := []float64{0, 0.3, 1}[(seed/9)%3] // lies inside heapSort/siftDown
				adv := func(ph string, call int, ei, ej int64) int64 {
					if ej <= ei {
						return 0 // no lie possible; honest
					}
					var p float64
					switch ph {
					case "partition":
						p = pPart // everything looks >= pivot: maximally unbalanced
					case "choosePivot":
						p = qPiv // push the median towards the max
					case "heapSort":
						p = pHeap
					case "predCheck":
						p = 0 // keep the predecessor check honest (avoid partitionEqual)
					default:
						p = pOther
					}
					if r.Float64() < p {
						return ej - ei
					}
					return 0
				}
				res, counts := runCopyThenReal(t, keys, adv)
				desc := fmt.Sprintf("n=%d keys=%s seed=%d pPart=%v qPiv=%v pOther=%v pHeap=%v counts=%v", n, kg.name, seed, pPart, qPiv, pOther, pHeap, counts)
				all.add(res, desc)
				if counts["breakPatterns"] > 0 {
					breakRuns++
				}
				if counts["heapSort"] > 0 {
					heapRuns++
					byN[n]++
					heap.add(res, desc)
				}
			}
		}
	}
	t.Logf("runs reaching breakPatterns: %d, heapSort: %d (by n: %v)", breakRuns, heapRuns, byN)
	report(t, "heap-forcing adversaries, all runs", &all)
	report(t, "heap-forcing adversaries, runs that reached heapSort", &heap)
	if heapRuns == 0 {
		t.Errorf("heapSort never reached")
	}
}
