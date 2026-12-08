package sortgap

import (
	"fmt"
	"math"
	"math/rand"
	"testing"
)

// heapSort in isolation (the copy, whose logic the replay test checks against
// sort.Sort): does heapSort alone keep misorder <= sum of its gaps?
func TestHeapSortAlone(t *testing.T) {
	var st stats
	best := int64(math.MinInt64)
	for _, n := range []int{2, 3, 4, 5, 7, 8, 13, 16, 31, 64, 100, 257, 1000} {
		for _, kg := range keyGens {
			for seed := 0; seed < scaled(300); seed++ {
				r := rand.New(rand.NewSource(int64(seed*13 + n)))
				keys := kg.gen(r, n)
				p := []float64{0.02, 0.1, 0.3, 0.7, 1}[seed%5]
				d := spread(keys) / int64(1+r.Intn(n))
				lieSet := map[int]bool{}
				eval := func(mode int) result {
					s := &sim{a: make([]elem, n), first: true, clock: 1000}
					for i, k := range keys {
						s.a[i] = elem{k, i}
					}
					rr := rand.New(rand.NewSource(int64(seed)))
					s.adv = func(call int, ei, ej int64, _, _ int) (int64, int64) {
						if ej <= ei {
							return 0, 0
						}
						lie := false
						switch mode {
						case 0:
							lie = rr.Float64() < p
						case 1:
							lie = ej-ei <= d
						case 2:
							lie = lieSet[call]
						}
						if lie {
							return 0, ej - ei
						}
						return 0, 0
					}
					cHeapSort(s, 0, n)
					return measure(s, keys)
				}
				for mode := 0; mode < 2; mode++ {
					st.add(eval(mode), fmt.Sprintf("heap n=%d keys=%s seed=%d mode=%d", n, kg.name, seed, mode))
				}
				if n <= 100 && seed%10 == 0 { // hill climb lie sets
					cur := eval(2)
					curSet := map[int]bool{}
					for it := 0; it < 200; it++ {
						lieSet = map[int]bool{}
						for k := range curSet {
							lieSet[k] = true
						}
						for m := 0; m < 1+r.Intn(3); m++ {
							k := r.Intn(cur.calls + 1)
							lieSet[k] = !lieSet[k]
						}
						res := eval(2)
						st.add(res, fmt.Sprintf("heap-hill n=%d keys=%s seed=%d lies=%v", n, kg.name, seed, lieSet))
						if res.misorder-res.gapSum >= cur.misorder-cur.gapSum {
							cur, curSet = res, lieSet
						}
					}
					best = max(best, cur.misorder-cur.gapSum)
				}
			}
		}
	}
	t.Logf("heap hill climb: best misorder - sum(gaps) = %d", best)
	report(t, "heapSort alone", &st)
}

func measure(s *sim, keys []int64) result {
	seen := make([]bool, len(keys))
	for _, e := range s.a {
		if seen[e.id] || keys[e.id] != e.key {
			panic("not a permutation")
		}
		seen[e.id] = true
	}
	var mis int64
	pm := int64(math.MinInt64)
	for q, e := range s.a {
		if q > 0 && pm-e.key > mis {
			mis = pm - e.key
		}
		pm = max(pm, e.key)
	}
	span := s.t1 - s.t0
	if s.calls == 0 {
		span = 0
	}
	return result{len(keys), mis, span, s.gapSum, s.gapMax, s.calls}
}
