package sortgap

import (
	"fmt"
	"math"
	"math/rand"
	"sort"
	"testing"
)

type elem struct {
	key int64
	id  int
}

// adversary chooses, for the call-th Less call on keys (ei, ej), the clock
// advance before the first read (pre) and between the two reads (gap).
type adversary func(call int, ei, ej int64, ii, ij int) (pre, gap int64)

type sim struct {
	a      []elem
	clock  int64
	t0, t1 int64
	first  bool
	calls  int
	gapSum int64
	gapMax int64
	adv    adversary
}

func (s *sim) Len() int      { return len(s.a) }
func (s *sim) Swap(i, j int) { s.a[i], s.a[j] = s.a[j], s.a[i] }
func (s *sim) Less(i, j int) bool {
	pre, gap := s.adv(s.calls, s.a[i].key, s.a[j].key, s.a[i].id, s.a[j].id)
	s.calls++
	if pre < 0 || gap < 0 {
		panic("negative advance")
	}
	s.clock += pre
	u := s.clock
	if s.first {
		s.t0, s.first = u, false
	}
	ri := s.a[i].key - u
	s.clock += gap
	v := s.clock
	rj := s.a[j].key - v
	s.t1 = v
	s.gapSum += gap
	if gap > s.gapMax {
		s.gapMax = gap
	}
	return ri < rj
}

type result struct {
	n                      int
	misorder, span, gapSum int64
	gapMax                 int64
	calls                  int
}

func run(keys []int64, adv adversary) result {
	s := &sim{a: make([]elem, len(keys)), first: true, adv: adv, clock: 1000}
	for i, k := range keys {
		s.a[i] = elem{k, i}
	}
	sort.Sort(s)
	// permutation check
	seen := make([]bool, len(keys))
	for _, e := range s.a {
		if seen[e.id] || keys[e.id] != e.key {
			panic("not a permutation")
		}
		seen[e.id] = true
	}
	// misorder = max over p < q of e[p] - e[q]
	var mis int64
	pm := int64(math.MinInt64)
	for q, e := range s.a {
		if q > 0 && pm-e.key > mis {
			mis = pm - e.key
		}
		if e.key > pm {
			pm = e.key
		}
	}
	span := s.t1 - s.t0
	if s.calls == 0 {
		span = 0
	}
	return result{len(keys), mis, span, s.gapSum, s.gapMax, s.calls}
}

// ---------- key distributions ----------

type keyGen struct {
	name string
	gen  func(r *rand.Rand, n int) []int64
}

var keyGens = []keyGen{
	{"equal", func(r *rand.Rand, n int) []int64 {
		k := make([]int64, n)
		for i := range k {
			k[i] = 5_000_000
		}
		return k
	}},
	{"small-range-3", func(r *rand.Rand, n int) []int64 { return uni(r, n, 3) }},
	{"small-range-10", func(r *rand.Rand, n int) []int64 { return uni(r, n, 10) }},
	{"range-n", func(r *rand.Rand, n int) []int64 { return uni(r, n, int64(n)) }},
	{"wide", func(r *rand.Rand, n int) []int64 { return uni(r, n, 1<<40) }},
	{"ttl1-10+jitter", func(r *rand.Rand, n int) []int64 {
		k := make([]int64, n)
		for i := range k {
			k[i] = int64(1+r.Intn(10))*1_000_000 + r.Int63n(1000)
		}
		return k
	}},
	{"sorted", func(r *rand.Rand, n int) []int64 {
		k := uni(r, n, 1_000_000)
		sort.Slice(k, func(a, b int) bool { return k[a] < k[b] })
		return k
	}},
	{"reversed", func(r *rand.Rand, n int) []int64 {
		k := uni(r, n, 1_000_000)
		sort.Slice(k, func(a, b int) bool { return k[a] > k[b] })
		return k
	}},
	{"nearly-sorted", func(r *rand.Rand, n int) []int64 {
		k := make([]int64, n)
		for i := range k {
			k[i] = int64(i)*1000 + r.Int63n(3000)
		}
		return k
	}},
	{"sawtooth", func(r *rand.Rand, n int) []int64 {
		k := make([]int64, n)
		m := 1 + r.Intn(20)
		for i := range k {
			k[i] = int64(i%m) * 1000
		}
		return k
	}},
}

func uni(r *rand.Rand, n int, m int64) []int64 {
	k := make([]int64, n)
	for i := range k {
		k[i] = 1_000_000 + r.Int63n(m)
	}
	return k
}

// ---------- adversaries ----------
// Only the in-call gap affects answers: Less(i,j) = e_i < e_j - gap.
// A gap >= e_j - e_i > 0 turns a true answer into false (a "lie" at exact cost).

type advGen struct {
	name string
	mk   func(r *rand.Rand, keys []int64) adversary
}

func spread(keys []int64) int64 {
	lo, hi := keys[0], keys[0]
	for _, k := range keys {
		lo, hi = min(lo, k), max(hi, k)
	}
	return hi - lo + 1
}

var advGens = []advGen{
	{"none", func(r *rand.Rand, keys []int64) adversary {
		return func(int, int64, int64, int, int) (int64, int64) { return 0, 0 }
	}},
	{"random", func(r *rand.Rand, keys []int64) adversary {
		s := spread(keys)
		return func(int, int64, int64, int, int) (int64, int64) {
			return r.Int63n(s/10 + 1), r.Int63n(s/10 + 1)
		}
	}},
	{"heavy-tail", func(r *rand.Rand, keys []int64) adversary {
		s := float64(spread(keys))
		return func(int, int64, int64, int, int) (int64, int64) {
			g := int64(0)
			if r.Intn(50) == 0 { // burst: Pareto
				g = int64(s * 0.01 / math.Pow(r.Float64()+1e-9, 1.5))
				if g > int64(s)*4 {
					g = int64(s) * 4
				}
			}
			return int64(r.Intn(3)), g
		}
	}},
	{"single-huge", func(r *rand.Rand, keys []int64) adversary {
		k := r.Intn(len(keys)*int(math.Log2(float64(len(keys))+2))*2 + 1)
		g := spread(keys) * int64(1+r.Intn(3)) / 2
		return func(call int, _, _ int64, _, _ int) (int64, int64) {
			if call == k {
				return 0, g
			}
			return 0, 0
		}
	}},
	{"targeted-elem", func(r *rand.Rand, keys []int64) adversary {
		victim := r.Intn(len(keys))
		s := spread(keys)
		return func(_ int, ei, ej int64, ii, ij int) (int64, int64) {
			if ij == victim && ej > ei {
				return 0, ej - ei // make victim look no larger than anything
			}
			if ii == victim && r.Intn(4) == 0 {
				return 0, r.Int63n(s/4 + 1)
			}
			return 0, 0
		}
	}},
	{"greedy-close", func(r *rand.Rand, keys []int64) adversary {
		// lie whenever the keys are close: cheap lies, many of them
		d := spread(keys)/int64(len(keys)) + 1
		d *= int64(1 + r.Intn(4))
		return func(_ int, ei, ej int64, _, _ int) (int64, int64) {
			if ej > ei && ej-ei <= d {
				return 0, ej - ei
			}
			return 0, 0
		}
	}},
	{"budgeted-liar", func(r *rand.Rand, keys []int64) adversary {
		// spend a budget on lies, each the exact cost of flipping the answer
		budget := spread(keys) / int64(1+r.Intn(8))
		p := 1 + r.Intn(20)
		return func(_ int, ei, ej int64, _, _ int) (int64, int64) {
			if ej > ei && ej-ei <= budget && r.Intn(p) == 0 {
				budget -= ej - ei
				return 0, ej - ei
			}
			return 0, 0
		}
	}},
	{"lie-k-calls", func(r *rand.Rand, keys []int64) adversary {
		// lie at a few random call indices, whatever it costs
		m := map[int]bool{}
		for i := 0; i < 1+r.Intn(4); i++ {
			m[r.Intn(len(keys)*8+1)] = true
		}
		return func(call int, ei, ej int64, _, _ int) (int64, int64) {
			if m[call] && ej > ei {
				return 0, ej - ei
			}
			return 0, 0
		}
	}},
}

type stats struct {
	runs           int
	maxRatioSpan   float64
	maxRatioGapSum float64
	maxRatioGapMax float64
	worst          string
	violations     int
	firstViolation string
}

func (st *stats) add(res result, desc string) {
	st.runs++
	if res.misorder > res.span {
		st.violations++
		if st.firstViolation == "" {
			st.firstViolation = fmt.Sprintf("%s: %+v", desc, res)
		}
	}
	if res.misorder > 0 {
		rs := float64(res.misorder) / float64(max(res.span, 1))
		if rs > st.maxRatioSpan {
			st.maxRatioSpan = rs
			st.worst = fmt.Sprintf("%s: %+v", desc, res)
		}
		st.maxRatioGapSum = math.Max(st.maxRatioGapSum, float64(res.misorder)/float64(max(res.gapSum, 1)))
		st.maxRatioGapMax = math.Max(st.maxRatioGapMax, float64(res.misorder)/float64(max(res.gapMax, 1)))
	}
}

var sizes = []int{1, 2, 3, 5, 8, 11, 12, 13, 14, 20, 33, 49, 50, 51, 64, 100, 128, 257, 1000, 2048, 5000}

func TestRandomStrategies(t *testing.T) {
	var st stats
	for _, n := range sizes {
		seeds := scaled(3000)
		if n >= 1000 {
			seeds = scaled(100)
		}
		for _, kg := range keyGens {
			for _, ag := range advGens {
				for seed := 0; seed < seeds; seed++ {
					r := rand.New(rand.NewSource(int64(seed*7919 + n)))
					keys := kg.gen(r, n)
					res := run(keys, ag.mk(r, keys))
					st.add(res, fmt.Sprintf("n=%d keys=%s adv=%s seed=%d", n, kg.name, ag.name, seed))
				}
			}
		}
	}
	report(t, "random strategies", &st)
}

// Exhaustive single and double lies: for small n, lie (exact cost) at call k
// (and k2 for n <= 20), for every k where a lie is possible.
func TestExhaustiveLies(t *testing.T) {
	var st stats
	for _, n := range []int{2, 3, 4, 5, 8, 12, 13, 20, 50, 51, 60, 100} {
		for _, kg := range keyGens {
			for seed := 0; seed < scaled(8); seed++ {
				r := rand.New(rand.NewSource(int64(seed + 100*n)))
				keys := kg.gen(r, n)
				base := run(keys, advGens[0].mk(r, keys))
				for k := 0; k < base.calls; k++ {
					lie := func(call int, ei, ej int64, _, _ int) (int64, int64) {
						if call == k && ej > ei {
							return 0, ej - ei
						}
						return 0, 0
					}
					res := run(keys, lie)
					st.add(res, fmt.Sprintf("single n=%d keys=%s seed=%d k=%d", n, kg.name, seed, k))
					if n <= 20 {
						for k2 := k + 1; k2 < res.calls; k2++ {
							lie2 := func(call int, ei, ej int64, _, _ int) (int64, int64) {
								if (call == k || call == k2) && ej > ei {
									return 0, ej - ei
								}
								return 0, 0
							}
							st.add(run(keys, lie2), fmt.Sprintf("double n=%d keys=%s seed=%d k=%d k2=%d", n, kg.name, seed, k, k2))
						}
					}
				}
			}
		}
	}
	report(t, "exhaustive single/double lies", &st)
}

// Random search: each call lies with probability p (exact cost), many seeds.
func TestLieSearch(t *testing.T) {
	var st stats
	for _, n := range []int{6, 12, 13, 25, 49, 50, 51, 80, 150, 300, 1000} {
		for _, kg := range keyGens {
			seeds := scaled(400)
			if n >= 1000 {
				seeds = scaled(40)
			}
			for seed := 0; seed < seeds; seed++ {
				r := rand.New(rand.NewSource(int64(seed*31 + n)))
				keys := kg.gen(r, n)
				p := []float64{0.01, 0.05, 0.2, 0.5, 1}[seed%5]
				adv := func(_ int, ei, ej int64, _, _ int) (int64, int64) {
					if ej > ei && r.Float64() < p {
						return 0, ej - ei
					}
					return 0, 0
				}
				st.add(run(keys, adv), fmt.Sprintf("n=%d keys=%s seed=%d p=%v", n, kg.name, seed, p))
			}
		}
	}
	report(t, "lie search", &st)
}

// Hill climbing over lie sets: maximise misorder - sum(gaps) (the conjecture,
// via sum(gaps) <= T1-T0, says this is <= 0). A lie at call k answers false
// where e_i < e_j, at the exact cost e_j - e_i.
func TestHillClimb(t *testing.T) {
	var st stats
	best := int64(math.MinInt64)
	bestDesc := ""
	for _, n := range []int{8, 12, 13, 16, 30, 49, 50, 51, 64, 100, 200} {
		for _, kg := range keyGens {
			for seed := 0; seed < scaled(12); seed++ {
				r := rand.New(rand.NewSource(int64(seed*101 + n)))
				keys := kg.gen(r, n)
				base := run(keys, advGens[0].mk(r, keys))
				eval := func(set map[int]bool) result {
					return run(keys, func(call int, ei, ej int64, _, _ int) (int64, int64) {
						if set[call] && ej > ei {
							return 0, ej - ei
						}
						return 0, 0
					})
				}
				cur := map[int]bool{}
				curRes := eval(cur)
				score := func(x result) int64 { return x.misorder - x.gapSum }
				for it := 0; it < 300; it++ {
					nxt := map[int]bool{}
					for k := range cur {
						nxt[k] = true
					}
					for m := 0; m < 1+r.Intn(3); m++ {
						k := r.Intn(base.calls*2 + 1)
						nxt[k] = !nxt[k]
					}
					res := eval(nxt)
					st.add(res, fmt.Sprintf("hill n=%d keys=%s seed=%d it=%d lies=%v", n, kg.name, seed, it, nxt))
					if score(res) >= score(curRes) {
						cur, curRes = nxt, res
					}
				}
				if s := score(curRes); s > best {
					best = s
					bestDesc = fmt.Sprintf("n=%d keys=%s seed=%d %+v", n, kg.name, seed, curRes)
				}
			}
		}
	}
	t.Logf("hill climb: best misorder - sum(gaps) = %d (%s)", best, bestDesc)
	report(t, "hill climb", &st)
}

// scaled is n, or under -short a hundredth of it (at least 1): the quick run.
func scaled(n int) int {
	if testing.Short() {
		return max(1, n/100)
	}
	return n
}

func report(t *testing.T, name string, st *stats) {
	t.Logf("%s: runs=%d violations=%d", name, st.runs, st.violations)
	t.Logf("  max misorder/(T1-T0)=%.4f  max misorder/sum(gaps)=%.4f  max misorder/max(gap)=%.4f",
		st.maxRatioSpan, st.maxRatioGapSum, st.maxRatioGapMax)
	t.Logf("  worst: %s", st.worst)
	if st.violations > 0 {
		t.Errorf("  first violation: %s", st.firstViolation)
	}
}
