package txnwork

import (
	"math/rand"
	"testing"

	"github.com/anishathalye/porcupine"
)

// The model before the lazy closure (2026-12-06, the cache workload's checker running out of
// memory): every state closed under pending writes taking effect, all of them (closure with no
// bound). TestLazyClosure checks Model() against it: the same verdict on every history.
func eagerModel() porcupine.Model {
	m := Model()
	m.Step = func(st, input, output any) (bool, any) {
		in := input.(Input)
		out := output.(Output)
		next := state{}
		for _, c := range st.(state) {
			for _, d := range step(c, in, out) {
				next = addConfig(next, d)
			}
		}
		next = closure(next, 1<<63-1)
		return len(next) > 0, next
	}
	return m
}

// lazyHistory runs n operations of genFrom (sizes sz) of c clients in a random sequential order on
// the model's step (the true execution), as concurrent calls consistent with that order; some fail
// (a failed write taking effect at its point, later, or never), some are refused, and with
// probability 1/2 one output is corrupted (corrupt).
func lazyHistory(rng *rand.Rand, sz Sizes, c, n int) []porcupine.Operation {
	st := store{rev: 1}
	var late []Input
	ops := []porcupine.Operation{}
	t := int64(0)
	bad := rng.Intn(2) == 0
	badAt := rng.Intn(n)
	for i := 0; i < n; i++ {
		if len(late) > 0 && rng.Intn(3) == 0 {
			j := rng.Intn(len(late))
			st, _ = mstep(late[j], st)
			late = append(late[:j], late[j+1:]...)
		}
		in := genFrom(rng.Uint64, sz)
		next, out := mstep(in, st)
		if rng.Intn(5) == 0 {
			switch rng.Intn(3) {
			case 0:
				st = next
			case 1:
				if isWrite(in) {
					late = append(late, in)
				}
			}
			out = Output{Err: true}
		} else {
			st = next
			if bad && i == badAt {
				out = corrupt(rng, in, out)
			}
		}
		call := t - int64(rng.Intn(3))
		if call < 0 {
			call = 0
		}
		ret := t + 1 + int64(rng.Intn(3))
		t = ret
		ops = append(ops, porcupine.Operation{ClientId: rng.Intn(c), Input: in, Call: call, Output: out, Return: ret})
	}
	return ops
}

// TestLazyClosure: Model() (a state closed only as far as an answer's revision needs) and
// eagerModel() (every state closed) agree on random histories of every kind of operation, with
// failed writes taking effect late or never, refusals, and corrupted outputs.
func TestLazyClosure(t *testing.T) {
	rng := rand.New(rand.NewSource(1))
	sz := Sizes{Keys: 3, Vals: 3, Ops: 2, Cmps: 2, Nested: 2, Num: 3}
	ok, bad := 0, 0
	for iter := 0; iter < 20000; iter++ {
		ops := lazyHistory(rng, sz, 3, 2+rng.Intn(10))
		a := porcupine.CheckOperations(Model(), ops)
		b := porcupine.CheckOperations(eagerModel(), ops)
		if a != b {
			t.Fatalf("iteration %d: Model() %v, eagerModel() %v on\n%+v", iter, a, b, ops)
		}
		if a {
			ok++
		} else {
			bad++
		}
	}
	t.Logf("agreed on %d legal and %d illegal histories", ok, bad)
	if ok < 1000 || bad < 1000 {
		t.Fatalf("too few of one verdict: %d legal, %d illegal", ok, bad)
	}
}
