package chord

import (
	"bytes"
	"math/big"
	"math/rand"
	"testing"
)

// The fork computes powerOffset and distance on byte arrays instead of math/big
// (notes/chord-plain-plan.md, Q2). These tests compare them with upstream's math/big versions,
// copied here unchanged but for their names.

func powerOffsetBig(id []byte, exp int, mod int) []byte {
	idInt := big.Int{}
	idInt.SetBytes(id)
	two := big.NewInt(2)
	offset := big.Int{}
	offset.Exp(two, big.NewInt(int64(exp)), nil)
	sum := big.Int{}
	sum.Add(&idInt, &offset)
	ceil := big.Int{}
	ceil.Exp(two, big.NewInt(int64(mod)), nil)
	idInt.Mod(&sum, &ceil)
	return idInt.Bytes()
}

func distanceBig(a, b []byte, bits int) *big.Int {
	var ring big.Int
	ring.Exp(big.NewInt(2), big.NewInt(int64(bits)), nil)
	var a_int, b_int big.Int
	(&a_int).SetBytes(a)
	(&b_int).SetBytes(b)
	var dist big.Int
	(&dist).Sub(&b_int, &a_int)
	(&dist).Mod(&dist, &ring)
	return &dist
}

// randBytes is n random bytes, biased toward 0x00 and 0xff (the carry and borrow edges).
func randBytes(r *rand.Rand, n int) []byte {
	b := make([]byte, n)
	for i := range b {
		switch r.Intn(4) {
		case 0:
			b[i] = 0
		case 1:
			b[i] = 0xff
		default:
			b[i] = byte(r.Intn(256))
		}
	}
	return b
}

func TestPowerOffsetMatchesBig(t *testing.T) {
	r := rand.New(rand.NewSource(1))
	for i := 0; i < 200000; i++ {
		n := r.Intn(24)
		if i%2 == 0 {
			n = 20 // SHA-1's, the workload's
		}
		id := randBytes(r, n)
		mod := r.Intn(200)
		if i%2 == 0 {
			mod = 160
		}
		exp := r.Intn(mod + 20)
		if i%2 == 0 {
			exp = r.Intn(160)
		}
		got, want := powerOffset(id, exp, mod), powerOffsetBig(id, exp, mod)
		if !bytes.Equal(got, want) {
			t.Fatalf("powerOffset(%x, %d, %d) = %x, math/big gives %x", id, exp, mod, got, want)
		}
	}
}

func TestDistanceMatchesBig(t *testing.T) {
	r := rand.New(rand.NewSource(2))
	for i := 0; i < 200000; i++ {
		na, nb, bits := r.Intn(24), r.Intn(24), r.Intn(200)
		if i%2 == 0 {
			na, nb, bits = 20, 20, 160
		}
		a, b := randBytes(r, na), randBytes(r, nb)
		w := distanceWidth(a, b, bits) + r.Intn(3)
		got := distance(a, b, bits, w)
		want := distanceBig(a, b, bits)
		if len(got) != w || new(big.Int).SetBytes(got).Cmp(want) != 0 {
			t.Fatalf("distance(%x, %x, %d, %d) = %x, math/big gives %v", a, b, bits, w, got, want)
		}
	}
}

// closest_preceeding_vnode picks the same vnode as with math/big's distances.
func TestClosestMatchesBig(t *testing.T) {
	r := rand.New(rand.NewSource(3))
	for i := 0; i < 100000; i++ {
		a := &Vnode{Id: randBytes(r, 20)}
		b := &Vnode{Id: randBytes(r, 20)}
		if i%10 == 0 {
			b.Id = append([]byte(nil), a.Id...)
		}
		key := randBytes(r, 20)
		want := b
		if distanceBig(a.Id, key, 160).Cmp(distanceBig(b.Id, key, 160)) <= 0 {
			want = a
		}
		if got := closest_preceeding_vnode(a, b, key, 160); got != want {
			t.Fatalf("closest_preceeding_vnode(%x, %x, %x) differs from math/big's", a.Id, b.Id, key)
		}
	}
}
