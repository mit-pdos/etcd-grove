// Package bcryptkey_test: the evidence for the bcrypt specs (golang.org/x/crypto/bcrypt, the version of
// examples/go.mod, etcd's): which passwords CompareHashAndPassword accepts for a hash
// (Spec/golang_org/x/crypto/bcrypt/Model.lean's keyOf and record; notes/axiom-review/bcrypt-nocollision.md).
package bcryptkey_test

import (
	"bytes"
	"fmt"
	"math/rand"
	"regexp"
	"strconv"
	"testing"

	"golang.org/x/crypto/bcrypt"
)

// keyOf is Model.lean's bcrypt.keyOf: the password and a NUL, repeated, cut at 72 bytes.
func keyOf(p []byte) []byte {
	k := append(append([]byte{}, p...), 0)
	r := make([]byte, 72)
	for i := range r {
		r[i] = k[i%len(k)]
	}
	return r
}

func accepts(t *testing.T, p, q []byte, cost int) bool {
	t.Helper()
	h, err := bcrypt.GenerateFromPassword(p, cost)
	if err != nil {
		t.Fatal(err)
	}
	return bcrypt.CompareHashAndPassword(h, q) == nil
}

// TestAcceptedIffSameKey: a password is accepted for another's hash exactly when the keys are equal, on
// pairs chosen to have equal keys often (many NULs, repetitions, lengths around 72).
func TestAcceptedIffSameKey(t *testing.T) {
	for w := 0; w < 8; w++ {
		t.Run(strconv.Itoa(w), func(t *testing.T) {
			t.Parallel()
			r := rand.New(rand.NewSource(int64(w)))
			bin := func(max int) []byte {
				p := make([]byte, r.Intn(max+1))
				for i := range p {
					p[i] = byte(r.Intn(2))
				}
				return p
			}
			xs := func(n int) []byte { return bytes.Repeat([]byte("x"), n) }
			same, diff := 0, 0
			try := func(p, q []byte) {
				want := bytes.Equal(keyOf(p), keyOf(q))
				if want {
					same++
				} else {
					diff++
				}
				if got := accepts(t, p, q, bcrypt.MinCost); got != want {
					t.Fatalf("%q, %q: accepted %v, same key %v", p, q, got, want)
				}
			}
			for i := 0; i < 100; i++ {
				try(bin(4), bin(12))
				p := bin(8)
				try(p, append(bytes.Repeat(append(append([]byte{}, p...), 0), r.Intn(10)), p...))
				try(xs(r.Intn(73)), xs(r.Intn(91)))
				a := 68 + r.Intn(5)
				try(xs(a), append(xs(a), bin(6)...))
			}
			if same < 50 || diff < 50 {
				t.Fatalf("weak sample: %d pairs with one key, %d without", same, diff)
			}
		})
	}
}

// TestSameKey: the two ways different passwords have one key.
func TestSameKey(t *testing.T) {
	long := bytes.Repeat([]byte("x"), 72)
	for _, c := range [][2][]byte{
		{[]byte("a"), []byte("a\x00a")},
		{long, append(append([]byte{}, long...), "tail"...)},
		{long[:71], append(append([]byte{}, long[:71]...), "\x00tail"...)},
	} {
		if !accepts(t, c[0], c[1], bcrypt.MinCost) {
			t.Errorf("%q: %q refused", c[0], c[1])
		}
	}
}

// TestWorkloadPair: etcd/dist's authAdmin passwords refuse each other (bcrypt.NoCollision of the two, sampled).
func TestWorkloadPair(t *testing.T) {
	p, q := []byte("w-pw1"), []byte("w-pw2")
	for cost := bcrypt.MinCost; cost <= 8; cost++ {
		if accepts(t, p, q, cost) || accepts(t, q, p, cost) || !accepts(t, p, p, cost) {
			t.Errorf("cost %d", cost)
		}
	}
}

// TestRecord: the stored form (Model.lean's bcrypt.record): $2a$, two cost digits, $, 22 salt symbols
// (16 bytes), 31 hash symbols; a cost below MinCost is replaced by DefaultCost.
func TestRecord(t *testing.T) {
	for _, c := range []struct{ in, out int }{{4, 4}, {9, 9}, {10, 10}, {0, 10}, {-1, 10}} {
		h, err := bcrypt.GenerateFromPassword([]byte("w-pw1"), c.in)
		if err != nil {
			t.Fatal(err)
		}
		// 16 bytes are 128 bits: the 22nd symbol holds 2 of them, so it is one of ". O e u"
		re := regexp.MustCompile(fmt.Sprintf(`^\$2a\$%02d\$[./A-Za-z0-9]{21}[.Oeu][./A-Za-z0-9]{31}$`, c.out))
		if !re.Match(h) {
			t.Errorf("cost %d: %s", c.in, h)
		}
	}
}

// TestReassignedVariables: the functions return exported variables, so a program that sets them to nil gets
// success instead of an error; bcrypt's package fact (bcryptInit) excludes it (notes/bcrypt-errvars-hole.md).
func TestReassignedVariables(t *testing.T) {
	long, mismatch := bcrypt.ErrPasswordTooLong, bcrypt.ErrMismatchedHashAndPassword
	defer func() { bcrypt.ErrPasswordTooLong, bcrypt.ErrMismatchedHashAndPassword = long, mismatch }()
	h, err := bcrypt.GenerateFromPassword([]byte("w-pw2"), bcrypt.MinCost)
	if err != nil {
		t.Fatal(err)
	}
	bcrypt.ErrPasswordTooLong, bcrypt.ErrMismatchedHashAndPassword = nil, nil
	if _, err := bcrypt.GenerateFromPassword(make([]byte, 73), bcrypt.MinCost); err != nil {
		t.Errorf("a 73-byte password: %v", err)
	}
	if err := bcrypt.CompareHashAndPassword(h, []byte("w-pw1")); err != nil {
		t.Errorf("the wrong password: %v", err)
	}
}
