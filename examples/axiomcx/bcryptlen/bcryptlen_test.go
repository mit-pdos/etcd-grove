// Package bcryptlen is the Go evidence for the length `bcrypt.GenerateFromPassword.implOk` states
// (etcd-grove#91, landing B1, 2026-12-23): a hash made without an error is 60 bytes, at every password
// length and cost bcrypt accepts. By the source (golang.org/x/crypto v0.57.0, bcrypt.go:243-263), `Hash()`
// writes "$2a" (3 bytes; newFromPassword always sets the minor version, :145), "$", the cost in two digits,
// "$", 22 bytes of salt and 31 of hash. etcd's UserAdd and UserChangePassword propose the hash's base64, so
// their request's size needs it.
package bcryptlen

import (
	"bytes"
	"crypto/rand"
	"errors"
	"fmt"
	"testing"

	"golang.org/x/crypto/bcrypt"
)

const alphabet = "./ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789"

func check(t *testing.T, length, cost int) {
	t.Helper()
	pw := make([]byte, length)
	rand.Read(pw)
	h, err := bcrypt.GenerateFromPassword(pw, cost)
	if err != nil {
		t.Fatalf("length %d, cost %d: %v", length, cost, err)
	}
	if len(h) != 60 {
		t.Fatalf("length %d, cost %d: a hash of %d bytes", length, cost, len(h))
	}
	eff := cost
	if cost < bcrypt.MinCost {
		eff = bcrypt.DefaultCost
	}
	if want := fmt.Sprintf("$2a$%02d$", eff); !bytes.HasPrefix(h, []byte(want)) {
		t.Fatalf("length %d, cost %d: %q does not start with %q", length, cost, h, want)
	}
	for _, c := range h[7:] {
		if bytes.IndexByte([]byte(alphabet), c) < 0 {
			t.Fatalf("length %d, cost %d: %q has a byte outside bcrypt's base64", length, cost, h)
		}
	}
}

func TestHashIs60Bytes(t *testing.T) {
	for length := 0; length <= 72; length++ {
		check(t, length, bcrypt.MinCost)
	}
	for _, cost := range []int{-1, 0, 3, 5, 6, 7, 8, 9, bcrypt.DefaultCost, 11} {
		for _, length := range []int{0, 1, 55, 72} {
			check(t, length, cost)
		}
	}
}

// Past the limits there is an error and no hash.
func TestRefused(t *testing.T) {
	if h, err := bcrypt.GenerateFromPassword(make([]byte, 73), bcrypt.MinCost); h != nil || !errors.Is(err, bcrypt.ErrPasswordTooLong) {
		t.Fatalf("73 bytes: %q, %v", h, err)
	}
	var ice bcrypt.InvalidCostError
	if h, err := bcrypt.GenerateFromPassword([]byte("pw"), bcrypt.MaxCost+1); h != nil || !errors.As(err, &ice) {
		t.Fatalf("cost 32: %q, %v", h, err)
	}
}
