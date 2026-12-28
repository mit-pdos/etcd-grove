//go:build pbtextchoose

package pbtexttest

import (
	"bytes"
	"math/rand"
	"testing"

	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/types/known/emptypb"

	"models.lab/pbtext"
)

// TestSpacing: setting detrand's seed does change protobuf-go's output (else the tests of both
// spacings would test one of them twice), and the two outputs are the two expected.
func TestSpacing(t *testing.T) {
	m := &emptypb.Empty{}
	m.ProtoReflect().SetUnknown([]byte{0x08, 1, 0x10, 2})
	want := []string{"1:1 2:2", "1:1  2:2"}
	for i, space := range []bool{false, true} {
		WithSpace(space, func() {
			if s := m.String(); s != want[i] {
				t.Errorf("space %v: %q, want %q", space, s, want[i])
			}
		})
	}
}

// TestUnknown: random unknown fields, half of them mutated, against real prototext, at both spacings.
func TestUnknown(t *testing.T) {
	r := rand.New(rand.NewSource(1))
	n, panics := envInt("PBTEXT_RANDOM", 3000)*100, 0
	good, bad := unknowns()
	fixed := append(good, bad...)
	for i := int64(0); i < n; i++ {
		b := RandUnknown(r, i%2 == 0)
		if i < int64(len(fixed)) {
			b = fixed[i]
		}
		m := &emptypb.Empty{}
		m.ProtoReflect().SetUnknown(b)
		o, err := Compare(m.String, func() string {
			e := pbtext.NewEncoder()
			e.WriteUnknown(b)
			return e.String()
		})
		if err != nil {
			t.Fatalf("unknown fields %x: %v", b, err)
		}
		if o[0].Panic != "" {
			panics++
			// what Unmarshal leaves in a message never panics
			if proto.Unmarshal(b, &emptypb.Empty{}) == nil {
				t.Fatalf("unknown fields %x: accepted by Unmarshal, but String panics: %s", b, o[0].Panic)
			}
		} else if i >= int64(len(good)) && i < int64(len(fixed)) {
			t.Fatalf("malformed unknown fields %x: no panic", b)
		}
		if i < int64(len(good)) && o[0].Panic != "" {
			t.Fatalf("well-formed unknown fields %x: %s", b, o[0].Panic)
		}
	}
	t.Logf("%d unknown fields, %d panics", n, panics)
}

// TestGroupDepth: groups nested to protowire's limit, and one more: as the real one.
func TestGroupDepth(t *testing.T) {
	for _, d := range []int{10000, 10001, 10002} {
		b := append(bytes.Repeat([]byte{0x0b}, d), bytes.Repeat([]byte{0x0c}, d)...)
		m := &emptypb.Empty{}
		m.ProtoReflect().SetUnknown(b)
		o, err := Compare(m.String, func() string {
			e := pbtext.NewEncoder()
			e.WriteUnknown(b)
			return e.String()
		})
		if err != nil {
			t.Fatalf("depth %d: they differ", d)
		}
		t.Logf("depth %d: panic %q", d, o[0].Panic)
	}
}
