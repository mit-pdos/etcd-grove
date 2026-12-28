//go:build pbtextchoose

package pbtexttest

import (
	"bytes"
	"math/rand"
	"testing"

	"google.golang.org/protobuf/encoding/protowire"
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

// anyVarint is a varint of up to 64 bits as an encoder need not write it: minimal, overlong, overflowing
// 64 bits, or truncated.
func anyVarint(r *rand.Rand, v uint64) []byte {
	b := protowire.AppendVarint(nil, v)
	switch r.Intn(12) {
	case 0, 1: // overlong, up to 11 bytes (10 is the most ConsumeVarint takes)
		b[len(b)-1] |= 0x80
		for k := r.Intn(11 - min(len(b), 10)); k > 0; k-- {
			b = append(b, 0x80)
		}
		return append(b, 0)
	case 2: // the 10th byte overflows, or an 11th is needed
		return append(bytes.Repeat([]byte{0x80 | byte(r.Intn(128))}, 9), byte(r.Intn(256)))
	case 3:
		return b[:r.Intn(len(b))]
	}
	return b
}

// structuredFields is a few fields written from their parts, each part possibly wrong: field numbers up to
// 2^40 (protowire's limit is 2^31-1) and 0, varints of anyVarint, lengths past the end, groups with
// another end tag or none, wire types 4, 6 and 7.
func structuredFields(r *rand.Rand, depth int) (out []byte) {
	for k := r.Intn(4); k > 0; k-- {
		num := r.Uint64() >> (24 + uint(r.Intn(40)))
		if r.Intn(3) > 0 {
			num = uint64(1 + r.Intn(40))
		}
		typ := uint64([]int{0, 0, 1, 2, 2, 3, 3, 5, 0, 1, 2, 3, 5, 4 + 2*r.Intn(2), 7}[r.Intn(15)])
		if typ >= 4 && typ != 5 && r.Intn(3) > 0 {
			typ = 0
		}
		out = append(out, anyVarint(r, num<<3|typ)...)
		switch typ {
		case 0:
			out = append(out, anyVarint(r, r.Uint64()>>uint(r.Intn(64)))...)
		case 1, 5:
			n := 8
			if typ == 5 {
				n = 4
			}
			if r.Intn(12) == 0 {
				n = r.Intn(n)
			}
			for ; n > 0; n-- {
				out = append(out, byte(r.Intn(256)))
			}
		case 2:
			n := r.Intn(6)
			l := uint64(n)
			if r.Intn(8) == 0 {
				l = r.Uint64() >> uint(r.Intn(64)) // past the end, or a negative int
			}
			out = append(out, anyVarint(r, l)...)
			for ; n > 0; n-- {
				out = append(out, byte(r.Intn(256)))
			}
		case 3:
			if depth > 0 {
				out = append(out, structuredFields(r, depth-1)...)
			}
			switch r.Intn(10) {
			case 0: // no end
			case 1: // another group's
				out = append(out, anyVarint(r, uint64(1+r.Intn(40))<<3|4)...)
			default:
				out = append(out, anyVarint(r, num<<3|4)...)
			}
		}
	}
	return out
}

// TestUnknownStructured: structuredFields against real prototext, at both spacings (PBTEXT_RANDOM scales it).
func TestUnknownStructured(t *testing.T) {
	r := rand.New(rand.NewSource(2))
	n, panics, texts := envInt("PBTEXT_RANDOM", 3000)*100, 0, 0
	for i := int64(0); i < n; i++ {
		b := structuredFields(r, 4)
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
			if proto.Unmarshal(b, &emptypb.Empty{}) == nil {
				t.Fatalf("unknown fields %x: accepted by Unmarshal, but String panics: %s", b, o[0].Panic)
			}
		} else if o[0].Text != "" {
			texts++
		}
	}
	if panics == 0 || texts == 0 {
		t.Fatalf("one-sided: %d panics, %d texts", panics, texts)
	}
	t.Logf("%d unknown fields, %d panics, %d nonempty texts", n, panics, texts)
}

// TestGroupDepth: groups nested to protowire's limit, and one more: as the real one, which renders 10001 and
// panics on 10002.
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
		if (o[0].Panic != "") != (d > 10001) {
			t.Fatalf("depth %d: panic %q", d, o[0].Panic)
		}
		t.Logf("depth %d: panic %q", d, o[0].Panic)
	}
}
