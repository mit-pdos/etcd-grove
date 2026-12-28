//go:build pbtextchoose

package pbtext

import (
	"math"
	"math/rand"
	"os"
	"strconv"
	"testing"

	"google.golang.org/protobuf/encoding/prototext"
	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/types/known/emptypb"
	"google.golang.org/protobuf/types/known/wrapperspb"
)

// The encoder against real prototext, through protobuf-go's well-known types: a value as the one
// field of a wrapper message, unknown fields as those of an empty message. (pbtexttest, which the
// generated methods' tests use, compares panics and both spacings; it imports this package, so the
// little needed of it is here again, and its unknown fields are tested by pbtexttest's own test.)

func format(m proto.Message) string { return prototext.MarshalOptions{}.Format(m) }

func field(write func(e *Encoder)) string {
	e := NewEncoder()
	e.WriteName("value")
	write(e)
	return e.String()
}

func checkString(t *testing.T, s string) {
	t.Helper()
	if s == "" {
		return // an empty string is not a set field
	}
	real := format(&wrapperspb.BytesValue{Value: []byte(s)})
	if got := field(func(e *Encoder) { e.WriteString(s) }); got != real {
		t.Fatalf("WriteString(%q): %q, real %q", s, got, real)
	}
	if got := format(&wrapperspb.StringValue{Value: s}); got != real {
		t.Fatalf("a string and a bytes field differ: %q, %q", got, real)
	}
}

func TestWriteString(t *testing.T) {
	n := 0
	for a := 0; a < 256; a++ {
		checkString(t, string([]byte{byte(a)}))
		for b := 0; b < 256; b++ {
			checkString(t, string([]byte{byte(a), byte(b)}))
			checkString(t, string([]byte{'x', byte(a), byte(b), 0x80, 'y'}))
			n += 2
		}
		n++
	}
	for r := rune(0); r <= 0x10ffff+1; r++ { // every rune (surrogates and the last one as U+FFFD)
		checkString(t, string(r))
		n++
	}
	r := rand.New(rand.NewSource(1))
	for i := 0; i < 300000; i++ {
		b := make([]byte, r.Intn(10))
		for j := range b {
			b[j] = []byte{byte(r.Intn(256)), byte(0x80 + r.Intn(64)), byte(0xe0 + r.Intn(24)), 'a'}[r.Intn(4)]
		}
		checkString(t, string(b))
		n++
	}
	t.Logf("%d strings", n)
}

func TestScalars(t *testing.T) {
	check := func(got, real string) {
		t.Helper()
		if got != real {
			t.Fatalf("%q, real %q", got, real)
		}
	}
	check(field(func(e *Encoder) { e.WriteBool(true) }), format(wrapperspb.Bool(true)))
	r := rand.New(rand.NewSource(1))
	for i := 0; i < 100000; i++ {
		v := r.Uint64() >> uint(r.Intn(64))
		switch i {
		case 0:
			v = math.MaxUint64
		case 1:
			v = 1 << 63
		}
		if v == 0 {
			continue
		}
		check(field(func(e *Encoder) { e.WriteUint(v) }), format(wrapperspb.UInt64(v)))
		check(field(func(e *Encoder) { e.WriteInt(int64(v)) }), format(wrapperspb.Int64(int64(v))))
	}
}

// call is f's result, or its panic.
func call(f func() string) (s string, p any) {
	defer func() { p = recover() }()
	return f(), nil
}

// TestUnknownExhaustive: every sequence of up to 2 bytes (3 with PBTEXT_LONG=1), and every one after a
// group's start tag, as a message's unknown fields: the text, or that it panics.
func TestUnknownExhaustive(t *testing.T) {
	n, panics := 0, 0
	check := func(b []byte) {
		m := &emptypb.Empty{}
		m.ProtoReflect().SetUnknown(b)
		real, rp := call(func() string { return format(m) })
		model := func() string {
			e := NewEncoder()
			e.WriteUnknown(b)
			return e.String()
		}
		got, gp := call(model)
		_, rs := rp.(string)
		_, gs := gp.(string)
		if (rp != nil) != (gp != nil) || rs != gs || (rs && rp != gp) {
			t.Fatalf("unknown fields %x: panic %v, real %v", b, gp, rp)
		}
		if rp == nil && got != real { // the program's spacing may be the other one
			ChooseForTest = true
			got2, _ := call(model)
			ChooseForTest = false
			if got2 != real {
				t.Fatalf("unknown fields %x: %q or %q, real %q", b, got, got2, real)
			}
		}
		n++
		if rp != nil {
			panics++
		}
	}
	var all func(prefix []byte, k int)
	all = func(prefix []byte, k int) {
		check(prefix)
		if k == 0 {
			return
		}
		for a := 0; a < 256; a++ {
			all(append(prefix[:len(prefix):len(prefix)], byte(a)), k-1)
		}
	}
	k := 2
	if v, _ := strconv.Atoi(os.Getenv("PBTEXT_LONG")); v == 1 {
		k = 3
	}
	all(nil, k)
	all([]byte{0x0b}, k)
	t.Logf("%d byte sequences, %d panics", n, panics)
}
