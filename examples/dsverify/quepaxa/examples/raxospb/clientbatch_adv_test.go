package raxospb

// cbEncC_ok at the inputs clientbatch_test.go's generator does not make: unknown fields, at both
// levels of client.ClientBatch, with groups (nested, and nested 10001 deep), large and reserved field
// numbers, declared numbers with wire types their decoder does not take, non-minimal values and inner
// tags; every one checked against the Lean ufWire (transcribed below), then cbEnc against
// proto.Marshal/proto.Size, and proto.Unmarshal(cbEnc c) against c (the pattern of
// examples/stdlib/walpb/snapshot_adv_test.go). And the converse at the edges of ufWire: bytes it
// refuses that protobuf-go cannot leave in the unknown fields (a group 10002 deep fails to decode).

import (
	"bytes"
	"math/rand"
	"slices"
	"testing"

	"google.golang.org/protobuf/encoding/protowire"
	"google.golang.org/protobuf/proto"
	"raxos/proto/client"
)

var cbSchemaAdv = map[uint64][]uint64{1: {0}, 2: {2}, 3: {2}}
var cbSingleSchemaAdv = map[uint64][]uint64{1: {2}}

// ---- Lean ufWire, transcribed ----

func readVarint(b []byte) (uint64, int, bool) {
	var v uint64
	for i := 0; i < len(b) && i < 10; i++ {
		x := uint64(b[i] & 0x7f)
		if i == 9 && b[i] > 1 {
			return 0, 0, false
		}
		v |= x << (7 * i)
		if b[i] < 128 {
			return v, i + 1, true
		}
	}
	return 0, 0, false
}

func wval(b []byte, d int, num, wt uint64) (int, bool) {
	switch wt {
	case 0:
		_, n, ok := readVarint(b)
		return n, ok
	case 1:
		if len(b) < 8 {
			return 0, false
		}
		return 8, true
	case 5:
		if len(b) < 4 {
			return 0, false
		}
		return 4, true
	case 2:
		l, n, ok := readVarint(b)
		if !ok || uint64(len(b)-n) < l {
			return 0, false
		}
		return n + int(l), true
	case 3:
		if d < 1 {
			return 0, false
		}
		i := 0
		for {
			t, n, ok := readVarint(b[i:])
			if !ok {
				return 0, false
			}
			tn, twt := t>>3, t&7
			if tn < 1 || tn >= 1<<31 {
				return 0, false
			}
			if twt == 4 {
				if tn != num {
					return 0, false
				}
				return i + n, true
			}
			m, ok := wval(b[i+n:], d-1, tn, twt)
			if !ok {
				return 0, false
			}
			i += n + m
		}
	}
	return 0, false
}

func ufWire(s map[uint64][]uint64, b []byte) bool {
	for len(b) > 0 {
		t, n, ok := readVarint(b)
		if !ok {
			return false
		}
		num, wt := t>>3, t&7
		if num < 1 || num >= 1<<29 {
			return false
		}
		if !bytes.Equal(b[:n], protowire.AppendVarint(nil, t)) {
			return false
		}
		if slices.Contains(s[num], wt) {
			return false
		}
		m, ok := wval(b[n:], 10001, num, wt)
		if !ok {
			return false
		}
		b = b[n+m:]
	}
	return true
}

// ---- a generator of ufWire-valid unknown fields ----

func appNonMinVarint(r *rand.Rand, b []byte, v uint64) []byte {
	b = protowire.AppendVarint(b, v)
	if r.Intn(4) == 0 && len(protowire.AppendVarint(nil, v)) < 10 {
		b[len(b)-1] |= 0x80
		b = append(b, 0)
	}
	return b
}

var bigNums = []uint64{1, 2, 3, 4, 5, 6, 15, 16, 2047, 19000, 19500, 19999, 1<<29 - 1}

func genVal(r *rand.Rand, b []byte, num, wt uint64, depth int) []byte {
	switch wt {
	case 0:
		v := []uint64{0, 1, 127, 128, 1 << 63, ^uint64(0), r.Uint64()}[r.Intn(7)]
		b = appNonMinVarint(r, b, v)
	case 1:
		x := make([]byte, 8)
		r.Read(x)
		b = append(b, x...)
	case 5:
		x := make([]byte, 4)
		r.Read(x)
		b = append(b, x...)
	case 2:
		x := make([]byte, r.Intn(6))
		r.Read(x)
		b = protowire.AppendBytes(b, x)
	case 3:
		if depth < 4 {
			for k := r.Intn(3); k > 0; k-- {
				b = genInner(r, b, depth+1)
			}
		}
		b = appNonMinVarint(r, b, num<<3|4)
	}
	return b
}

func genInner(r *rand.Rand, b []byte, depth int) []byte {
	num := bigNums[r.Intn(len(bigNums))]
	if r.Intn(5) == 0 {
		num = 1<<31 - 1 // allowed inside groups
	}
	wt := []uint64{0, 1, 2, 3, 5}[r.Intn(5)]
	b = appNonMinVarint(r, b, num<<3|wt)
	return genVal(r, b, num, wt, depth)
}

func genUFAdv(r *rand.Rand, s map[uint64][]uint64) []byte {
	var b []byte
	for k := r.Intn(4); k > 0; k-- {
		var num, wt uint64
		for {
			num = bigNums[r.Intn(len(bigNums))]
			wt = []uint64{0, 1, 2, 3, 5}[r.Intn(5)]
			if !slices.Contains(s[num], wt) {
				break
			}
		}
		b = protowire.AppendVarint(b, num<<3|wt) // minimal outer tag
		b = genVal(r, b, num, wt, 0)
	}
	return b
}

// genUFAdvAt is genUFAdv at the Go schema's level (the generator genCB takes).
func genUFAdvAt(r *rand.Rand, s map[protowire.Number][]protowire.Type) []byte {
	if len(s) == len(cbSchema) {
		return genUFAdv(r, cbSchemaAdv)
	}
	return genUFAdv(r, cbSingleSchemaAdv)
}

func TestClientBatchEncoderAdversarialUF(t *testing.T) {
	r := rand.New(rand.NewSource(7))
	groups := 0
	for i := 0; i < 300000; i++ {
		c := genCB(r, genUFAdvAt)
		if !ufWire(cbSchemaAdv, c.uf) {
			t.Fatalf("generator: not ufWire")
		}
		for _, s := range c.msgs {
			if !ufWire(cbSingleSchemaAdv, s.uf) {
				t.Fatalf("generator: not ufWire")
			}
		}
		if bytes.Contains(c.uf, []byte{0x04}) {
			groups++
		}
		checkCB(t, c)
	}
	if groups == 0 {
		t.Fatal("no group generated")
	}
}

// deepGroup is an unknown group of number num nested d deep (each level a group of the same number).
func deepGroup(num uint64, d int) []byte {
	var b []byte
	for i := 0; i < d; i++ {
		b = protowire.AppendVarint(b, num<<3|3)
	}
	for i := 0; i < d; i++ {
		b = protowire.AppendVarint(b, num<<3|4)
	}
	return b
}

// TestClientBatchDeepGroups: unknown groups nested 10001 deep (ufWire's bound) round-trip at both
// levels; 10002 deep, ufWire refuses them and protobuf-go fails to decode them.
func TestClientBatchDeepGroups(t *testing.T) {
	ok := deepGroup(7, 10001)
	if !ufWire(cbSchemaAdv, ok) || !ufWire(cbSingleSchemaAdv, ok) {
		t.Fatal("ufWire refuses 10001")
	}
	checkCB(t, cbC{sender: 5, msgs: []singleC{{msg: "x", uf: ok}}, id: "i", uf: ok})
	bad := deepGroup(7, 10002)
	if ufWire(cbSchemaAdv, bad) {
		t.Fatal("ufWire accepts 10002")
	}
	for _, c := range []cbC{{uf: bad}, {msgs: []singleC{{uf: bad}}}} {
		var d client.ClientBatch
		if err := proto.Unmarshal(cbEnc(c), &d); err == nil {
			t.Fatalf("Unmarshal of a group 10002 deep succeeded")
		}
	}
}

// TestClientBatchDeclaredWrongType: a declared number with a wire type its decoder does not take
// (Sender as bytes, Messages and Id as varints, Message as a varint) is routed to the unknown fields
// (Routed), and comes back verbatim.
func TestClientBatchDeclaredWrongType(t *testing.T) {
	uf := append(protowire.AppendBytes(protowire.AppendTag(nil, 1, protowire.BytesType), []byte("x")),
		protowire.AppendVarint(protowire.AppendTag(nil, 2, protowire.VarintType), 3)...)
	uf = append(uf, protowire.AppendVarint(protowire.AppendTag(nil, 3, protowire.VarintType), 4)...)
	suf := protowire.AppendVarint(protowire.AppendTag(nil, 1, protowire.VarintType), 9)
	if !ufWire(cbSchemaAdv, uf) || !ufWire(cbSingleSchemaAdv, suf) {
		t.Fatal("not ufWire")
	}
	checkCB(t, cbC{sender: -3, msgs: []singleC{{msg: "m", uf: suf}}, id: "i", uf: uf})
}
