package raxospb

// Checks the Lean model of client.ClientBatch's wire format (CbC, cbEnc, cbSchema, cbSingleSchema in
// Dsverify/Proof/raxos/proto/client/PbClientBatch.lean) against protobuf-go. cbEnc below transcribes
// the Lean definition one for one. For random wire contents (Sender any int64, zero included; 0 to 5
// messages, each a string, empty or not, with or without unknown fields; Id empty or not; unknown
// fields at the batch's level) the tests compare proto.Marshal with cbEnc, proto.Size with cbEnc's
// length, and proto.Unmarshal(cbEnc c) with c itself (every field, every message, the unknown fields
// verbatim at both levels); the descriptors with the schemas; and that proto.Marshal and
// proto.Unmarshal refuse a string that is not valid UTF-8 (the instance's `marshals`, batchOk).

import (
	"bytes"
	"math"
	"math/rand"
	"slices"
	"testing"
	"unicode/utf8"

	"google.golang.org/protobuf/encoding/protowire"
	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/reflect/protoreflect"
	"raxos/proto/client"
)

// singleC is the Lean CbSingleC.
type singleC struct {
	msg string
	uf  []byte
}

// cbC is the Lean CbC.
type cbC struct {
	sender int64
	msgs   []singleC
	id     string
	uf     []byte
}

// varint is the Lean varint/varintEnc (protowire.AppendVarint).
func varint(v uint64) []byte {
	var b []byte
	for v >= 128 {
		b = append(b, byte(v%128+128))
		v /= 128
	}
	return append(b, byte(v))
}

func tag(num, typ int) []byte { return varint(uint64(num*8 + typ)) }

// fVarint is the Lean fVarint: omitted at zero, an int64 as its two's complement.
func fVarint(num int, x int64) []byte {
	if x == 0 {
		return nil
	}
	return append(tag(num, 0), varint(uint64(x))...)
}

// fBytes is the Lean fBytes: always written.
func fBytes(num int, b []byte) []byte {
	out := append(tag(num, 2), varint(uint64(len(b)))...)
	return append(out, b...)
}

// fStr is the Lean fStr: omitted when empty.
func fStr(num int, s string) []byte {
	if s == "" {
		return nil
	}
	return fBytes(num, []byte(s))
}

// fBool is the Lean fBool: omitted when false.
func fBool(num int, b bool) []byte {
	if !b {
		return nil
	}
	return append(tag(num, 0), 1)
}

// fStrs is the Lean fStrs: each element, empty ones too.
func fStrs(num int, ss []string) []byte {
	var b []byte
	for _, s := range ss {
		b = append(b, fBytes(num, []byte(s))...)
	}
	return b
}

// cbSingleEnc is the Lean cbSingleEnc.
func cbSingleEnc(s singleC) []byte {
	return append(fStr(1, s.msg), s.uf...)
}

// cbEnc is the Lean cbEnc.
func cbEnc(c cbC) []byte {
	b := fVarint(1, c.sender)
	for _, s := range c.msgs {
		b = append(b, fBytes(2, cbSingleEnc(s))...)
	}
	b = append(b, fStr(3, c.id)...)
	return append(b, c.uf...)
}

// cbSchema and cbSingleSchema are the Lean schemas.
var cbSchema = map[protowire.Number][]protowire.Type{
	1: {protowire.VarintType},
	2: {protowire.BytesType},
	3: {protowire.BytesType},
}

var cbSingleSchema = map[protowire.Number][]protowire.Type{
	1: {protowire.BytesType},
}

// rval is a random uint64 of a random magnitude.
func rval(r *rand.Rand) uint64 {
	switch r.Intn(5) {
	case 0:
		return 0
	case 1:
		return uint64(r.Intn(128))
	case 2:
		return uint64(r.Intn(1 << 20))
	case 3:
		return math.MaxUint64 - uint64(r.Intn(3))
	}
	return r.Uint64() >> uint(r.Intn(64))
}

// rstr is a random valid UTF-8 string, empty or not.
func rstr(r *rand.Rand) string {
	if r.Intn(4) == 0 {
		return ""
	}
	rs := []rune{'a', 'Z', '0', '.', 'é', '世', '𝄞', 0, 0x7f, 0x10ffff}
	var b []rune
	for k := 1 + r.Intn(12); k > 0; k-- {
		b = append(b, rs[r.Intn(len(rs))])
	}
	return string(b)
}

// genUFAt: whole fields routed to the unknown fields at the schema s, minimal tags.
func genUFAt(r *rand.Rand, s map[protowire.Number][]protowire.Type) []byte {
	var b []byte
	for k := r.Intn(3); k > 0; k-- {
		var num protowire.Number
		var wt protowire.Type
		for {
			num = protowire.Number(1 + r.Intn(40))
			wt = []protowire.Type{protowire.VarintType, protowire.Fixed64Type, protowire.BytesType,
				protowire.Fixed32Type}[r.Intn(4)]
			if !slices.Contains(s[num], wt) {
				break
			}
		}
		b = protowire.AppendTag(b, num, wt)
		switch wt {
		case protowire.VarintType:
			b = protowire.AppendVarint(b, rval(r))
		case protowire.Fixed64Type:
			b = protowire.AppendFixed64(b, r.Uint64())
		case protowire.Fixed32Type:
			b = protowire.AppendFixed32(b, r.Uint32())
		case protowire.BytesType:
			d := make([]byte, r.Intn(20))
			r.Read(d)
			b = protowire.AppendBytes(b, d)
		}
	}
	return b
}

func genCB(r *rand.Rand, uf func(*rand.Rand, map[protowire.Number][]protowire.Type) []byte) cbC {
	c := cbC{sender: int64(rval(r)), id: rstr(r)}
	for k := r.Intn(6); k > 0; k-- {
		s := singleC{msg: rstr(r)}
		if r.Intn(3) == 0 {
			s.uf = uf(r, cbSingleSchema)
		}
		c.msgs = append(c.msgs, s)
	}
	if r.Intn(3) == 0 {
		c.uf = uf(r, cbSchema)
	}
	return c
}

func cbToGo(c cbC) *client.ClientBatch {
	m := &client.ClientBatch{Sender: c.sender, Id: c.id}
	for _, s := range c.msgs {
		sm := &client.ClientBatch_SingleMessage{Message: s.msg}
		if s.uf != nil {
			sm.ProtoReflect().SetUnknown(protoreflect.RawFields(s.uf))
		}
		m.Messages = append(m.Messages, sm)
	}
	if c.uf != nil {
		m.ProtoReflect().SetUnknown(protoreflect.RawFields(c.uf))
	}
	return m
}

func sameCB(t *testing.T, m *client.ClientBatch, c cbC, enc []byte) {
	t.Helper()
	if m.Sender != c.sender || m.Id != c.id {
		t.Fatalf("Sender/Id differ, encoding %x", enc)
	}
	if !bytes.Equal(m.ProtoReflect().GetUnknown(), c.uf) {
		t.Fatalf("unknown fields differ, encoding %x", enc)
	}
	if len(m.Messages) != len(c.msgs) {
		t.Fatalf("%d messages, want %d, encoding %x", len(m.Messages), len(c.msgs), enc)
	}
	for i, s := range c.msgs {
		if m.Messages[i] == nil || m.Messages[i].Message != s.msg {
			t.Fatalf("message %d differs, encoding %x", i, enc)
		}
		if !bytes.Equal(m.Messages[i].ProtoReflect().GetUnknown(), s.uf) {
			t.Fatalf("message %d's unknown fields differ, encoding %x", i, enc)
		}
	}
	if len(c.msgs) == 0 && m.Messages != nil {
		t.Fatalf("no message decoded as a non-nil slice, encoding %x", enc)
	}
}

func checkCB(t *testing.T, c cbC) {
	t.Helper()
	want := cbEnc(c)
	m := cbToGo(c)
	if got := proto.Size(m); got != len(want) {
		t.Fatalf("proto.Size %d, cbEnc's length %d", got, len(want))
	}
	got, err := proto.Marshal(m)
	if err != nil || !bytes.Equal(got, want) {
		t.Fatalf("proto.Marshal %x (%v), cbEnc %x", got, err, want)
	}
	var d client.ClientBatch
	if err := proto.Unmarshal(want, &d); err != nil {
		t.Fatalf("Unmarshal(cbEnc) failed: %v", err)
	}
	sameCB(t, &d, c, want)
}

func TestClientBatchEncoder(t *testing.T) {
	r := rand.New(rand.NewSource(1))
	for i := 0; i < 200000; i++ {
		checkCB(t, genCB(r, genUFAt))
	}
	// the corners: the zero batch, the extremes of Sender, an empty message, no message
	for _, c := range []cbC{{}, {sender: math.MinInt64}, {sender: math.MaxInt64}, {sender: -1},
		{msgs: []singleC{{}}}, {msgs: []singleC{{msg: "1key00000"}}, id: "21.0"}} {
		checkCB(t, c)
	}
}

// TestClientBatchUTF8: a string that is not valid UTF-8, at either level, makes proto.Marshal fail
// and proto.Unmarshal of its bytes (cbEnc's) fail: protobuf-go checks proto3 strings both ways (the
// instance's marshals, batchOk's strOk).
func TestClientBatchUTF8(t *testing.T) {
	bad := string([]byte{0xff, 'a'})
	if utf8.ValidString(bad) {
		t.Fatal("not a bad string")
	}
	for _, c := range []cbC{{id: bad}, {msgs: []singleC{{msg: bad}}}, {msgs: []singleC{{msg: "ok"}, {msg: bad}}}} {
		if _, err := proto.Marshal(cbToGo(c)); err == nil {
			t.Fatalf("proto.Marshal of %+v succeeded", c)
		}
		var d client.ClientBatch
		if err := proto.Unmarshal(cbEnc(c), &d); err == nil {
			t.Fatalf("proto.Unmarshal of %x succeeded", cbEnc(c))
		}
	}
}

func checkSchema(t *testing.T, fds protoreflect.FieldDescriptors, s map[protowire.Number][]protowire.Type) {
	t.Helper()
	if fds.Len() != len(s) {
		t.Fatalf("%d fields, schema %d", fds.Len(), len(s))
	}
	for i := 0; i < fds.Len(); i++ {
		fd := fds.Get(i)
		wts, ok := s[fd.Number()]
		if !ok {
			t.Fatalf("field %v not in the schema", fd.Number())
		}
		if fd.Cardinality() == protoreflect.Repeated && fd.Kind() != protoreflect.MessageKind {
			t.Fatalf("field %v: a repeated scalar", fd.Number())
		}
		var want []protowire.Type
		switch fd.Kind() {
		case protoreflect.Int64Kind:
			want = []protowire.Type{protowire.VarintType}
		case protoreflect.StringKind, protoreflect.MessageKind:
			want = []protowire.Type{protowire.BytesType}
		default:
			t.Fatalf("field %v kind %v", fd.Number(), fd.Kind())
		}
		if !slices.Equal(wts, want) {
			t.Fatalf("field %v: schema %v, descriptor %v", fd.Number(), wts, want)
		}
	}
}

func TestClientBatchSchema(t *testing.T) {
	checkSchema(t, (&client.ClientBatch{}).ProtoReflect().Descriptor().Fields(), cbSchema)
	checkSchema(t, (&client.ClientBatch_SingleMessage{}).ProtoReflect().Descriptor().Fields(), cbSingleSchema)
}
