package n1b4pinrereview

// Question 3: what protobuf-go's decoder (proto.Unmarshal, pbutil.MustUnmarshalMessage's) makes of
// arbitrary bytes. For every input that decodes to a heap the Lean predicate holds of, (a) a
// comparison's unused operand has no cell to come from (the oneof holds one wrapper: the pin is
// what the model has to say), and (b) a permission's / user option's unknown fields satisfy
// Lean's ufWire. Inputs: hand-built edge cases, then random ones.

import (
	"math/rand"
	"testing"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"google.golang.org/protobuf/encoding/protowire"
	"google.golang.org/protobuf/proto"
)

type rec struct {
	num protowire.Number
	wt  protowire.Type
	v   []byte // raw value bytes (after the tag)
}

func vint(x uint64) []byte { return protowire.AppendVarint(nil, x) }
func lenb(b []byte) []byte { return protowire.AppendBytes(nil, b) }

func enc(rs ...rec) []byte {
	var b []byte
	for _, r := range rs {
		b = protowire.AppendTag(b, r.num, r.wt)
		b = append(b, r.v...)
	}
	return b
}

func msg(num protowire.Number, body []byte) rec { return rec{num, protowire.BytesType, lenb(body)} }

// an IRR whose Txn holds one compare with the given body
func irrCmp(cmp []byte) []byte { return enc(msg(6, enc(msg(1, cmp)))) }

// an IRR whose AuthRoleGrantPermission holds the given perm bodies (each a record of field 2)
func irrPerm(perms ...[]byte) []byte {
	var rs []rec
	rs = append(rs, rec{1, protowire.BytesType, lenb([]byte("role"))})
	for _, p := range perms {
		rs = append(rs, msg(2, p))
	}
	return enc(msg(1203, enc(rs...)))
}

type outcome struct {
	decoded bool
	model   string
	ok      bool
}

func decodeCheck(t *testing.T, name string, bs []byte) outcome {
	t.Helper()
	d := &pb.InternalRaftRequest{}
	if err := proto.Unmarshal(bs, d); err != nil {
		return outcome{}
	}
	m, ok := irrModel(d)
	if ok {
		// stability: the decoded heap re-encodes to the same model (MarshalIRR of a decoded heap)
		bs2, err := proto.Marshal(d)
		if err != nil {
			t.Fatalf("%s: re-marshal: %v", name, err)
		}
		d2 := &pb.InternalRaftRequest{}
		if err := proto.Unmarshal(bs2, d2); err != nil {
			t.Fatalf("%s: re-unmarshal: %v", name, err)
		}
		if m2, ok2 := irrModel(d2); !ok2 || m2 != m {
			t.Fatalf("%s: re-encoding changed the model", name)
		}
	}
	return outcome{true, m, ok}
}

func TestDecoderEdgeCases(t *testing.T) {
	nonMinTag := func(num protowire.Number, wt protowire.Type) []byte {
		// tag as a 3-byte non-minimal varint
		x := uint64(num)<<3 | uint64(wt)
		return []byte{byte(x&0x7f | 0x80), byte((x>>7)&0x7f | 0x80), byte(x >> 14)}
	}
	cases := []struct {
		name   string
		bs     []byte
		wantOk bool // decodes and the predicate holds
	}{
		{"VALUE: version then value (oneof set twice, last wins)",
			irrCmp(enc(rec{2, 0, vint(3)}, rec{4, 0, vint(5)}, rec{7, 2, lenb([]byte("x"))})), true},
		{"VALUE: value then version (last wins: a Version wrapper under VALUE)",
			irrCmp(enc(rec{2, 0, vint(3)}, rec{7, 2, lenb([]byte("x"))}, rec{4, 0, vint(5)})), false},
		{"VERSION target with a Value wrapper",
			irrCmp(enc(rec{7, 2, lenb([]byte("x"))})), false},
		{"VERSION: version twice", irrCmp(enc(rec{4, 0, vint(5)}, rec{4, 0, vint(6)})), true},
		{"target after operand (out of order)", irrCmp(enc(rec{7, 2, lenb([]byte("x"))}, rec{2, 0, vint(3)})), true},
		{"target out of the enum (7)", irrCmp(enc(rec{2, 0, vint(7)})), false},
		{"result out of the enum (-1)", irrCmp(enc(rec{1, 0, vint(1<<64 - 1)})), false},
		{"empty range end on the wire (decoded nil)", irrCmp(enc(rec{64, 2, lenb(nil)})), true},
		{"compare with unknown fields", irrCmp(enc(rec{999, 2, lenb([]byte("q"))}, rec{3, 0, vint(1)})), true},
		{"RequestOp: range then put (oneof set twice)",
			enc(msg(6, enc(msg(2, enc(msg(1, enc(rec{1, 2, lenb([]byte("a"))})), msg(2, enc(rec{1, 2, lenb([]byte("b"))}))))))), true},
		{"RequestOp: empty", enc(msg(6, enc(msg(2, nil)))), false},
		{"perm: none", enc(msg(1203, enc(rec{1, 2, lenb([]byte("r"))}))), true},
		{"perm: empty", irrPerm(nil), true},
		{"perm: repeated records merged",
			irrPerm(enc(rec{2, 2, lenb([]byte("k1"))}, rec{50, 0, vint(1)}), enc(rec{3, 2, lenb([]byte("e"))}, rec{51, 5, []byte{1, 2, 3, 4}})), true},
		{"perm: declared numbers, wrong wire types", irrPerm(enc(rec{1, 2, lenb([]byte("x"))}, rec{2, 0, vint(9)}, rec{3, 1, make([]byte, 8)})), true},
		{"perm: wrong wire type under a non-minimal tag (re-minimized)",
			irrPerm(append(nonMinTag(2, 0), vint(9)...)), true},
		{"perm: right wire type under a non-minimal tag (a key)",
			irrPerm(append(nonMinTag(2, 2), lenb([]byte("kk"))...)), true},
		{"perm: unknown under a non-minimal tag",
			irrPerm(append(nonMinTag(77, 0), vint(1)...)), true},
		{"perm: number 2^29-1", irrPerm(enc(rec{1<<29 - 1, 0, vint(1)})), true},
		{"perm: number 2^29 (beyond MaxValidNumber)", irrPerm(append(vint(uint64(1<<29)<<3), vint(1)...)), false},
		{"perm: group with an inner number 2^30 and non-minimal inner tags",
			irrPerm(enc(rec{8, 3, append(append(vint(uint64(1<<30)<<3), vint(1)...), []byte{0x80 | (8<<3 | 4), 0x00}...)})), true},
		{"perm: group, wrong end number", irrPerm(enc(rec{8, 3, enc(rec{9, 4, nil})})), false},
		{"perm: 10001 nested groups", irrPerm(nestedGroups(10001, 5)), true},
		{"perm: 10002 nested groups", irrPerm(nestedGroups(10002, 5)), false},
		{"perm: wire type 6", irrPerm(append(vint(9<<3|6), 0)), false},
		{"perm: 10-byte varint value 2^64-1", irrPerm(enc(rec{40, 0, vint(1<<64 - 1)})), true},
		{"perm: 11-byte varint", irrPerm(append(vint(40<<3), []byte{0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0}...)), false},
		{"user options: declared number, wrong wire type, and a group",
			enc(msg(1100, enc(rec{1, 2, lenb([]byte("n"))}, msg(3, enc(rec{1, 2, lenb([]byte("z"))}, rec{9, 3, enc(rec{1, 0, vint(1)}, rec{9, 4, nil})}))))), true},
	}
	for _, c := range cases {
		o := decodeCheck(t, c.name, c.bs)
		got := o.decoded && o.ok
		t.Logf("%-70s decoded=%v predicate=%v", c.name, o.decoded, o.ok)
		if got != c.wantOk {
			t.Errorf("%s: want predicate %v, got decoded=%v ok=%v model=%s", c.name, c.wantOk, o.decoded, o.ok, o.model)
		}
	}
}

// Random permission bodies (and user options), mostly well-formed records of random numbers,
// wire types, nested groups and non-minimal tags, with random corruption. Every decoded heap
// whose permission/options' unknown fields fail ufWire would be a counterexample to (b).
func randRecs(r *rand.Rand, depth int) []byte {
	var b []byte
	n := r.Intn(5)
	for i := 0; i < n; i++ {
		var num uint64
		switch r.Intn(5) {
		case 0, 1:
			num = uint64(1 + r.Intn(4))
		case 2:
			num = uint64(1 + r.Intn(200))
		case 3:
			num = uint64(1<<29 - 1 - r.Intn(2))
		default:
			num = uint64(r.Int63n(1 << 31))
		}
		wt := uint64(r.Intn(8))
		if r.Intn(4) > 0 && wt > 5 {
			wt = uint64(r.Intn(3))
		}
		tag := vint(num<<3 | wt)
		if r.Intn(6) == 0 { // non-minimal
			tag[len(tag)-1] |= 0x80
			tag = append(tag, 0)
		}
		b = append(b, tag...)
		switch wt {
		case 0:
			b = append(b, vint(r.Uint64()>>uint(r.Intn(64)))...)
		case 1:
			b = append(b, make([]byte, 8)...)
		case 5:
			b = append(b, make([]byte, 4)...)
		case 2:
			var body []byte
			if r.Intn(2) == 0 {
				body = []byte("ab")
			} else {
				body = randRecs(r, depth+1)
			}
			b = append(b, lenb(body)...)
		case 3:
			if depth < 4 {
				b = append(b, randRecs(r, depth+1)...)
			}
			en := num
			if r.Intn(10) == 0 {
				en++
			}
			b = append(b, vint(en<<3|4)...)
		}
	}
	if r.Intn(20) == 0 && len(b) > 0 { // corruption
		b[r.Intn(len(b))] ^= byte(1 << uint(r.Intn(8)))
	}
	if r.Intn(20) == 0 && len(b) > 0 {
		b = b[:r.Intn(len(b))]
	}
	return b
}

func TestDecoderRandom(t *testing.T) {
	r := rand.New(rand.NewSource(20261128))
	const N = 300000
	dec, okPerm, okOpts := 0, 0, 0
	for i := 0; i < N; i++ {
		var bs []byte
		if i%2 == 0 {
			ps := [][]byte{randRecs(r, 0)}
			if r.Intn(3) == 0 {
				ps = append(ps, randRecs(r, 0))
			}
			bs = irrPerm(ps...)
		} else {
			bs = enc(msg(1100, enc(rec{1, 2, lenb([]byte("n"))}, msg(3, randRecs(r, 0)))))
		}
		d := &pb.InternalRaftRequest{}
		if err := proto.Unmarshal(bs, d); err != nil {
			continue
		}
		dec++
		if p := d.AuthRoleGrantPermission.GetPerm(); p != nil {
			if err := ufWire(permSchema, p.ProtoReflect().GetUnknown()); err != nil {
				t.Fatalf("decoded permission's unknown fields not ufWire: %v\n input %x\n uf %x", err, bs, p.ProtoReflect().GetUnknown())
			}
			okPerm++
		}
		if o := d.AuthUserAdd.GetOptions(); o != nil {
			if err := ufWire(userOptsSchema, o.ProtoReflect().GetUnknown()); err != nil {
				t.Fatalf("decoded options' unknown fields not ufWire: %v\n input %x", err, bs)
			}
			okOpts++
		}
		if _, ok := irrModel(d); !ok {
			t.Fatalf("decoded heap with no model: %x", bs)
		}
		_ = decodeCheck(t, "random", bs)
	}
	t.Logf("%d random inputs, %d decoded; ufWire held of %d permissions and %d options", N, dec, okPerm, okOpts)
}
