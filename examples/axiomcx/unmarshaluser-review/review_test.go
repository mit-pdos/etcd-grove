// Package unmarshalreview: the non-author review of proto.UnmarshalUser.spec after its UTF-8 fix
// (Spec/google_golang_org/protobuf/proto/UnmarshalUser.lean; report
// notes/axiom-review/unmarshaluser-utf8.md). Every record the spec quantifies over that has a
// message (auth.ownUser) is built, marshalled, and unmarshalled into a *authpb.User holding
// garbage (prior Options, Roles, unknown fields, a Name aliasing the input), and the result is
// checked against auth.ownUserX: fields, nil unknown fields, Options nil iff optsUF = none,
// Options' unknown fields byte-for-byte, results not aliasing the input, the input unchanged.
// TestNoPasswordWithoutOptions shows the one record shape with no message (noPassword = true,
// optsUF = none), for which ownUserX is unsatisfiable; TestUnmarshalAlwaysReturns, that every
// input returns (so no choice of userEncode's bytes makes that triple vacuously true).
package unmarshalreview

import (
	"bytes"
	"math/rand"
	"sync"
	"testing"

	"go.etcd.io/etcd/api/v3/authpb"
	"google.golang.org/protobuf/encoding/protowire"
	"google.golang.org/protobuf/proto"
)

func deepGroup(num protowire.Number, n int) []byte {
	var b []byte
	for i := 0; i < n; i++ {
		b = protowire.AppendTag(b, num, protowire.StartGroupType)
	}
	for i := 0; i < n; i++ {
		b = protowire.AppendTag(b, num, protowire.EndGroupType)
	}
	return b
}

// optsUFs: unknown-field byte strings valid for UserAddOptions (ufWire userOptsSchema).
func optsUFs() map[string][]byte {
	m := map[string][]byte{}
	m["empty"] = []byte{}
	var v []byte
	v = protowire.AppendTag(v, 2, protowire.VarintType)
	v = protowire.AppendVarint(v, 7)
	m["varint2"] = v
	// field 1 with a wire type its decoder does not take (bool: varint only)
	var l []byte
	l = protowire.AppendTag(l, 1, protowire.BytesType)
	l = protowire.AppendBytes(l, []byte("xyz"))
	m["f1len"] = l
	var f []byte
	f = protowire.AppendTag(f, 1, protowire.Fixed32Type)
	f = protowire.AppendFixed32(f, 1)
	f = protowire.AppendTag(f, 1, protowire.Fixed64Type)
	f = protowire.AppendFixed64(f, 1)
	m["f1fixed"] = f
	var hi []byte
	hi = protowire.AppendTag(hi, protowire.MaxValidNumber, protowire.BytesType)
	hi = protowire.AppendBytes(hi, nil)
	m["maxnum"] = hi
	// a non-minimal varint value (kept verbatim)
	nm := protowire.AppendTag(nil, 3, protowire.VarintType)
	nm = append(nm, 0x80, 0x80, 0x00)
	m["nonminval"] = nm
	// a group with a non-minimal inner tag of number 2^31-1 and a non-minimal end tag
	g := protowire.AppendTag(nil, 9, protowire.StartGroupType)
	inner := protowire.EncodeTag(1<<31-1, protowire.VarintType)
	g = append(g, protowire.AppendVarint(nil, inner)...)
	g = append(g, 0x01)
	et := protowire.EncodeTag(9, protowire.EndGroupType)
	etb := protowire.AppendVarint(nil, et)
	etb[len(etb)-1] |= 0x80
	etb = append(etb, 0x00)
	g = append(g, etb...)
	m["groupnonmin"] = g
	m["deep10001"] = deepGroup(5, 10001)
	return m
}

type rec struct {
	name, pw   []byte
	roles      []string
	noPassword bool
	optsUF     []byte // nil: none
	hasOpts    bool
}

func (r rec) msg() *authpb.User {
	u := &authpb.User{Name: r.name, Password: r.pw, Roles: r.roles}
	if r.hasOpts {
		o := &authpb.UserAddOptions{NoPassword: r.noPassword}
		o.ProtoReflect().SetUnknown(r.optsUF)
		u.Options = o
	}
	return u
}

func records() []rec {
	var rs []rec
	names := [][]byte{nil, []byte("a"), []byte("\xff\x00binary"), bytes.Repeat([]byte("n"), 300)}
	rolesets := [][]string{nil, {""}, {"a", "b"}, {"été", "z", ""}}
	for _, n := range names {
		for _, rl := range rolesets {
			for _, np := range []bool{false, true} {
				if !np {
					rs = append(rs, rec{name: n, pw: n, roles: rl})
				}
				for _, uf := range optsUFs() {
					rs = append(rs, rec{name: n, pw: []byte("pw\xfe"), roles: rl, noPassword: np, optsUF: uf, hasOpts: true})
				}
			}
		}
	}
	return rs
}

func garbage(alias []byte) *authpb.User {
	g := &authpb.User{Name: alias[:len(alias)/2], Password: alias, Roles: []string{"old1", "old2", "old3"},
		Options: &authpb.UserAddOptions{NoPassword: true}}
	g.ProtoReflect().SetUnknown(protowire.AppendVarint(protowire.AppendTag(nil, 99, protowire.VarintType), 1))
	g.Options.ProtoReflect().SetUnknown([]byte{0x10, 0x01})
	return g
}

func check(t *testing.T, r rec, b []byte, p *authpb.User) {
	t.Helper()
	if !bytes.Equal(p.Name, r.name) || !bytes.Equal(p.Password, r.pw) {
		t.Fatalf("bytes fields: %q %q", p.Name, p.Password)
	}
	if len(p.Roles) != len(r.roles) {
		t.Fatalf("roles %q want %q", p.Roles, r.roles)
	}
	for i := range r.roles {
		if p.Roles[i] != r.roles[i] {
			t.Fatalf("roles %q want %q", p.Roles, r.roles)
		}
	}
	if p.ProtoReflect().GetUnknown() != nil {
		t.Fatalf("User unknown fields not nil: %x", p.ProtoReflect().GetUnknown())
	}
	if (p.Options != nil) != r.hasOpts {
		t.Fatalf("Options nil-ness: %v want %v", p.Options != nil, r.hasOpts)
	}
	if p.GetOptions().GetNoPassword() != r.noPassword {
		t.Fatalf("NoPassword")
	}
	if r.hasOpts && !bytes.Equal(p.Options.ProtoReflect().GetUnknown(), r.optsUF) {
		t.Fatalf("Options unknown: %x want %x", p.Options.ProtoReflect().GetUnknown(), r.optsUF)
	}
	// nothing decoded aliases the input
	save := append([]byte(nil), b...)
	for i := range b {
		b[i] ^= 0xff
	}
	if !bytes.Equal(p.Name, r.name) || !bytes.Equal(p.Password, r.pw) ||
		(r.hasOpts && !bytes.Equal(p.Options.ProtoReflect().GetUnknown(), r.optsUF)) {
		t.Fatalf("decoded fields alias the input")
	}
	copy(b, save)
}

func TestRecordsRoundTrip(t *testing.T) {
	n := 0
	for _, r := range records() {
		b, err := proto.Marshal(r.msg())
		if err != nil {
			t.Fatalf("Marshal: %v", err)
		}
		orig := append([]byte(nil), b...)
		// the prior message's byte fields alias b
		p := garbage(b)
		if err := proto.Unmarshal(b, p); err != nil {
			t.Fatalf("Unmarshal of Marshal output: %v (rec %+v)", err, r.optsUF)
		}
		if !bytes.Equal(b, orig) {
			t.Fatalf("Unmarshal wrote its input")
		}
		check(t, r, b, p)
		// the zero message as prior value too
		var z authpb.User
		if err := proto.Unmarshal(b, &z); err != nil {
			t.Fatal(err)
		}
		check(t, r, b, &z)
		// the Roles slice is the caller's: appending to it and sorting in place leaves the
		// next decode's result alone
		z.Roles = append(z.Roles, "x")
		n++
	}
	t.Logf("%d records round-trip", n)
}

// Group depth inside the nested Options is counted afresh (protowire.ConsumeFieldValue starts at
// DefaultRecursionLimit), not from the message depth: 10001 decodes inside User.Options, 10002
// fails (outside ufWire, the control).
func TestDeepGroupBoundInsideOptions(t *testing.T) {
	for _, d := range []int{10001, 10002} {
		r := rec{hasOpts: true, optsUF: deepGroup(5, d)}
		b, err := proto.Marshal(r.msg())
		if err != nil {
			t.Fatal(err)
		}
		var p authpb.User
		err = proto.Unmarshal(b, &p)
		t.Logf("depth %d: %v", d, err)
		if (err == nil) != (d == 10001) {
			t.Fatalf("depth %d: %v", d, err)
		}
	}
}

// Readers of b under a fraction: concurrent Unmarshals of one input (run with -race).
func TestConcurrentReaders(t *testing.T) {
	r := rec{name: []byte("n"), pw: []byte("p"), roles: []string{"a", "b"}, noPassword: true,
		hasOpts: true, optsUF: optsUFs()["groupnonmin"]}
	b, _ := proto.Marshal(r.msg())
	var wg sync.WaitGroup
	for i := 0; i < 16; i++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for j := 0; j < 200; j++ {
				var p authpb.User
				if err := proto.Unmarshal(b, &p); err != nil {
					t.Error(err)
					return
				}
				if !bytes.Equal(p.Name, r.name) || p.GetOptions().GetNoPassword() != true {
					t.Error("wrong")
					return
				}
			}
		}()
	}
	wg.Wait()
}

// The record shape with no message: noPassword = true with optsUF = none. auth.userOptsIs o true
// none is unsatisfiable (its nil disjunct needs b = false, its non-nil one ou = some _), so
// auth.ownUserX p x is too, and the triple's post is False there. In Go the shape does not exist:
// GetNoPassword() of a User whose Options is nil is false, whatever bytes it came from.
func TestNoPasswordWithoutOptions(t *testing.T) {
	u := &authpb.User{Name: []byte("a")}
	if u.GetOptions().GetNoPassword() {
		t.Fatal("unreachable")
	}
	var p authpb.User
	b, _ := proto.Marshal(u)
	if err := proto.Unmarshal(b, &p); err != nil || p.Options != nil || p.GetOptions().GetNoPassword() {
		t.Fatal("a nil-Options user decoded with NoPassword")
	}
}

// Every input makes proto.Unmarshal into a User return (nil or an error), never panic or loop:
// random and mutated byte strings. So for the record shape above no byte string userEncode could
// denote makes the triple (post False) hold: whichever it is, the run returns.
func TestUnmarshalAlwaysReturns(t *testing.T) {
	rng := rand.New(rand.NewSource(1))
	seeds := [][]byte{}
	for _, r := range records()[:40] {
		b, _ := proto.Marshal(r.msg())
		seeds = append(seeds, b)
	}
	ok, bad := 0, 0
	for i := 0; i < 200000; i++ {
		var b []byte
		if i%2 == 0 {
			b = make([]byte, rng.Intn(40))
			rng.Read(b)
		} else {
			s := seeds[rng.Intn(len(seeds))]
			b = append([]byte(nil), s...)
			if len(b) > 0 {
				b[rng.Intn(len(b))] = byte(rng.Intn(256))
			}
		}
		var p authpb.User
		if err := proto.Unmarshal(b, &p); err == nil {
			ok++
			if p.Options == nil && p.GetOptions().GetNoPassword() {
				t.Fatal("unreachable")
			}
		} else {
			bad++
		}
	}
	t.Logf("returned nil %d times, an error %d times, never a panic", ok, bad)
}

// Addendum (H1 fix, UserRec.npOk): every value etcd's auth store puts in authUsers is
// proto.Marshal of a real authpb.User (store.go:464,529,575,646,759 via UnsafePutUser), and any
// bytes that decode give NoPassword only through a non-nil Options, so a npOk witness exists for
// every stored value. UserAdd with a nil r.Options stores a non-nil empty Options (store.go:442-447):
// field 4 present, decoded as optsUF = some [], noPassword = false.
func TestStoredShapesHaveNpOkWitness(t *testing.T) {
	shapes := []*authpb.User{
		{Name: []byte("u"), Password: []byte("h"), Options: &authpb.UserAddOptions{NoPassword: false}}, // UserAdd, nil r.Options
		{Name: []byte("u"), Options: &authpb.UserAddOptions{NoPassword: true}},                         // UserAdd, NoPassword
		{Name: []byte("u"), Roles: []string{"a", "b"}, Password: []byte("h")},                          // pre-3.4 record, nil Options, then copied
	}
	for _, u := range shapes {
		b, err := proto.Marshal(u)
		if err != nil {
			t.Fatal(err)
		}
		var p authpb.User
		if err := proto.Unmarshal(b, &p); err != nil {
			t.Fatal(err)
		}
		if (p.Options != nil) != (u.Options != nil) || (p.GetOptions().GetNoPassword() && p.Options == nil) {
			t.Fatalf("shape %v decoded %v", u, &p)
		}
		t.Logf("%x: Options nil %v, NoPassword %v", b, p.Options == nil, p.GetOptions().GetNoPassword())
	}
}
