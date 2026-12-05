package jsonpkgtest

import (
	"bytes"
	"encoding/json"
	"fmt"
	"math/rand"
	"os"
	"strings"
	"testing"

	"models.lab/internal/stuck"
)

// The encoding/json model's element dispatch of Marshal (models/encoding/json/model.go,
// marshalElems; mit-pdos/etcd-grove#85, M1): Marshal and Encoder.Encode of a slice of *T where *T
// has the generated methods, with no codec registered. Each case is run in the real build and in
// the model's (internal/jsonstreamtest/run.sh runs TestDispatch* in both); both must reproduce the
// transcript the real build wrote (testdata/marshal_elems.golden, `go test -run
// TestDispatchMarshalElems -update` in the real build): the error's nil-ness, Marshal's bytes, and
// the bytes Encode writes (in one Write: the stream tests).

const marshalElemsGolden = "testdata/marshal_elems.golden"

// Slice types with encoding methods of their own: Go's encoding/json calls them, so the dispatch
// does not take them (stuck with no codec).
type msMarshalJSON []*Member

func (s msMarshalJSON) MarshalJSON() ([]byte, error) { return []byte(`"own"`), nil }

type msMarshalText []*Member

// msAppendText has encoding.TextAppender (which encoding/json/v2 calls before MarshalText): the
// dispatch does not take it (the review's CX2).
type msAppendText []*Member

func (s msAppendText) AppendText(b []byte) ([]byte, error) { return append(b, "own"...), nil }

func (s msMarshalText) MarshalText() ([]byte, error) { return []byte("own"), nil }

// A named pointer type has no methods: a slice of it is not taken.
type memberP *Member

// The strings the cases' names and URLs are drawn from: JSON's escapes (quote, backslash, the
// control characters), HTML's (<, >, &: Marshal and a default Encoder escape them), U+2028 and
// U+2029 (escaped), non-ASCII, and invalid UTF-8 (written as U+FFFD).
var marshalStrs = []string{
	"", "a", "m1", "http://10.0.0.1:2380", "https://[::1]:2380/x?y=1&z=2",
	`"`, `\`, `a"b\c`, "\x00", "\x01\x1f", "\n\r\t\b\f", "\x7f",
	"<script>", "a&b", ">", "\u2028", "\u2029", "é", "日本", "😀",
	"\xff", "a\xc0b", "\xed\xa0\x80", "/", "\u00a0",
}

// rawNest is a Raw whose RawMessage nests k arrays.
func rawNest(k int) *Raw {
	return &Raw{R: json.RawMessage(strings.Repeat("[", k) + strings.Repeat("]", k))}
}

func randStr(r *rand.Rand) string {
	var b strings.Builder
	for k := r.Intn(4); k > 0; k-- {
		b.WriteString(marshalStrs[r.Intn(len(marshalStrs))])
	}
	return b.String()
}

func randURLs(r *rand.Rand) []string {
	switch r.Intn(4) {
	case 0:
		return nil
	case 1:
		return []string{}
	}
	us := make([]string, 1+r.Intn(3))
	for i := range us {
		us[i] = randStr(r)
	}
	return us
}

func randMember(r *rand.Rand) *Member {
	if r.Intn(6) == 0 {
		return nil
	}
	ids := []MemberID{0, 1, 0x8e9e05c52164694d, 1<<63 - 1, 1 << 63, 1<<64 - 1}
	return &Member{
		ID:          ids[r.Intn(len(ids))],
		RaftAttrs:   RaftAttrs{PeerURLs: randURLs(r), IsLearner: r.Intn(2) == 0},
		MemberAttrs: MemberAttrs{Name: randStr(r), ClientURLs: randURLs(r)},
	}
}

// marshalLine is one case's line: Marshal's error and bytes, Encode's error and the bytes written.
func marshalLine(t *testing.T, name string, v any) string {
	var b []byte
	var err error
	run(t, "Marshal "+name, func() { b, err = json.Marshal(v) })
	var buf bytes.Buffer
	var eerr error
	run(t, "Encode "+name, func() { eerr = json.NewEncoder(&buf).Encode(v) })
	return fmt.Sprintf("%s: %s %q | %s %q", name, errStr(err), b, errStr(eerr), buf.String())
}

func marshalElemsTranscript(t *testing.T) []string {
	var out []string
	add := func(name string, v any) { out = append(out, marshalLine(t, name, v)) }

	m1 := &Member{ID: 1, RaftAttrs: RaftAttrs{PeerURLs: []string{"http://a:2380"}}, MemberAttrs: MemberAttrs{Name: "m1"}}
	m2 := &Member{ID: 2, RaftAttrs: RaftAttrs{IsLearner: true}}
	esc := &Member{ID: 3, MemberAttrs: MemberAttrs{Name: "<a&b>\"\\\u2028\x00\xff", ClientURLs: []string{"x<y"}}}

	// nil vs empty, nil elements, one and many elements, escapes
	add("nil []*Member", []*Member(nil))
	add("empty []*Member", []*Member{})
	add("empty cap 3 []*Member", make([]*Member, 0, 3))
	add("[m1]", []*Member{m1})
	add("[m1 m2]", []*Member{m1, m2})
	add("[nil]", []*Member{nil})
	add("[nil nil]", []*Member{nil, nil})
	add("[m1 nil m2]", []*Member{m1, nil, m2})
	add("[esc]", []*Member{esc})
	add("[m1 m1]", []*Member{m1, m1})
	add("len 2 of cap 4", append(make([]*Member, 0, 4), m2, m1))
	add("subslice [1:]", []*Member{m1, m2, esc}[1:])
	// a named slice type (no methods of its own), and the other roots
	add("nil Members", Members(nil))
	add("Members", Members{m1, nil})
	add("[]*Rec", []*Rec{{ID: 1, Attrs: Attrs{URLs: []string{"a"}}, Name: "n", hidden: 7}, nil})
	add("[]*Ctx", []*Ctx{{Rec: Rec{ID: 2, Next: &Attrs{}}, Promote: true}, {}})
	add("[]*Batch", []*Batch{{Recs: []Rec{{ID: 1}}, Ptr: &Rec{Name: "p"}}, {}})
	add("[]*token", []*token{{Version: "v1", Rev: 3}, nil})
	add("empty []*token", []*token{})
	// *Wrap has *Rec's generated method by promotion: the dispatch takes []*Wrap, and its elements
	// are stuck (TestDispatchMarshalElemsStuck), but a nil or empty one, or a nil element, calls no
	// method: as Go's
	add("nil []*Wrap", []*Wrap(nil))
	add("empty []*Wrap", []*Wrap{})
	add("[]*Wrap{nil}", []*Wrap{nil})
	// an element nesting maxNesting-1 deep: 1 + 9998 inside the struct, and the slice's `[` makes
	// 10000, Go's limit (one deeper is TestDispatchMarshalElemsStuck's)
	add("[]*Raw depth 9999", []*Raw{rawNest(9998)})
	add("[]*Raw shallow", []*Raw{{R: json.RawMessage(`[{"a":"[["}]`)}, nil})

	// seeded random slices of members, the same in both builds
	r := rand.New(rand.NewSource(85))
	for k := 0; k < 400; k++ {
		var ms []*Member
		switch r.Intn(8) {
		case 0: // nil
		case 1:
			ms = []*Member{}
		default:
			ms = make([]*Member, 1+r.Intn(5))
			for i := range ms {
				ms[i] = randMember(r)
			}
		}
		add(fmt.Sprintf("random %d", k), ms)
	}
	return out
}

func TestDispatchMarshalElems(t *testing.T) {
	got := marshalElemsTranscript(t)
	text := strings.Join(got, "\n") + "\n"
	if *updateElems {
		if modelBuild {
			t.Fatal("-update writes the real build's transcript: run it without the model")
		}
		if err := os.MkdirAll("testdata", 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(marshalElemsGolden, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
		return
	}
	want, err := os.ReadFile(marshalElemsGolden)
	if err != nil {
		t.Fatal(err)
	}
	wl := strings.Split(strings.TrimSuffix(string(want), "\n"), "\n")
	if len(wl) != len(got) {
		t.Fatalf("%d cases, the golden transcript has %d", len(got), len(wl))
	}
	bad := 0
	for i := range got {
		if got[i] != wl[i] {
			bad++
			if bad <= 20 {
				t.Errorf("case %d:\n got  %s\n want %s", i, got[i], wl[i])
			}
		}
	}
	if bad > 0 {
		t.Fatalf("%d of %d cases differ from the real encoding/json's", bad, len(got))
	}
	t.Logf("%d cases as the real encoding/json", len(got))
}

// The shapes the marshal dispatch does not take stay as before: with no codec registered, stuck in
// the model (not modelled), where the real encoding/json encodes. Wrap has Rec's methods by
// promotion: the dispatch reaches *Rec's generated method through a *Wrap, which is stuck for a
// *Wrap (as in TestDispatchPromoted).
func TestDispatchMarshalElemsStuck(t *testing.T) {
	m := &Member{ID: 1}
	cases := []struct {
		name    string
		v       any
		realErr bool // the real encoding/json returns an error (else nil)
	}{
		{"[]Member", []Member{{ID: 1}}, false},
		{"[]**Member", []**Member{&m}, false},
		{"[][]*Member", [][]*Member{{m}}, false},
		{"[]memberP", []memberP{m}, false},
		{"[]any", []any{m}, false},
		{"[1]*Member", [1]*Member{m}, false},
		{"msMarshalJSON", msMarshalJSON{m}, false},
		{"msMarshalText", msMarshalText{m}, false},
		{"msAppendText", msAppendText{m}, false},
		{"nil msAppendText", msAppendText(nil), false},
		// an element nesting 10000 deep (1 + 9999): Go's depth error inside the slice
		{"[]*Raw depth 10000", []*Raw{rawNest(9999)}, true},
		{"[]*Wrap", []*Wrap{{Rec: Rec{ID: 1}, Extra: 2}}, false},
	}
	for _, c := range cases {
		var err error
		o, p := stuck.Run(func() { _, err = json.Marshal(c.v) })
		if !modelBuild {
			if o != stuck.Returned || (err != nil) != c.realErr {
				t.Errorf("real %s: %v %v %v", c.name, o, p, err)
			}
			continue
		}
		if o != stuck.Stuck {
			t.Errorf("model %s: %v %v %v (want stuck: not modelled)", c.name, o, p, err)
		}
	}
}

// Encoder.SetEscapeHTML(false) is not modelled (stuck): Go then writes '<', '>' and '&' in strings
// unescaped, where every route of the model escapes them (notes/axiom-review/json-marshal-elems.md,
// CX4). The real encoding/json's output is checked too, so the case stays one the model would get
// wrong.
func TestEncodeEscapeHTMLOff(t *testing.T) {
	v := []*Member{{ID: 1, MemberAttrs: MemberAttrs{Name: "<a&b>"}}}
	var buf strings.Builder
	var err error
	o, p := stuck.Run(func() {
		enc := json.NewEncoder(&buf)
		enc.SetEscapeHTML(false)
		err = enc.Encode(v)
	})
	if !modelBuild {
		if o != stuck.Returned || err != nil || !strings.Contains(buf.String(), "<a&b>") {
			t.Errorf("real: %v %v %v %q", o, p, err, buf.String())
		}
		return
	}
	if o != stuck.Stuck {
		t.Errorf("model: %v %v %v %q (want stuck: not modelled)", o, p, err, buf.String())
	}
}
