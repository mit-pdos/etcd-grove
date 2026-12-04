package jsonpkgtest

import (
	"encoding/json"
	"flag"
	"fmt"
	"os"
	"strings"
	"testing"

	"models.lab/internal/stuck"
)

// The encoding/json model's element dispatch (models/encoding/json/model.go, unmarshalElems):
// Unmarshal into a **T, a *[]*T or a *[]T where *T has the generated methods, with no codec
// registered. Each case is run in the real build and in the model's (internal/jsonstreamtest/run.sh
// runs TestDispatch* in both); both must reproduce the transcript the real build wrote
// (testdata/elems.golden, `go test -run TestDispatchElems -update` in the real build): the error's
// nil-ness, and the target after the call, pointers and backing arrays compared with the ones before
// it (reused or new), lengths and capacities included.

var updateElems = flag.Bool("update", false, "write testdata/elems.golden (real build only)")

const elemsGolden = "testdata/elems.golden"

// Members is a named slice type of *Member (the dispatch takes any slice type).
type Members []*Member

func errStr(err error) string {
	if err != nil {
		return "err"
	}
	return "ok"
}

func memberStr(m Member) string {
	return fmt.Sprintf("{ID:%d PeerURLs:%#v IsLearner:%v Name:%q ClientURLs:%#v}",
		m.ID, m.PeerURLs, m.IsLearner, m.Name, m.ClientURLs)
}

// ptrStr describes p against the pointers olds held before the call: nil, the k'th old pointer
// (and what it holds now), or a new one.
func ptrStr(p *Member, olds []*Member) string {
	if p == nil {
		return "nil"
	}
	for k, o := range olds {
		if o == p {
			return fmt.Sprintf("old%d=%s", k, memberStr(*p))
		}
	}
	return "new=" + memberStr(*p)
}

// sliceHead describes a slice header: nil, or its length and capacity and whether its backing
// array is the old one's (compared at the first element of the whole capacity).
func sliceHead[E any](s, old []E) string {
	if s == nil {
		return "nil"
	}
	arr := "new"
	if cap(s) > 0 && cap(old) > 0 && &s[:cap(s)][0] == &old[:cap(old)][0] {
		arr = "same"
	}
	if cap(s) == 0 {
		arr = "empty"
	}
	return fmt.Sprintf("len=%d cap=%d arr=%s", len(s), cap(s), arr)
}

// The initial states of a *[]*Member: their pointers (the whole capacity's) are the olds.
func ptrSliceStates() map[string]func() []*Member {
	return map[string]func() []*Member{
		"nil":   func() []*Member { return nil },
		"empty": func() []*Member { return []*Member{} },
		"len2": func() []*Member {
			return []*Member{{ID: 10, MemberAttrs: MemberAttrs{Name: "a"}}, {ID: 11, RaftAttrs: RaftAttrs{PeerURLs: []string{"p"}}}}
		},
		"len1cap3": func() []*Member {
			s := []*Member{{ID: 20}, {ID: 21, MemberAttrs: MemberAttrs{Name: "stale1"}}, {ID: 22, MemberAttrs: MemberAttrs{Name: "stale2"}}}
			return s[:1]
		},
		"nilelem": func() []*Member { return []*Member{nil, {ID: 31}} },
	}
}

func valSliceStates() map[string]func() []Member {
	return map[string]func() []Member{
		"nil":   func() []Member { return nil },
		"empty": func() []Member { return []Member{} },
		"len2": func() []Member {
			return []Member{{ID: 10, MemberAttrs: MemberAttrs{Name: "a"}}, {ID: 11, RaftAttrs: RaftAttrs{PeerURLs: []string{"p"}}}}
		},
		"len1cap3": func() []Member {
			s := []Member{{ID: 20}, {ID: 21, MemberAttrs: MemberAttrs{Name: "stale1"}}, {ID: 22, MemberAttrs: MemberAttrs{Name: "stale2"}}}
			return s[:1]
		},
	}
}

var sliceInputs = []string{
	`[]`,
	` [ ] `,
	`null`,
	`[{"id":1}]`,
	`[{"id":1,"peerURLs":["u1","u2"],"name":"m1","clientURLs":["c"]},{"id":2},{"id":3,"isLearner":true}]`,
	`[null,{"id":2}]`,
	`[ {"id":1} , null ]`,
	`[{"id":"x","name":"q"},{"id":2}]`,
	`[1,{"id":2}]`,
	`[{"name":"only"}]`,
	`[{"ID":7,"PEERURLS":["k"]}]`,
	`[{},{},{},{},{},{}]`,
	`{}`,
	`"s"`,
	`7`,
	`[{"id":1}`,
	`[{"id":1},]`,
	``,
}

var ptrInputs = []string{
	`{"id":1,"peerURLs":["a"],"name":"n"}`,
	`{"peerURLs":["a"]}`,
	`null`,
	` null `,
	`{}`,
	`{"id":1`,
	`{"id":"x","name":"q"}`,
	`{"name":"q","id":-1}`,
	`5`,
	`[1]`,
	`"str"`,
	`true`,
	`{"id":2,"clientURLs":null,"peerURLs":[]}`,
}

func sortedKeys[V any](m map[string]V) []string {
	ks := make([]string, 0, len(m))
	for k := range m {
		ks = append(ks, k)
	}
	for i := range ks {
		for j := i + 1; j < len(ks); j++ {
			if ks[j] < ks[i] {
				ks[i], ks[j] = ks[j], ks[i]
			}
		}
	}
	return ks
}

// run calls f, failing the test unless it returns (a panic, or the model's stuck, is a difference
// here: the cases of this file are all modelled).
func run(t *testing.T, what string, f func()) {
	t.Helper()
	if o, p := stuck.Run(f); o != stuck.Returned {
		t.Errorf("%s: %v %v", what, o, p)
	}
}

// elemsTranscript runs every case and returns the transcript, one line per case.
func elemsTranscript(t *testing.T) []string {
	var out []string
	add := func(format string, a ...any) { out = append(out, fmt.Sprintf(format, a...)) }

	// **Member: a nil and a non-nil inner pointer (ReadMembers': a *Member with its ID set)
	for _, in := range ptrInputs {
		for _, start := range []string{"nil", "set"} {
			var m *Member
			if start == "set" {
				m = &Member{ID: 9, MemberAttrs: MemberAttrs{Name: "old", ClientURLs: []string{"c0"}}}
			}
			old := m
			var err error
			run(t, "**Member "+in, func() { err = json.Unmarshal([]byte(in), &m) })
			add("**Member %s %q: %s %s", start, in, errStr(err), ptrStr(m, []*Member{old}))
		}
	}
	// a nil **Member
	{
		var err error
		run(t, "nil **Member", func() { err = json.Unmarshal([]byte(`{}`), (**Member)(nil)) })
		add("nil **Member: %s", errStr(err))
	}
	// **Rec (its embedded Attrs, its Next pointer) and **Ctx (embedding Rec)
	for _, in := range []string{`{"id":3,"urls":["x"],"next":{"isLearner":true}}`, `null`, `{"next":null,"name":"z"}`, `{"id":[]}`} {
		var r *Rec
		var err error
		run(t, "**Rec "+in, func() { err = json.Unmarshal([]byte(in), &r) })
		s := "nil"
		if r != nil {
			s = fmt.Sprintf("{ID:%d URLs:%#v Learner:%v Name:%q Next:%v hidden:%d}", r.ID, r.URLs, r.Learner, r.Name, r.Next != nil && r.Next.Learner, r.hidden)
		}
		add("**Rec nil %q: %s %s", in, errStr(err), s)
		c := &Ctx{Promote: true}
		oc := c
		run(t, "**Ctx "+in, func() { err = json.Unmarshal([]byte(in), &c) })
		s = "nil"
		if c != nil {
			s = fmt.Sprintf("same=%v {ID:%d Name:%q Promote:%v}", c == oc, c.ID, c.Name, c.Promote)
		}
		add("**Ctx set %q: %s %s", in, errStr(err), s)
	}

	// *[]*Member
	states := ptrSliceStates()
	for _, in := range sliceInputs {
		for _, st := range sortedKeys(states) {
			s := states[st]()
			old := s
			olds := append([]*Member(nil), s[:cap(s)]...)
			var err error
			run(t, "*[]*Member "+st+" "+in, func() { err = json.Unmarshal([]byte(in), &s) })
			var es []string
			for _, p := range s {
				es = append(es, ptrStr(p, olds))
			}
			// the old capacity beyond the new length (Go leaves it as it was, or decoded into)
			var stale []string
			if cap(old) > 0 && cap(s) > 0 && &s[:cap(s)][0] == &old[:cap(old)][0] {
				for _, p := range s[len(s):cap(s)] {
					stale = append(stale, ptrStr(p, olds))
				}
			}
			add("*[]*Member %s %q: %s %s [%s] beyond=[%s]", st, in, errStr(err), sliceHead(s, old), strings.Join(es, " "), strings.Join(stale, " "))
		}
	}
	// a named slice type of *Member
	for _, in := range []string{`[{"id":5},null]`, `null`, `[]`} {
		ms := Members{{ID: 1}}
		olds := []*Member{ms[0]}
		var err error
		run(t, "*Members "+in, func() { err = json.Unmarshal([]byte(in), &ms) })
		var es []string
		for _, p := range ms {
			es = append(es, ptrStr(p, olds))
		}
		add("*Members len1 %q: %s nil=%v len=%d [%s]", in, errStr(err), ms == nil, len(ms), strings.Join(es, " "))
	}
	// a nil *[]*Member, a nil *[]Member
	{
		var err error
		run(t, "nil *[]*Member", func() { err = json.Unmarshal([]byte(`[]`), (*[]*Member)(nil)) })
		add("nil *[]*Member: %s", errStr(err))
		run(t, "nil *[]Member", func() { err = json.Unmarshal([]byte(`[]`), (*[]Member)(nil)) })
		add("nil *[]Member: %s", errStr(err))
	}

	// *[]Member
	vstates := valSliceStates()
	for _, in := range sliceInputs {
		for _, st := range sortedKeys(vstates) {
			s := vstates[st]()
			old := s
			var err error
			run(t, "*[]Member "+st+" "+in, func() { err = json.Unmarshal([]byte(in), &s) })
			var es []string
			for _, m := range s {
				es = append(es, memberStr(m))
			}
			var stale []string
			if cap(old) > 0 && cap(s) > 0 && &s[:cap(s)][0] == &old[:cap(old)][0] {
				for _, m := range s[len(s):cap(s)] {
					stale = append(stale, memberStr(m))
				}
			}
			add("*[]Member %s %q: %s %s [%s] beyond=[%s]", st, in, errStr(err), sliceHead(s, old), strings.Join(es, " "), strings.Join(stale, " "))
		}
	}
	// *[]Rec (Recs with an unexported field, kept) and *[]token (an unexported root)
	{
		rs := []Rec{{ID: 1, hidden: 5}}
		var err error
		run(t, "*[]Rec", func() { err = json.Unmarshal([]byte(`[{"name":"a"},{"id":2,"next":{}}]`), &rs) })
		var es []string
		for _, r := range rs {
			es = append(es, fmt.Sprintf("{ID:%d Name:%q Next:%v hidden:%d}", r.ID, r.Name, r.Next != nil, r.hidden))
		}
		add("*[]Rec len1: %s [%s]", errStr(err), strings.Join(es, " "))
		var ts []token
		run(t, "*[]token", func() { err = json.Unmarshal([]byte(`[{"v":"a","rv":1},{"rv":"no"}]`), &ts) })
		add("*[]token nil: %s %#v", errStr(err), ts)
	}
	return out
}

func TestDispatchElems(t *testing.T) {
	got := elemsTranscript(t)
	text := strings.Join(got, "\n") + "\n"
	if *updateElems {
		if modelBuild {
			t.Fatal("-update writes the real build's transcript: run it without the model")
		}
		if err := os.MkdirAll("testdata", 0o755); err != nil {
			t.Fatal(err)
		}
		if err := os.WriteFile(elemsGolden, []byte(text), 0o644); err != nil {
			t.Fatal(err)
		}
		return
	}
	want, err := os.ReadFile(elemsGolden)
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

// The shapes the element dispatch does not take stay as before: with no codec registered, stuck in
// the model (not modelled), where the real encoding/json decodes. Wrap has Rec's methods by
// promotion: the dispatch reaches them through *Wrap, and Rec's generated Unmarshal method is stuck
// for a *Wrap (as in TestDispatchPromoted).
func TestDispatchElemsStuck(t *testing.T) {
	cases := []struct {
		name string
		f    func() error
	}{
		{"***Member", func() error { var p **Member; return json.Unmarshal([]byte(`{"id":1}`), &p) }},
		{"*[]**Member", func() error { var s []**Member; return json.Unmarshal([]byte(`[{"id":1}]`), &s) }},
		{"*[][]Member", func() error { var s [][]Member; return json.Unmarshal([]byte(`[[{"id":1}]]`), &s) }},
		{"*[]Wrap", func() error { var s []Wrap; return json.Unmarshal([]byte(`[{"id":1,"extra":2}]`), &s) }},
		{"**Wrap", func() error { var p *Wrap; return json.Unmarshal([]byte(`{"id":1,"extra":2}`), &p) }},
		{"*[]*Wrap", func() error { var s []*Wrap; return json.Unmarshal([]byte(`[{"id":1}]`), &s) }},
	}
	for _, c := range cases {
		var err error
		o, p := stuck.Run(func() { err = c.f() })
		if !modelBuild {
			if o != stuck.Returned || err != nil {
				t.Errorf("real %s: %v %v %v", c.name, o, p, err)
			}
			continue
		}
		if o != stuck.Stuck {
			t.Errorf("model %s: %v %v %v (want stuck: not modelled)", c.name, o, p, err)
		}
	}
}
