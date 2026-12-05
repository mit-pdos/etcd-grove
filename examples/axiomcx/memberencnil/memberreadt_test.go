package memberencnil

// The save-and-read test of the two membership-backend axioms after B3 (2026-12-04, coordinator-E
// #50 7419009237; notes/axiom-review/member-readt-b3.md, member-save-b3.md): members saved through
// etcd's real `schema.NewMembershipBackend(lg, be).MustSaveMemberToBackend(m)` into a real backend
// (`betesting.NewDefaultTmpBackend`) are read back through the real `MustReadMembersFromBackend()`,
// and each is compared with what the Lean statements predict:
//
//   - the saved bytes (read raw from the `members` bucket) are `membership.memberEncB` of the member
//     at its peer-URL slice's nil-ness (`MustSaveMemberToBackend.spec`, `apply.memberEnc`,
//     `memberAt`'s `peerNil ↔ pu = nil`);
//   - each value decodes without error under `membership.memDecodeT ⟨id,[],false,[],[],true⟩`
//     (mirrored below, `memDecodeT`), and the read record holds what it decodes: ID the key, peer
//     and client URLs, name, learner flag, each URL slice nil iff the decoder's `peerNil`/`clientNil`
//     (`MustReadMembersFromBackend.spec`'s `membersReadT`, `memDecPostT`, which claims only the `→`
//     direction of the nil-ness; the test checks `↔`);
//   - the removed map holds the deleted ids (`removedMap`).
//
// `memDecodeT` is a transcription of `membership.memDecodeT`/`memRunT`/`decMember` and the helpers'
// pure forms (`Proof/go_etcd_io/etcd/server/v3/etcdserver/api/membership/JsonDecMemberT.lean`) over
// models.lab/jsoncodec's Go helpers, each the function whose proved spec is the pure form it stands
// for (`Net/Spec/models_lab/jsoncodec/`: `At` ~ `jAt`, `Scan`/`ValueEnd` ~ `jEnd`, `Empty` ~ `jEmpty`,
// `Next` ~ `jNext`, `Str` ~ `unqFrom`/`unqEnd`, `Uint` ~ `uintRes`, `String`, `Bool`), each premise the
// pure form checks (an index in range, a complete value) checked here too, so that a `none` of the
// Lean definition is `stuck` here. TestMemDecodeTMirror checks the mirror against real
// encoding/json on hand-written values (escapes, `null`, `[]`, missing, case-folded and repeated
// keys, wrong kinds).

import (
	"bytes"
	"encoding/json"
	"math/rand"
	"strings"
	"testing"

	"go.etcd.io/etcd/client/pkg/v3/types"
	"go.etcd.io/etcd/server/v3/etcdserver/api/membership"
	"go.etcd.io/etcd/server/v3/storage/backend"
	betesting "go.etcd.io/etcd/server/v3/storage/backend/testing"
	"go.etcd.io/etcd/server/v3/storage/schema"
	"go.uber.org/zap"
	"models.lab/jsoncodec"
)

// memSt is `membership.MemSt` (its `m` without `peerNil`, which the decoder never sets).
type memSt struct {
	id                 uint64
	peers, clients     []string
	learner            bool
	name               string
	peerNil, clientNil bool
	err                bool
}

// Outcomes of the mirror: `ok` (`memDecodeT = some st`), `bad` (`none`: invalid bytes or an error
// recorded), `stuck` (`memRunT = none` on valid bytes: the model gets stuck).
const (
	ok    = 0
	bad   = 1
	stuck = 2
)

func jAt(b []byte, i uint64) (uint64, byte, bool) {
	if i > uint64(len(b)) {
		return 0, 0, false
	}
	j := jsoncodec.SkipSpace(b, i)
	if j >= uint64(len(b)) {
		return 0, 0, false
	}
	return j, b[j], true
}

func jEnd(b []byte, j uint64) (uint64, bool) {
	if j > uint64(len(b)) {
		return 0, false
	}
	st, n := jsoncodec.Scan(b[j:], true)
	if st != jsoncodec.Done {
		return 0, false
	}
	return j + n, true
}

func jEmpty(b []byte, j uint64) (bool, uint64, bool) {
	if j >= uint64(len(b)) {
		return false, 0, false
	}
	k := jsoncodec.SkipSpace(b, j+1)
	if k >= uint64(len(b)) {
		return false, 0, false
	}
	if b[k] == ']' || b[k] == '}' {
		return true, k + 1, true
	}
	return false, j + 1, true
}

func jNext(b []byte, k uint64) (bool, uint64, bool) {
	j, c, okA := jAt(b, k)
	if !okA {
		return false, 0, false
	}
	return c == ',', j + 1, true
}

// jMem: the key (`unqFrom`) and the index after the colon; `Str` returns `unqEnd + 1`.
func jMem(b []byte, k uint64) (string, uint64, bool) {
	if k > uint64(len(b)) {
		return "", 0, false
	}
	j := jsoncodec.SkipSpace(b, k)
	if j >= uint64(len(b)) || b[j] != '"' {
		return "", 0, false
	}
	key, e := jsoncodec.Str(b, j)
	if e-1 >= uint64(len(b)) {
		return "", 0, false
	}
	return key, jsoncodec.SkipSpace(b, e) + 1, true
}

func jStr(b []byte, i uint64) (string, uint64, uint64, bool) {
	j, c, okA := jAt(b, i)
	if !okA {
		return "", 0, 0, false
	}
	if c == '"' {
		s, k := jsoncodec.Str(b, j)
		return s, jsoncodec.Set, k, true
	}
	k, okE := jEnd(b, j)
	if !okE {
		return "", 0, 0, false
	}
	if c == 'n' {
		return "", jsoncodec.Keep, k, true
	}
	return "", jsoncodec.TypeErr, k, true
}

func jBool(b []byte, i uint64) (bool, uint64, uint64, bool) {
	j, _, okA := jAt(b, i)
	if !okA {
		return false, 0, 0, false
	}
	if _, okE := jEnd(b, j); !okE {
		return false, 0, 0, false
	}
	v, s, k := jsoncodec.Bool(b, j)
	return v, s, k, true
}

func jUint(b []byte, i uint64) (uint64, uint64, uint64, bool) {
	j, _, okA := jAt(b, i)
	if !okA {
		return 0, 0, 0, false
	}
	if _, okE := jEnd(b, j); !okE {
		return 0, 0, 0, false
	}
	v, s, k := jsoncodec.Uint(b, j, ^uint64(0))
	return v, s, k, true
}

// sres is `membership.SRes`: keep, null, or an array.
type sres struct {
	kind int // 0 keep, 1 null, 2 arr
	xs   []string
}

func strsLoop(b []byte, fuel int, k uint64, acc []string, er bool) ([]string, bool, uint64, bool) {
	for ; fuel > 0; fuel-- {
		y, s, k1, okS := jStr(b, k)
		if !okS {
			return nil, false, 0, false
		}
		more, k2, okN := jNext(b, k1)
		if !okN {
			return nil, false, 0, false
		}
		if s != jsoncodec.Set {
			y = ""
		}
		acc = append(acc, y)
		er = er || s == jsoncodec.TypeErr
		if !more {
			return acc, er, k2, true
		}
		k = k2
	}
	return nil, false, 0, false
}

func decStrs(b []byte, i uint64, isNil bool) (sres, bool, uint64, bool) {
	j, c, okA := jAt(b, i)
	if !okA {
		return sres{}, false, 0, false
	}
	if c == 'n' {
		return sres{kind: 1}, false, j + 4, true
	}
	if c != '[' {
		k, okE := jEnd(b, j)
		return sres{kind: 0}, true, k, okE
	}
	e, k, okM := jEmpty(b, j)
	if !okM {
		return sres{}, false, 0, false
	}
	if e {
		return sres{kind: 2, xs: []string{}}, false, k, true
	}
	if !isNil {
		return sres{}, false, 0, false // stuck: a non-empty array into a set slice
	}
	xs, er, k2, okL := strsLoop(b, len(b)+1, k, []string{}, false)
	return sres{kind: 2, xs: xs}, er, k2, okL
}

func (r sres) apply(xs []string, n bool) ([]string, bool) {
	switch r.kind {
	case 1:
		return nil, true
	case 2:
		return r.xs, false
	}
	return xs, n
}

// memFieldOf: 0 id, 1 peer, 2 learner, 3 name, 4 client, -1 none.
func memFieldOf(key string) int {
	names := []string{"id", "peerURLs", "isLearner", "name", "clientURLs"}
	for f, n := range names {
		if key == n {
			return f
		}
	}
	for f, n := range names {
		if strings.EqualFold(key, n) {
			return f
		}
	}
	return -1
}

func memField(b []byte, i uint64, st memSt, f int) (memSt, uint64, bool) {
	switch f {
	case 0:
		v, s, k, okU := jUint(b, i)
		if s == jsoncodec.Set {
			st.id = v
		}
		st.err = st.err || s == jsoncodec.TypeErr
		return st, k, okU
	case 2:
		v, s, k, okB := jBool(b, i)
		if s == jsoncodec.Set {
			st.learner = v
		}
		st.err = st.err || s == jsoncodec.TypeErr
		return st, k, okB
	case 3:
		v, s, k, okS := jStr(b, i)
		if s == jsoncodec.Set {
			st.name = v
		}
		st.err = st.err || s == jsoncodec.TypeErr
		return st, k, okS
	case 1:
		r, er, k, okD := decStrs(b, i, st.peerNil)
		st.peers, st.peerNil = r.apply(st.peers, st.peerNil)
		st.err = st.err || er
		return st, k, okD
	default:
		r, er, k, okD := decStrs(b, i, st.clientNil)
		st.clients, st.clientNil = r.apply(st.clients, st.clientNil)
		st.err = st.err || er
		return st, k, okD
	}
}

func memMember(b []byte, i uint64, key string, st memSt) (memSt, uint64, bool) {
	if f := memFieldOf(key); f >= 0 {
		return memField(b, i, st, f)
	}
	if i > uint64(len(b)) {
		return st, 0, false
	}
	k, okE := jEnd(b, jsoncodec.SkipSpace(b, i))
	return st, k, okE
}

func memLoop(b []byte, fuel int, k uint64, st memSt) (memSt, bool) {
	for ; fuel > 0; fuel-- {
		key, k1, okM := jMem(b, k)
		if !okM {
			return st, false
		}
		st2, k2, okF := memMember(b, k1, key, st)
		if !okF {
			return st, false
		}
		more, k3, okN := jNext(b, k2)
		if !okN {
			return st, false
		}
		st = st2
		if !more {
			return st, true
		}
		k = k3
	}
	return st, false
}

func decMember(b []byte, st memSt) (memSt, bool) {
	j, c, okA := jAt(b, 0)
	if !okA {
		return st, false
	}
	if c == 'n' {
		return st, true
	}
	if c != '{' {
		_, okE := jEnd(b, j)
		st.err = true
		return st, okE
	}
	e, k, okM := jEmpty(b, j)
	if !okM {
		return st, false
	}
	if e {
		return st, true
	}
	return memLoop(b, len(b)+1, k, st)
}

// memDecodeT is `membership.memDecodeT ⟨id, [], false, [], [], true⟩ v`, with `stuck` for valid bytes
// on which `memRunT` is `none`.
func memDecodeT(id uint64, v []byte) (memSt, int) {
	if !jsoncodec.Valid(v) {
		return memSt{}, bad
	}
	st, okR := decMember(v, memSt{id: id, peers: []string{}, clients: []string{}, peerNil: true, clientNil: true})
	if !okR {
		return memSt{}, stuck
	}
	if st.err {
		return memSt{}, bad
	}
	return st, ok
}

// sameRecord: the member `m` holds the decoded `st` (ID, fields, URL slices' contents and nil-ness).
func sameRecord(m *membership.Member, st memSt) bool {
	return m != nil && uint64(m.ID) == st.id && m.IsLearner == st.learner && m.Name == st.name &&
		eqStrs(m.PeerURLs, st.peers) && eqStrs(m.ClientURLs, st.clients) &&
		(m.PeerURLs == nil) == st.peerNil && (m.ClientURLs == nil) == st.clientNil
}

func eqStrs(a, b []string) bool {
	if len(a) != len(b) {
		return false
	}
	for i := range a {
		if a[i] != b[i] {
			return false
		}
	}
	return true
}

// TestMemDecodeTMirror: the mirror against real encoding/json (`json.Unmarshal(v, &m)`, m preset to
// `&Member{ID: id}`, as `snapshotmeta.ReadMembers`) on hand-written values: where the mirror decodes,
// real encoding/json decodes to the same record without error; where it says `bad`, real
// encoding/json errs; `stuck` is the model's refusal (no claim). The expected outcome of each value is
// stated too, so that a change of the mirror that makes it vacuous fails.
func TestMemDecodeTMirror(t *testing.T) {
	q := string(rune(92)) // backslash
	cases := []struct {
		v    string
		want int
	}{
		{`{"id":1,"peerURLs":null}`, ok},
		{`{"id":1,"peerURLs":[]}`, ok},
		{`{"id":1}`, ok},
		{`{}`, ok},
		{` { "id" : 7 , "peerURLs" : [ "a" , "b" ] , "isLearner" : true , "name" : "n" , "clientURLs" : [ "c" ] } `, ok},
		{`{"id":18446744073709551615,"peerURLs":["x"]}`, ok},
		{`{"id":18446744073709551616}`, bad},
		{`{"id":-1}`, bad},
		{`{"id":1.5}`, bad},
		{`{"id":"1"}`, bad},
		{`{"id":null,"name":null,"isLearner":null}`, ok},
		{`{"ID":3,"PEERURLS":["p"],"IsLearner":true,"NAME":"x","ClientUrls":["c"]}`, ok},
		{`{"id":1,"name":"a` + q + `u0026b` + q + `u003c` + q + `"` + q + q + q + `n` + q + `u2028` + q + `ufffd` + q + `ud83d` + q + `ude00` + q + `ud800x"}`, ok},
		{"{\"id\":1,\"name\":\"\xff\xc3\xed\xa0\x80é\"}", ok},
		{`{"id":1,"peerURLs":"x"}`, bad},
		{`{"id":1,"peerURLs":[1]}`, bad},
		{`{"id":1,"peerURLs":[null,"a"]}`, ok},
		{`{"id":1,"isLearner":1}`, bad},
		{`{"id":1,"name":5}`, bad},
		{`{"id":1,"other":{"a":[1,2]},"name":"z"}`, ok},
		{`{"id":1,"peerURLs":["a"],"peerURLs":["b"]}`, stuck},
		{`{"id":1,"peerURLs":["a"],"PeerURLs":["b"]}`, stuck},
		{`{"id":1,"peerURLs":["a"],"peerURLs":null}`, ok},
		{`{"id":1,"peerURLs":["a"],"peerURLs":[]}`, ok},
		{`{"id":1,"peerURLs":null,"peerURLs":["b"]}`, ok},
		{`{"id":1,"id":2}`, ok},
		// review-item2 (2026-12-04): the peer URLs' nil-ness where the decoder says non-nil.
		{`{"id":1,"peerURLs":[ ]}`, ok},
		{"{\"id\":1,\"peerURLs\":[\t\n\r ]}", ok},
		{`{"id":1,"PeerURLs":[]}`, ok},
		{`{"id":1,"peerurls":[]}`, ok},
		{`{"id":1,"PEERURLS":["a"]}`, ok},
		{`{"id":1,"peerURL` + q + `u017f":[]}`, ok}, // U+017F folds to s
		{"{\"id\":1,\"peerURLſ\":[]}", ok},
		{`{"id":1,"peerURLs":null,"peerURLs":[]}`, ok},
		{`{"id":1,"peerURLs":[],"peerURLs":null}`, ok},
		{`{"id":1,"peerURLs":[],"PeerURLs":null}`, ok},
		{`{"id":1,"peerURLs":null,"PEERURLS":[ ]}`, ok},
		{`{"id":1,"peerURLs":[],"peerURLs":[]}`, ok},
		{`{"id":1,"peerURLs":["a"],"peerURLs":[ ]}`, ok},
		{`{"id":1,"peerURLs":[],"peerURLs":["b"]}`, stuck},
		{`{"id":1,"peerURLs":[],"peerURLs":true}`, bad},
		{`{"id":1,"peerURLs":{}}`, bad},
		{`{"id":1,"peerURLs":[""]}`, ok},
		{`{"id":1,"peerURLs":[null]}`, ok},
		{"{\"id\":1,\"peerURLs\":[\"\xff\xfe\"]}", ok},
		{`{"id":1,"RaftAttributes":{"peerURLs":["a"]}}`, ok},
		{`{"id":1,"RaftAttributes":{"peerURLs":[]},"peerURLs":[]}`, ok},
		{`{"id":1,"Attributes":{"clientURLs":[]}}`, ok},
		{`{"id":1,"peer_urls":[]}`, ok},
		{`[1]`, bad},
		{`"x"`, bad},
		{`{"id":1`, bad},
		{`{"id":1}x`, bad},
	}
	for _, c := range cases {
		st, out := memDecodeT(9, []byte(c.v))
		if out != c.want {
			t.Errorf("%q: mirror outcome %d, want %d", c.v, out, c.want)
			continue
		}
		m := &membership.Member{ID: types.ID(9)}
		err := json.Unmarshal([]byte(c.v), &m)
		switch out {
		case ok:
			if err != nil || !sameRecord(m, st) {
				t.Errorf("%q: mirror %+v, json.Unmarshal %#v (err %v)", c.v, st, m, err)
			}
		case bad:
			if err == nil {
				t.Errorf("%q: mirror bad, json.Unmarshal no error: %#v", c.v, m)
			}
		}
	}
	// `null`: the struct decoder leaves the record (ok), but `json.Unmarshal` into the `**Member`
	// sets the pointer nil; `membersDecode` excludes such a value (`memberEnc` is an object).
	m := &membership.Member{ID: types.ID(9)}
	if st, out := memDecodeT(9, []byte("null")); out != ok || st.id != 9 {
		t.Fatalf("null: %+v %d", st, out)
	}
	if err := json.Unmarshal([]byte("null"), &m); err != nil || m != nil {
		t.Fatalf("null: json.Unmarshal %#v %v", m, err)
	}
}

// TestMemberSaveReadT: 20000 random members (TestMemberEncBDiff's generator), saved through the
// real MustSaveMemberToBackend into a real backend, 50 per round, one deleted per round; the raw
// bytes are memberEncB's, each value decodes under memDecodeT, MustReadMembersFromBackend's records
// are memDecodeT's, keyed by the id, and its removed map holds the deleted ids.
func TestMemberSaveReadT(t *testing.T) {
	be, _ := betesting.NewDefaultTmpBackend(t)
	defer betesting.Close(t, be)
	mb := schema.NewMembershipBackend(zap.NewNop(), be)
	mb.MustCreateBackendBuckets()
	r := rand.New(rand.NewSource(2))
	ids := []uint64{0, 1, 9, 10, 0x1234, 1<<63 - 1, 1 << 63, ^uint64(0)}
	nonEmptyNil, total, emptyPeer := 0, 0, 0
	for round := 0; round < 400; round++ {
		saved := map[uint64]*membership.Member{}
		for i := 0; i < 50; i++ {
			id := ids[r.Intn(len(ids))]
			if r.Intn(2) == 0 {
				id = r.Uint64()
			}
			m := &membership.Member{ID: types.ID(id),
				RaftAttributes: membership.RaftAttributes{PeerURLs: randSlice(r), IsLearner: r.Intn(2) == 0},
				Attributes:     membership.Attributes{Name: randStr(r), ClientURLs: randSlice(r)}}
			mb.MustSaveMemberToBackend(m)
			saved[id] = m // a later save of the same id overwrites
			total++
		}
		var del uint64
		for id := range saved {
			del = id
			break
		}
		mb.MustDeleteMemberFromBackend(types.ID(del))
		delete(saved, del)

		raw := rawMembers(be)
		if len(raw) != len(saved) {
			t.Fatalf("round %d: %d values in the bucket, %d saved", round, len(raw), len(saved))
		}
		members, removed := mb.MustReadMembersFromBackend()
		if len(members) != len(saved) || len(removed) != 1 || !removed[types.ID(del)] {
			t.Fatalf("round %d: read %d members, removed %v; saved %d, deleted %x", round, len(members), removed, len(saved), del)
		}
		for id, m := range saved {
			v, okK := raw[types.ID(id).String()]
			if !okK {
				t.Fatalf("no value under %x", id)
			}
			if want := memberEncB(m.PeerURLs == nil, id, m.PeerURLs, m.IsLearner, m.Name, m.ClientURLs); !bytes.Equal(v, want) {
				t.Fatalf("member %#v: saved %q, memberEncB %q", m, v, want)
			}
			st, out := memDecodeT(id, v)
			if out != ok {
				t.Fatalf("member %#v: saved %q, memDecodeT outcome %d", m, v, out)
			}
			if st.id != id {
				t.Fatalf("%q: decoded id %x, key %x", v, st.id, id)
			}
			got := members[types.ID(id)]
			if !sameRecord(got, st) {
				t.Fatalf("saved %q: read %#v, memDecodeT %+v", v, got, st)
			}
			if st.peerNil && m.PeerURLs != nil {
				t.Fatalf("saved %q: empty non-nil peer URLs read nil", v)
			}
			// review-item2: a saved non-nil peer slice (`[]` included) decodes non-nil and reads non-nil.
			if m.PeerURLs != nil && (st.peerNil || got.PeerURLs == nil) {
				t.Fatalf("saved %q: non-nil peer URLs, decoder peerNil %v, read %#v", v, st.peerNil, got.PeerURLs)
			}
			if m.PeerURLs != nil && len(m.PeerURLs) == 0 {
				emptyPeer++
			}
			if m.ClientURLs != nil && len(m.ClientURLs) == 0 {
				nonEmptyNil++
			}
		}
		if err := mb.TrimMembershipFromBackend(); err != nil {
			t.Fatal(err)
		}
	}
	if total != 20000 || nonEmptyNil == 0 || emptyPeer == 0 {
		t.Fatalf("total %d, empty non-nil client URLs %d, peer URLs %d", total, nonEmptyNil, emptyPeer)
	}
	t.Logf("empty non-nil URL slices saved and read back non-nil: client %d, peer %d", nonEmptyNil, emptyPeer)
}

// rawMembers: the members bucket's values by key, through a read transaction.
func rawMembers(be backend.Backend) map[string][]byte {
	out := map[string][]byte{}
	tx := be.ReadTx()
	tx.RLock()
	defer tx.RUnlock()
	_ = tx.UnsafeForEach(schema.Members, func(k, v []byte) error {
		out[string(k)] = append([]byte(nil), v...)
		return nil
	})
	return out
}
