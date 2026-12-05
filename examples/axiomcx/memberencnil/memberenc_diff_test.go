package memberencnil

// The difference test of `membership.memberEncB` (B3 after the total spec, notes/recover-proof.md,
// "B3 (recover-b3, 2026-12-04)"): the Lean pure function proposed as `apply.memberEnc`
// (`Proof/go_etcd_io/etcd/server/v3/etcdserver/api/membership/JsonMemberEnc.lean`), transcribed here
// over models.lab/jsoncodec's `AppendUint` (`decU64`) and `AppendString` (`jsonQuote`), against real
// encoding/json's `json.Marshal` of a `*membership.Member` (what `MustSaveMemberToBackend` writes), on
// members with escaped, non-ASCII, invalid-UTF-8 and line-separator strings, nil and empty URL slices,
// learners and not.

import (
	"bytes"
	"encoding/json"
	"math/rand"
	"testing"

	"go.etcd.io/etcd/client/pkg/v3/types"
	"go.etcd.io/etcd/server/v3/etcdserver/api/membership"
	"models.lab/jsoncodec"
)

// memberEncB is `membership.memberEncB pn mm`: `pn` the peer-URL slice's nil-ness (a nil slice holds
// no strings, so `pn` matters only when `peers` is empty).
func memberEncB(pn bool, id uint64, peers []string, learner bool, name string, clients []string) []byte {
	b := []byte(`{"id":`)
	b = jsoncodec.AppendUint(b, id)
	b = append(b, `,"peerURLs":`...)
	b = strSlice(b, pn && len(peers) == 0, peers)
	if learner {
		b = append(b, `,"isLearner":true`...)
	}
	if name != "" {
		b = append(b, `,"name":`...)
		b = jsoncodec.AppendString(b, name)
	}
	if len(clients) != 0 {
		b = append(b, `,"clientURLs":`...)
		b = strSlice(b, false, clients)
	}
	return append(b, '}')
}

// strSlice is `membership.jsonStrSlice isNil xs`.
func strSlice(b []byte, isNil bool, xs []string) []byte {
	if isNil {
		return append(b, "null"...)
	}
	b = append(b, '[')
	for i, x := range xs {
		if i > 0 {
			b = append(b, ',')
		}
		b = jsoncodec.AppendString(b, x)
	}
	return append(b, ']')
}

var pieces = []string{"", "a", "http://h:2380", "&", "<", ">", "\"", "\\", "\n", "\x00", "\x1f", "\x7f",
	"é", "\u2028", "\u2029", "\xff", "\xc3", "\xed\xa0\x80", "日本", "\U0001F600", "/", "?x=1&y=2"}

func randStr(r *rand.Rand) string {
	n := r.Intn(4)
	s := ""
	for i := 0; i < n; i++ {
		s += pieces[r.Intn(len(pieces))]
	}
	return s
}

// randSlice: nil, empty non-nil, or some strings.
func randSlice(r *rand.Rand) []string {
	switch r.Intn(3) {
	case 0:
		return nil
	case 1:
		return []string{}
	}
	xs := make([]string, 1+r.Intn(3))
	for i := range xs {
		xs[i] = randStr(r)
	}
	return xs
}

func TestMemberEncBDiff(t *testing.T) {
	r := rand.New(rand.NewSource(1))
	ids := []uint64{0, 1, 9, 10, 0x1234, 1<<63 - 1, 1 << 63, ^uint64(0)}
	for i := 0; i < 20000; i++ {
		id := ids[r.Intn(len(ids))]
		if r.Intn(2) == 0 {
			id = r.Uint64()
		}
		m := &membership.Member{ID: types.ID(id),
			RaftAttributes: membership.RaftAttributes{PeerURLs: randSlice(r), IsLearner: r.Intn(2) == 0},
			Attributes:     membership.Attributes{Name: randStr(r), ClientURLs: randSlice(r)}}
		want, err := json.Marshal(m)
		if err != nil {
			t.Fatal(err)
		}
		got := memberEncB(m.PeerURLs == nil, id, m.PeerURLs, m.IsLearner, m.Name, m.ClientURLs)
		if !bytes.Equal(got, want) {
			t.Fatalf("member %#v:\n json.Marshal %q\n memberEncB   %q", m, want, got)
		}
	}
}
