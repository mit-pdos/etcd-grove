// Package memberencnil is the Go evidence for two findings of `Recover`'s blocker B3
// (notes/recover-proof.md, "B3 implementation attempt (2026-12-04)"; notes/specs-only/ledger.md, the
// entry of the same date): what `MustSaveMemberToBackend` writes (`json.Marshal` of the `*Member`,
// `server/v3/storage/schema/membership.go`) is not a function of the member's value as
// `apply.MemberM` holds it, and is outside the encoding/json model decoder's plain subset for some
// members the apply thread can save.
package memberencnil

import (
	"bytes"
	"encoding/json"
	"testing"

	"go.etcd.io/etcd/client/pkg/v3/types"
	"go.etcd.io/etcd/server/v3/etcdserver/api/membership"
	"go.etcd.io/etcd/server/v3/storage/backend"
	"go.etcd.io/etcd/server/v3/storage/schema"
	"go.etcd.io/etcd/server/v3/storage/schema/snapshotmeta"
	"go.uber.org/zap"
)

// TestPeerURLsNilVsEmpty: two members equal as `apply.MemberM` values (id 1, no peer URLs, not a
// learner, no name, no client URLs) that `json.Marshal` writes differently: `"peerURLs":null` for
// a nil slice, `"peerURLs":[]` for an empty non-nil one (the field has no `omitempty`). So
// `MustSaveMemberToBackend`'s axiom, which states the bucket holds `apply.memberEnc mm` for the
// member's value `mm`, gives both saves the same bytes: a program that saves the two members in
// turn, reads the bucket after each save and panics when the bytes differ panics in Go, while the
// axiom (with `apply.memberEnc` opaque or defined) proves it does not.
func TestPeerURLsNilVsEmpty(t *testing.T) {
	nilPeers := &membership.Member{ID: types.ID(1)}
	emptyPeers := &membership.Member{ID: types.ID(1), RaftAttributes: membership.RaftAttributes{PeerURLs: []string{}}}
	a, err := json.Marshal(nilPeers)
	if err != nil {
		t.Fatal(err)
	}
	b, err := json.Marshal(emptyPeers)
	if err != nil {
		t.Fatal(err)
	}
	if string(a) != `{"id":1,"peerURLs":null}` || string(b) != `{"id":1,"peerURLs":[]}` {
		t.Fatalf("json.Marshal: %s, %s", a, b)
	}
	// both read back to the same value (no peer URLs): the decoding cannot tell them apart
	for _, v := range [][]byte{a, b} {
		ms := read(t, 1, v)
		if m := ms[types.ID(1)]; m == nil || len(m.PeerURLs) != 0 {
			t.Fatalf("ReadMembers of %s: %#v", v, ms)
		}
	}
}

// TestNotPlainNames: a member whose name or client URL has a byte `json.Marshal` escapes (`&`, `<`,
// `"`: encoding/json's default HTML-safe escaping) or a non-ASCII byte is written outside the
// encoding/json model's plain subset (the model's decoder, `models.lab/jsoncodec.Str`, is stuck on
// an escape or a non-ASCII byte), and the real `snapshotmeta.ReadMembers` reads it back. The apply
// thread saves such names: `ClusterMemberAttrSet`'s attributes are any strings.
func TestNotPlainNames(t *testing.T) {
	m := &membership.Member{ID: types.ID(2),
		RaftAttributes: membership.RaftAttributes{PeerURLs: []string{"http://a:2380"}},
		Attributes:     membership.Attributes{Name: "a&b<c\"é", ClientURLs: []string{"http://x?y=1&z=2"}}}
	v, err := json.Marshal(m)
	if err != nil {
		t.Fatal(err)
	}
	amp, lt := esc("0026"), esc("003c")
	want := `{"id":2,"peerURLs":["http://a:2380"],"name":"a` + amp + "b" + lt + `c\"é","clientURLs":["http://x?y=1` + amp + `z=2"]}`
	if string(v) != want {
		t.Fatalf("json.Marshal: %q, want %q", v, want)
	}
	ms := read(t, 2, v)
	if r := ms[types.ID(2)]; r == nil || r.Name != m.Name || len(r.ClientURLs) != 1 || r.ClientURLs[0] != m.ClientURLs[0] {
		t.Fatalf("ReadMembers: %#v", ms)
	}
}

// esc is JSON's six-byte escape of the code point with hex digits h (backslash, u, h).
func esc(h string) string { return string(rune(92)) + "u" + h }

// read returns what the real snapshotmeta.ReadMembers (readMembersFromBackend's reader) makes of a
// members bucket holding v under member id's key.
func read(t *testing.T, id uint64, v []byte) map[types.ID]*membership.Member {
	t.Helper()
	r := &bucketReader{keys: [][]byte{schema.BackendMemberKey(types.ID(id))}, vals: [][]byte{v}}
	ms, err := snapshotmeta.ReadMembers(zap.NewNop(), r, schema.Members)
	if err != nil {
		t.Fatal(err)
	}
	return ms
}

// bucketReader is a `backend.UnsafeReader` over one bucket's records, in order.
type bucketReader struct {
	keys, vals [][]byte
}

func (r *bucketReader) UnsafeRange(_ backend.Bucket, key, _ []byte, _ int64) ([][]byte, [][]byte) {
	for i, k := range r.keys {
		if bytes.Equal(k, key) {
			return [][]byte{k}, [][]byte{r.vals[i]}
		}
	}
	return nil, nil
}

func (r *bucketReader) UnsafeForEach(_ backend.Bucket, visitor func(k, v []byte) error) error {
	for i := range r.keys {
		if err := visitor(r.keys[i], r.vals[i]); err != nil {
			return err
		}
	}
	return nil
}
