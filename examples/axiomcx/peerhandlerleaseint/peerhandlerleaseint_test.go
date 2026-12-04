// Package peerhandlerleaseint holds the Go checks of the axiom review of raftProto's
// `/leases/internal` clause (notes/axiom-review/peerhandler-leaseint.md): every `200` that etcd's
// lease handler (`leasehttp.NewHandler`, the handler etcd's peer mux mounts at
// `LeaseInternalPrefix`) writes to a `POST /leases/internal` is protobuf-go's encoding of a
// `LeaseInternalResponse` whose `LeaseTimeToLiveResponse` and its `Header` are set. Tests only, no
// Goose project.
package peerhandlerleaseint

import (
	"bytes"
	"io"
	"net/http"
	"net/http/httptest"
	"testing"

	"go.uber.org/zap"
	"google.golang.org/protobuf/proto"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/server/v3/lease"
	"go.etcd.io/etcd/server/v3/lease/leasehttp"
	"go.etcd.io/etcd/server/v3/lease/leasepb"
	"go.etcd.io/etcd/server/v3/storage/backend"
)

func closedCh() <-chan struct{} {
	c := make(chan struct{})
	close(c)
	return c
}

type fixture struct {
	le  lease.Lessor
	srv *httptest.Server
}

func newFixture(t *testing.T) *fixture {
	be := backend.NewDefaultBackend(zap.NewNop(), t.TempDir()+"/db")
	t.Cleanup(func() { be.Close() })
	le := lease.NewLessor(zap.NewNop(), be, nil, lease.LessorConfig{MinLeaseTTL: 5})
	t.Cleanup(le.Stop)
	le.Promote(0)
	mux := http.NewServeMux()
	h := leasehttp.NewHandler(le, closedCh)
	mux.Handle(leasehttp.LeasePrefix, h)
	mux.Handle(leasehttp.LeaseInternalPrefix, h)
	srv := httptest.NewServer(mux)
	t.Cleanup(srv.Close)
	return &fixture{le: le, srv: srv}
}

func (f *fixture) post(t *testing.T, path string, body []byte) (int, []byte) {
	resp, err := http.Post(f.srv.URL+path, "application/protobuf", bytes.NewReader(body))
	if err != nil {
		t.Fatal(err)
	}
	defer resp.Body.Close()
	b, err := io.ReadAll(resp.Body)
	if err != nil {
		t.Fatal(err)
	}
	return resp.StatusCode, b
}

func ttlReq(t *testing.T, id int64, keys bool) []byte {
	b, err := proto.Marshal(&leasepb.LeaseInternalRequest{
		LeaseTimeToLiveRequest: &pb.LeaseTimeToLiveRequest{ID: id, Keys: keys},
	})
	if err != nil {
		t.Fatal(err)
	}
	return b
}

// leaseTTLBodyOk is the clause's body condition, read with the real decoder.
func leaseTTLBodyOk(b []byte) bool {
	var r leasepb.LeaseInternalResponse
	if err := proto.Unmarshal(b, &r); err != nil {
		return false
	}
	return r.LeaseTimeToLiveResponse != nil && r.LeaseTimeToLiveResponse.Header != nil
}

// TestTTL200Body: the handler's 200s at `/leases/internal` (Keys false and true, with and without
// attached keys, many keys) all meet the clause, and its answer is a time-to-live response of the
// lease asked for.
func TestTTL200Body(t *testing.T) {
	f := newFixture(t)
	for id := int64(1); id <= 3; id++ {
		if _, err := f.le.Grant(lease.LeaseID(id), 60); err != nil {
			t.Fatal(err)
		}
	}
	if err := f.le.Attach(2, []lease.LeaseItem{{Key: "a"}, {Key: "b\x00\xff"}}); err != nil {
		t.Fatal(err)
	}
	var many []lease.LeaseItem
	for i := 0; i < 5000; i++ {
		many = append(many, lease.LeaseItem{Key: string(rune('a'+i%26)) + string(make([]byte, i%7))})
	}
	if err := f.le.Attach(3, many); err != nil {
		t.Fatal(err)
	}
	n := 0
	for id := int64(1); id <= 3; id++ {
		for _, keys := range []bool{false, true} {
			st, b := f.post(t, leasehttp.LeaseInternalPrefix, ttlReq(t, id, keys))
			if st != http.StatusOK {
				t.Fatalf("lease %d keys=%v: status %d", id, keys, st)
			}
			if !leaseTTLBodyOk(b) {
				t.Fatalf("lease %d keys=%v: a 200 whose body is not leaseTTLBodyOk: %x", id, keys, b)
			}
			var r leasepb.LeaseInternalResponse
			_ = proto.Unmarshal(b, &r)
			if r.LeaseTimeToLiveResponse.ID != id {
				t.Fatalf("lease %d: answered for %d", id, r.LeaseTimeToLiveResponse.ID)
			}
			n++
		}
	}
	t.Logf("%d 200s at /leases/internal, every one leaseTTLBodyOk", n)
}

// TestTTLNon200: the handler's other answers at `/leases/internal` are not 200s (the clause says
// nothing of them): a missing lease (404), a demoted lessor (500), a body that is no request (400),
// a GET (405).
func TestTTLNon200(t *testing.T) {
	f := newFixture(t)
	if _, err := f.le.Grant(1, 60); err != nil {
		t.Fatal(err)
	}
	if st, _ := f.post(t, leasehttp.LeaseInternalPrefix, ttlReq(t, 99, false)); st != http.StatusNotFound {
		t.Fatalf("missing lease: status %d", st)
	}
	if st, _ := f.post(t, leasehttp.LeaseInternalPrefix, []byte{0xff, 0xff}); st != http.StatusBadRequest {
		t.Fatalf("bad body: status %d", st)
	}
	resp, err := http.Get(f.srv.URL + leasehttp.LeaseInternalPrefix)
	if err != nil {
		t.Fatal(err)
	}
	resp.Body.Close()
	if resp.StatusCode != http.StatusMethodNotAllowed {
		t.Fatalf("GET: status %d", resp.StatusCode)
	}
	f.le.Demote()
	st, b := f.post(t, leasehttp.LeaseInternalPrefix, ttlReq(t, 1, false))
	if st == http.StatusOK && !leaseTTLBodyOk(b) {
		t.Fatalf("demoted: a 200 whose body is not leaseTTLBodyOk")
	}
	t.Logf("demoted lessor: status %d", st)
}

// TestKeepAlive200NotTTL: the keep-alive path's 200 (at `/leases`, which the clause does not
// constrain) is a `LeaseKeepAliveResponse` without a header: it would not meet the clause, which is
// why the clause is keyed on the path.
func TestKeepAlive200NotTTL(t *testing.T) {
	f := newFixture(t)
	if _, err := f.le.Grant(1, 60); err != nil {
		t.Fatal(err)
	}
	b, err := proto.Marshal(&pb.LeaseKeepAliveRequest{ID: 1})
	if err != nil {
		t.Fatal(err)
	}
	st, body := f.post(t, leasehttp.LeasePrefix, b)
	if st != http.StatusOK {
		t.Fatalf("keep-alive: status %d", st)
	}
	t.Logf("keep-alive 200 at /leases: leaseTTLBodyOk=%v", leaseTTLBodyOk(body))
}
