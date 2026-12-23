// Package peerhandlerleaseint holds the Go checks of the axiom review of raftProto's
// `/leases/internal` clause (notes/axiom-review/peerhandler-leaseint.md): every `200` that etcd's
// lease handler (`leasehttp.NewHandler`, the handler etcd's peer mux mounts at
// `LeaseInternalPrefix`) writes to a `POST /leases/internal` is protobuf-go's encoding of a
// `LeaseInternalResponse` whose `LeaseTimeToLiveResponse` and its `Header` are set. Tests only, no
// Goose project.
package peerhandlerleaseint

import (
	"bytes"
	"context"
	"fmt"
	"io"
	"net/http"
	"net/http/httptest"
	"testing"
	"time"

	"go.uber.org/zap"
	"google.golang.org/protobuf/proto"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/client/pkg/v3/types"
	"go.etcd.io/etcd/server/v3/config"
	"go.etcd.io/etcd/server/v3/etcdserver"
	servererrors "go.etcd.io/etcd/server/v3/etcdserver/errors"
	"go.etcd.io/etcd/server/v3/features"
	"go.etcd.io/etcd/server/v3/lease/leasehttp"
	"go.etcd.io/etcd/server/v3/lease/leasepb"
)

func closedCh() <-chan struct{} {
	c := make(chan struct{})
	close(c)
	return c
}

type fixture struct {
	s   *etcdserver.EtcdServer
	srv *httptest.Server
}

func newFixture(t *testing.T) *fixture {
	// The server now supplies the TTL response, including its header.
	// Use its real primary callbacks so this test checks the producer as well as the encoder.
	lg := zap.NewNop()
	peer := types.URLs{{Scheme: "http", Host: "127.0.0.1:2380"}}
	s, err := etcdserver.NewServer(config.ServerConfig{
		Name: "ttl", DataDir: t.TempDir(), NewCluster: true, InitialClusterToken: "ttl",
		InitialPeerURLsMap: types.URLsMap{"ttl": peer}, PeerURLs: peer,
		ClientURLs: types.URLs{{Scheme: "http", Host: "127.0.0.1:2379"}},
		TickMs:     50, ElectionTicks: 10, MaxTxnOps: 128, MaxRequestBytes: 1536 * 1024,
		AuthToken: "simple", TokenTTL: 300, Logger: lg,
		ServerFeatureGate: features.NewDefaultServerFeatureGate("ttl", lg),
	})
	if err != nil {
		t.Fatal(err)
	}
	s.Start()
	t.Cleanup(s.Stop)
	select {
	case <-s.ReadyNotify():
	case <-time.After(10 * time.Second):
		t.Fatal("member did not become ready")
	}
	mux := http.NewServeMux()
	h := s.LeaseHandler()
	mux.Handle(leasehttp.LeasePrefix, h)
	mux.Handle(leasehttp.LeaseInternalPrefix, h)
	srv := httptest.NewServer(mux)
	t.Cleanup(srv.Close)
	return &fixture{s: s, srv: srv}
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
		if _, err := f.s.LeaseGrant(t.Context(), &pb.LeaseGrantRequest{ID: id, TTL: 60}); err != nil {
			t.Fatal(err)
		}
	}
	for _, key := range []string{"a", "b\x00\xff"} {
		if _, err := f.s.Put(t.Context(), &pb.PutRequest{Key: []byte(key), Value: []byte("v"), Lease: 2}); err != nil {
			t.Fatal(err)
		}
	}
	for batch := 0; batch < 50; batch++ {
		var req pb.TxnRequest
		for i := 0; i < 100; i++ {
			put := &pb.PutRequest{Key: []byte(fmt.Sprintf("key-%d-%d", batch, i)), Value: []byte("v"), Lease: 3}
			req.Success = append(req.Success, &pb.RequestOp{Request: &pb.RequestOp_RequestPut{RequestPut: put}})
		}
		if _, err := f.s.Txn(t.Context(), &req); err != nil {
			t.Fatal(err)
		}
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
			want := 0
			if keys {
				want = []int{0, 2, 5000}[id-1]
			}
			if got := len(r.LeaseTimeToLiveResponse.Keys); got != want {
				t.Fatalf("lease %d keys=%v: got %d keys, want %d", id, keys, got, want)
			}
			n++
		}
	}
	t.Logf("%d 200s at /leases/internal, every one leaseTTLBodyOk", n)
}

// TestTTLNon200: the handler's other answers at `/leases/internal` are not 200s (the clause says
// nothing of them): a missing lease (404), a primary change error (500), a body that is no request (400),
// a GET (405).
func TestTTLNon200(t *testing.T) {
	f := newFixture(t)
	if _, err := f.s.LeaseGrant(t.Context(), &pb.LeaseGrantRequest{ID: 1, TTL: 60}); err != nil {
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
	// Demotion is private to the server's apply loop. Exercise the HTTP
	// error mapping with the error returned by leaseTimeToLiveAsPrimary.
	h := leasehttp.NewHandler(closedCh, f.s.LeaseRenew, func(context.Context, *pb.LeaseTimeToLiveRequest) (*pb.LeaseTimeToLiveResponse, error) {
		return nil, servererrors.ErrLeaderChanged
	})
	w := httptest.NewRecorder()
	h.ServeHTTP(w, httptest.NewRequest(http.MethodPost, leasehttp.LeaseInternalPrefix, bytes.NewReader(ttlReq(t, 1, false))))
	if w.Code != http.StatusInternalServerError {
		t.Fatalf("primary changed: status %d", w.Code)
	}
}

// TestKeepAlive200NotTTL: the keep-alive path's 200 (at `/leases`, which the clause does not
// constrain) is a `LeaseKeepAliveResponse` without a header: it would not meet the clause, which is
// why the clause is keyed on the path.
func TestKeepAlive200NotTTL(t *testing.T) {
	f := newFixture(t)
	if _, err := f.s.LeaseGrant(t.Context(), &pb.LeaseGrantRequest{ID: 1, TTL: 60}); err != nil {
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
	var ack pb.LeaseKeepAliveResponse
	if err := proto.Unmarshal(body, &ack); err != nil {
		t.Fatal(err)
	}
	if ack.ID != 1 || ack.Header != nil || leaseTTLBodyOk(body) {
		t.Fatalf("unexpected keep-alive reply: %x", body)
	}
}
