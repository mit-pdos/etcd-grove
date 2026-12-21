// Package leasettlpeerproto holds the Go checks of the review of
// EtcdServer.leaseTimeToLive.implOk_peerProto (notes/axiom-review/leasettl-peerproto.md): what a
// follower's leasehttp.TimeToLiveHTTP does against each kind of server at the leader's peer URL.
// Tests only, no Goose project.
package leasettlpeerproto

import (
	"context"
	"fmt"
	"net/http"
	"net/http/httptest"
	"strings"
	"testing"

	"go.uber.org/zap"

	"go.etcd.io/etcd/server/v3/etcdserver/api/rafthttp"
	"go.etcd.io/etcd/server/v3/lease"
	"go.etcd.io/etcd/server/v3/lease/leasehttp"
)

func ttl(url string) (err error, panicked any) {
	defer func() { panicked = recover() }()
	_, err = leasehttp.TimeToLiveHTTP(context.Background(), lease.LeaseID(7), false,
		url+leasehttp.LeaseInternalPrefix, http.DefaultTransport)
	return
}

func serve(t *testing.T, h http.Handler) string {
	s := httptest.NewServer(h)
	t.Cleanup(s.Close)
	return s.URL
}

// A: leasePeersOk's counterexample (a peer address answering an empty 200): the follower panics.
// raftProto excludes this handler: WriteHeader(200)/Write at POST /leases/internal needs
// leaseTTLBodyOk of the written bytes, and returning without a write needs a committed writer.
func TestA_EmptyOKPanics(t *testing.T) {
	u := serve(t, http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {}))
	err, p := ttl(u)
	t.Logf("err=%v panic=%v", err, p)
	if p == nil {
		t.Fatal("expected the nil-dereference panic")
	}
}

// B: etcdstart's peer listener serves only rafthttp's handler: /leases/internal is the mux's 404.
func TestB_RaftHandlerOnly404(t *testing.T) {
	tr := &rafthttp.Transport{Logger: zap.NewNop(), ID: 1, ClusterID: 1}
	u := serve(t, tr.Handler())
	err, p := ttl(u)
	t.Logf("err=%v panic=%v", err, p)
	if p != nil || err != lease.ErrLeaseNotFound {
		t.Fatalf("want ErrLeaseNotFound, got err=%v panic=%v", err, p)
	}
}

// C: a raftProto-admissible handler that redirects /leases/internal (307) to a path whose 200 is
// empty (raftProto says nothing of a 200 at another path): CheckRedirect returns
// ErrUseLastResponse, so the 307 itself comes back, an "unknown error", no panic.
func TestC_RedirectNotFollowed(t *testing.T) {
	mux := http.NewServeMux()
	mux.HandleFunc("/leases/internal", func(w http.ResponseWriter, r *http.Request) {
		http.Redirect(w, r, "/x", http.StatusTemporaryRedirect)
	})
	mux.HandleFunc("/x", func(w http.ResponseWriter, r *http.Request) { w.WriteHeader(200) })
	u := serve(t, mux)
	err, p := ttl(u)
	t.Logf("err=%v panic=%v", err, p)
	if p != nil || err == nil || !strings.Contains(err.Error(), "unknown error") {
		t.Fatalf("got err=%v panic=%v", err, p)
	}
}

// D: commit 200 then panic before any byte: the server drops the connection, the client errors.
func TestD_HeaderThenPanic(t *testing.T) {
	u := serve(t, http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w.WriteHeader(200)
		panic(http.ErrAbortHandler)
	}))
	err, p := ttl(u)
	t.Logf("err=%v panic=%v", err, p)
	if p != nil || err == nil {
		t.Fatalf("got err=%v panic=%v", err, p)
	}
}

// E: a 200 whose body decodes to a LeaseInternalResponse without its TTL response (an unknown
// field, 4 KiB, so Go flushes chunked before the handler panics): the body is truncated, the
// client errors (readResponse), no panic.
func TestE_PartialBodyThenPanic(t *testing.T) {
	body := append([]byte{0x7a, 0x80, 0x20}, make([]byte, 4096)...) // field 15, bytes, len 4096
	u := serve(t, http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w.WriteHeader(200)
		w.Write(body)
		w.(http.Flusher).Flush()
		panic(http.ErrAbortHandler)
	}))
	err, p := ttl(u)
	t.Logf("err=%v panic=%v", err, p)
	if p != nil || err == nil {
		t.Fatalf("got err=%v panic=%v", err, p)
	}
	// The same body delivered whole: the follower panics (what raftProto's leaseTTLBodyOk excludes).
	u2 := serve(t, http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) { w.Write(body) }))
	err, p = ttl(u2)
	t.Logf("whole: err=%v panic=%v", err, p)
	if p == nil {
		t.Fatal(fmt.Sprint("expected panic for a whole unknown-field body"))
	}
}
