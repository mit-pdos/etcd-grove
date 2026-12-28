// Package peerroutes holds the Go evidence for the draft interim route axioms of #85 S5/S6 (h33, 2026-12-05):
// `etcdhttp.versionHandler.wp_proofRaft` (`/version`), `mvcc.store.hashByRev.wp_proof` (under the proved
// `/members/hashkv` route; it replaced that route's draft axiom, #85 S6 (B)), the proved `/members` route's answers, and the statuses of
// `etcdhttp.peerMemberPromoteHandler.ServeHTTP.wp_proofRaft` (`/members/promote/`), against etcd's real peer
// handler (`etcdhttp.NewPeerHandler` on an embedded member, the fork at the pin of etc/goose.py's project etcd).
//
// For each route: its answers at each status the axiom admits, the headers, and no panic under concurrent load
// (writes, compactions, defragmentations). And the case the `/version` and hashKV axioms exclude by the store
// token each request borrows: after `Cleanup` (a stopped server), the same handlers panic.
//
// Run: GOTOOLCHAIN=go1.27.3 go test -v ./axiomcx/peerroutes/ (from examples/). Tests only, no Goose project.
package peerroutes

import (
	"bytes"
	"context"
	"encoding/json"
	"fmt"
	"io"
	"math"
	"net"
	"net/http"
	"net/http/httptest"
	"net/url"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"go.uber.org/zap"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/api/v3/version"
	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/server/v3/embed"
	"go.etcd.io/etcd/server/v3/etcdserver/api/etcdhttp"
)

func freeURLString(t *testing.T) string {
	u := freeURL(t)
	return u.String()
}

func freeURL(t *testing.T) url.URL {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	addr := l.Addr().String()
	l.Close()
	return url.URL{Scheme: "http", Host: addr}
}

type member struct {
	e      *embed.Etcd
	peer   string
	client string
	cli    *clientv3.Client
}

func startMember(t *testing.T) *member {
	cfg := embed.NewConfig()
	cfg.Dir = t.TempDir()
	cfg.Name = "m0"
	pu, cu := freeURL(t), freeURL(t)
	cfg.ListenPeerUrls, cfg.AdvertisePeerUrls = []url.URL{pu}, []url.URL{pu}
	cfg.ListenClientUrls, cfg.AdvertiseClientUrls = []url.URL{cu}, []url.URL{cu}
	cfg.InitialCluster = cfg.InitialClusterFromName(cfg.Name)
	cfg.LogLevel = "error"
	e, err := embed.StartEtcd(cfg)
	if err != nil {
		t.Fatal(err)
	}
	select {
	case <-e.Server.ReadyNotify():
	case <-time.After(30 * time.Second):
		e.Close()
		t.Fatal("member not ready")
	}
	cli, err := clientv3.New(clientv3.Config{Endpoints: []string{cu.String()}, DialTimeout: 5 * time.Second})
	if err != nil {
		e.Close()
		t.Fatal(err)
	}
	t.Cleanup(func() { cli.Close(); e.Close() })
	return &member{e: e, peer: pu.String(), client: cu.String(), cli: cli}
}

type answer struct {
	status int
	hdr    http.Header
	body   []byte
}

func do(t *testing.T, method, u string, body []byte, hdr map[string]string) answer {
	var rd io.Reader
	if body != nil {
		rd = bytes.NewReader(body)
	}
	req, err := http.NewRequest(method, u, rd)
	if err != nil {
		t.Fatal(err)
	}
	for k, v := range hdr {
		req.Header.Set(k, v)
	}
	resp, err := http.DefaultClient.Do(req)
	if err != nil {
		t.Fatalf("%s %s: %v", method, u, err)
	}
	defer resp.Body.Close()
	b, err := io.ReadAll(resp.Body)
	if err != nil {
		t.Fatal(err)
	}
	return answer{resp.StatusCode, resp.Header, b}
}

// load runs writes, compactions and defragmentations until stop is closed.
func load(t *testing.T, m *member, stop <-chan struct{}, wg *sync.WaitGroup) {
	wg.Add(1)
	go func() {
		defer wg.Done()
		ctx := context.Background()
		for i := 0; ; i++ {
			select {
			case <-stop:
				return
			default:
			}
			r, err := m.cli.Put(ctx, fmt.Sprintf("k%03d", i%200), strings.Repeat("v", i%50))
			if err != nil {
				continue
			}
			if i%97 == 0 {
				m.cli.Compact(ctx, r.Header.Revision-10)
			}
			if i%331 == 0 {
				m.cli.Defragment(ctx, m.client)
			}
		}
	}()
}

func badStatus(st int) bool { return st == http.StatusForbidden || st == http.StatusGone }

// TestVersion: `/version` answers `405` with `Allow: GET` to every other method and `200` with the versions'
// JSON (`Content-Type: application/json`) to a `GET`; under load, every one of many concurrent `GET`s gets a
// `200` and the member never panics.
func TestVersion(t *testing.T) {
	m := startMember(t)
	u := m.peer + "/version"
	a := do(t, "GET", u, nil, nil)
	if a.status != 200 || a.hdr.Get("Content-Type") != "application/json" {
		t.Fatalf("GET: %d %v %q", a.status, a.hdr, a.body)
	}
	var vs version.Versions
	if err := json.Unmarshal(a.body, &vs); err != nil || vs.Server == "" || vs.Storage == "" || vs.Cluster == "" {
		t.Fatalf("GET body: %q (%v)", a.body, err)
	}
	// the shape raft's protocol claims of the answer (version.versionsBodyOk, in raftRespOk): exactly the JSON of the
	// versions, its keys in this order, the server's version this build's
	if want := fmt.Sprintf(`{"etcdserver":%q,"etcdcluster":%q,"storage":%q}`, version.Version, vs.Cluster, vs.Storage); string(a.body) != want {
		t.Fatalf("GET body: %q, want %q", a.body, want)
	}
	t.Logf("GET /version: 200 %s", a.body)
	for _, meth := range []string{"POST", "PUT", "DELETE", "HEAD", "PATCH"} {
		a := do(t, meth, u, []byte("x"), nil)
		if a.status != 405 || a.hdr.Get("Allow") != "GET" {
			t.Fatalf("%s: %d %v", meth, a.status, a.hdr)
		}
	}
	t.Logf("POST/PUT/DELETE/HEAD/PATCH /version: 405, Allow: GET")

	stop := make(chan struct{})
	var lw sync.WaitGroup
	load(t, m, stop, &lw)
	var n, bad atomic.Int64
	var wg sync.WaitGroup
	for g := 0; g < 64; g++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for i := 0; i < 40; i++ {
				a := do(t, "GET", u, nil, nil)
				n.Add(1)
				if a.status != 200 {
					bad.Add(1)
				}
			}
		}()
	}
	wg.Wait()
	close(stop)
	lw.Wait()
	if bad.Load() != 0 {
		t.Fatalf("%d of %d concurrent GETs not 200", bad.Load(), n.Load())
	}
	t.Logf("%d concurrent GET /version under writes, compactions, defrags: all 200", n.Load())
}

func hashReq(t *testing.T, rev int64) []byte {
	b, err := json.Marshal(&pb.HashKVRequest{Revision: rev})
	if err != nil {
		t.Fatal(err)
	}
	return b
}

// TestHashKV: `/members/hashkv` answers `405` (not a `GET`), `412` (another cluster id), `400` (a body that is
// no request, a future revision, a compacted one, `MaxInt64`) and `200` (revision `0`, the current one, a negative
// one), with `X-Etcd-Cluster-ID` and `Content-Type` on its `200`s; never `403`/`410`; and under load every answer
// to many concurrent requests at assorted revisions is one of those, with no panic.
func TestHashKV(t *testing.T) {
	m := startMember(t)
	ctx := context.Background()
	var last int64
	for i := 0; i < 50; i++ {
		r, err := m.cli.Put(ctx, fmt.Sprintf("k%d", i%7), "v")
		if err != nil {
			t.Fatal(err)
		}
		last = r.Header.Revision
	}
	if _, err := m.cli.Compact(ctx, last-20); err != nil {
		t.Fatal(err)
	}
	u := m.peer + "/members/hashkv"
	cid := fmt.Sprintf("%x", uint64(m.e.Server.Cluster().ID()))
	type cse struct {
		name   string
		meth   string
		body   []byte
		hdr    map[string]string
		status int
	}
	cases := []cse{
		{"POST", "POST", hashReq(t, 0), nil, 405},
		{"PUT", "PUT", hashReq(t, 0), nil, 405},
		{"cluster id mismatch", "GET", hashReq(t, 0), map[string]string{"X-Etcd-Cluster-ID": "deadbeef"}, 412},
		{"bad body", "GET", []byte("{not json"), nil, 400},
		{"string revision", "GET", []byte(`{"revision":"5"}`), nil, 400},
		{"future revision", "GET", hashReq(t, last+1000), nil, 400},
		{"MaxInt64", "GET", hashReq(t, math.MaxInt64), nil, 400},
		{"compacted revision", "GET", hashReq(t, last-30), nil, 400},
		{"revision 0", "GET", hashReq(t, 0), nil, 200},
		{"own cluster id", "GET", hashReq(t, 0), map[string]string{"X-Etcd-Cluster-ID": cid}, 200},
		{"current revision", "GET", hashReq(t, last), nil, 200},
		{"compact revision", "GET", hashReq(t, last-20), nil, 200},
		{"negative revision", "GET", hashReq(t, -5), nil, 200},
		{"MinInt64", "GET", hashReq(t, math.MinInt64), nil, 200},
		{"empty body", "GET", nil, nil, 400},
	}
	for _, c := range cases {
		a := do(t, c.meth, u, c.body, c.hdr)
		if a.status != c.status {
			t.Fatalf("%s: status %d, want %d (%q)", c.name, a.status, c.status, a.body)
		}
		switch a.status {
		case 405:
			if a.hdr.Get("Allow") != "GET" {
				t.Fatalf("%s: Allow %q", c.name, a.hdr.Get("Allow"))
			}
		case 200:
			var r pb.HashKVResponse
			if err := json.Unmarshal(a.body, &r); err != nil || r.Header == nil {
				t.Fatalf("%s: 200 body %q (%v)", c.name, a.body, err)
			}
			if a.hdr.Get("X-Etcd-Cluster-ID") != cid || a.hdr.Get("Content-Type") != "application/json" {
				t.Fatalf("%s: 200 headers %v", c.name, a.hdr)
			}
		}
		t.Logf("%-20s %d %s", c.name, a.status, strings.TrimSpace(string(a.body)))
	}

	stop := make(chan struct{})
	var lw sync.WaitGroup
	load(t, m, stop, &lw)
	var n atomic.Int64
	counts := make([]atomic.Int64, 600)
	var wg sync.WaitGroup
	for g := 0; g < 64; g++ {
		wg.Add(1)
		go func(g int) {
			defer wg.Done()
			for i := 0; i < 40; i++ {
				rev := []int64{0, -1, int64(g*i) % (last + 400), math.MaxInt64, last + int64(i)}[i%5]
				a := do(t, "GET", u, hashReq(t, rev), nil)
				n.Add(1)
				counts[a.status].Add(1)
				if a.status != 200 && a.status != 400 {
					t.Errorf("rev %d: status %d %q", rev, a.status, a.body)
				}
			}
		}(g)
	}
	wg.Wait()
	close(stop)
	lw.Wait()
	t.Logf("%d concurrent GET /members/hashkv under load: 200 x%d, 400 x%d", n.Load(), counts[200].Load(),
		counts[400].Load())
}

// TestMembers: `/members` answers `405` (`Allow: GET`) to every other method and, to a `GET`, a `200` whose body
// is a JSON array of non-null member objects and a newline, with `X-Etcd-Cluster-Id` and `Content-Type`; also with
// a learner added that has not started (no name, no client URLs); `/members/x` is the mux's `404`.
func TestMembers(t *testing.T) {
	m := startMember(t)
	u := m.peer + "/members"
	check := func(want int) {
		a := do(t, "GET", u, nil, nil)
		if a.status != 200 || a.hdr.Get("Content-Type") != "application/json" || a.hdr.Get("X-Etcd-Cluster-Id") == "" {
			t.Fatalf("GET: %d %v", a.status, a.hdr)
		}
		if !bytes.HasSuffix(a.body, []byte("\n")) {
			t.Fatalf("GET body without newline: %q", a.body)
		}
		var elems []json.RawMessage
		if err := json.Unmarshal(a.body, &elems); err != nil {
			t.Fatalf("GET body not an array: %q", a.body)
		}
		for _, e := range elems {
			if string(e) == "null" || e[0] != '{' {
				t.Fatalf("GET body element %q", e)
			}
		}
		if len(elems) != want {
			t.Fatalf("GET: %d members, want %d", len(elems), want)
		}
		t.Logf("GET /members: 200 %s", bytes.TrimSpace(a.body))
	}
	check(1)
	for _, meth := range []string{"POST", "PUT", "DELETE", "HEAD"} {
		a := do(t, meth, u, nil, nil)
		if a.status != 405 || a.hdr.Get("Allow") != "GET" {
			t.Fatalf("%s: %d %v", meth, a.status, a.hdr)
		}
	}
	if a := do(t, "GET", m.peer+"/members/x", nil, nil); a.status != 404 {
		t.Fatalf("GET /members/x: %d", a.status)
	}
	if _, err := m.cli.MemberAddAsLearner(context.Background(), []string{freeURLString(t)}); err != nil {
		t.Fatal(err)
	}
	check(2)
}

// TestPromoteStatuses: the promote handler's answers on a single-member leader: `405` (not a `POST`), `404` (an id
// that does not parse, an unknown id), `412` (a voter: not a learner; a learner that has not started: not ready).
// All in the set the S5 axiom's docstring lists. (The S5 gap is about the KV invariant, not a Go panic: a
// voter's promotion is refused on a single member before `configure`, so it is not exercised here.)
func TestPromoteStatuses(t *testing.T) {
	m := startMember(t)
	self := uint64(m.e.Server.MemberID())
	lr, err := m.cli.MemberAddAsLearner(context.Background(), []string{freeURLString(t)})
	if err != nil {
		t.Fatal(err)
	}
	cases := []struct {
		name, meth, path string
		status           int
	}{
		{"GET", "GET", fmt.Sprintf("/members/promote/%d", self), 405},
		{"unparsable id", "POST", "/members/promote/abc", 404},
		{"unknown id", "POST", "/members/promote/12345", 404},
		{"voter", "POST", fmt.Sprintf("/members/promote/%d", self), 412},
		{"learner not ready", "POST", fmt.Sprintf("/members/promote/%d", lr.Member.ID), 412},
	}
	for _, c := range cases {
		a := do(t, c.meth, m.peer+c.path, nil, nil)
		if a.status != c.status || badStatus(a.status) {
			t.Fatalf("%s: %d, want %d (%q)", c.name, a.status, c.status, a.body)
		}
		t.Logf("%-18s %d %s", c.name, a.status, strings.TrimSpace(string(a.body)))
	}
}

// serveRecover runs the peer handler on one request and reports a panic.
func serveRecover(h http.Handler, req *http.Request) (st int, p any) {
	rec := httptest.NewRecorder()
	defer func() {
		p = recover()
		st = rec.Code
	}()
	h.ServeHTTP(rec, req)
	return
}

// TestAfterCleanup: the case the `/version` and hashKV route axioms exclude by the store reader token each request
// borrows (`EtcdServer.Cleanup.spec` takes every token of the store). Before the stop both routes answer `200`
// through the same handler; after `HardStop` (whose `run` ends with `Cleanup`, closing the store and the backend)
// `/version` panics (a nil dereference: etcd-io/etcd#22189, issues/etcd-read-after-backend-close-panic.md) and
// `/members/hashkv` does not return (measured: no answer within 10s; the probe is left blocked).
func TestAfterCleanup(t *testing.T) {
	m := startMember(t)
	h := etcdhttp.NewPeerHandler(zap.NewNop(), m.e.Server)
	ver := func() *http.Request { return httptest.NewRequest("GET", "/version", nil) }
	hkv := func() *http.Request {
		return httptest.NewRequest("GET", "/members/hashkv", bytes.NewReader(hashReq(t, 0)))
	}
	for name, mk := range map[string]func() *http.Request{"/version": ver, "/members/hashkv": hkv} {
		if st, p := serveRecover(h, mk()); p != nil || st != 200 {
			t.Fatalf("%s before the stop: %d, panic %v", name, st, p)
		}
	}
	m.e.Server.HardStop()
	<-m.e.Server.StopNotify()
	for name, mk := range map[string]func() *http.Request{"/version": ver, "/members/hashkv": hkv} {
		type res struct {
			st int
			p  any
		}
		ch := make(chan res, 1)
		go func() { st, p := serveRecover(h, mk()); ch <- res{st, p} }()
		select {
		case r := <-ch:
			if r.p == nil {
				t.Fatalf("%s after Cleanup: returned %d, no panic", name, r.st)
			}
			t.Logf("%s after Cleanup: panic: %v", name, r.p)
		case <-time.After(10 * time.Second):
			if name == "/version" {
				t.Fatalf("/version after Cleanup: no answer in 10s")
			}
			t.Logf("%s after Cleanup: no answer in 10s (blocked)", name)
		}
	}
}
