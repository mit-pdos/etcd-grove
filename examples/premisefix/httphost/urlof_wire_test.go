package httphost

// Decision: where http.urlOf stands in the axioms (Proof/net/http/AxiomsCore.lean), against etcd's own calls.
//
// NewRequest_implOk has it in a premise only: the string argument is urlOf host path. If no caller's string
// were such a string, the axiom would say nothing of etcd's calls. So the strings etcd builds are compared
// with it: leasehttp's RenewHTTP and TimeToLiveHTTP and etcdserver's HashByRev are run themselves, on url +
// prefix as v3_server.go and corrupt.go pass it, and rafthttp's createPostRequest and dial by their first
// lines (uu := u; uu.Path = p; uu.String()), which are not exported (TestURLOfEtcdCalls).
// URLString_spec has it in its post: String's result. Its premises leave Host and Path free, so any bytes are
// tried (urlof_test.go; TestURLOfAllShort: every path of up to two bytes after '/', every host of the grammar
// with a name of up to two bytes, and every byte in every place of a longer one).
//
// Allowed: the request NewRequest makes has the URL whose String is the argument, with an empty RawPath, and a
// server reads that host and path (TestURLOfWire). A '%' of the path is escaped: path "/a%2Fb" is sent as
// "/a%252Fb" and read as "/a%2Fb", RawPath empty.
// Excluded: a URL with RawPath set (URLString_spec's premise; its String is another string: TestRawPathDiffers);
// an IPv6 host for NewRequest (http.urlHostOk has no brackets; String alone is as urlOf says, and Go accepts
// it: TestURLOfIPv6); a peer URL with a trailing '/', which types.NewURLs refuses (TestTrailingSlash).
// Evidence: measured (go test, Go 1.27.3 linux/amd64, GOTOOLCHAIN=go1.27.3).

import (
	"context"
	"io"
	"math/rand"
	"net"
	"net/http"
	"net/http/httptest"
	"net/url"
	"path"
	"strings"
	"testing"

	"go.etcd.io/etcd/client/pkg/v3/types"
	"go.etcd.io/etcd/server/v3/etcdserver"
	"go.etcd.io/etcd/server/v3/etcdserver/api/rafthttp"
	"go.etcd.io/etcd/server/v3/lease"
	"go.etcd.io/etcd/server/v3/lease/leasehttp"
)

var grammarHosts = []string{"127.0.0.1:2380", "10.0.0.1:2380", "127.0.0.1:0080", "localhost:2380", "Host-1.x:1", "-.:0", "a:99999999"}

type recorder struct{ req *http.Request }

func (r *recorder) RoundTrip(req *http.Request) (*http.Response, error) {
	r.req = req
	return &http.Response{StatusCode: http.StatusTeapot, Header: http.Header{}, Body: io.NopCloser(strings.NewReader("")), Request: req}, nil
}

// checkBuilt: s, which etcd passes to NewRequest, is urlOf h p, and u, the request's URL, renders to s.
func checkBuilt(t *testing.T, what, s string, u *url.URL, h, p string) {
	t.Helper()
	if want := leanURLOf(h, p); s != want || u.String() != want {
		t.Errorf("%s host %q path %q: argument %q, request's URL %q, urlOf %q", what, h, p, s, u.String(), want)
	}
	if u.Host != h || u.Path != p || u.RawPath != "" || !renders(u) {
		t.Errorf("%s host %q path %q: request URL %#v", what, h, p, u)
	}
}

func TestURLOfEtcdCalls(t *testing.T) {
	ctx := context.Background()
	for _, h := range grammarHosts {
		us, err := types.NewURLs([]string{"http://" + h})
		if err != nil {
			t.Logf("not a peer URL (NewURLs): %v", err)
			continue
		}
		peer := us.StringSlice()[0] // a member's PeerURLs entry
		rec := &recorder{}

		leasehttp.RenewHTTP(ctx, lease.LeaseID(1), peer+leasehttp.LeasePrefix, rec)
		checkBuilt(t, "RenewHTTP", peer+leasehttp.LeasePrefix, rec.req.URL, h, "/leases")

		leasehttp.TimeToLiveHTTP(ctx, lease.LeaseID(1), true, peer+leasehttp.LeaseInternalPrefix, rec)
		checkBuilt(t, "TimeToLiveHTTP", peer+leasehttp.LeaseInternalPrefix, rec.req.URL, h, "/leases/internal")

		etcdserver.HashByRev(ctx, types.ID(1), &http.Client{Transport: rec}, peer, 1)
		checkBuilt(t, "HashByRev", peer+etcdserver.PeerHashKVPath, rec.req.URL, h, "/members/hashkv")

		for _, p := range []string{rafthttp.RaftPrefix, rafthttp.RaftSnapshotPrefix,
			path.Join(rafthttp.RaftStreamPrefix, "msgapp", types.ID(0xabc).String()),
			path.Join(rafthttp.RaftStreamPrefix, "message", types.ID(1<<63).String())} {
			uu := us[0]
			uu.Path = p
			for _, m := range []string{http.MethodPost, http.MethodGet} {
				req, err := http.NewRequest(m, uu.String(), nil)
				if err != nil {
					t.Fatal(err)
				}
				checkBuilt(t, "rafthttp", uu.String(), req.URL, h, p)
			}
		}
	}
}

func builds(t *testing.T, h, p string) {
	t.Helper()
	sameString(t, h, p)
	s := leanURLOf(h, p)
	req, err := http.NewRequest(http.MethodPost, s, nil)
	if err != nil {
		t.Errorf("host %q path %q: %v", h, p, err)
		return
	}
	checkBuilt(t, "NewRequest", s, req.URL, h, p)
	if req.Host != h {
		t.Errorf("host %q path %q: Host %q", h, p, req.Host)
	}
}

func TestURLOfAllShort(t *testing.T) {
	all := make([]byte, 256)
	for i := range all {
		all[i] = byte(i)
	}
	for _, a := range all {
		builds(t, "a:1", "/"+string([]byte{a}))
		builds(t, "a:1", "/long/"+string([]byte{a})+"/x/")
		for _, b := range all {
			builds(t, "a:1", "/"+string([]byte{a, b}))
		}
	}
	const name = "abcdefghijklmnopqrstuvwxyzABCDEFGHIJKLMNOPQRSTUVWXYZ0123456789.-"
	for _, a := range name {
		builds(t, string(a)+":1", "/p")
		builds(t, "x"+string(a)+"y.z:65535", "/p")
		for _, b := range name {
			builds(t, string(a)+string(b)+":1", "/p")
		}
	}
	for _, port := range []string{"0", "9", "00", "65536", strings.Repeat("7", 5000)} {
		builds(t, "a:"+port, "/p")
		builds(t, strings.Repeat("a.", 5000)+"b:"+port, "/p/")
	}
	for _, p := range []string{"/", "/a/", "//", "/a//", "/a%2Fb", "/a%2fb/", "/%25", "/%zz", "/a?b=c#d", "/é", "/" + strings.Repeat("%/", 5000)} {
		builds(t, "127.0.0.1:2380", p)
	}
}

// TestURLOfWire: what a server reads, over TCP, of a request of urlOf h p. The dialer goes to the server
// whatever the host is.
func TestURLOfWire(t *testing.T) {
	type seen struct{ host, uri, path, rawPath string }
	got := make(chan seen, 1)
	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		got <- seen{r.Host, r.RequestURI, r.URL.Path, r.URL.RawPath}
	}))
	defer srv.Close()
	tr := &http.Transport{DialContext: func(ctx context.Context, _, _ string) (net.Conn, error) {
		return (&net.Dialer{}).DialContext(ctx, "tcp", srv.Listener.Addr().String())
	}}
	defer tr.CloseIdleConnections()
	check := func(h, p string) {
		t.Helper()
		req, err := http.NewRequest(http.MethodPost, leanURLOf(h, p), nil)
		if err != nil {
			t.Fatal(err)
		}
		resp, err := tr.RoundTrip(req)
		if err != nil {
			t.Errorf("host %q path %q: %v", h, p, err)
			return
		}
		resp.Body.Close()
		if g, want := <-got, (seen{h, leanEscape(p, false), p, ""}); g != want {
			t.Errorf("host %q path %q: server read %+v", h, p, g)
		}
	}
	for _, h := range grammarHosts {
		for _, p := range []string{"/leases", "/leases/internal", "/members/hashkv", "/raft", "/raft/snapshot", "/raft/stream/msgapp/abc",
			"/", "/a/", "//a", "/a%2Fb", "/%", "/a?b#c", "/a b", "/é"} {
			check(h, p)
		}
	}
	for c := 0; c < 256; c++ {
		check("a:1", "/x"+string([]byte{byte(c)})+"y")
	}
	rng := rand.New(rand.NewSource(5))
	for k := 0; k < 3000; k++ {
		check("a:1", "/"+randBytes(rng, 14))
	}
}

func TestRawPathDiffers(t *testing.T) {
	u := url.URL{Scheme: "http", Host: "a:1", Path: "/a/b", RawPath: "/a%2Fb"}
	if s := u.String(); s != "http://a:1/a%2Fb" || s == leanURLOf(u.Host, u.Path) {
		t.Errorf("String %q, urlOf %q", s, leanURLOf(u.Host, u.Path))
	}
	r, err := http.NewRequest(http.MethodGet, u.String(), nil)
	if err != nil || r.URL.Path != "/a/b" || r.URL.RawPath != "/a%2Fb" {
		t.Errorf("%v %#v", err, r)
	}
}

func TestURLOfIPv6(t *testing.T) {
	for _, h := range []string{"[::1]:2380", "[::1]", "[fe80::1%eth0]:2380", "[2001:DB8::1]:1"} {
		builds(t, h, "/leases/internal")
		builds(t, h, "/a%2Fb/")
	}
}

func TestTrailingSlash(t *testing.T) {
	if us, err := types.NewURLs([]string{"http://127.0.0.1:2380/"}); err == nil {
		t.Errorf("NewURLs accepts a trailing slash: %v", us)
	}
	// Why it matters: the concatenation would name another path.
	if s := "http://127.0.0.1:2380/" + leasehttp.LeasePrefix; s != leanURLOf("127.0.0.1:2380", "//leases") {
		t.Errorf("%q", s)
	}
}
