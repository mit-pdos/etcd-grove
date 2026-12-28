package httphost

// Decision: a client request being built (Lean's http.reqRest, Proof/net/http/Boundary.lean) has a URL field
// that holds one pointer for good, to a url.URL nobody writes, with a scheme and no user, opaque part or
// fragment (http.urlRenders). NewRequest gives it, and Request.WithContext keeps it: the copy has the same
// pointer.
//
// Allowed: NewRequest of urlOf host path (urlof_test.go) and of the two literal URLs of NewRequest_spec,
// "http://" + host + "/leases" and "http://" + host + "/members/hashkv" (TestLiteralRequestURL).
// Excluded: a request sent to a unix or unixs URL. etcd's client/pkg/transport unixTransport.RoundTrip
// assigns req.URL; the transport calls it only for those schemes, and NewRequest_spec's URLs are http.
// Excluded: a URL string with no scheme ("/x", "//a:1/x", ""), which NewRequest takes and whose URL has an empty
// Scheme (TestRelativeURLHasNoScheme). NewRequest_spec's string is urlOf host path, which is
// "http://" ++ host ++ escaped path (Lean's urlOf.interp_plain), or "http://" ++ host ++ one of two paths.
// Evidence: measured (go test, Go 1.27.3 linux/amd64, GOTOOLCHAIN=go1.27.3): the tests below, the race
// detector's view included with -race. Read (go1.27.3 net/http): the only assignments to a request's URL or
// its fields are to copies (Request.Clone request.go:398, ServeMux and AllowQuerySemicolons server.go:2416,
// 3455, Client.send's cookieURL client.go:177), in readRequest on the request it is making (request.go:1144),
// on the server's request in fs.go:1000, and in roundtrip_js.go (js only); a redirect makes a new Request with
// a new URL (client.go, Client.do).

import (
	"context"
	"io"
	"net/http"
	"net/http/httptest"
	"net/url"
	"strings"
	"testing"
)

func renders(u *url.URL) bool {
	return u.Scheme != "" && u.Opaque == "" && u.User == nil && !u.OmitHost && u.Fragment == ""
}

func TestLiteralRequestURL(t *testing.T) {
	for _, h := range []string{"a:1", "127.0.0.1:2380", "Host-1.x:0080", "-.:0", "localhost:99999999"} {
		for _, p := range []string{"/leases", "/members/hashkv"} {
			for _, m := range []string{"GET", "POST"} {
				r, err := http.NewRequest(m, "http://"+h+p, strings.NewReader("x"))
				if err != nil {
					t.Fatal(err)
				}
				if !renders(r.URL) || r.URL.Host != h || r.URL.Path != p || r.URL.RawQuery != "" {
					t.Errorf("%q %q: %#v", h, p, r.URL)
				}
			}
		}
	}
}

func TestWithContextKeepsURL(t *testing.T) {
	r, err := http.NewRequest("POST", leanURLOf("a:1", "/raft?#%"), strings.NewReader("x"))
	if err != nil {
		t.Fatal(err)
	}
	up, u := r.URL, *r.URL
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()
	r2 := r.WithContext(ctx)
	if r2 == r || r2.URL != up || r.URL != up || *up != u || !renders(up) {
		t.Errorf("WithContext: %p %p %#v", r2.URL, up, *up)
	}
}

// TestSendKeepsURL sends requests through Client.Do (redirects followed and not) and Transport.RoundTrip,
// answered and refused, and checks that the request's URL field and the URL are unchanged.
func TestSendKeepsURL(t *testing.T) {
	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		switch r.URL.Path {
		case "/302":
			http.Redirect(w, r, "/ok", http.StatusFound)
		case "/307":
			http.Redirect(w, r, "/ok#frag", http.StatusTemporaryRedirect)
		}
		io.Copy(io.Discard, r.Body)
	}))
	defer srv.Close()
	host := strings.TrimPrefix(srv.URL, "http://")
	tr := &http.Transport{Proxy: http.ProxyFromEnvironment}
	defer tr.CloseIdleConnections()
	send := map[string]func(*http.Request) (*http.Response, error){
		"Do":         (&http.Client{Transport: tr}).Do,
		"DoNoFollow": (&http.Client{Transport: tr, CheckRedirect: func(*http.Request, []*http.Request) error { return http.ErrUseLastResponse }}).Do,
		"RoundTrip":  tr.RoundTrip,
	}
	for name, f := range send {
		for _, h := range []string{host, "127.0.0.1:1"} {
			for _, p := range []string{"/ok", "/302", "/307"} {
				for _, m := range []string{"GET", "POST"} {
					r, err := http.NewRequest(m, leanURLOf(h, p), strings.NewReader("body"))
					if err != nil {
						t.Fatal(err)
					}
					r = r.WithContext(context.Background())
					up, u := r.URL, *r.URL
					resp, err := f(r)
					if (err == nil) != (h == host) {
						t.Errorf("%s %s %q %s: err %v", name, m, h, p, err)
					}
					if err == nil {
						io.Copy(io.Discard, resp.Body)
						resp.Body.Close()
					}
					if r.URL != up || *up != u {
						t.Errorf("%s %s %q %s: URL changed: %#v, was %#v", name, m, h, p, *r.URL, u)
					}
				}
			}
		}
	}
}

func TestRelativeURLHasNoScheme(t *testing.T) {
	for _, s := range []string{"/x", "//a:1/x", "x", ""} {
		r, err := http.NewRequest("GET", s, nil)
		if err != nil || r.URL.Scheme != "" || renders(r.URL) {
			t.Errorf("%q: %v %#v", s, err, r)
		}
	}
	// No string of NewRequest_spec's premise is one: each starts with "http://" and the host.
	for _, h := range []string{"a:1", "127.0.0.1:2380", "Host-1.x:0080"} {
		for _, p := range []string{"/", "/x", "//a:1/x", "/leases", "/?#%"} {
			s := leanURLOf(h, p)
			r, err := http.NewRequest("GET", s, nil)
			if !strings.HasPrefix(s, "http://"+h+"/") || err != nil || r.URL.Scheme != "http" {
				t.Errorf("%q %q: %q %v", h, p, s, err)
			}
		}
	}
}
