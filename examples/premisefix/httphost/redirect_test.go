package httphost

// Decision: ClientDo.implOk and ClientGet_implOk (Proof/.../leasehttp/ClientDo.lean, Proof/net/http/AxiomsCore.lean)
// take a round tripper that need only handle requests whose URL is http.urlRenders (reqRest's definition). Both
// take redirLastOk cr: the client's CheckRedirect returns http.ErrUseLastResponse for every request.
//
// Allowed: such a client calls its round tripper once, with the caller's URL (the same *URL for Do), whatever
// Location says (TestNoFollowSendsOnce).
// Excluded: a request made from a Location reaching the round tripper. CheckRedirect is handed that request, and
// its URL can have a user and a fragment (seen in the test); redirLastOk gives CheckRedirect nothing about it.
// A client that follows does send it (TestFollowSendsLocation), so without redirLastOk the axioms would be false.
// Evidence: measured (go test, Go 1.27.3 linux/amd64, GOTOOLCHAIN=go1.27.3); read: go1.27.3 net/http/client.go, do.

import (
	"io"
	"net/http"
	"net/url"
	"strings"
	"testing"
)

const badLocation = "http://user:pw@b:2/next#frag"

// redirector answers the first request with status and badLocation, any other with 200.
type redirector struct {
	status int
	urls   []*url.URL
}

func (rt *redirector) RoundTrip(req *http.Request) (*http.Response, error) {
	rt.urls = append(rt.urls, req.URL)
	st := rt.status
	if len(rt.urls) > 1 {
		st = http.StatusOK
	}
	return &http.Response{StatusCode: st, Header: http.Header{"Location": {badLocation}}, Body: io.NopCloser(strings.NewReader("")), Request: req}, nil
}

var redirects = []int{301, 302, 303, 307, 308}

func TestNoFollowSendsOnce(t *testing.T) {
	for _, st := range redirects {
		for _, get := range []bool{false, true} {
			rt := &redirector{status: st}
			var handed []*url.URL
			c := &http.Client{Transport: rt, CheckRedirect: func(req *http.Request, via []*http.Request) error {
				handed = append(handed, req.URL)
				return http.ErrUseLastResponse
			}}
			var resp *http.Response
			var err error
			var up *url.URL
			if get {
				resp, err = c.Get("http://a:1/members")
			} else {
				req, err1 := http.NewRequest("POST", leanURLOf("a:1", "/leases/internal"), strings.NewReader("x"))
				if err1 != nil {
					t.Fatal(err1)
				}
				up = req.URL
				resp, err = c.Do(req)
			}
			if err != nil || resp.StatusCode != st {
				t.Fatalf("%d get=%v: %v %v", st, get, resp, err)
			}
			if len(rt.urls) != 1 || !renders(rt.urls[0]) || rt.urls[0].Host != "a:1" || (!get && rt.urls[0] != up) {
				t.Errorf("%d get=%v: round tripper got %v", st, get, rt.urls)
			}
			if len(handed) != 1 || handed[0] == rt.urls[0] || renders(handed[0]) || handed[0].User == nil || handed[0].Fragment != "frag" {
				t.Errorf("%d get=%v: CheckRedirect got %v", st, get, handed)
			}
		}
	}
}

func TestFollowSendsLocation(t *testing.T) {
	for _, st := range redirects {
		rt := &redirector{status: st}
		resp, err := (&http.Client{Transport: rt}).Get("http://a:1/members")
		if err != nil || resp.StatusCode != http.StatusOK || len(rt.urls) != 2 || renders(rt.urls[1]) {
			t.Errorf("%d: %v %v, round tripper got %v", st, resp, err, rt.urls)
		}
	}
}
