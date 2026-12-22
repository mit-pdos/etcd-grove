package httpreqquery

import (
	"io"
	"net/http"
	"net/url"
	"strings"
	"sync"
	"testing"
	"time"
)

// Request bytes with a query hidden in bodies and headers a modelled client may set: no handler run sees a query.
func TestSmuggling(t *testing.T) {
	evil := "GET /x?q=1 HTTP/1.1\r\nHost: a\r\n\r\n"
	var mu sync.Mutex
	runs, bad := 0, 0
	read := false
	a := serve(t, http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		mu.Lock()
		runs++
		if r.URL.RawQuery != "" {
			bad++
			t.Logf("BAD %v %v", r.RequestURI, r.Header)
		}
		mu.Unlock()
		if read {
			io.Copy(io.Discard, r.Body)
		}
	}))
	c := noRedir()
	c.Timeout = 5 * time.Second
	hdrs := [][2]string{{"X-A", "b"}, {"Transfer-Encoding", "chunked"}, {"Transfer-Encoding", "identity"}, {"Content-Length", "0"},
		{"Expect", "100-continue"}, {"Connection", "Upgrade"}, {"Upgrade", "h2c"}, {"Trailer", "X"}, {"Host", "b?x"},
		{"X-Http-Method-Override", "CONNECT"}, {"X-A", "b\r\n\r\n" + evil}, {"X-A\r\n\r\n" + evil, "b"}, {"X-Original-Url", "/x?q"}}
	bodies := []string{"", evil, "0\r\n\r\n" + evil, strings.Repeat(evil, 20000)}
	errs, sent := 0, 0
	for _, read = range []bool{false, true} {
		for _, m := range []string{"GET", "POST"} {
			for _, h := range hdrs {
				for _, b := range bodies {
					for _, stream := range []bool{false, true} {
						var rd io.Reader = strings.NewReader(b)
						if stream {
							rd = struct{ io.Reader }{rd}
						}
						u := (&url.URL{Scheme: "http", Host: a, Path: "/p"}).String()
						req, err := http.NewRequest(m, u, rd)
						if err != nil {
							t.Fatal(err)
						}
						req.Header.Set(h[0], h[1])
						sent++
						resp, err := c.Do(req)
						if err != nil {
							errs++
							continue
						}
						io.Copy(io.Discard, resp.Body)
						resp.Body.Close()
					}
				}
			}
		}
	}
	mu.Lock()
	n := runs
	mu.Unlock()
	t.Logf("sent %d, client errors %d, handler runs %d, with a query %d", sent, errs, n, bad)
	st := raw(t, a, "PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n"+evil)
	time.Sleep(100 * time.Millisecond)
	mu.Lock()
	t.Logf("PRI then a pipelined request: %q, %d more handler runs, with a query %d", st, runs-n, bad)
	if bad > 0 {
		t.Error("query")
	}
	mu.Unlock()
}
