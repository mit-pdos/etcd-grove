// Run with GOTOOLCHAIN=go1.27.3 go test -race -count=20 -timeout=3m -v drain_test.go
package drain_test

import (
	"bytes"
	"compress/gzip"
	"fmt"
	"io"
	"net/http"
	"net/http/httptest"
	"sync"
	"testing"
	"time"
)

// The server withholds payload until all three goroutines are ready. As in
// snapshotSender.post the drain owns Close and can finish before ReadAll.
// No assertion requires one of the competing readers to get any bytes.
func TestSharedResponse(t *testing.T) {
	for _, tt := range []struct {
		path, typ string
		timeout   time.Duration
		writerTo  bool
	}{
		{"empty", "http.noBody", 0, true},
		{"stream", "*http.bodyEOFSignal", 0, false},
		{"gzip", "*http.gzipReader", 0, false},
		{"timer", "*http.cancelTimerBody", 10 * time.Second, false},
	} {
		t.Run(tt.path, func(t *testing.T) {
			ready := make(chan struct{})
			payload := bytes.Repeat([]byte("response data\n"), 8192)
			s := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
				if tt.path == "empty" {
					w.WriteHeader(http.StatusNoContent)
					return
				}
				if tt.path == "gzip" {
					w.Header().Set("Content-Encoding", "gzip")
				}
				w.WriteHeader(http.StatusOK)
				w.(http.Flusher).Flush()
				select {
				case <-ready:
				case <-r.Context().Done():
					return
				}
				var out io.Writer = w
				if tt.path == "gzip" {
					gz := gzip.NewWriter(w)
					defer gz.Close()
					out = gz
				}
				_, _ = out.Write(payload)
			}))
			defer s.Close()
			tr := &http.Transport{}
			defer tr.CloseIdleConnections()
			cl := http.Client{Transport: tr, Timeout: tt.timeout}
			resp, err := cl.Get(s.URL)
			if err != nil {
				t.Fatal(err)
			}
			body := resp.Body
			_, wt := body.(io.WriterTo)
			if got := fmt.Sprintf("%T", body); got != tt.typ || wt != tt.writerTo {
				body.Close()
				t.Fatalf("body %s WriterTo=%t", got, wt)
			}
			if _, ok := io.Discard.(io.ReaderFrom); !ok {
				t.Fatal("missing ReaderFrom")
			}
			var waiting, done sync.WaitGroup
			start := make(chan struct{})
			run := func(f func()) {
				waiting.Add(1)
				done.Add(1)
				go func() { defer done.Done(); waiting.Done(); <-start; f() }()
			}
			run(func() {
				var b [8192]byte
				n, e := body.Read(b[:])
				if n < 0 || n > len(b) {
					t.Errorf("bad count %d", n)
				}
				t.Logf("read %d %T", n, e)
			})
			run(func() { b, e := io.ReadAll(body); t.Logf("ReadAll %d %T", len(b), e) })
			run(func() {
				n, e := io.Copy(io.Discard, body)
				ce := body.Close()
				t.Logf("drain %d %T close %T", n, e, ce)
			})
			waiting.Wait()
			close(start)
			close(ready)
			done.Wait()
		})
	}
}
