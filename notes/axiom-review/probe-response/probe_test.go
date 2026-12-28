package probe_test

import (
	"bytes"
	"encoding/json"
	"io"
	"net/http"
	"net/http/httptest"
	"testing"
	"time"

	"github.com/xiang90/probing"
)

// Count calls made by the handler only. The server may commit its own
// default response after ServeHTTP has returned.
type writes struct {
	http.ResponseWriter
	calls int
}

func (w *writes) Write(p []byte) (int, error) { w.calls++; return w.ResponseWriter.Write(p) }
func (w *writes) WriteHeader(s int)           { w.calls++; w.ResponseWriter.WriteHeader(s) }

func TestHandlerReturn(t *testing.T) {
	_, off := time.Now().Zone()
	_, err := json.Marshal(probing.Health{OK: true, Now: time.Now()})
	for _, name := range []string{"http1", "http2"} {
		t.Run(name, func(t *testing.T) {
			h := probing.NewHandler()
			returns := make(chan int, 1)
			server := httptest.NewUnstartedServer(http.HandlerFunc(func(rw http.ResponseWriter, r *http.Request) {
				w := &writes{ResponseWriter: rw}
				h.ServeHTTP(w, r)
				returns <- w.calls
			}))
			want := 1
			if name == "http2" {
				want = 2
				server.EnableHTTP2 = true
				server.StartTLS()
			} else {
				server.Start()
			}
			defer server.Close()
			resp, e := server.Client().Get(server.URL + "/raft/probing")
			if e != nil {
				t.Fatal(e)
			}
			defer resp.Body.Close()
			var health probing.Health
			var body bytes.Buffer
			stream := io.TeeReader(resp.Body, &body)
			decode := json.NewDecoder(stream).Decode(&health)
			if _, e := io.Copy(io.Discard, stream); e != nil {
				t.Fatal(e)
			}
			n := <-returns
			t.Logf("offset=%d marshal=%v handler writes=%d response=%d bytes=%d decode=%v",
				off, err, n, resp.StatusCode, body.Len(), decode)
			if resp.ProtoMajor != want || resp.StatusCode != http.StatusOK {
				t.Fatalf("got %s %s", resp.Proto, resp.Status)
			}
			switch off {
			case 0:
				if err != nil || n == 0 || decode != nil || !health.OK || health.Now.IsZero() {
					t.Fatalf("expected a successful probe, got %+v", health)
				}
			case 86400:
				if err == nil || n != 0 || body.Len() != 0 || decode != io.EOF {
					t.Fatal("expected an unwritten response and EOF at Decode")
				}
			default:
				t.Fatalf("unexpected offset %d", off)
			}
		})
	}
}
