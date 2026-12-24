package probe_test

import (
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
	h := probing.NewHandler()
	returns := make(chan int, 1)
	server := httptest.NewServer(http.HandlerFunc(func(rw http.ResponseWriter, r *http.Request) {
		w := &writes{ResponseWriter: rw}
		h.ServeHTTP(w, r)
		returns <- w.calls
	}))
	defer server.Close()
	resp, e := server.Client().Get(server.URL + "/raft/probing")
	if e != nil {
		t.Fatal(e)
	}
	defer resp.Body.Close()
	data, e := io.ReadAll(resp.Body)
	if e != nil {
		t.Fatal(e)
	}
	n := <-returns
	t.Logf("offset=%d marshal=%v handler writes=%d response=%d bytes=%d", off, err, n, resp.StatusCode, len(data))
	if resp.StatusCode != 200 {
		t.Fail()
	}
	switch off {
	case 0:
		if err != nil || n == 0 || len(data) == 0 {
			t.Fail()
		}
	case 86400:
		if err == nil || n != 0 || len(data) != 0 {
			t.Fail()
		}
	default:
		t.Fatalf("unexpected offset %d", off)
	}
}
