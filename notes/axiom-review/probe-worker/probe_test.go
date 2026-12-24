package probe_test

import (
	"context"
	"fmt"
	"net/http"
	"net/http/httptest"
	"strings"
	"testing"
)

// A plain host and a GET do not select a registered peer protocol.
// Only the successful branch needs permission to decode an HTTP body.
func TestProbeStatus(t *testing.T) {
	for _, status := range []int{101, 200, 503} {
		t.Run(fmt.Sprint(status), func(t *testing.T) {
			srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
				if r.Method != "GET" || r.URL.Path != "/raft/probing" || r.URL.RawQuery != "" {
					t.Errorf("unexpected request %s %v", r.Method, r.URL)
				}
				if status == 101 {
					w.Header().Set("Connection", "Upgrade")
					w.Header().Set("Upgrade", "example")
				}
				w.WriteHeader(status)
			}))
			defer srv.Close()
			req, err := http.NewRequest("GET", srv.URL+"/raft/probing", nil)
			if err != nil {
				t.Fatal(err)
			}
			if req.Context() != context.Background() || req.Body != nil {
				t.Fatal("unexpected request state")
			}
			tr := &http.Transport{}
			defer tr.CloseIdleConnections()
			resp, err := tr.RoundTrip(req)
			if err != nil {
				t.Fatal(err)
			}
			if resp.StatusCode != status || resp.Body == nil {
				t.Fatalf("unexpected response %v", resp)
			}
			name := fmt.Sprintf("%T", resp.Body)
			t.Log(resp.Status, name)
			if status == 101 && !strings.HasSuffix(name, ".readWriteCloserBody") {
				t.Fatalf("unexpected upgrade body %s", name)
			}
			resp.Body.Close()
		})
	}
}
