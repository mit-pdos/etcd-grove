package probe_test

import (
	"context"
	"errors"
	"fmt"
	"io"
	"net"
	"net/http"
	"net/http/httptest"
	"net/http/httptrace"
	"strings"
	"testing"
	"time"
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

// Keep the peer open until it sees the client close the upgraded stream.
func upgradeAndWait(w http.ResponseWriter) error {
	conn, rw, err := http.NewResponseController(w).Hijack()
	if err != nil {
		return err
	}
	defer conn.Close()
	if err := conn.SetDeadline(time.Now().Add(10 * time.Second)); err != nil {
		return err
	}
	if _, err := rw.WriteString("HTTP/1.1 101 Switching Protocols\r\nConnection: Upgrade\r\nUpgrade: example\r\n\r\n"); err != nil {
		return err
	}
	if err := rw.Flush(); err != nil {
		return err
	}
	_, err = rw.ReadByte()
	return err
}

func TestProbeUpgradeClose(t *testing.T) {
	peer := make(chan error, 1)
	srv := httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		peer <- upgradeAndWait(w)
	}))
	defer srv.Close()
	req, err := http.NewRequest("GET", srv.URL+"/raft/probing", nil)
	if err != nil {
		t.Fatal(err)
	}
	// Observe the standard transport's socket without replacing its dialer.
	gotConn := make(chan net.Conn, 1)
	trace := &httptrace.ClientTrace{GotConn: func(info httptrace.GotConnInfo) {
		gotConn <- info.Conn
	}}
	req = req.WithContext(httptrace.WithClientTrace(req.Context(), trace))
	tr := &http.Transport{}
	defer tr.CloseIdleConnections()
	resp, err := tr.RoundTrip(req)
	if err != nil {
		t.Fatal(err)
	}
	if resp.StatusCode != http.StatusSwitchingProtocols {
		t.Errorf("unexpected status %s", resp.Status)
	}
	if _, ok := resp.Body.(io.ReadWriteCloser); !ok {
		t.Errorf("unexpected upgrade body %T", resp.Body)
	}
	conn := <-gotConn
	if err := conn.SetDeadline(time.Time{}); err != nil {
		t.Errorf("connection already closed before Body.Close: %v", err)
	}
	if err := resp.Body.Close(); err != nil {
		t.Errorf("Body.Close: %v", err)
	}
	if err := conn.SetDeadline(time.Time{}); !errors.Is(err, net.ErrClosed) {
		t.Errorf("connection after Body.Close: got %v, want net.ErrClosed", err)
	}
	if err := <-peer; err != io.EOF {
		t.Errorf("peer read: got %v, want EOF", err)
	}
}
