package probe_test

import (
	"compress/gzip"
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

// The probe uses plain HTTP/1.1. Exercise HTTP/2 separately over loopback TLS.
func TestProbeTerminalReads(t *testing.T) {
	const payload = `{"ok":true}`
	var compressed strings.Builder
	zw := gzip.NewWriter(&compressed)
	if _, err := io.WriteString(zw, payload); err != nil {
		t.Fatal(err)
	}
	if err := zw.Close(); err != nil {
		t.Fatal(err)
	}
	gz := compressed.String()
	badCRC := []byte(gz)
	badCRC[len(badCRC)-8] ^= 1

	for _, tc := range []struct {
		name     string
		wire     string
		missing  int // extra bytes promised by Content-Length
		gzip     bool
		want     string
		terminal error
	}{
		{"empty", "", 0, false, "", io.EOF},
		{"fixed", payload, 0, false, payload, io.EOF},
		{"short-empty", "", 1, false, "", io.ErrUnexpectedEOF},
		{"short-fixed", payload, 1, false, payload, io.ErrUnexpectedEOF},
		{"gzip", gz, 0, true, payload, io.EOF},
		{"gzip-short-header", gz[:5], 0, true, "", io.ErrUnexpectedEOF},
		{"gzip-short-trailer", gz[:len(gz)-1], 0, true, payload, io.ErrUnexpectedEOF},
		{"gzip-bad-header", "not a gzip stream", 0, true, "", gzip.ErrHeader},
		{"gzip-bad-crc", string(badCRC), 0, true, payload, gzip.ErrChecksum},
	} {
		for _, proto := range []string{"HTTP/1.1", "HTTP/2.0"} {
			t.Run(proto+"/"+tc.name, func(t *testing.T) {
				srv := httptest.NewUnstartedServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
					if tc.gzip {
						w.Header().Set("Content-Encoding", "gzip")
					}
					w.Header().Set("Content-Length", fmt.Sprint(len(tc.wire)+tc.missing))
					if _, err := io.WriteString(w, tc.wire); err != nil {
						t.Error(err)
					}
				}))
				if proto == "HTTP/2.0" {
					srv.EnableHTTP2 = true
					srv.StartTLS()
				} else {
					srv.Start()
				}
				defer srv.Close()
				req, err := http.NewRequest("GET", srv.URL+"/raft/probing", nil)
				if err != nil {
					t.Fatal(err)
				}
				resp, err := srv.Client().Transport.RoundTrip(req)
				if err != nil {
					t.Fatal(err)
				}
				defer resp.Body.Close()
				if resp.Proto != proto || resp.StatusCode != 200 || resp.Uncompressed != tc.gzip {
					t.Fatalf("unexpected response %s %s, uncompressed=%t", resp.Proto, resp.Status, resp.Uncompressed)
				}
				checkTerminalReads(t, resp.Body, tc.want, tc.terminal)
			})
		}
	}
}

func checkTerminalReads(t *testing.T, body io.Reader, want string, terminal error) {
	t.Helper()
	var got strings.Builder
	var buf [32]byte
	for {
		n, err := body.Read(buf[:3])
		got.Write(buf[:n])
		if err != nil {
			if err != terminal || got.String() != want {
				t.Fatalf("%T returned %q, %v; want %q, %v", body, got.String(), err, want, terminal)
			}
			// The final bytes and the error can arrive together. In that
			// case also demand an actual zero-byte terminal read.
			if n > 0 {
				if n, err := body.Read(buf[:]); n != 0 || err != terminal {
					t.Fatalf("got (%d, %v), want (0, %v)", n, err, terminal)
				}
			}
			break
		}
		if n == 0 || got.Len() > len(want) {
			t.Fatalf("unexpected read (%d, nil) after %q", n, got.String())
		}
	}
	// Use nonempty buffers and keep the body open throughout.
	for _, size := range []int{1, 32, 3} {
		if n, err := body.Read(buf[:size]); n != 0 {
			t.Fatalf("%T read after (0, %v) returned (%d, %v)", body, terminal, n, err)
		}
	}
}
