// Package httpconnclose is the evidence that a response's `Connection: close` header does not reach
// the client as the handler wrote it (#85, 2026-12-04), which the HTTP boundary's header view
// (Proof/net/http/Boundary.lean: `respHdrsOk`, "which Go carries to the client unchanged", with
// `Connection` not in `respNoKeys`) did not account for:
//
//   - Go's HTTP/1.1 client deletes a response's `Connection` header that holds `close`
//     (go1.27.3 net/http/transfer.go:510, `shouldClose(…, removeCloseHeader=true)`, :767);
//   - `http.MaxBytesReader` past its limit sets `Connection: close` in the server's response
//     header map (the `requestTooLarger` assertion, request.go:1269, `(*response).requestTooLarge`,
//     server.go:566), so a handler that reads its body through one (etcd's `leasehttp` handler)
//     has its header map changed by a `Read`, without a `Header().Set` of its own.
package httpconnclose

import (
	"bytes"
	"errors"
	"io"
	"net"
	"net/http"
	"testing"
)

func serve(t *testing.T, h http.Handler) string {
	t.Helper()
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { l.Close() })
	go http.Serve(l, h)
	return "http://" + l.Addr().String()
}

// A handler's `Connection: close` is not what the client reads back.
func TestConnectionCloseStripped(t *testing.T) {
	url := serve(t, http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Connection", "close")
		w.Header().Set("X-Other", "kept")
		w.WriteHeader(200)
	}))
	resp, err := http.Get(url)
	if err != nil {
		t.Fatal(err)
	}
	defer resp.Body.Close()
	t.Logf("handler set Connection=close; client reads Connection=%q X-Other=%q (resp.Close=%v)",
		resp.Header.Get("Connection"), resp.Header.Get("X-Other"), resp.Close)
	if resp.Header.Get("Connection") != "" || resp.Header.Get("X-Other") != "kept" {
		t.Fatalf("expected Connection stripped and X-Other kept")
	}
}

// `MaxBytesReader` past its limit: a `*MaxBytesError`, and `Connection: close` in the handler's
// header map, which the client does not read back.
func TestMaxBytesReaderSetsConnectionClose(t *testing.T) {
	type obs struct {
		isMax bool
		conn  string
	}
	got := make(chan obs, 1)
	url := serve(t, http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		before := w.Header().Get("Connection")
		_, err := io.ReadAll(http.MaxBytesReader(w, r.Body, 4))
		var mbe *http.MaxBytesError
		if before != "" {
			t.Errorf("Connection already set before the read: %q", before)
		}
		got <- obs{errors.As(err, &mbe), w.Header().Get("Connection")}
		http.Error(w, "too large", http.StatusRequestEntityTooLarge)
	}))
	resp, err := http.Post(url, "application/octet-stream", bytes.NewReader([]byte("0123456789")))
	if err != nil {
		t.Fatal(err)
	}
	defer resp.Body.Close()
	o := <-got
	t.Logf("handler: MaxBytesError=%v, Header()[Connection]=%q; client: status=%d Connection=%q",
		o.isMax, o.conn, resp.StatusCode, resp.Header.Get("Connection"))
	if !o.isMax || o.conn != "close" || resp.StatusCode != 413 || resp.Header.Get("Connection") != "" {
		t.Fatalf("unexpected")
	}
}

// Within the limit: the body, no error, the header map untouched.
func TestMaxBytesReaderWithinLimit(t *testing.T) {
	type obs struct {
		body string
		err  error
		conn string
	}
	got := make(chan obs, 1)
	url := serve(t, http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		b, err := io.ReadAll(http.MaxBytesReader(w, r.Body, 4))
		got <- obs{string(b), err, w.Header().Get("Connection")}
		w.WriteHeader(204)
	}))
	resp, err := http.Post(url, "application/octet-stream", bytes.NewReader([]byte("0123")))
	if err != nil {
		t.Fatal(err)
	}
	resp.Body.Close()
	o := <-got
	if o.body != "0123" || o.err != nil || o.conn != "" {
		t.Fatalf("unexpected: %+v", o)
	}
}
