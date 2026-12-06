// Package peerrtallnet checks T5(b) (i)'s claim (notes/axiom-review/transport-rt-allnet.md; ledger
// 2026-12-05 "T5(b) (i)"): one round tripper from `transport.NewTimeoutTransport` (rafthttp's
// `NewRoundTripper`, `bootstrap`'s `prt`) serves every network. Its requests to servers with
// different handlers each get their own server's response, concurrently and interleaved. So the
// round tripper carries no state tied to one server's protocol (`transport.peerRtOk`:
// `□ ∀ H, http.roundTripperOk H rt`).
package peerrtallnet

import (
	"fmt"
	"io"
	"net"
	"net/http"
	"net/http/httptest"
	"sync"
	"testing"
	"time"

	"go.etcd.io/etcd/client/pkg/v3/transport"
)

func TestOneTransportManyNetworks(t *testing.T) {
	// rafthttp.NewRoundTripper(tlsInfo, dialTimeout) is NewTimeoutTransport(tlsInfo, dialTimeout, 0, 0)
	rt, err := transport.NewTimeoutTransport(transport.TLSInfo{}, time.Second, 0, 0)
	if err != nil {
		t.Fatal(err)
	}
	const n = 4
	srvs := make([]*httptest.Server, n)
	for i := range srvs {
		i := i
		srvs[i] = httptest.NewServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			// a different protocol per server: the status and the body name the server
			w.WriteHeader(200 + i)
			fmt.Fprintf(w, "server %d %s", i, r.URL.Path)
		}))
		defer srvs[i].Close()
	}
	var wg sync.WaitGroup
	for round := 0; round < 25; round++ {
		for i := range srvs {
			wg.Add(1)
			go func(i, round int) {
				defer wg.Done()
				path := fmt.Sprintf("/r%d", round)
				req, _ := http.NewRequest("GET", srvs[i].URL+path, nil)
				resp, err := rt.RoundTrip(req)
				if err != nil {
					t.Errorf("server %d: %v", i, err)
					return
				}
				defer resp.Body.Close()
				b, _ := io.ReadAll(resp.Body)
				if want := fmt.Sprintf("server %d %s", i, path); resp.StatusCode != 200+i || string(b) != want {
					t.Errorf("server %d: got %d %q, want %d %q", i, resp.StatusCode, b, 200+i, want)
				}
			}(i, round)
		}
	}
	wg.Wait()
}

// TestReplacedServerIdleConn: a server at an address is replaced by one with another handler (the
// first's listener closed, its connections left open; the second listens at the same address). The
// idle pool is keyed by the address (`connectMethodKey`), so the next request to the address goes
// over the pooled connection and the first server's handler answers it. An answer for host `a` may
// come from any server that was ever at `a` in the run: the model's protocol is per address and set
// once per run (`httpProtoAtG`: every listener at `a` serves `a`'s one protocol), so it covers both.
func TestReplacedServerIdleConn(t *testing.T) {
	rt, err := transport.NewTimeoutTransport(transport.TLSInfo{}, time.Second, 0, 0)
	if err != nil {
		t.Fatal(err)
	}
	ln1, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	addr := ln1.Addr().String()
	s1 := &http.Server{Handler: http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) { io.WriteString(w, "old") })}
	go s1.Serve(ln1)
	defer s1.Close()
	get := func() string {
		req, _ := http.NewRequest("GET", "http://"+addr+"/", nil)
		resp, err := rt.RoundTrip(req)
		if err != nil {
			t.Fatal(err)
		}
		defer resp.Body.Close()
		b, _ := io.ReadAll(resp.Body)
		return string(b)
	}
	if got := get(); got != "old" {
		t.Fatalf("first: %q", got)
	}
	ln1.Close() // the listener only: s1 keeps serving its open connections
	time.Sleep(50 * time.Millisecond)
	ln2, err := net.Listen("tcp", addr)
	if err != nil {
		t.Fatal(err)
	}
	s2 := &http.Server{Handler: http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) { io.WriteString(w, "new") })}
	go s2.Serve(ln2)
	defer s2.Close()
	got := get()
	t.Logf("after the replacement, over the pooled connection: %q", got)
	if got != "old" {
		t.Fatalf("expected the old handler over the pooled connection, got %q", got)
	}
	rt.CloseIdleConnections()
	got = get()
	t.Logf("after CloseIdleConnections, a fresh connection: %q", got)
	if got != "new" {
		t.Fatalf("expected the new handler, got %q", got)
	}
}

// TestNoHTTP2: the transport speaks HTTP/1.1 to an `http://` URL even to a server offering h2c
// (`Protocols` unset on the client; `TLSClientConfig` and `Dial` set turn off the automatic HTTP/2),
// so no per-host protocol upgrade or alternative protocol is state a later request to the host sees.
func TestNoHTTP2(t *testing.T) {
	rt, err := transport.NewTimeoutTransport(transport.TLSInfo{}, time.Second, 0, 0)
	if err != nil {
		t.Fatal(err)
	}
	srv := httptest.NewUnstartedServer(http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		io.WriteString(w, r.Proto)
	}))
	srv.Config.Protocols = new(http.Protocols)
	srv.Config.Protocols.SetHTTP1(true)
	srv.Config.Protocols.SetUnencryptedHTTP2(true)
	srv.Start()
	defer srv.Close()
	for i := 0; i < 3; i++ {
		req, _ := http.NewRequest("GET", srv.URL+"/", nil)
		resp, err := rt.RoundTrip(req)
		if err != nil {
			t.Fatal(err)
		}
		b, _ := io.ReadAll(resp.Body)
		resp.Body.Close()
		if resp.Proto != "HTTP/1.1" || string(b) != "HTTP/1.1" {
			t.Fatalf("round %d: client %s, server saw %q", i, resp.Proto, b)
		}
	}
}
