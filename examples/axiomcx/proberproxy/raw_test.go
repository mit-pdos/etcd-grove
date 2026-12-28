package proberproxy

import (
	"net"
	"os"
	"os/exec"
	"strings"
	"testing"
	"time"
	_ "unsafe"

	"github.com/prometheus/client_golang/prometheus"
	"github.com/xiang90/probing"
	"go.etcd.io/etcd/client/pkg/v3/transport"
	_ "go.etcd.io/etcd/server/v3/etcdserver/api/rafthttp"
	"go.uber.org/zap"
)

//go:linkname addPeerToProber go.etcd.io/etcd/server/v3/etcdserver/api/rafthttp.addPeerToProber
func addPeerToProber(lg *zap.Logger, p probing.Prober, id string, us []string, name string, h *prometheus.HistogramVec)

// rawMain is the program that refutes the axiom `rafthttp.addPeerToProber.implOk` as it was before the proposal, with no proxy
// and on loopback (from its independent review, 2026-12-25). It calls the real, unexported addPeerToProber at an address where it
// listens itself with a protocol of its own, "every client sends only 'p'", and panics on another byte. No client but the
// prober breaks the protocol. No Lean triple of it was written; no program that uses only rafthttp's exported API reaches this
// (AddPeer's spec asks for the peers' protocol).
func rawMain(peer func(a string) string) {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		return
	}
	a := l.Addr().String()
	go func() {
		for {
			c, err := l.Accept()
			if err != nil {
				return
			}
			b := make([]byte, 1)
			n, _ := c.Read(b)
			if n == 1 && b[0] != 'p' {
				panic("not of this address's protocol: " + string(b))
			}
			c.Close()
		}
	}()
	tr, err := transport.NewTimeoutTransport(transport.TLSInfo{}, time.Second, 0, 0)
	if err != nil {
		return
	}
	h := prometheus.NewHistogramVec(prometheus.HistogramOpts{Name: "x"}, []string{"To"})
	addPeerToProber(nil, probing.NewProber(tr), "2", []string{"http://" + peer(a)}, "n", h)
	c, err := net.Dial("tcp", a)
	if err == nil {
		c.Write([]byte("p"))
		c.Close()
	}
	time.Sleep(6 * time.Second)
}

// TestRaw: rawMain crashes with the prober's peer at its own address, and does not with the peer elsewhere.
func TestRaw(t *testing.T) {
	switch os.Getenv("RAW") {
	case "at":
		rawMain(func(a string) string { return a })
		return
	case "elsewhere":
		rawMain(func(string) string { return "127.0.0.1:1" })
		return
	}
	for _, w := range []string{"at", "elsewhere"} {
		cmd := exec.Command(os.Args[0], "-test.run=^TestRaw$")
		cmd.Env = append(os.Environ(), "RAW="+w)
		out, err := cmd.CombinedOutput()
		ln, _, _ := strings.Cut(string(out), "\n")
		t.Logf("prober's peer %s: %v: %s", w, err, ln)
		if (err != nil) != (w == "at") || strings.Contains(ln, "panic: not of this address's protocol: G") != (w == "at") {
			t.Error("unexpected")
		}
	}
}
