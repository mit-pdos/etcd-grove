// Package transportnoerr is the Go evidence for the conjunct of `transport.NewTimeoutTransport.implOk`
// (Proof/go_etcd_io/etcd/client/pkg/v3/transport/NewTimeoutTransport.lean; p2-mainlibs, 2026-12-28, approved
// by coordinator-E, #102 8139051641) that says: for a TLSInfo with CertFile, KeyFile, TrustedCAFile and
// LocalAddr empty and EmptyCN false (`transport.tlsNone`), NewTimeoutTransport returns no error.
//
// NewTimeoutTransport (client/pkg/transport/timeout_transport.go:27) fails only when NewTransport does
// (transport.go:27), and NewTransport only at three sites, none reached under the premise:
//   - ClientConfig's CA read (listener.go:576-581): tlsutil.NewCertPool(info.cafiles()), and cafiles()
//     is empty when TrustedCAFile is "";
//   - ClientConfig's EmptyCN check (listener.go:588-610), skipped when EmptyCN is false (and
//     baseConfig, listener.go:566-570, runs only when !info.Empty(), i.e. a cert or key file is set);
//   - net.ResolveTCPAddr("tcp", info.LocalAddr+":0") (transport.go:34-38), skipped when LocalAddr is "".
//
// The cases: the zero TLSInfo, and the deployed member's peer TLSInfo (zero but AllowedCNs,
// AllowedHostnames, MinVersion and MaxVersion, Proof/.../dist/server/EmbedCfg.lean, EmbedStartServer.lean),
// with every timeout combination rafthttp uses (NewRoundTripper: rd = wr = 0; newStreamRoundTripper:
// ConnReadTimeout, ConnWriteTimeout).
package transportnoerr

import (
	"crypto/tls"
	"testing"
	"time"

	"go.etcd.io/etcd/client/pkg/v3/transport"
)

func TestNoErrorAtTlsNone(t *testing.T) {
	infos := map[string]transport.TLSInfo{
		"zero": {},
		"member peer": {
			AllowedCNs:       []string{"a", "b"},
			AllowedHostnames: []string{"h"},
			MinVersion:       tls.VersionTLS12,
			MaxVersion:       tls.VersionTLS13,
		},
	}
	timeouts := [][3]time.Duration{{time.Second, 0, 0}, {time.Second, 5 * time.Second, 5 * time.Second}, {0, 0, 0}}
	for name, info := range infos {
		for _, d := range timeouts {
			tr, err := transport.NewTimeoutTransport(info, d[0], d[1], d[2])
			if err != nil {
				t.Fatalf("%s %v: err = %v, want nil", name, d, err)
			}
			if tr == nil {
				t.Fatalf("%s %v: nil transport", name, d)
			}
		}
	}
}

// The three error sites are real: each premise matters.
func TestErrorsOutsideTlsNone(t *testing.T) {
	cases := map[string]transport.TLSInfo{
		"TrustedCAFile": {TrustedCAFile: "/nonexistent/ca.pem"},
		"EmptyCN":       {EmptyCN: true},
		"LocalAddr":     {LocalAddr: "not a host:with:colons"},
	}
	for name, info := range cases {
		if _, err := transport.NewTimeoutTransport(info, time.Second, 0, 0); err == nil {
			t.Errorf("%s: no error", name)
		}
	}
}
