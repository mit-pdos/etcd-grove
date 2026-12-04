// Package clientget is the Go evidence for T1 of #85 (notes/axiom-review/http-clientget.md): the
// trusted whole-function spec `http.ClientGet_spec` of `(*http.Client).Get`, for a client built as
// etcd's `getClusterFromRemotePeers` builds it (server/etcdserver/cluster_util.go:76-92):
// `&http.Client{Transport: rt, Timeout: tmo, CheckRedirect: <returns http.ErrUseLastResponse>}`, with
// `rt` a `*http.Transport`, and a URL `"http://" + a + path`.
//
// The test (clientget_test.go) drives this client against a real go1.27.3 net/http server on a
// loopback listener and checks what the spec claims of each answer the protocol allows.
package clientget

import (
	"net/http"
	"time"
)

// NewClient is the client of getClusterFromRemotePeers.
func NewClient(rt http.RoundTripper, tmo time.Duration) *http.Client {
	return &http.Client{
		Transport: rt,
		Timeout:   tmo,
		CheckRedirect: func(req *http.Request, via []*http.Request) error {
			return http.ErrUseLastResponse
		},
	}
}

// NewTransport is a round tripper of the shape rafthttp's NewRoundTripper builds
// (client/pkg/transport.NewTransport: a *http.Transport with ProxyFromEnvironment).
func NewTransport() *http.Transport {
	return &http.Transport{Proxy: http.ProxyFromEnvironment}
}
