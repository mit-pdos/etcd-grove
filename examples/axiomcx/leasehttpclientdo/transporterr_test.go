package leasehttpclientdo

// The Go check of the review of http.transportErr and its law leasehttp.transportErr_notLeaseNotFound
// (notes/axiom-review/leasehttp-transporterr.md): for every error Do or a response body's Read
// returns, over HTTP/1.1 and HTTP/2 and leasehttp's transport (rafthttp.NewRoundTripper), walk the
// error tree (Unwrap() error and Unwrap() []error), record each node's dynamic type and the package
// that declares it, call its Error() (and errors.Is) under recover, and check that
// errors.Is(err, lease.ErrLeaseNotFound) and errors.Is(err, freshSentinel) are false. Nodes equal
// to ctx.Err() or context.Cause(ctx) are marked, to see which of the two foreign values a tree
// holds.

import (
	"context"
	"crypto/ecdsa"
	"crypto/elliptic"
	"crypto/rand"
	"crypto/tls"
	"crypto/x509"
	"crypto/x509/pkix"
	"encoding/pem"
	"errors"
	"fmt"
	"io"
	"math/big"
	"net"
	"net/http"
	"net/http/httptest"
	"os"
	"path/filepath"
	"reflect"
	"strings"
	"testing"
	"time"

	"go.etcd.io/etcd/api/v3/v3rpc/rpctypes"
	"go.etcd.io/etcd/client/pkg/v3/transport"
	"go.etcd.io/etcd/server/v3/etcdserver/api/rafthttp"
	"go.etcd.io/etcd/server/v3/lease"
)

var freshSentinel = errors.New("leasehttpclientdo: a fresh sentinel")

// pkgOf: the package declaring e's dynamic type (through pointers).
func pkgOf(e error) string {
	t := reflect.TypeOf(e)
	for t.Kind() == reflect.Pointer {
		t = t.Elem()
	}
	return t.PkgPath()
}

type node struct {
	depth int
	typ   string
	pkg   string
	msg   string
	mark  string
}

// walk lists err's tree, depth first; Error() of each node under recover.
func walk(err error, ctx context.Context, depth int, out *[]node) {
	if err == nil {
		return
	}
	msg := func() (s string) {
		defer func() {
			if r := recover(); r != nil {
				s = fmt.Sprintf("PANIC in Error(): %v", r)
			}
		}()
		return err.Error()
	}()
	mark := ""
	if ctx != nil {
		if c := context.Cause(ctx); c != nil && c == err {
			mark += " =Cause(ctx)"
		}
		if e := ctx.Err(); e != nil && e == err {
			mark += " =ctx.Err()"
		}
	}
	*out = append(*out, node{depth, fmt.Sprintf("%T", err), pkgOf(err), msg, mark})
	switch u := err.(type) {
	case interface{ Unwrap() error }:
		walk(u.Unwrap(), ctx, depth+1, out)
	case interface{ Unwrap() []error }:
		for _, e := range u.Unwrap() {
			walk(e, ctx, depth+1, out)
		}
	}
}

// stdPkgs: the packages of transportErr's docstring, and the internal packages under them.
var docPkgs = []string{"net/http", "net/url", "net", "crypto/tls", "syscall", "io"}

func inDoc(pkg string) bool {
	for _, p := range docPkgs {
		if pkg == p || strings.HasPrefix(pkg, p+"/internal") || strings.HasPrefix(pkg, "net/http/internal") {
			return true
		}
	}
	return false
}

func safeIs(err, target error) (b bool, p any) {
	defer func() { p = recover() }()
	return errors.Is(err, target), nil
}

// treeCheck: the checks on one error; logs the tree. Returns the packages outside the docstring.
func treeCheck(t *testing.T, name string, err error, ctx context.Context) {
	t.Helper()
	if err == nil {
		t.Logf("%-44s no error", name)
		return
	}
	var ns []node
	walk(err, ctx, 0, &ns)
	var b strings.Builder
	var extra []string
	for _, n := range ns {
		flag := ""
		if !inDoc(n.pkg) {
			flag = "  <-- outside the docstring's list"
			extra = append(extra, n.pkg+"."+strings.TrimPrefix(n.typ, "*"))
		}
		fmt.Fprintf(&b, "\n      %s%s (%s)%s %q%s", strings.Repeat("  ", n.depth), n.typ, n.pkg, n.mark, n.msg, flag)
		if strings.HasPrefix(n.msg, "PANIC") {
			t.Errorf("%s: Error() panics at %s", name, n.typ)
		}
	}
	isL, pL := safeIs(err, lease.ErrLeaseNotFound)
	isF, pF := safeIs(err, freshSentinel)
	cause := "-"
	if ctx != nil {
		cause = fmt.Sprintf("Err()=%v Cause=%v", ctx.Err(), context.Cause(ctx))
	}
	t.Logf("%-44s Is(LeaseNotFound)=%v Is(fresh)=%v  ctx: %s  outside: %v%s", name, isL, isF, cause, extra, b.String())
	if isL || isF || pL != nil || pF != nil {
		t.Errorf("%s: errors.Is: LeaseNotFound %v (panic %v), fresh %v (panic %v)", name, isL, pL, isF, pF)
	}
}

// doRead: Do, then (if a response) read the whole body; checks both errors.
func doRead(t *testing.T, name string, ctx context.Context, rt http.RoundTripper, url string) {
	t.Helper()
	resp, err := Post(ctx, rt, url, body(), nil)
	if err != nil {
		treeCheck(t, name+" [Do]", err, ctx)
		return
	}
	_, rerr := io.ReadAll(resp.Body)
	resp.Body.Close()
	treeCheck(t, fmt.Sprintf("%s [Read, status %d]", name, resp.StatusCode), rerr, ctx)
}

// rawServer: a TCP server running f on each connection after reading the request's head.
func rawServer(t *testing.T, f func(c *net.TCPConn)) string {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { l.Close() })
	go func() {
		for {
			c, err := l.Accept()
			if err != nil {
				return
			}
			go func() {
				buf := make([]byte, 4096)
				c.SetReadDeadline(time.Now().Add(2 * time.Second))
				n := 0
				for !strings.Contains(string(buf[:n]), "\r\n\r\n") && n < len(buf) {
					m, err := c.Read(buf[n:])
					n += m
					if err != nil {
						break
					}
				}
				// the 2-byte body
				time.Sleep(20 * time.Millisecond)
				f(c.(*net.TCPConn))
			}()
		}
	}()
	return l.Addr().String()
}

// midBody: headers and part of a body, flushed, then wait for the request's context.
func midBody(w http.ResponseWriter, r *http.Request) {
	io.ReadAll(r.Body)
	w.Header().Set("Content-Length", "1000")
	w.WriteHeader(200)
	io.WriteString(w, "partial")
	w.(http.Flusher).Flush()
	select {
	case <-r.Context().Done():
	case <-time.After(5 * time.Second):
	}
}

// doCancelMid: Do succeeds, then cancel runs, then the body is read.
func doCancelMid(t *testing.T, name string, ctx context.Context, rt http.RoundTripper, url string, cancel func()) {
	t.Helper()
	resp, err := Post(ctx, rt, url, body(), nil)
	if err != nil {
		treeCheck(t, name+" [Do]", err, ctx)
		return
	}
	buf := make([]byte, 7)
	io.ReadFull(resp.Body, buf)
	if cancel != nil {
		cancel()
	}
	_, rerr := io.ReadAll(resp.Body)
	resp.Body.Close()
	treeCheck(t, name+" [Read]", rerr, ctx)
}

func h2cProtocols() *http.Protocols {
	p := new(http.Protocols)
	p.SetUnencryptedHTTP2(true)
	return p
}

func listenH2C(t *testing.T, h http.Handler) (string, *http.Server) {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	p := new(http.Protocols)
	p.SetHTTP1(true)
	p.SetUnencryptedHTTP2(true)
	srv := &http.Server{Handler: h, Protocols: p}
	go srv.Serve(l)
	t.Cleanup(func() { srv.Close() })
	return l.Addr().String(), srv
}

// TestTransportErrTreesH1: HTTP/1.1, over net/http's default-configured transport and leasehttp's
// (rafthttp.NewRoundTripper).
func TestTransportErrTreesH1(t *testing.T) {
	rafthttpRT, err := rafthttp.NewRoundTripper(transport.TLSInfo{}, time.Second)
	if err != nil {
		t.Fatal(err)
	}
	rts := map[string]http.RoundTripper{"plain": &http.Transport{}, "rafthttp": rafthttpRT}

	rst := rawServer(t, func(c *net.TCPConn) {
		io.WriteString(c, "HTTP/1.1 200 OK\r\nContent-Length: 1000\r\n\r\npartial")
		time.Sleep(50 * time.Millisecond)
		c.SetLinger(0)
		c.Close()
	})
	truncCL := rawServer(t, func(c *net.TCPConn) {
		io.WriteString(c, "HTTP/1.1 200 OK\r\nContent-Length: 100\r\n\r\nabc")
		c.Close()
	})
	truncChunked := rawServer(t, func(c *net.TCPConn) {
		io.WriteString(c, "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n5\r\nab")
		c.Close()
	})
	badChunk := rawServer(t, func(c *net.TCPConn) {
		io.WriteString(c, "HTTP/1.1 200 OK\r\nTransfer-Encoding: chunked\r\n\r\nzz\r\nab\r\n")
		c.Close()
	})
	garbage := rawServer(t, func(c *net.TCPConn) {
		io.WriteString(c, "garbage\r\n\r\n")
		c.Close()
	})
	rstHead := rawServer(t, func(c *net.TCPConn) {
		c.SetLinger(0)
		c.Close()
	})
	mid := listen(t, http.HandlerFunc(midBody))

	for rn, rt := range rts {
		doRead(t, rn+" mid-body RST", context.Background(), rt, "http://"+rst+"/x")
		doRead(t, rn+" RST before the headers", context.Background(), rt, "http://"+rstHead+"/x")
		doRead(t, rn+" truncated Content-Length", context.Background(), rt, "http://"+truncCL+"/x")
		doRead(t, rn+" truncated chunked", context.Background(), rt, "http://"+truncChunked+"/x")
		doRead(t, rn+" malformed chunk size", context.Background(), rt, "http://"+badChunk+"/x")
		doRead(t, rn+" malformed response", context.Background(), rt, "http://"+garbage+"/x")

		cc := newCancellableContext(context.Background())
		doCancelMid(t, rn+" mid-body cancel NoLeader", cc, rt, "http://"+mid+"/x", func() { cc.Cancel(rpctypes.ErrGRPCNoLeader) })

		cc = newCancellableContext(context.Background())
		tctx, tcancel := context.WithTimeout(cc, 300*time.Millisecond)
		doCancelMid(t, rn+" mid-body timeout", tctx, rt, "http://"+mid+"/x", func() { time.Sleep(400 * time.Millisecond) })
		tcancel()

		cc = newCancellableContext(context.Background())
		tctx, tcancel = context.WithTimeout(cc, 5*time.Second)
		doCancelMid(t, rn+" mid-body parent NoLeader (WithTimeout)", tctx, rt, "http://"+mid+"/x", func() { cc.Cancel(rpctypes.ErrGRPCNoLeader) })
		tcancel()

		// A read after Close.
		resp, err := Post(context.Background(), rt, "http://"+mid+"/x", body(), nil)
		if err == nil {
			resp.Body.Close()
			_, rerr := resp.Body.Read(make([]byte, 4))
			treeCheck(t, rn+" read after Close", rerr, nil)
		}
	}

	// The transport's own dial deadline (leasehttp's transport, dialTimeout 1ns), and DNS.
	rt1ns, _ := rafthttp.NewRoundTripper(transport.TLSInfo{}, time.Nanosecond)
	doRead(t, "rafthttp dial timeout 1ns", context.Background(), rt1ns, "http://"+mid+"/x")
	doRead(t, "rafthttp DNS .invalid", context.Background(), rafthttpRT, "http://no-such-host.invalid/x")
}

// TestTransportErrTreesH2: HTTP/2 (h2c, prior knowledge).
func TestTransportErrTreesH2(t *testing.T) {
	newRT := func() *http.Transport { return &http.Transport{Protocols: h2cProtocols()} }
	reset, _ := listenH2C(t, http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		io.ReadAll(r.Body)
		w.WriteHeader(200)
		io.WriteString(w, "partial")
		w.(http.Flusher).Flush()
		time.Sleep(50 * time.Millisecond)
		panic(http.ErrAbortHandler)
	}))
	mid, _ := listenH2C(t, http.HandlerFunc(midBody))
	slow, _ := listenH2C(t, stall(3*time.Second))
	short, _ := listenH2C(t, http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
		w.Header().Set("Content-Length", "100")
		w.WriteHeader(200)
		io.WriteString(w, "abc")
	}))

	doRead(t, "h2 stream reset (handler aborts)", context.Background(), newRT(), "http://"+reset+"/x")
	doRead(t, "h2 short Content-Length", context.Background(), newRT(), "http://"+short+"/x")

	cc := newCancellableContext(context.Background())
	doCancelMid(t, "h2 mid-body cancel NoLeader", cc, newRT(), "http://"+mid+"/x", func() { cc.Cancel(rpctypes.ErrGRPCNoLeader) })

	cc = newCancellableContext(context.Background())
	tctx, tcancel := context.WithTimeout(cc, 300*time.Millisecond)
	doCancelMid(t, "h2 mid-body timeout", tctx, newRT(), "http://"+mid+"/x", func() { time.Sleep(400 * time.Millisecond) })
	tcancel()

	cc = newCancellableContext(context.Background())
	time.AfterFunc(100*time.Millisecond, func() { cc.Cancel(rpctypes.ErrGRPCNoLeader) })
	doRead(t, "h2 NoLeader awaiting headers", cc, newRT(), "http://"+slow+"/x")

	cc = newCancellableContext(context.Background())
	cc.Cancel(rpctypes.ErrGRPCNoLeader)
	tctx, tcancel = context.WithTimeout(cc, 5*time.Second)
	doRead(t, "h2 WithTimeout of a done NoLeader parent", tctx, newRT(), "http://"+slow+"/x")
	tcancel()

	tctx, tcancel = context.WithTimeout(context.Background(), 100*time.Millisecond)
	doRead(t, "h2 timeout awaiting headers", tctx, newRT(), "http://"+slow+"/x")
	tcancel()

	// The server closes mid-body (GOAWAY, then the connection).
	addr, srv := listenH2C(t, http.HandlerFunc(midBody))
	rt := newRT()
	resp, err := Post(context.Background(), rt, "http://"+addr+"/x", body(), nil)
	if err != nil {
		treeCheck(t, "h2 server closed mid-body [Do]", err, nil)
	} else {
		io.ReadFull(resp.Body, make([]byte, 7))
		srv.Close()
		_, rerr := io.ReadAll(resp.Body)
		treeCheck(t, "h2 server closed mid-body [Read]", rerr, nil)
	}
}

// selfSigned writes a self-signed CA certificate for 127.0.0.1 (CN cn) and its key to dir.
func selfSigned(t *testing.T, dir, cn string) (certFile, keyFile string, cert tls.Certificate) {
	k, err := ecdsa.GenerateKey(elliptic.P256(), rand.Reader)
	if err != nil {
		t.Fatal(err)
	}
	tmpl := &x509.Certificate{
		SerialNumber:          big.NewInt(1),
		Subject:               pkix.Name{CommonName: cn},
		NotBefore:             time.Now().Add(-time.Hour),
		NotAfter:              time.Now().Add(time.Hour),
		IsCA:                  true,
		BasicConstraintsValid: true,
		KeyUsage:              x509.KeyUsageCertSign | x509.KeyUsageDigitalSignature,
		ExtKeyUsage:           []x509.ExtKeyUsage{x509.ExtKeyUsageServerAuth, x509.ExtKeyUsageClientAuth},
		IPAddresses:           []net.IP{net.ParseIP("127.0.0.1")},
	}
	der, err := x509.CreateCertificate(rand.Reader, tmpl, tmpl, &k.PublicKey, k)
	if err != nil {
		t.Fatal(err)
	}
	kb, _ := x509.MarshalECPrivateKey(k)
	certPEM := pem.EncodeToMemory(&pem.Block{Type: "CERTIFICATE", Bytes: der})
	keyPEM := pem.EncodeToMemory(&pem.Block{Type: "EC PRIVATE KEY", Bytes: kb})
	certFile = filepath.Join(dir, cn+".crt")
	keyFile = filepath.Join(dir, cn+".key")
	os.WriteFile(certFile, certPEM, 0o600)
	os.WriteFile(keyFile, keyPEM, 0o600)
	cert, err = tls.X509KeyPair(certPEM, keyPEM)
	if err != nil {
		t.Fatal(err)
	}
	return
}

// TestTransportErrTreesTLS: TLS failures, over net/http's transport and leasehttp's (etcd's peer
// TLSInfo: AllowedCNs, client certificate files).
func TestTransportErrTreesTLS(t *testing.T) {
	ts := httptest.NewTLSServer(http.HandlerFunc(midBody))
	defer ts.Close()
	doRead(t, "tls unknown authority (plain transport)", context.Background(), &http.Transport{}, ts.URL+"/x")

	dir := t.TempDir()
	srvCert, srvKey, srvPair := selfSigned(t, dir, "srv")
	_ = srvKey
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	srv := &http.Server{Handler: http.HandlerFunc(midBody), TLSConfig: &tls.Config{
		Certificates: []tls.Certificate{srvPair}, ClientAuth: tls.RequireAnyClientCert}}
	go srv.ServeTLS(l, "", "")
	defer srv.Close()
	url := "https://" + l.Addr().String() + "/x"

	cliCert, cliKey, _ := selfSigned(t, dir, "cli")

	// The happy path first: leasehttp's transport with a client certificate and the CA.
	rt, err := rafthttp.NewRoundTripper(transport.TLSInfo{CertFile: cliCert, KeyFile: cliKey, TrustedCAFile: srvCert}, time.Second)
	if err != nil {
		t.Fatal(err)
	}
	doRead(t, "etcd TLS ok (sanity)", context.Background(), rt, url)

	// AllowedCNs on the client: the server's CN is not allowed (etcd's VerifyPeerCertificate).
	rt, err = rafthttp.NewRoundTripper(transport.TLSInfo{CertFile: cliCert, KeyFile: cliKey, TrustedCAFile: srvCert,
		AllowedCNs: []string{"someone-else"}}, time.Second)
	if err != nil {
		t.Fatal(err)
	}
	doRead(t, "etcd TLS AllowedCNs mismatch", context.Background(), rt, url)

	// The client certificate files gone after the transport was built (etcd's GetClientCertificate).
	dir2 := t.TempDir()
	c2, k2, _ := selfSigned(t, dir2, "cli2")
	rt, err = rafthttp.NewRoundTripper(transport.TLSInfo{CertFile: c2, KeyFile: k2, TrustedCAFile: srvCert}, time.Second)
	if err != nil {
		t.Fatal(err)
	}
	os.Remove(c2)
	os.Remove(k2)
	doRead(t, "etcd TLS client cert files removed", context.Background(), rt, url)

	// Unknown authority over leasehttp's transport (no CA given).
	rt, _ = rafthttp.NewRoundTripper(transport.TLSInfo{}, time.Second)
	doRead(t, "etcd TLS unknown authority", context.Background(), rt, url)
}

// errCtx: a context whose Err() returns lease.ErrLeaseNotFound once its *cancelCtx has a cause, and
// whose causes are context errors: it meets v3rpc.ctxCauseOk's stated meaning (i) (the *cancelCtx
// Value(&cancelCtxKey) finds holds only Canceled) and (ii) (Err() is non-nil only while that cause
// field is non-nil), which say nothing of Err() otherwise. No producer of ctxCauseOk builds one
// (their Err() is a cause error); the test shows what transportErr's "at most context.Cause(ctx)"
// and the law's step 2 lean on.
type errCtx struct{ context.Context }

func (c errCtx) Err() error {
	if context.Cause(c.Context) != nil {
		return lease.ErrLeaseNotFound
	}
	return c.Context.Err()
}

// TestErrNotCause: over HTTP/2, Do's error holds ctx.Err(), not context.Cause(ctx); with errCtx,
// errors.Is(err, lease.ErrLeaseNotFound) is true. Over HTTP/1.1 the same context gives Cause.
func TestErrNotCause(t *testing.T) {
	slow, _ := listenH2C(t, stall(3*time.Second))
	for _, h2 := range []bool{false, true} {
		base, cancel := context.WithCancel(context.Background())
		ctx := errCtx{base}
		time.AfterFunc(100*time.Millisecond, cancel)
		rt := &http.Transport{}
		if h2 {
			rt.Protocols = h2cProtocols()
		}
		_, err := Post(ctx, rt, "http://"+slow+"/x", body(), nil)
		var ns []node
		walk(err, ctx, 0, &ns)
		var b strings.Builder
		for _, n := range ns {
			fmt.Fprintf(&b, "\n      %s%s (%s)%s %q", strings.Repeat("  ", n.depth), n.typ, n.pkg, n.mark, n.msg)
		}
		is := errors.Is(err, lease.ErrLeaseNotFound)
		t.Logf("h2=%v: Cause=%v Err()=%v; Do's error: errors.Is(err, ErrLeaseNotFound)=%v%s", h2,
			context.Cause(ctx), ctx.Err(), is, b.String())
		if is != h2 {
			t.Errorf("h2=%v: errors.Is(err, ErrLeaseNotFound)=%v, expected %v", h2, is, h2)
		}
	}
}
