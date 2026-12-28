package servelis

import (
	"io"
	"log"
	"net"
	"net/http"
	"os"
	"sync/atomic"
	"testing"
	"time"

	"github.com/soheilhy/cmux"
	"google.golang.org/grpc"
)

// The proxy need not be the port the client dials. A client of the plain gRPC server at A, whose HTTPS proxy is another
// served port M, writes CONNECT at M. So a condition only on the clients of M does not make M's clients write the preface
// first. M is behind cmux, then a plain net/http server.
func TestProxyIsOtherPort(t *testing.T) {
	if a := os.Getenv("PROXYOTHER"); a != "" {
		if _, err := grpc.Dial(a, grpc.WithInsecure()); err != nil {
			t.Fatal(err)
		}
		time.Sleep(500 * time.Millisecond)
		return
	}
	host := hostIP(t)
	listen := func() net.Listener {
		l, err := net.Listen("tcp", host+":0")
		if err != nil {
			t.Fatal(err)
		}
		return l
	}
	for _, behindMux := range []bool{true, false} {
		a, m := listen(), listen()
		al := &countLis{Listener: a}
		go grpc.NewServer().Serve(al)
		var req atomic.Value
		req.Store("")
		srv := &http.Server{ErrorLog: log.New(io.Discard, "", 0), Handler: http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			req.Store(r.Method)
			w.WriteHeader(http.StatusForbidden)
		})}
		if behindMux {
			mux := cmux.New(m)
			go srv.Serve(mux.Match(cmux.HTTP1()))
			go grpc.NewServer().Serve(mux.Match(cmux.HTTP2()))
			go mux.Serve()
		} else {
			go srv.Serve(m)
		}
		out, err := runSelf("TestProxyIsOtherPort", "PROXYOTHER="+a.Addr().String(), "HTTPS_PROXY=http://"+m.Addr().String())
		if err != nil {
			t.Fatal(out)
		}
		t.Logf("M behind cmux %v: M's handler got %q; A got %d connections", behindMux, req.Load(), al.n.Load())
		if req.Load() != "CONNECT" || al.n.Load() != 0 {
			t.Error("unexpected")
		}
		a.Close()
		m.Close()
	}
}
