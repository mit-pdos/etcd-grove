package newstream

import (
	"bytes"
	"context"
	"fmt"
	"io"
	"net"
	"sync/atomic"
	"testing"
	"time"

	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/keepalive"
	"google.golang.org/grpc/status"
	"google.golang.org/protobuf/types/known/wrapperspb"
)

// pingProxy forwards one connection to addr, counting the client's keepalive pings (PING frames that are no
// acknowledgement and whose payload is zero: the bandwidth estimator's is not). Once cut, it forwards nothing.
type pingProxy struct {
	pings atomic.Int32
	cut   atomic.Bool
}

func (p *pingProxy) start(t *testing.T, addr string) string {
	lis, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { lis.Close() })
	go func() {
		c, err := lis.Accept()
		if err != nil {
			return
		}
		s, err := net.Dial("tcp", addr)
		if err != nil {
			return
		}
		t.Cleanup(func() { c.Close(); s.Close() })
		go func() { // server to client
			b := make([]byte, 4096)
			for {
				n, err := s.Read(b)
				if err != nil {
					c.Close()
					return
				}
				if !p.cut.Load() {
					c.Write(b[:n])
				}
			}
		}()
		pre := make([]byte, 24) // the client preface
		io.ReadFull(c, pre)
		s.Write(pre)
		for h := make([]byte, 9); ; {
			if _, err := io.ReadFull(c, h); err != nil {
				s.Close()
				return
			}
			b := make([]byte, int(h[0])<<16|int(h[1])<<8|int(h[2]))
			io.ReadFull(c, b)
			if h[3] == 6 && h[4]&1 == 0 && bytes.Equal(b, make([]byte, 8)) {
				p.pings.Add(1)
			}
			if !p.cut.Load() {
				s.Write(append(bytes.Clone(h), b...))
			}
		}
	}()
	return lis.Addr().String()
}

// TestKeepalivePings: a stream open while the client sends keepalive pings, every 10s (grpc's least interval).
func TestKeepalivePings(t *testing.T) {
	if testing.Short() {
		t.Skip("takes a minute")
	}
	for _, x := range []struct {
		name string
		so   []grpc.ServerOption
		idle time.Duration // between the first message and the second
		cut  bool
		code codes.Code
	}{
		{"allowed", []grpc.ServerOption{grpc.KeepaliveEnforcementPolicy(keepalive.EnforcementPolicy{MinTime: time.Second})}, 35 * time.Second, false, codes.OK},
		{"tooMany", nil, 60 * time.Second, false, codes.Unavailable},
		{"dead", nil, 60 * time.Second, true, codes.Unavailable},
	} {
		if model && x.name != "allowed" { // the model has no pings
			continue
		}
		t.Run(x.name, func(t *testing.T) {
			t.Parallel()
			_, a := start(t, bidi, func(_ any, ss grpc.ServerStream) error {
				for i := range 2 {
					if err := ss.SendMsg(wrapperspb.String(fmt.Sprint(i))); err != nil {
						return err
					}
					if i == 0 {
						select {
						case <-time.After(x.idle):
						case <-ss.Context().Done():
							return ss.Context().Err()
						}
					}
				}
				return nil
			}, x.so...)
			p := new(pingProxy)
			if !model { // the model's connections do not speak HTTP/2
				a = p.start(t, a)
			}
			c := dial(t, a, grpc.WithKeepaliveParams(keepalive.ClientParameters{Time: 10 * time.Second, Timeout: time.Second}))
			cs, err := c.NewStream(context.Background(), &bidi, "/S/B")
			if err != nil {
				t.Fatal(err)
			}
			m, began := new(wrapperspb.StringValue), time.Now()
			if err := cs.RecvMsg(m); err != nil || m.Value != "0" {
				t.Fatalf("first: %q, %v", m.Value, err)
			}
			p.cut.Store(x.cut)
			err = cs.RecvMsg(m)
			took := time.Since(began).Round(time.Second)
			if err == nil {
				if m.Value != "1" {
					t.Errorf("second: %q", m.Value)
				}
				if err = cs.RecvMsg(m); err != io.EOF {
					t.Errorf("the end: %v", err)
				}
				err = nil
			} else {
				shape(t, err)
			}
			fmt.Printf("keepalive %s: %d pings, %v after %v\n", x.name, p.pings.Load(), err, took)
			if status.Code(err) != x.code {
				t.Errorf("%v, want %v", err, x.code)
			}
			if !model && p.pings.Load() == 0 {
				t.Error("no ping")
			}
		})
	}
}
