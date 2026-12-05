package authnfrozen

// Review s10a: the frozen AuthenticateResponse reply (pbAuthenticateResponse.send at 9a55a953db).
// One *AuthenticateResponse, frozen (never written after construction), is returned by the
// Authenticate handler to many concurrent RPCs while other goroutines read its fields and call
// proto.Size/proto.Marshal on it (the persistent send lets the handler and others keep reading it).
// Checks: no panic, -race clean, each client's decoded Token is the frozen one (recv), its
// unknown fields empty, and the client's message is fresh (not the server's).

import (
	"context"
	"net"
	"sync"
	"testing"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"google.golang.org/grpc"
	"google.golang.org/grpc/credentials/insecure"
	"google.golang.org/protobuf/proto"
)

type authSrv struct {
	pb.UnimplementedAuthServer
	resp *pb.AuthenticateResponse
}

func (s *authSrv) Authenticate(ctx context.Context, r *pb.AuthenticateRequest) (*pb.AuthenticateResponse, error) {
	return s.resp, nil
}

func run(t *testing.T, resp *pb.AuthenticateResponse, wantTok string, wantHdr bool) {
	lis, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	gs := grpc.NewServer()
	pb.RegisterAuthServer(gs, &authSrv{resp: resp})
	go gs.Serve(lis)
	defer gs.Stop()
	cc, err := grpc.NewClient(lis.Addr().String(), grpc.WithTransportCredentials(insecure.NewCredentials()))
	if err != nil {
		t.Fatal(err)
	}
	defer cc.Close()
	cl := pb.NewAuthClient(cc)

	stop := make(chan struct{})
	var rd sync.WaitGroup
	for i := 0; i < 4; i++ {
		rd.Add(1)
		go func() { // concurrent readers of the frozen message
			defer rd.Done()
			for {
				select {
				case <-stop:
					return
				default:
				}
				_ = resp.Token
				if h := resp.Header; h != nil {
					_ = h.Revision + int64(h.ClusterId)
				}
				_ = proto.Size(resp)
				if _, err := proto.Marshal(resp); err != nil {
					panic(err)
				}
			}
		}()
	}
	var wg sync.WaitGroup
	for i := 0; i < 32; i++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for j := 0; j < 50; j++ {
				out, err := cl.Authenticate(context.Background(), &pb.AuthenticateRequest{Name: "u", Password: "p"})
				if err != nil {
					panic(err)
				}
				if out == resp {
					panic("client got the server's object")
				}
				if out.Token != wantTok {
					panic("recv: token differs")
				}
				if len(out.ProtoReflect().GetUnknown()) != 0 {
					panic("unknown fields on the client")
				}
				if (out.Header != nil) != wantHdr {
					panic("header presence differs")
				}
				out.Token = "client-owned" // the client's message is its own
			}
		}()
	}
	wg.Wait()
	close(stop)
	rd.Wait()
}

func TestFrozenWithHeader(t *testing.T) {
	resp := &pb.AuthenticateResponse{Token: "tok.simple.123"}
	// a stale size cache from before the freeze (sized while Header was nil)
	_ = proto.Size(resp)
	resp.Header = &pb.ResponseHeader{ClusterId: 7, MemberId: 9, Revision: 1 << 40, RaftTerm: 3}
	run(t, resp, "tok.simple.123", true)
}

func TestFrozenNilHeader(t *testing.T) {
	resp := &pb.AuthenticateResponse{Token: "tok"}
	run(t, resp, "tok", false)
}

func TestFrozenStaleNestedCache(t *testing.T) {
	h := &pb.ResponseHeader{ClusterId: 1}
	resp := &pb.AuthenticateResponse{Header: h, Token: "t"}
	_ = proto.Size(resp) // caches both levels
	h.Revision = 1 << 50 // owned writes before the freeze make both caches stale
	h.MemberId = 1 << 60
	resp.Token = "a-much-longer-token-than-before"
	run(t, resp, "a-much-longer-token-than-before", true)
	// and the bytes grpc sent decode to the frozen content (checked through a direct round trip)
	b, _ := proto.Marshal(resp)
	var back pb.AuthenticateResponse
	if err := proto.Unmarshal(b, &back); err != nil || back.Header.Revision != 1<<50 || back.Token != resp.Token {
		t.Fatal("round trip")
	}
}

// Invalid UTF-8 token: the marshal fails; grpc answers Internal, the client gets an error, no panic.
func TestInvalidUTF8Token(t *testing.T) {
	resp := &pb.AuthenticateResponse{Token: "\xff\xfe"}
	lis, _ := net.Listen("tcp", "127.0.0.1:0")
	gs := grpc.NewServer()
	pb.RegisterAuthServer(gs, &authSrv{resp: resp})
	go gs.Serve(lis)
	defer gs.Stop()
	cc, _ := grpc.NewClient(lis.Addr().String(), grpc.WithTransportCredentials(insecure.NewCredentials()))
	defer cc.Close()
	out, err := pb.NewAuthClient(cc).Authenticate(context.Background(), &pb.AuthenticateRequest{})
	t.Logf("invalid UTF-8: out=%v err=%v", out, err)
	if err == nil {
		t.Fatal("expected an error")
	}
}
