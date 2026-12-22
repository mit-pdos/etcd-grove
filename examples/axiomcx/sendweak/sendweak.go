// Package sendweak: an Auth server whose AuthEnable handler returns its reply while a goroutine it
// started keeps writing it, so that grpc's codec reads the reply during the writes: the server
// panics. It attacks grpc.Server.Serve's axiom at the registered reply pbAuthEnableResponse, whose
// `send` is only "not nil": notes/axiom-review/send-weak.md.
package sendweak

import (
	"context"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
)

// Server is an Auth server with AuthEnable alone.
type Server struct {
	pb.UnimplementedAuthServer
}

// Whole overwrites the whole reply with the zero one, forever (what the generated Reset does, but
// Reset then restores the message's hidden type information, which grpc's codec needs).
func Whole(resp *pb.AuthEnableResponse) {
	for {
		*resp = pb.AuthEnableResponse{}
	}
}

// AuthEnable returns a fresh reply that Whole keeps writing.
func (s *Server) AuthEnable(ctx context.Context, r *pb.AuthEnableRequest) (*pb.AuthEnableResponse, error) {
	resp := &pb.AuthEnableResponse{}
	go Whole(resp)
	return resp, nil
}
