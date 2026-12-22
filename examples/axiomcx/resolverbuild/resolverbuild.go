// Package resolverbuild is the counterexample to grpc.ClientConn.Invoke's axiom as it stood until
// 2026-12-22 (notes/axiom-review/resolver-build-error.md): grpcResolverAt let a resolver's Build
// return any error, and Invoke's axiom said that an error whose description is one of handlerDescs
// is the method's handler's. grpc-go v1.84.0 fails the RPC with Build's error as it is: Main panics,
// with no server at all.
package resolverbuild

import (
	"context"
	"errors"

	"google.golang.org/grpc"
	"google.golang.org/grpc/credentials/insecure"
	"google.golang.org/grpc/resolver"
	"google.golang.org/grpc/status"
	"google.golang.org/protobuf/types/known/wrapperspb"
)

// Desc is a description of handlerDescs (go_etcd_io.etcd.cache.v3.compactedDesc).
const Desc = "etcdserver: mvcc: required revision has been compacted"

// Failing is a resolver builder whose Build fails.
type Failing struct{}

// Scheme is Failing's.
func (*Failing) Scheme() string { return "evil" }

// Build fails with Desc.
func (*Failing) Build(resolver.Target, resolver.ClientConn, resolver.BuildOptions) (resolver.Resolver, error) {
	return nil, errors.New(Desc)
}

// Main panics if a call that reached no server fails with a handler's description.
func Main() {
	cc, err := grpc.NewClient("evil://h/x", grpc.WithTransportCredentials(insecure.NewCredentials()),
		grpc.WithResolvers(&Failing{}))
	if err != nil {
		return
	}
	in := wrapperspb.String("x")
	out := new(wrapperspb.StringValue)
	err = cc.Invoke(context.Background(), "/s.S/M", in, out)
	if err != nil && status.Convert(err).Message() == Desc {
		panic("no handler exists")
	}
}
