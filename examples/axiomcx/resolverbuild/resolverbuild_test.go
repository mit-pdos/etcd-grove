package resolverbuild

import (
	"context"
	"errors"
	"reflect"
	"testing"

	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/credentials/insecure"
	"google.golang.org/grpc/resolver"
	"google.golang.org/grpc/status"
	"google.golang.org/protobuf/types/known/wrapperspb"
)

// The evidence for grpcResolverAt's Build returning no error (Proof/google_golang_org/grpc/InvDial.lean;
// notes/axiom-review/resolver-build-error.md), against grpc-go v1.84.0:
//
//	cd examples && go test ./axiomcx/resolverbuild/

// TestMain_ runs the counterexample: Main panics.
func TestMain_(t *testing.T) {
	defer func() {
		if r := recover(); r != "no handler exists" {
			t.Fatalf("Main: recovered %v, want its panic", r)
		}
	}()
	Main()
	t.Fatal("Main returned")
}

// own is an error of the program's with a GRPCStatus method, not a *status.Error.
type own struct{ d string }

func (o own) Error() string              { return o.d }
func (o own) GRPCStatus() *status.Status { return status.New(codes.PermissionDenied, o.d) }

type builder struct{ err error }

func (builder) Scheme() string { return "evil" }
func (b builder) Build(resolver.Target, resolver.ClientConn, resolver.BuildOptions) (resolver.Resolver, error) {
	return nil, b.err
}

// TestBuildError: the call's error is Build's: its text with no prefix, code Unavailable, or, for an
// error with a status, the error itself (so neither the description nor the dynamic type is grpc's).
// The same of a stream, and with and without grpc's proxy-aware wrapper of the builder.
func TestBuildError(t *testing.T) {
	st := status.Error(codes.PermissionDenied, Desc)
	for _, c := range []struct {
		build error
		code  codes.Code
		same  bool // the call returns Build's error itself
	}{
		{errors.New(Desc), codes.Unavailable, false},
		{st, codes.PermissionDenied, true},
		{own{Desc}, codes.PermissionDenied, true},
	} {
		for _, noProxy := range []bool{false, true} {
			opts := []grpc.DialOption{grpc.WithTransportCredentials(insecure.NewCredentials()),
				grpc.WithResolvers(builder{c.build})}
			if noProxy {
				opts = append(opts, grpc.WithNoProxy())
			}
			cc, err := grpc.NewClient("evil://h/x", opts...)
			if err != nil {
				t.Fatal(err)
			}
			check := func(what string, err error) {
				t.Helper()
				s := status.Convert(err)
				if err == nil || s.Message() != Desc || s.Code() != c.code {
					t.Errorf("%s, Build error %T: %v, want code %v and description %q", what, c.build, err, c.code, Desc)
				}
				if c.same && reflect.TypeOf(err) != reflect.TypeOf(c.build) {
					t.Errorf("%s, Build error %T: error of type %T", what, c.build, err)
				}
			}
			ctx := context.Background()
			check("Invoke", cc.Invoke(ctx, "/s.S/M", wrapperspb.String("x"), new(wrapperspb.StringValue)))
			_, err = cc.NewStream(ctx, &grpc.StreamDesc{ServerStreams: true, ClientStreams: true}, "/s.S/M")
			check("NewStream", err)
			cc.Close()
		}
	}
}
