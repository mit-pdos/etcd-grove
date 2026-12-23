package grpcdifftest_test

import (
	"context"
	"errors"
	"testing"
	"time"

	"google.golang.org/grpc"
	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/credentials/insecure"
	"google.golang.org/grpc/resolver"
	"google.golang.org/grpc/status"
	"google.golang.org/protobuf/types/known/wrapperspb"

	"models.lab/internal/grpcdifftest/svc"
)

// errResolver is a resolver builder that runs report on the connection, then fails with err, if any.
type errResolver struct {
	report func(cc resolver.ClientConn)
	err    error
}

func (errResolver) Scheme() string { return "errtest" }
func (b errResolver) Build(_ resolver.Target, cc resolver.ClientConn, _ resolver.BuildOptions) (resolver.Resolver, error) {
	if b.report != nil {
		b.report(cc)
	}
	if b.err != nil {
		return nil, b.err
	}
	return b, nil
}
func (errResolver) ResolveNow(resolver.ResolveNowOptions) {}
func (errResolver) Close()                                {}

// ownStatus is a program's error with a GRPCStatus method, not a *status.Error.
type ownStatus struct {
	c codes.Code
	d string
}

func (o ownStatus) Error() string              { return "text of " + o.d }
func (o ownStatus) GRPCStatus() *status.Status { return status.New(o.c, o.d) }

// TestResolverErrors: the error of an RPC on a connection whose resolver gave no address. Before the
// resolver's first state grpc-go has no balancer, and the RPC fails with the resolver's error itself: a
// failed Build's or ReportError's text has no prefix, and a status error ends even a wait-for-ready
// RPC (gRFC A54's restricted codes rewritten). Once a state was reported the error is a balancer's,
// with one (pick_first's "name resolver error: ").
//
// Each case makes a wait-for-ready RPC, which ends with its context if grpc-go's picker does not end
// it, then a fail-fast one (the first RPC has let the balancer settle), by Invoke and then by NewStream.
func TestResolverErrors(t *testing.T) {
	zero := func(cc resolver.ClientConn) { cc.UpdateState(resolver.State{}) }
	zeroNotNil := func(cc resolver.ClientConn) {
		cc.UpdateState(resolver.State{Addresses: []resolver.Address{}, Endpoints: []resolver.Endpoint{}})
	}
	newAddress := func(cc resolver.ClientConn) { cc.NewAddress(nil) }
	newAddressNotNil := func(cc resolver.ClientConn) { cc.NewAddress([]resolver.Address{}) }
	zeroRR := func(cc resolver.ClientConn) {
		cc.UpdateState(resolver.State{ServiceConfig: cc.ParseServiceConfig(`{"loadBalancingPolicy": "round_robin"}`)})
	}
	report := func(err error) func(resolver.ClientConn) {
		return func(cc resolver.ClientConn) { cc.ReportError(err) }
	}
	seq := func(fs ...func(resolver.ClientConn)) func(resolver.ClientConn) {
		return func(cc resolver.ClientConn) {
			for _, f := range fs {
				f(cc)
			}
		}
	}
	plain := errors.New("evil")
	st := status.Error(codes.PermissionDenied, "evil")
	own := ownStatus{codes.PermissionDenied, "evil"}
	ownOK := ownStatus{codes.OK, "evil"} // an error whose GRPCStatus says OK
	const (
		zeroDesc    = "name resolver error: produced zero addresses"
		noChildren  = "no children to pick from"
		illegal     = "received picker error with illegal status: "
		unavailable = codes.Unavailable
	)
	for _, c := range []struct {
		name string
		r    errResolver
		same error // the RPC's error is this one itself, whether it waits or not
		code codes.Code
		desc string
		mdl  string // the model's desc, if not desc (models/README.md)
	}{
		{name: "Build", r: errResolver{err: plain}, code: unavailable, desc: "evil"},
		{name: "Build, status", r: errResolver{err: st}, same: st},
		{name: "Build, own status", r: errResolver{err: own}, same: own},
		{name: "Build, own OK status", r: errResolver{err: ownOK}, same: ownOK},
		{name: "ReportError, own OK status", r: errResolver{report: report(ownOK)}, same: ownOK},
		{name: "Build, restricted status", r: errResolver{err: status.Error(codes.NotFound, "evil")},
			code: codes.Internal, desc: illegal + "rpc error: code = NotFound desc = evil"},
		{name: "Build, own restricted status", r: errResolver{err: ownStatus{codes.NotFound, "evil"}},
			code: codes.Internal, desc: illegal + "text of evil"},
		{name: "ReportError", r: errResolver{report: report(plain)}, code: unavailable, desc: "evil"},
		{name: "ReportError, status", r: errResolver{report: report(st)}, same: st},
		{name: "zero addresses", r: errResolver{report: zero}, code: unavailable, desc: zeroDesc},
		{name: "zero addresses, not nil", r: errResolver{report: zeroNotNil}, code: unavailable, desc: zeroDesc},
		{name: "NewAddress of none", r: errResolver{report: newAddress}, code: unavailable, desc: zeroDesc},
		{name: "NewAddress of none, not nil", r: errResolver{report: newAddressNotNil}, code: unavailable, desc: zeroDesc},
		{name: "NewAddress of none, ReportError", r: errResolver{report: seq(newAddress, report(plain))},
			code: unavailable, desc: "name resolver error: evil"},
		{name: "zero, ReportError", r: errResolver{report: seq(zero, report(plain))},
			code: unavailable, desc: "name resolver error: evil"},
		{name: "zero, ReportError, status", r: errResolver{report: seq(zero, report(st))},
			code: unavailable, desc: "name resolver error: rpc error: code = PermissionDenied desc = evil"},
		{name: "ReportError, zero", r: errResolver{report: seq(report(plain), zero)}, code: unavailable, desc: zeroDesc},
		{name: "zero, Build", r: errResolver{report: zero, err: plain}, code: unavailable, desc: "name resolver error: evil"},
		{name: "round_robin: zero", r: errResolver{report: zeroRR}, code: unavailable, desc: noChildren, mdl: zeroDesc},
		{name: "round_robin: zero, Build", r: errResolver{report: zeroRR, err: plain}, code: unavailable,
			desc: noChildren, mdl: "name resolver error: evil"},
	} {
		t.Run(c.name, func(t *testing.T) {
			if model && c.mdl != "" {
				c.desc = c.mdl
			}
			cc, err := grpc.NewClient("errtest:///x", grpc.WithResolvers(c.r),
				grpc.WithTransportCredentials(insecure.NewCredentials()))
			if err != nil {
				t.Fatal(err)
			}
			defer cc.Close()
			invoke := func(ctx context.Context, wait bool) error {
				return cc.Invoke(ctx, "/s.S/M", wrapperspb.String("x"), new(wrapperspb.StringValue), grpc.WaitForReady(wait))
			}
			newStream := func(ctx context.Context, wait bool) error {
				_, err := cc.NewStream(ctx, &grpc.StreamDesc{StreamName: "B", ClientStreams: true, ServerStreams: true},
					"/s.S/B", grpc.WaitForReady(wait))
				return err
			}
			for i, call := range []func(context.Context, bool) error{invoke, invoke, newStream, newStream} {
				wait := i%2 == 0
				ctx, cancel := context.WithTimeout(context.Background(), 300*time.Millisecond)
				err := call(ctx, wait)
				cancel()
				code, desc := c.code, c.desc
				if wait && code == unavailable {
					code, desc = codes.DeadlineExceeded, "latest balancer error: "+desc
				}
				if c.same != nil {
					if err != c.same {
						t.Errorf("call %d (wait %v): %T %v, want %v itself", i, wait, err, err, c.same)
					}
				} else if s := status.Convert(err); err == nil || s.Code() != code || s.Message() != desc {
					t.Errorf("call %d (wait %v): %v, want code %v and description %q", i, wait, err, code, desc)
				}
			}
		})
	}
}

// TestResolverErrorCodes: a failed Build's status error of every code, for a call that waits and one
// that does not: the call's error is that error, but for the codes gRFC A54 forbids a picker, which
// become Internal.
func TestResolverErrorCodes(t *testing.T) {
	restricted := map[codes.Code]bool{codes.InvalidArgument: true, codes.NotFound: true, codes.AlreadyExists: true,
		codes.FailedPrecondition: true, codes.Aborted: true, codes.OutOfRange: true, codes.DataLoss: true}
	for c := codes.Canceled; c <= codes.Unauthenticated; c++ {
		t.Run(c.String(), func(t *testing.T) {
			berr := status.Error(c, "evil")
			cc, err := grpc.NewClient("errtest:///x", grpc.WithResolvers(errResolver{err: berr}),
				grpc.WithTransportCredentials(insecure.NewCredentials()))
			if err != nil {
				t.Fatal(err)
			}
			defer cc.Close()
			for _, wait := range []bool{true, false} {
				err := cc.Invoke(ctx5(t), "/s.S/M", wrapperspb.String("x"), new(wrapperspb.StringValue), grpc.WaitForReady(wait))
				if !restricted[c] {
					if err != berr {
						t.Errorf("wait %v: %v, want %v itself", wait, err, berr)
					}
				} else if s := status.Convert(err); s.Code() != codes.Internal ||
					s.Message() != "received picker error with illegal status: "+berr.Error() {
					t.Errorf("wait %v: %v", wait, err)
				}
			}
		})
	}
}

// TestResolverErrorCanceled: a wait-for-ready call canceled while the resolver's error stands says so,
// with code Canceled (TestResolverErrors has the deadline's).
func TestResolverErrorCanceled(t *testing.T) {
	cc, err := grpc.NewClient("errtest:///x", grpc.WithResolvers(errResolver{err: errors.New("evil")}),
		grpc.WithTransportCredentials(insecure.NewCredentials()))
	if err != nil {
		t.Fatal(err)
	}
	defer cc.Close()
	ctx, cancel := context.WithCancel(ctx5(t))
	defer cancel()
	time.AfterFunc(200*time.Millisecond, cancel)
	err = cc.Invoke(ctx, "/s.S/M", wrapperspb.String("x"), new(wrapperspb.StringValue), grpc.WaitForReady(true))
	if s := status.Convert(err); s.Code() != codes.Canceled || s.Message() != "latest balancer error: evil" {
		t.Fatal(err)
	}
}

// TestResolverErrorThenAddress: a wait-for-ready call that met the resolver's error succeeds once the
// resolver reports an address.
func TestResolverErrorThenAddress(t *testing.T) {
	_, addr := serve(t)
	ccs := make(chan resolver.ClientConn, 1)
	r := errResolver{report: func(cc resolver.ClientConn) { cc.ReportError(errors.New("evil")); ccs <- cc }}
	_, c := dialOpts(t, "errtest:///x", grpc.WithResolvers(r))
	done := make(chan error, 1)
	go func() {
		_, err := c.Unary(ctx5(t), svc.M(fresh()+" echo"), grpc.WaitForReady(true))
		done <- err
	}()
	rcc := <-ccs
	time.Sleep(100 * time.Millisecond)
	select {
	case err := <-done:
		t.Fatalf("returned before the resolver's address: %v", err)
	default:
	}
	rcc.UpdateState(resolver.State{Addresses: []resolver.Address{{Addr: addr}}})
	if err := <-done; err != nil {
		t.Fatal(err)
	}
}
