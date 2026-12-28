package streamctx

import (
	"context"
	"fmt"
	"testing"

	grpcprom "github.com/grpc-ecosystem/go-grpc-middleware/providers/prometheus"
	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.opentelemetry.io/contrib/instrumentation/google.golang.org/grpc/otelgrpc"
	"go.opentelemetry.io/otel/propagation"
	sdktrace "go.opentelemetry.io/otel/sdk/trace"
	oteltrace "go.opentelemetry.io/otel/trace"
	"google.golang.org/grpc"
	"google.golang.org/grpc/metadata"
)

const traceparent = "00-0123456789abcdef0123456789abcdef-0123456789abcdef-01"

// spanLinks counts ctx's links at otel's span key.
func spanLinks(ctx context.Context) int {
	n := 0
	for _, k := range chainKeys(ctx) {
		if k == "trace.traceContextKeyType" {
			n++
		}
	}
	return n
}

// TestRunCtxNoSpan: without a stats handler, nothing in grpc's server or go-grpc-prometheus's
// interceptors stores a span: the handler's context has no link at otel's span key, and
// trace.SpanFromContext gives otel's no-op span, also when the client sends a traceparent header.
// The control: with otelgrpc's stats handler the context has one, with the client's trace id.
func TestRunCtxNoSpan(t *testing.T) {
	for _, viaHTTP := range []bool{false, true} {
		for _, prom := range []bool{false, true} {
			for _, otel := range []bool{false, true} {
				t.Run(fmt.Sprintf("http=%v prom=%v otel=%v", viaHTTP, prom, otel), func(t *testing.T) {
					testRunCtxNoSpan(t, viaHTTP, prom, otel)
				})
			}
		}
	}
}

func testRunCtxNoSpan(t *testing.T, viaHTTP, prom, otel bool) {
	var opts []grpc.ServerOption
	if prom {
		m := grpcprom.NewServerMetrics()
		opts = append(opts, grpc.ChainUnaryInterceptor(m.UnaryServerInterceptor()),
			grpc.ChainStreamInterceptor(m.StreamServerInterceptor()))
	}
	if otel {
		opts = append(opts, grpc.StatsHandler(otelgrpc.NewServerHandler(
			otelgrpc.WithTracerProvider(sdktrace.NewTracerProvider()),
			otelgrpc.WithPropagators(propagation.TraceContext{}))))
	}
	calls := 0
	check := func(kind string, ctx context.Context) {
		calls++
		n, sp := spanLinks(ctx), oteltrace.SpanFromContext(ctx)
		id := sp.SpanContext().TraceID().String()
		if otel {
			if n == 0 || id != traceparent[3:35] {
				t.Errorf("%s: control: %d links, trace id %s", kind, n, id)
			}
			return
		}
		if n != 0 {
			t.Errorf("%s: %d links at otel's span key: %v", kind, n, chainKeys(ctx))
		}
		if ty := fmt.Sprintf("%T", sp); ty != "trace.noopSpan" || !sp.SpanContext().Equal(oteltrace.SpanContext{}) {
			t.Errorf("%s: SpanFromContext is a %s with %v", kind, ty, sp.SpanContext())
		}
	}
	s := grpc.NewServer(opts...)
	pb.RegisterKVServer(s, &unaryProbe{observe: func(ctx context.Context) { check("unary", ctx) }})
	s.RegisterService(&grpc.ServiceDesc{
		ServiceName: "t.S",
		HandlerType: (*any)(nil),
		Streams: []grpc.StreamDesc{{StreamName: "S", ServerStreams: true, ClientStreams: true,
			Handler: func(_ any, ss grpc.ServerStream) error { check("stream", ss.Context()); return nil }}},
	}, struct{}{})
	serve := serveTCP
	if viaHTTP {
		serve = serveHTTP
	}
	cc := serve(t, s)
	ctx := metadata.AppendToOutgoingContext(context.Background(), "traceparent", traceparent)
	if _, err := pb.NewKVClient(cc).Range(ctx, &pb.RangeRequest{Key: []byte("k")}); err != nil {
		t.Fatal(err)
	}
	cs, err := cc.NewStream(ctx, &streamDesc, "/t.S/S")
	if err != nil {
		t.Fatal(err)
	}
	if err := cs.RecvMsg(new(pb.RangeResponse)); err == nil {
		t.Fatal("the stream sent a message")
	}
	if calls != 2 {
		t.Fatalf("%d handler calls, want 2", calls)
	}
}
