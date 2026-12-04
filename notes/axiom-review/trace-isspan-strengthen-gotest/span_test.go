package r23spantest

import (
	"context"
	"math"
	"strings"
	"sync"
	"testing"

	"go.opentelemetry.io/contrib/instrumentation/google.golang.org/grpc/otelgrpc"
	"go.opentelemetry.io/otel"
	"go.opentelemetry.io/otel/attribute"
	"go.opentelemetry.io/otel/codes"
	"go.opentelemetry.io/otel/propagation"
	sdktrace "go.opentelemetry.io/otel/sdk/trace"
	"go.opentelemetry.io/otel/trace"
	"go.opentelemetry.io/otel/trace/noop"
	"google.golang.org/grpc/stats"
	"google.golang.org/grpc/status"
	grpccodes "google.golang.org/grpc/codes"
	"net"
)

// kvSets: nil, empty, zero KeyValue, invalid values, all kinds, nested, dupes, many, non-UTF8.
func kvSets() [][]attribute.KeyValue {
	nested := attribute.SliceValue(attribute.StringValue("a"))
	for i := 0; i < 200; i++ { // deeper than the depth limit 64
		nested = attribute.SliceValue(nested, attribute.MapValue(attribute.String("k", strings.Repeat("x", 50))))
	}
	many := make([]attribute.KeyValue, 0, 1000)
	for i := 0; i < 1000; i++ {
		many = append(many, attribute.Int("k"+strings.Repeat("y", i%7), i))
	}
	bad := string([]byte{0xff, 0xfe, 0xe2, 0x82})
	return [][]attribute.KeyValue{
		nil,
		{},
		{{}},
		{{Key: "k"}},                       // invalid value
		{{Key: "", Value: attribute.IntValue(1)}}, // empty key: invalid
		{attribute.Bool("b", true), attribute.Int("i", 1), attribute.Int64("i64", math.MinInt64),
			attribute.Float64("f", math.NaN()), attribute.String("s", strings.Repeat("z", 100000)),
			attribute.BoolSlice("bs", nil), attribute.IntSlice("is", []int{1, 2}),
			attribute.Int64Slice("i64s", nil), attribute.Float64Slice("fs", []float64{math.Inf(1)}),
			attribute.StringSlice("ss", []string{bad, strings.Repeat("q", 1000), "", "a", "b", "c", "d"}),
			attribute.ByteSlice("by", []byte(bad+strings.Repeat("w", 300))),
			attribute.Slice("sl"), attribute.Map("m"),
			attribute.Slice("sl2", attribute.Value{}, attribute.StringValue(bad), nested),
			attribute.Map("m2", attribute.KeyValue{}, attribute.String("a", "1"), attribute.String("a", "2")),
			attribute.Key(bad).String(bad)},
		{attribute.String("dup", "1"), attribute.String("dup", "2"), attribute.String("dup", "3")},
		{attribute.KeyValue{Key: "nested", Value: nested}},
		many,
	}
}

var codeSet = []codes.Code{codes.Unset, codes.Error, codes.Ok, 3, 4, 255, math.MaxUint32}
var descSet = []string{"", "desc", string([]byte{0xff, 0x00}), strings.Repeat("d", 1 << 16)}

func exercise(t *testing.T, name string, sp trace.Span) {
	t.Helper()
	defer func() {
		if r := recover(); r != nil {
			t.Fatalf("%s (%T): panic: %v", name, sp, r)
		}
	}()
	for round := 0; round < 2; round++ {
		_ = sp.IsRecording()
		for _, kv := range kvSets() {
			sp.SetAttributes(kv...)
		}
		for _, c := range codeSet {
			for _, d := range descSet {
				sp.SetStatus(c, d)
			}
		}
		// concurrent calls
		var wg sync.WaitGroup
		for g := 0; g < 8; g++ {
			wg.Add(1)
			go func(g int) {
				defer wg.Done()
				defer func() {
					if r := recover(); r != nil {
						t.Errorf("%s (%T): goroutine panic: %v", name, sp, r)
					}
				}()
				for i := 0; i < 50; i++ {
					_ = sp.IsRecording()
					sp.SetAttributes(attribute.Int("g", g), attribute.String("i", "v"))
					sp.SetStatus(codes.Code(uint32(i%4)), "x")
					if g == 7 && i == 25 {
						sp.End()
					}
				}
			}(g)
		}
		wg.Wait()
		sp.End() // after End: second round exercises the ended span
	}
	t.Logf("%s: %T ok", name, sp)
}

type exp struct{}

func (exp) ExportSpans(context.Context, []sdktrace.ReadOnlySpan) error { return nil }
func (exp) Shutdown(context.Context) error                            { return nil }

func remoteCtx() context.Context {
	sc := trace.NewSpanContext(trace.SpanContextConfig{
		TraceID: trace.TraceID{1}, SpanID: trace.SpanID{2}, TraceFlags: trace.FlagsSampled, Remote: true})
	return trace.ContextWithRemoteSpanContext(context.Background(), sc)
}

func sdkProviders() map[string]*sdktrace.TracerProvider {
	return map[string]*sdktrace.TracerProvider{
		"sdk-always": sdktrace.NewTracerProvider(sdktrace.WithSampler(sdktrace.AlwaysSample()), sdktrace.WithSyncer(exp{})),
		"sdk-never":  sdktrace.NewTracerProvider(sdktrace.WithSampler(sdktrace.NeverSample())),
		"sdk-etcd":   sdktrace.NewTracerProvider(sdktrace.WithBatcher(exp{}), sdktrace.WithSampler(sdktrace.ParentBased(sdktrace.TraceIDRatioBased(1.0)))),
		"sdk-limit0": sdktrace.NewTracerProvider(sdktrace.WithSampler(sdktrace.AlwaysSample()), sdktrace.WithRawSpanLimits(sdktrace.SpanLimits{AttributeCountLimit: 0, AttributeValueLengthLimit: 0, AttributeValueDepthLimit: 0})),
		"sdk-limit1": sdktrace.NewTracerProvider(sdktrace.WithSampler(sdktrace.AlwaysSample()), sdktrace.WithRawSpanLimits(sdktrace.SpanLimits{AttributeCountLimit: 1, AttributeValueLengthLimit: 1, AttributeValueDepthLimit: 1})),
		"sdk-limit3": sdktrace.NewTracerProvider(sdktrace.WithSampler(sdktrace.AlwaysSample()), sdktrace.WithRawSpanLimits(sdktrace.SpanLimits{AttributeCountLimit: 3, AttributeValueLengthLimit: 3, AttributeValueDepthLimit: -1, EventCountLimit: -1, LinkCountLimit: -1, AttributePerEventCountLimit: -1, AttributePerLinkCountLimit: -1})),
		"sdk-neg":    sdktrace.NewTracerProvider(sdktrace.WithSampler(sdktrace.AlwaysSample()), sdktrace.WithRawSpanLimits(sdktrace.SpanLimits{AttributeCountLimit: -1, AttributeValueLengthLimit: -1, AttributeValueDepthLimit: -1})),
	}
}

func TestSpans(t *testing.T) {
	bg := context.Background()
	exercise(t, "trace.SpanFromContext(bg) noopSpan", trace.SpanFromContext(bg))
	exercise(t, "trace.SpanFromContext(remote) nonRecordingSpan", trace.SpanFromContext(remoteCtx()))
	_, s := noop.NewTracerProvider().Tracer("").Start(bg, "x")
	exercise(t, "noop.Tracer bg", s)
	_, s = noop.NewTracerProvider().Tracer("").Start(remoteCtx(), "x")
	exercise(t, "noop.Tracer remote", s)
	_, s = trace.NewNoopTracerProvider().Tracer("").Start(remoteCtx(), "x")
	exercise(t, "trace.noopTracer remote", s)
	_, s = otel.GetTracerProvider().Tracer("").Start(remoteCtx(), "x")
	exercise(t, "global (no delegate)", s)
	for n, tp := range sdkProviders() {
		for _, ctx := range []context.Context{bg, remoteCtx()} {
			c2, s := tp.Tracer("t").Start(ctx, "x")
			exercise(t, n, s)
			_, s2 := tp.Tracer("t").Start(c2, "child")
			exercise(t, n+" child", s2)
			// the noop tracer (traceutil's) given an SDK span's context
			_, s3 := noop.NewTracerProvider().Tracer("").Start(c2, "x")
			exercise(t, n+" via noop tracer", s3)
		}
	}
}

// The otelgrpc server handler with etcd's options, driving HandleRPC with every server event,
// including End with errors, and the span stored by TagRPC.
func TestHandler(t *testing.T) {
	for n, tp := range sdkProviders() {
		for _, opts := range [][]otelgrpc.Option{nil, {
			otelgrpc.WithPropagators(propagation.NewCompositeTextMapPropagator(propagation.TraceContext{}, propagation.Baggage{})),
			otelgrpc.WithTracerProvider(tp)}} {
			h := otelgrpc.NewServerHandler(opts...)
			ctx := h.TagConn(context.Background(), &stats.ConnTagInfo{})
			for _, meth := range []string{"/etcdserverpb.KV/Range", "", "noslash", "/a/b/c"} {
				c := h.TagRPC(ctx, &stats.RPCTagInfo{FullMethodName: meth})
				exercise(t, n+" TagRPC span "+meth, trace.SpanFromContext(c))
				c = h.TagRPC(ctx, &stats.RPCTagInfo{FullMethodName: meth})
				evs := []stats.RPCStats{&stats.Begin{}, &stats.InHeader{LocalAddr: &net.TCPAddr{IP: net.IPv4(1, 2, 3, 4), Port: 1}},
					&stats.InHeader{}, &stats.InPayload{}, &stats.OutHeader{}, &stats.OutPayload{}, &stats.OutTrailer{},
					&stats.End{Error: status.Error(grpccodes.Code(99), "e")}, &stats.End{}, &stats.End{Error: status.Error(grpccodes.Internal, "x")}}
				for _, ev := range evs {
					h.HandleRPC(c, ev)
				}
			}
		}
	}
	t.Log("handler ok")
}
