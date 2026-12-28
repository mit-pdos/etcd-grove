// Package tracerctx checks premise fixes 8's addition to traceutil.Tracer.Start's trusted spec
// (decided by etcd-grove-81, 2026-11-11): the context Start returns keeps context.libCtxOk
// (Proof/context/LibKeys.lean), libCtxOk ctx -* libCtxOk ctx'. For every tracer etcd can install
// at the pin (the noop tracer, tracing off, and the otel SDK tracer as etcd's server builds it,
// as examples/sweeprepairs/tracer), Start's context answers Value at grpc's keys (mdIncomingKey,
// mdOutgoingKey, peerKey) as its argument does, and at otel's currentSpanKey either its argument's
// value or a span of one of otel's types.
package tracerctx

import (
	"context"
	"errors"
	"net"
	"reflect"
	"strconv"
	"strings"
	"testing"

	"go.etcd.io/etcd/pkg/v3/traceutil"
	tracesdk "go.opentelemetry.io/otel/sdk/trace"
	"go.opentelemetry.io/otel/sdk/trace/tracetest"
	"go.opentelemetry.io/otel/trace"
	"go.opentelemetry.io/otel/trace/noop"
	"google.golang.org/grpc/metadata"
	"google.golang.org/grpc/peer"
)

// etcdSampler is etcd's determineSampler (server/embed/config_tracing.go).
func etcdSampler(samplingRate int) tracesdk.Sampler {
	if samplingRate == 0 {
		return tracesdk.NeverSample()
	}
	return tracesdk.TraceIDRatioBased(float64(samplingRate) / 1000000)
}

type tracerCase struct {
	name string
	tp   trace.TracerProvider
}

func tracers() []tracerCase {
	cs := []tracerCase{{"noop (tracing off)", noop.NewTracerProvider()}}
	for _, rate := range []int{0, 1, 500000, 1000000} {
		tp := tracesdk.NewTracerProvider(
			tracesdk.WithSyncer(tracetest.NewInMemoryExporter()),
			tracesdk.WithSampler(tracesdk.ParentBased(etcdSampler(rate))),
		)
		cs = append(cs, tracerCase{"sdk ParentBased rate " + strconv.Itoa(rate), tp})
	}
	return cs
}

// keyRecorder records the keys a library asks its Value for (the libraries' keys are unexported).
type keyRecorder struct {
	context.Context
	keys []any
}

func (r *keyRecorder) Value(k any) any { r.keys = append(r.keys, k); return r.Context.Value(k) }

func captureKey(t *testing.T, read func(context.Context)) any {
	r := &keyRecorder{Context: context.Background()}
	read(r)
	if len(r.keys) == 0 {
		t.Fatal("the library asked no key")
	}
	return r.keys[0]
}

// same: the identical value (a map, grpc's MD, by its identity).
func same(a, b any) bool {
	if a == nil || b == nil {
		return a == nil && b == nil
	}
	va, vb := reflect.ValueOf(a), reflect.ValueOf(b)
	if va.Type() != vb.Type() {
		return false
	}
	if va.Kind() == reflect.Map {
		return va.UnsafePointer() == vb.UnsafePointer()
	}
	if !va.Comparable() { // grpc's rawMD (a struct of slices)
		return reflect.DeepEqual(a, b)
	}
	return a == b
}

// otelType: v's dynamic type is declared in one of otel's packages.
func otelType(v any) bool {
	ty := reflect.TypeOf(v)
	for ty.Kind() == reflect.Pointer {
		ty = ty.Elem()
	}
	return strings.HasPrefix(ty.PkgPath(), "go.opentelemetry.io/otel")
}

func TestStartKeepsLibCtx(t *testing.T) {
	inKey := captureKey(t, func(c context.Context) { metadata.FromIncomingContext(c) })
	outKey := captureKey(t, func(c context.Context) { metadata.FromOutgoingContext(c) })
	peerKey := captureKey(t, func(c context.Context) { peer.FromContext(c) })
	spanKey := captureKey(t, func(c context.Context) { trace.SpanFromContext(c) })
	grpcKeys := map[string]any{"mdIncomingKey": inKey, "mdOutgoingKey": outKey, "peerKey": peerKey}

	runs := 0
	for _, tc := range tracers() {
		traceutil.Init(tc.tp)
		bg := context.Background()
		withMD := metadata.NewIncomingContext(bg, metadata.Pairs("token", "t"))
		withMD = metadata.NewOutgoingContext(withMD, metadata.Pairs("k", "v"))
		withMD = peer.NewContext(withMD, &peer.Peer{Addr: &net.TCPAddr{IP: net.IPv4(127, 0, 0, 1), Port: 1}})
		spanCtx, _ := traceutil.Tracer.Start(withMD, "parent")
		cctx, cancel := context.WithCancel(spanCtx)
		defer cancel()
		parents := map[string]context.Context{
			"Background":                 bg,
			"grpc values":                withMD,
			"grpc values, span context":  spanCtx,
			"WithCancel of span context": cctx,
			"StartTimeKey over span":     context.WithValue(spanCtx, traceutil.StartTimeKey{}, 1),
		}
		for pname, ctx := range parents {
			for i := 0; i < 20; i++ {
				ctx2, span := traceutil.Tracer.Start(ctx, "put")
				for kname, k := range grpcKeys {
					if got, want := ctx2.Value(k), ctx.Value(k); !same(got, want) {
						t.Fatalf("%s, parent %s: Value(%s) is %v, the argument's %v", tc.name, pname, kname, got, want)
					}
				}
				got, want := ctx2.Value(spanKey), ctx.Value(spanKey)
				if !same(got, want) {
					if got == nil || !otelType(got) {
						t.Fatalf("%s, parent %s: Value(currentSpanKey) is %T, neither the argument's nor otel's", tc.name, pname, got)
					}
					if _, ok := got.(trace.Span); !ok || !same(got, span) {
						t.Fatalf("%s, parent %s: Value(currentSpanKey) is not the span Start returned", tc.name, pname)
					}
				}
				span.End()
				runs++
			}
		}
	}
	t.Logf("%d Start calls over %d tracers: grpc's keys passed through, the span key the argument's or otel's span", runs, len(tracers()))
}

// TestNoopStartLink (2026-12-28; v3rpc.ctxCauseOk's clause of traceutil.Tracer.Start.implOk): the
// context the no-op tracer's Start returns is its argument itself, or one *context.valueCtx over it
// whose key is otel's currentSpanKey. In the source (otel/trace v1.47.0): noop/noop.go:60 (`return
// ctx, span`) and noop/noop.go:70 (`return trace.ContextWithSpan(ctx, span), span`), with
// trace/context.go:14 (`return context.WithValue(parent, currentSpanKey, span)`); the only other
// use of ctx is trace/context.go:43 (`ctx.Value(currentSpanKey)`, in SpanFromContext, noop.go:55). So
// its Deadline, Done and Err are the argument's, and Cause of it is the argument's, before and after
// the argument is cancelled, also when it is etcd's kind of wrapper, whose Err() returns an error of
// its own.
func TestNoopStartLink(t *testing.T) {
	spanKey := captureKey(t, func(c context.Context) { trace.SpanFromContext(c) })
	traceutil.Init(noop.NewTracerProvider())
	sc := trace.NewSpanContext(trace.SpanContextConfig{TraceID: trace.TraceID{1}, SpanID: trace.SpanID{1}})
	sdkCtx, sdkSpan := tracesdk.NewTracerProvider().Tracer("t").Start(context.Background(), "sdk")
	defer sdkSpan.End()
	own := errors.New("the wrapper's own error")
	parents := map[string]struct {
		ctx  context.Context
		same bool // Start returns ctx itself
	}{
		"no span":                         {context.Background(), false},
		"span context, not recording":     {trace.ContextWithRemoteSpanContext(context.Background(), sc), true},
		"span context, recording":         {sdkCtx, false},
		"no-op span without span context": {trace.ContextWithSpan(context.Background(), noop.Span{}), false},
	}
	for name, p := range parents {
		for _, wrapped := range []bool{false, true} {
			inner, cancel := context.WithCancel(p.ctx)
			ctx, wantErr := inner, context.Canceled
			if wrapped {
				ctx, wantErr = &ownErr{inner, own}, own
			}
			got, _ := traceutil.Tracer.Start(ctx, "op")
			if p.same {
				if got != ctx {
					t.Errorf("%s: Start returned %T, not its argument", name, got)
				}
			} else {
				v := reflect.ValueOf(got)
				if ty := v.Type().String(); ty != "*context.valueCtx" {
					t.Fatalf("%s: Start returned a %s", name, ty)
				}
				if parent := unexported(v.Elem().FieldByName("Context")); parent != any(ctx) {
					t.Errorf("%s: the link's parent is %T, not Start's argument", name, parent)
				}
				if key := unexported(v.Elem().FieldByName("key")); key != spanKey {
					t.Errorf("%s: the link's key is %T, not otel's", name, key)
				}
			}
			if context.Cause(got) != nil || got.Err() != nil || got.Done() != ctx.Done() {
				t.Errorf("%s: Cause %v, Err %v before the cancel", name, context.Cause(got), got.Err())
			}
			cancel()
			if got.Err() != wantErr || context.Cause(got) != context.Canceled || context.Cause(ctx) != context.Canceled {
				t.Errorf("%s, wrapped=%v: Err %v, Cause %v after the cancel", name, wrapped, got.Err(), context.Cause(got))
			}
		}
	}
}

// ownErr is a context whose Err(), once it is done, is its own error (as etcd's cancellableContext).
type ownErr struct {
	context.Context
	err error
}

func (c *ownErr) Err() error {
	if c.Context.Err() == nil {
		return nil
	}
	return c.err
}

// unexported reads a field, exported or not, of an addressable struct value.
func unexported(f reflect.Value) any {
	return reflect.NewAt(f.Type(), f.Addr().UnsafePointer()).Elem().Interface()
}
