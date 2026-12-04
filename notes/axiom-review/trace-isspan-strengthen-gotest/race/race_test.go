package race

import (
	"testing"
	"time"
	"context"

	"go.opentelemetry.io/otel/attribute"
	sdktrace "go.opentelemetry.io/otel/sdk/trace"
)

// A recording SDK span (provider with a value length limit) given a kv slice another goroutine
// writes concurrently: the Lean triple of SetAttributes asks no ownership of kv's elements.
func TestTornKV(t *testing.T) {
	tp := sdktrace.NewTracerProvider(sdktrace.WithSampler(sdktrace.AlwaysSample()),
		sdktrace.WithRawSpanLimits(sdktrace.SpanLimits{AttributeCountLimit: -1, AttributeValueLengthLimit: 1,
			AttributeValueDepthLimit: -1, EventCountLimit: -1, LinkCountLimit: -1,
			AttributePerEventCountLimit: -1, AttributePerLinkCountLimit: -1}))
	a := attribute.StringSlice("k", []string{"aa", "bb", "cc", "dd", "ee"})
	b := attribute.Int64Slice("k", []int64{0x10000, 1 << 40, 0x10000, 1 << 40, 0x10000})
	kv := []attribute.KeyValue{a}
	stop := make(chan struct{})
	go func() {
		for {
			select {
			case <-stop:
				return
			default:
			}
			kv[0] = b
			kv[0] = a
		}
	}()
	deadline := time.Now().Add(60 * time.Second)
	n := 0
	for time.Now().Before(deadline) {
		_, sp := tp.Tracer("t").Start(context.Background(), "x")
		for i := 0; i < 1000; i++ {
			sp.SetAttributes(kv...)
		}
		sp.End()
		n++
	}
	close(stop)
	t.Logf("no crash after %d spans x 1000 SetAttributes", n)
}
