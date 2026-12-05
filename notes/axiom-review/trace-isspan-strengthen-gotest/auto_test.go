package r23spantest

import (
	"context"
	"testing"

	autosdk "go.opentelemetry.io/auto/sdk"
	"go.opentelemetry.io/otel/trace"
)

func TestAutoSDK(t *testing.T) {
	_, s := autosdk.TracerProvider().Tracer("").Start(context.Background(), "x")
	exercise(t, "auto/sdk bg", s)
	_, s = autosdk.TracerProvider().Tracer("").Start(remoteCtx(), "x", trace.WithAttributes(kvSets()[5]...))
	exercise(t, "auto/sdk remote", s)
}
