//go:build !grpcnotrace

/*
 *
 * Copyright 2024 gRPC authors.
 *
 * Licensed under the Apache License, Version 2.0 (the "License");
 * you may not use this file except in compliance with the License.
 * You may obtain a copy of the License at
 *
 *     http://www.apache.org/licenses/LICENSE-2.0
 *
 * Unless required by applicable law or agreed to in writing, software
 * distributed under the License is distributed on an "AS IS" BASIS,
 * WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
 * See the License for the specific language governing permissions and
 * limitations under the License.
 *
 */

package grpc

import (
	"context"
)

// MODEL: grpc-go's trace_withtrace.go imports golang.org/x/net/trace and its three functions
// return x/net/trace's Trace, context and EventLog. The model does not import it: its functions
// are not modelled (stuck). EnableTracing is false for good (the model never sets it, nor does a program
// here: grpc's package fact grpcInit states it), grpc-go calls the three only under EnableTracing,
// and the model calls none of them. The import's only other effect was x/net/trace's own init,
// which registers the HTTP handlers /debug/requests and /debug/events on http.DefaultServeMux: the
// model does not register them, and the claim covers only programs that do not rely on those
// handlers (models/README.md, "The grpc model").

func newTrace(family, title string) traceLog {
	stuck() // MODEL: not modelled (stuck): tracing (EnableTracing)
	return nil
}

func newTraceContext(ctx context.Context, tr traceLog) context.Context {
	stuck() // MODEL: not modelled (stuck): tracing (EnableTracing)
	return ctx
}

func newTraceEventLog(family, title string) traceEventLog {
	stuck() // MODEL: not modelled (stuck): tracing (EnableTracing)
	return nil
}
