// Copyright 2026 The etcd Authors
//
// Licensed under the Apache License, Version 2.0 (the "License");
// you may not use this file except in compliance with the License.
// You may obtain a copy of the License at
//
//     http://www.apache.org/licenses/LICENSE-2.0
//
// Unless required by applicable law or agreed to in writing, software
// distributed under the License is distributed on an "AS IS" BASIS,
// WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
// See the License for the specific language governing permissions and
// limitations under the License.

package clientv3

import (
	"context"
	"testing"

	"google.golang.org/grpc/codes"
	"google.golang.org/grpc/status"
)

// A stream whose close reports the cancellation Close itself caused (its errc
// holds a gRPC Canceled error, which ContextError turns into context.Canceled)
// must not make Close fail: "Consider context.Canceled as a successful close".
func TestWatcherCloseIgnoresCanceledStream(t *testing.T) {
	ctx, cancel := context.WithCancel(context.Background())
	wgs := &watchGRPCStream{
		ctx:    ctx,
		cancel: cancel,
		donec:  make(chan struct{}),
		errc:   make(chan error, 1),
	}
	close(wgs.donec)
	wgs.errc <- status.Error(codes.Canceled, "context canceled")
	w := &watcher{streams: map[string]*watchGRPCStream{"": wgs}}
	if err := w.Close(); err != nil {
		t.Fatalf("Close() = %v, want nil (a canceled stream is a successful close)", err)
	}
}
