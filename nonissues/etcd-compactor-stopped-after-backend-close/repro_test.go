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

package integration

import (
	"context"
	"fmt"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/stretchr/testify/require"
	"go.uber.org/zap"
	"go.uber.org/zap/zapcore"
	"go.uber.org/zap/zaptest/observer"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/server/v3/etcdserver"
	"go.etcd.io/etcd/server/v3/etcdserver/api/v3compactor"
	"go.etcd.io/etcd/tests/v3/framework/integration"
)

// TestAutoCompactorInFlightAcrossStop stops a server while its periodic auto-compactor is
// compacting every few milliseconds under a write load. EtcdServer.Cleanup closes the backend
// before it stops the compactor, and the compactor's Stop does not wait for its goroutine, so a
// compaction in flight when the server stops returns only after the backend is closed, and the
// goroutine then reads the store's revision once more before it sees the cancellation.
//
// The test counts the rounds where a Compact call returned "etcdserver: request cancelled" or
// "etcdserver: server stopped": the first comes from the compactor's own context, cancelled only
// by its Stop, the last step of Cleanup, the second from the server's done channel, closed after
// Cleanup returns, so either means the call was waiting while the backend was closed. Such a
// round is the window the suspicion is about; the test passes when no round panics or races.
func TestAutoCompactorInFlightAcrossStop(t *testing.T) {
	integration.BeforeTest(t)

	const rounds = 10
	straddled := 0
	for i := 0; i < rounds; i++ {
		if runCompactorAcrossStop(t, i) {
			straddled++
		}
	}
	t.Logf("compaction in flight across Cleanup in %d of %d rounds", straddled, rounds)
}

func runCompactorAcrossStop(t *testing.T, i int) bool {
	m := integration.MustNewMember(t, integration.MemberConfig{Name: fmt.Sprintf("cmpstop%d", i)})
	m.AutoCompactionMode = v3compactor.ModePeriodic
	// Compacts every 20ms, retried every 2ms. (Not much shorter: before Start the compactor would
	// already run, nonissues/etcd-compactor-started-before-start.md.)
	m.AutoCompactionRetention = 20 * time.Millisecond

	// The compactor logs "starting auto periodic compaction" right before it calls Compact: once
	// armed, the hook tells the test, which stops the server while that call is in flight.
	var armed atomic.Bool
	startc := make(chan struct{}, 1)
	core, logs := observer.New(zapcore.InfoLevel)
	m.Logger = zap.New(core, zap.Hooks(func(e zapcore.Entry) error {
		if armed.Load() && e.Message == "starting auto periodic compaction" {
			select {
			case startc <- struct{}{}:
			default:
			}
		}
		return nil
	}))

	srv, err := etcdserver.NewServer(m.ServerConfig)
	require.NoError(t, err)
	srv.Start()

	ctx, cancel := context.WithCancel(context.Background())
	var wg sync.WaitGroup
	for w := 0; w < 4; w++ {
		wg.Add(1)
		go func(w int) {
			defer wg.Done()
			for j := 0; ctx.Err() == nil; j++ {
				pctx, pcancel := context.WithTimeout(ctx, time.Second)
				srv.Put(pctx, &pb.PutRequest{Key: []byte(fmt.Sprintf("k%d", w)), Value: []byte(fmt.Sprint(j))})
				pcancel()
			}
		}(w)
	}

	// Let compactions happen, then stop the server as the compactor starts a compaction.
	deadline := time.Now().Add(5 * time.Second)
	for logs.FilterMessage("completed auto periodic compaction").Len() < 5 && time.Now().Before(deadline) {
		time.Sleep(time.Millisecond)
	}
	armed.Store(true)
	select {
	case <-startc:
	case <-time.After(5 * time.Second):
	}
	srv.HardStop() // returns once Cleanup has returned (s.done is closed after it)
	cancel()
	wg.Wait()
	// The compactor goroutine exits at its next select; give it the time to.
	time.Sleep(100 * time.Millisecond)

	completed := logs.FilterMessage("completed auto periodic compaction").Len()
	require.Positive(t, completed, "the compactor never compacted")
	straddled := false
	for _, e := range logs.FilterMessage("failed auto periodic compaction").All() {
		for _, f := range e.Context {
			if f.Key != "error" {
				continue
			}
			msg := fmt.Sprint(f.Interface)
			// "request cancelled": the compactor's context, cancelled only by the compactor's
			// Stop, the last step of Cleanup (after the backend's Close); "server stopped": the
			// server's done channel, closed after Cleanup returns. Either way the Compact call
			// was waiting when Cleanup closed the backend, and the goroutine then calls
			// Rev() on the store over the closed backend before it sees the cancellation.
			if strings.Contains(msg, "etcdserver: request cancelled") || strings.Contains(msg, "etcdserver: server stopped") {
				straddled = true
			}
		}
	}
	return straddled
}
