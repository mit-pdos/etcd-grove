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

package e2e

import (
	"context"
	"fmt"
	"sync"
	"testing"
	"time"

	"github.com/stretchr/testify/require"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/tests/v3/framework/e2e"
)

// TestLeaseKeepAliveHangsAfterStaleEmptyEntry: a member whose apply loop lags
// behind its raft log loses the leadership and wins it back before it applies
// the empty entry of its first term. It then applies that entry and the next
// leader's empty entry while it leads, and promotes its lessor at each, with no
// demotion between them. A keep-alive of a lease that expired between the two
// promotions (its revocation refused while the apply loop lags) waits on the
// first promotion's demotion channel, which the second promotion replaces
// without closing. The keep-alive never answers, although the lease is alive
// and renewed by another client.
func TestLeaseKeepAliveHangsAfterStaleEmptyEntry(t *testing.T) {
	e2e.BeforeTest(t)
	ctx := t.Context()

	const (
		applyDelay = "5ms" // per normal entry, on member A only
		k          = 4000  // entries before A's first empty entry
		n          = 2000  // entries between A's first empty entry and B's
		m          = 6000  // entries after A's second term starts: keeps A's apply gap above 5000
		ttl        = 2
	)

	clus, err := e2e.NewEtcdProcessCluster(ctx, t,
		e2e.WithClusterSize(3),
		e2e.WithGoFailEnabled(true),
	)
	require.NoError(t, err)
	t.Cleanup(func() { require.NoError(t, clus.Stop()) })

	// Clients, one per member.
	clis := make([]*clientv3.Client, 3)
	ids := make([]uint64, 3)
	for i, p := range clus.Procs {
		clis[i] = newClient(t, p.EndpointsGRPC(), e2e.ClientConfig{})
		st, err := clis[i].Status(ctx, p.EndpointsGRPC()[0])
		require.NoError(t, err)
		ids[i] = st.Header.MemberId
	}
	status := func(i int) *clientv3.StatusResponse {
		st, err := clis[i].Status(ctx, clus.Procs[i].EndpointsGRPC()[0])
		require.NoError(t, err)
		return st
	}
	leaderIdx := func() int {
		lead := status(0).Leader
		for i := range ids {
			if ids[i] == lead {
				return i
			}
		}
		t.Fatalf("no leader")
		return -1
	}
	b := leaderIdx()
	a := (b + 1) % 3
	t.Logf("A = member %d (%x), B = member %d (%x)", a, ids[a], b, ids[b])
	moveLeader := func(from, to int) {
		_, err := clis[from].MoveLeader(ctx, ids[to])
		require.NoError(t, err)
		require.Eventually(t, func() bool { return status(a).Leader == ids[to] && status(b).Leader == ids[to] },
			10*time.Second, 10*time.Millisecond)
	}
	// puts writes count keys through member B (never through A, whose apply
	// gap makes it refuse proposals).
	puts := func(prefix string, count int) {
		var wg sync.WaitGroup
		work := make(chan int)
		for w := 0; w < 64; w++ {
			wg.Add(1)
			go func() {
				defer wg.Done()
				for i := range work {
					if _, err := clis[b].Put(ctx, fmt.Sprintf("%s/%d", prefix, i), "v"); err != nil {
						t.Error(err)
					}
				}
			}()
		}
		for i := 0; i < count; i++ {
			work <- i
		}
		close(work)
		wg.Wait()
	}

	// A's apply loop lags: every normal entry takes applyDelay.
	require.NoError(t, clus.Procs[a].Failpoints().SetupHTTP(ctx, "beforeApplyOneEntryNormal", fmt.Sprintf(`sleep("%s")`, applyDelay)))
	start := time.Now()
	puts("k", k)
	t.Logf("%v: %d entries before A's first term", time.Since(start), k)

	lresp, err := clis[b].Grant(ctx, ttl)
	require.NoError(t, err)
	leaseID := lresp.ID

	moveLeader(b, a) // A's first term: its empty entry e1, not yet applied by A
	e1 := status(a).RaftIndex
	t.Logf("%v: A leads, e1 at index <= %d, A applied %d", time.Since(start), e1, status(a).RaftAppliedIndex)
	puts("n", n)
	moveLeader(a, b) // A demoted; B's term: its empty entry e2
	e2 := status(b).RaftIndex
	moveLeader(b, a) // A leads again, before applying e1
	t.Logf("%v: A leads again, e2 at index <= %d, A applied %d", time.Since(start), e2, status(a).RaftAppliedIndex)
	puts("m", m)
	stA := status(a)
	t.Logf("%v: A applied %d, A's raft index %d", time.Since(start), stA.RaftAppliedIndex, stA.RaftIndex)
	require.Less(t, stA.RaftAppliedIndex, e1, "A applied its first empty entry before it led again: setup too slow, raise k")

	// P1: A applies e1 while it leads (first promotion; the lease expires ttl+1s later).
	require.Eventually(t, func() bool { return status(a).RaftAppliedIndex >= e1 }, 120*time.Second, 10*time.Millisecond)
	p1 := time.Now()
	t.Logf("%v: P1, A applied e1", time.Since(start))
	time.Sleep(time.Duration(ttl)*time.Second + 1500*time.Millisecond)
	stA = status(a)
	require.Less(t, stA.RaftAppliedIndex, e2, "A applied e2 before the lease expired: raise n")
	require.Greater(t, stA.RaftIndex, stA.RaftAppliedIndex+5000, "A's apply gap too small: its lessor's revocation may be accepted")

	// The keep-alive, on a stream to A.
	kctx, kcancel := context.WithCancel(ctx)
	defer kcancel()
	stream, err := pb.NewLeaseClient(clis[a].ActiveConnection()).LeaseKeepAlive(kctx)
	require.NoError(t, err)
	require.NoError(t, stream.Send(&pb.LeaseKeepAliveRequest{ID: int64(leaseID)}))
	type result struct {
		resp *pb.LeaseKeepAliveResponse
		err  error
	}
	done := make(chan result, 1)
	go func() {
		resp, err := stream.Recv()
		done <- result{resp, err}
	}()
	t.Logf("%v: keep-alive sent to A, %v after P1", time.Since(start), time.Since(p1))
	select {
	case r := <-done:
		t.Fatalf("keep-alive answered before the second promotion (%v, %v): the lease had not expired on A, retune", r.resp, r.err)
	case <-time.After(500 * time.Millisecond):
	}

	// P2: A applies e2 while it leads (second promotion, no demotion since P1).
	require.Eventually(t, func() bool { return status(a).RaftAppliedIndex >= e2 }, 120*time.Second, 10*time.Millisecond)
	p2 := time.Now()
	t.Logf("%v: P2, A applied e2", time.Since(start))

	// Another client keeps the lease alive through A.
	other := newClient(t, clus.Procs[a].EndpointsGRPC(), e2e.ClientConfig{})
	kach, err := other.KeepAlive(ctx, leaseID)
	require.NoError(t, err)
	go func() {
		for range kach {
		}
	}()

	select {
	case r := <-done:
		// Expected: an error the client retries on (the lessor answers "not
		// primary" and the server forwards the renewal), within the request
		// timeout of the second promotion.
		t.Logf("keep-alive answered %v after the second promotion: %v, %v", time.Since(p2), r.resp, r.err)
	case <-time.After(30 * time.Second):
		ttlResp, err := other.TimeToLive(ctx, leaseID)
		require.NoError(t, err)
		t.Fatalf("keep-alive to A still unanswered 30s after A's second promotion, while the lease is alive (TTL %d)", ttlResp.TTL)
	}
}
