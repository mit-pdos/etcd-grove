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

//go:build !cluster_proxy

package e2e

import (
	"context"
	"fmt"
	"sync"
	"testing"
	"time"

	"github.com/stretchr/testify/require"

	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/tests/v3/framework/e2e"
)

// TestLeaseRevokedByStaleLeaderAfterRenewal: a leader that stalls (here,
// SIGSTOP) past its leases' TTL resumes, still believes it is the leader, finds
// the leases expired on its own clock and proposes their revocation. Meanwhile
// a new leader was elected and the client kept the leases alive through it. The
// revocations are forwarded to the new leader and commit, so the keys of leases
// the client renewed a second ago disappear long before the TTL it was granted.
//
// The client never talks to the stalled member. Every renewal it relies on was
// acknowledged by the current leader, and it checks only that a key is still
// there before sendTime + TTL*(1-margin), sendTime read before the renewal was
// sent.
func TestLeaseRevokedByStaleLeaderAfterRenewal(t *testing.T) {
	const (
		ttl = 5 // seconds
		// More leases than maxPendingRevokes (16, server/etcdserver/server.go):
		// a revocation the old leader appends to its own log while it still
		// believes it leads is lost, but it holds one of the 16 slots until it
		// times out, and the ones after it are proposed as a follower and
		// forwarded. In the runs recorded, all were forwarded at once.
		nLeases = 40
		freeze  = 8 * time.Second // longer than ttl
		after   = 15 * time.Second
		margin  = 0.001
	)

	e2e.BeforeTest(t)
	ctx := t.Context()

	epc, err := e2e.NewEtcdProcessCluster(ctx, t, e2e.WithClusterSize(3))
	require.NoError(t, err)
	defer func() { require.NoError(t, epc.Close()) }()

	lead := epc.WaitLeader(t)
	var others []string
	for i, p := range epc.Procs {
		if i != lead {
			others = append(others, p.EndpointsGRPC()...)
		}
	}
	cli := newClient(t, others, e2e.ClientConfig{})

	var mu sync.Mutex
	deadline := make(map[clientv3.LeaseID]time.Time)
	keyOf := make(map[clientv3.LeaseID]string)
	ttlDur := func(sec int64) time.Duration {
		return time.Duration(float64(sec) * (1 - margin) * float64(time.Second))
	}
	extend := func(id clientv3.LeaseID, d time.Time) {
		mu.Lock()
		defer mu.Unlock()
		if d.After(deadline[id]) {
			deadline[id] = d
		}
	}

	t.Logf("granting %d leases of TTL %ds, one key each", nLeases, ttl)
	for i := 0; i < nLeases; i++ {
		t0 := time.Now()
		g, gerr := cli.Grant(ctx, ttl)
		require.NoError(t, gerr)
		extend(g.ID, t0.Add(ttlDur(g.TTL)))
		k := fmt.Sprintf("lt/%d", i)
		_, err = cli.Put(ctx, k, "v", clientv3.WithLease(g.ID))
		require.NoError(t, err)
		mu.Lock()
		keyOf[g.ID] = k
		mu.Unlock()
	}

	stop := make(chan struct{})
	var wg sync.WaitGroup

	// Renew every lease every second, through the members other than the
	// old leader.
	wg.Add(1)
	go func() {
		defer wg.Done()
		for {
			var rw sync.WaitGroup
			mu.Lock()
			ids := make([]clientv3.LeaseID, 0, len(keyOf))
			for id := range keyOf {
				ids = append(ids, id)
			}
			mu.Unlock()
			for _, id := range ids {
				rw.Add(1)
				go func(id clientv3.LeaseID) {
					defer rw.Done()
					t0 := time.Now()
					cctx, cancel := context.WithTimeout(ctx, 2*time.Second)
					defer cancel()
					resp, kerr := cli.KeepAliveOnce(cctx, id)
					if kerr == nil && resp.TTL > 0 {
						extend(id, t0.Add(ttlDur(resp.TTL)))
					}
				}(id)
			}
			rw.Wait()
			select {
			case <-stop:
				return
			case <-time.After(time.Second):
			}
		}
	}()

	// Check every key against its lease's deadline.
	type violation struct {
		key      string
		seenGone time.Time
		deadline time.Time
	}
	var violations []violation
	wg.Add(1)
	go func() {
		defer wg.Done()
		reported := make(map[string]bool)
		for {
			select {
			case <-stop:
				return
			case <-time.After(100 * time.Millisecond):
			}
			cctx, cancel := context.WithTimeout(ctx, time.Second)
			resp, gerr := cli.Get(cctx, "lt/", clientv3.WithPrefix())
			cancel()
			now := time.Now()
			if gerr != nil {
				continue
			}
			present := make(map[string]bool)
			for _, kv := range resp.Kvs {
				present[string(kv.Key)] = true
			}
			mu.Lock()
			for id, k := range keyOf {
				if !present[k] && now.Before(deadline[id]) && !reported[k] {
					reported[k] = true
					violations = append(violations, violation{k, now, deadline[id]})
				}
			}
			mu.Unlock()
		}
	}()

	time.Sleep(2 * time.Second)
	t.Logf("SIGSTOP the leader %s for %v", epc.Procs[lead].Config().Name, freeze)
	require.NoError(t, epc.Procs[lead].Pause())
	time.Sleep(freeze)
	t.Logf("SIGCONT %s", epc.Procs[lead].Config().Name)
	require.NoError(t, epc.Procs[lead].Resume())
	time.Sleep(after)
	close(stop)
	wg.Wait()

	for _, v := range violations {
		t.Errorf("key %s seen gone at %s, %v before its lease's deadline %s",
			v.key, v.seenGone.Format(time.StampMilli), v.deadline.Sub(v.seenGone), v.deadline.Format(time.StampMilli))
	}
	if len(violations) > 0 {
		t.Fatalf("%d of %d keys were deleted before their leases' deadlines", len(violations), nLeases)
	}
}
