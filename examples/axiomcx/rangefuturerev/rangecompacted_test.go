//go:build rangefuturerev

// The compacted half (K8-5; notes/axiom-review/k8s-rangeerr-packet.md, section 7): the proposed
// view arm says a Range failing with ErrGRPCCompacted ("etcdserver: mvcc: required revision has
// been compacted") had a read at a state whose revision is above the revision asked (form C1:
// o.rev < crev <= σ.rev, strict; review finding 3, packet section 7.9), and (the
// target form, D2) that the revision asked was positive: a Range at revision 0 (the current one)
// never fails as compacted, linearizable or serializable, whatever compaction races it.
//
// Refutations it looks for:
//   - ErrCompacted on a Range at revision 0 (k8s's Get/List without a revision, and the
//     serializable control);
//   - ErrCompacted on a k8s Get at a revision ask, after which the cluster's revision (a
//     linearizable read issued after the error returned) is still at or below ask: the cluster
//     was at or below ask during the whole request, so no read at a state above ask exists.
//
// Run as rangefuturerev_test.go says (copy both files); RFR_STRESS_SECONDS sets the length.
package rangefuturerev

import (
	"context"
	"errors"
	"fmt"
	"math/rand"
	"os"
	"strconv"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"go.etcd.io/etcd/api/v3/v3rpc/rpctypes"
	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/client/v3/kubernetes"
	"go.etcd.io/etcd/tests/v3/framework/integration"
)

func isCompacted(err error) bool { return errors.Is(err, rpctypes.ErrCompacted) }

// A writer; a compactor compacting at the latest committed revision every few milliseconds; readers
// on every member at revision 0 (k8s linearizable Get/List, serializable controls) and just above
// the committed revision (racing the writer and the compactor); a nemesis partitioning followers and
// restarting members (a restart restores compactMainRev from the backend).
func TestCompactedStress(t *testing.T) {
	integration.BeforeTest(t)
	clus := integration.NewCluster(t, &integration.ClusterConfig{Size: 3})
	defer clus.Terminate(t)
	clus.WaitLeader(t)
	secs := 60
	if s, err := strconv.Atoi(os.Getenv("RFR_STRESS_SECONDS")); err == nil {
		secs = s
	}
	ctx, cancel := context.WithTimeout(t.Context(), time.Duration(secs)*time.Second)
	defer cancel()

	var eps []string
	for _, m := range clus.Members {
		eps = append(eps, m.GRPCURL)
	}
	writer := newKube(t, eps)
	var committed atomic.Int64
	bump := func(r int64) {
		for {
			old := committed.Load()
			if r <= old || committed.CompareAndSwap(old, r) {
				return
			}
		}
	}
	var wg sync.WaitGroup

	wg.Add(1)
	go func() { // the writer
		defer wg.Done()
		for i := 0; ctx.Err() == nil; i++ {
			c, cc := context.WithTimeout(ctx, 2*time.Second)
			r, err := writer.Put(c, fmt.Sprintf("/k/%d", i%50), strconv.Itoa(i))
			cc()
			if err == nil {
				bump(r.Header.Revision)
			}
		}
	}()

	var compactions, compactErrs atomic.Int64
	wg.Add(1)
	go func() { // the compactor: at the head
		defer wg.Done()
		comp := newKube(t, eps)
		rnd := rand.New(rand.NewSource(3))
		for ctx.Err() == nil {
			if lo := committed.Load(); lo > 2 {
				c, cc := context.WithTimeout(ctx, 2*time.Second)
				if _, err := comp.Compact(c, lo); err == nil {
					compactions.Add(1)
				} else {
					compactErrs.Add(1)
				}
				cc()
			}
			time.Sleep(time.Duration(1+rnd.Intn(4)) * time.Millisecond)
		}
	}()

	var zeroLin, zeroSer, near, past counts
	var nearRefuted atomic.Int64
	reader := func(kc *kubernetes.Client, seed int64) {
		defer wg.Done()
		rnd := rand.New(rand.NewSource(seed))
		for ctx.Err() == nil {
			lo := committed.Load()
			if lo == 0 {
				time.Sleep(10 * time.Millisecond)
				continue
			}
			c, cc := context.WithTimeout(ctx, 2*time.Second)
			var err error
			switch rnd.Intn(5) {
			case 0: // k8s Get at revision 0
				_, err = kc.Kubernetes.Get(c, fmt.Sprintf("/k/%d", rnd.Intn(50)), kubernetes.GetOptions{})
				tally(&zeroLin, err)
				if isCompacted(err) {
					t.Errorf("REFUTED (positivity): k8s Get at revision 0 failed with ErrCompacted")
				}
			case 1: // k8s List at revision 0
				_, err = kc.Kubernetes.List(c, "/k/", kubernetes.ListOptions{Limit: 5})
				tally(&zeroLin, err)
				if isCompacted(err) {
					t.Errorf("REFUTED (positivity): k8s List at revision 0 failed with ErrCompacted")
				}
			case 2: // serializable at revision 0 (k8s never sends it; the arm covers it too)
				_, err = kc.KV.Get(c, "/k/1", clientv3.WithSerializable())
				tally(&zeroSer, err)
				if isCompacted(err) {
					t.Errorf("REFUTED (positivity): serializable Get at revision 0 failed with ErrCompacted")
				}
			case 3: // just above the committed revision: racing the writer and the compactor
				ask := lo + 1 + rnd.Int63n(3)
				_, err = kc.Kubernetes.Get(c, "/k/1", kubernetes.GetOptions{Revision: ask})
				tally(&near, err)
				if isCompacted(err) {
					c2, cc2 := context.WithTimeout(ctx, 5*time.Second)
					r, err2 := writer.KV.Get(c2, "/k/1") // linearizable, after the error returned
					cc2()
					if err2 == nil && r.Header.Revision <= ask { // C1 is strict: o.rev < σ.rev
						nearRefuted.Add(1)
						t.Errorf("REFUTED (o.rev < σ.rev): ErrCompacted at revision %d while the cluster's revision after it was %d", ask, r.Header.Revision)
					}
				}
			case 4: // positive control: a committed revision, likely compacted
				_, err = kc.Kubernetes.Get(c, "/k/1", kubernetes.GetOptions{Revision: lo - rnd.Int63n(3)})
				tally(&past, err)
			}
			cc()
		}
	}
	for i, m := range clus.Members {
		for j := 0; j < 2; j++ {
			wg.Add(1)
			go reader(newKube(t, []string{m.GRPCURL}), int64(100+10*i+j))
		}
	}
	wg.Add(1)
	go reader(newKube(t, eps), 199)

	var partitions, restarts int
	rnd := rand.New(rand.NewSource(11))
	for ctx.Err() == nil {
		switch rnd.Intn(2) {
		case 0:
			lead := clus.WaitLeader(t)
			f := (lead + 1 + rnd.Intn(2)) % 3
			var others []*integration.Member
			for i, m := range clus.Members {
				if i != f {
					others = append(others, m)
				}
			}
			clus.Members[f].InjectPartition(t, others...)
			time.Sleep(time.Duration(200+rnd.Intn(800)) * time.Millisecond)
			clus.Members[f].RecoverPartition(t, others...)
			partitions++
		case 1:
			lead := clus.WaitLeader(t)
			i := lead
			if rnd.Intn(2) == 0 {
				i = (lead + 1) % 3
			}
			clus.Members[i].Stop(t)
			time.Sleep(time.Duration(200+rnd.Intn(800)) * time.Millisecond)
			if err := clus.Members[i].Restart(t); err != nil {
				t.Fatalf("restart: %v", err)
			}
			restarts++
		}
		time.Sleep(time.Duration(100+rnd.Intn(400)) * time.Millisecond)
	}
	wg.Wait()
	t.Logf("RFC stress %ds: final committed revision %d; %d compactions (%d refused); nemesis: %d partitions, %d restarts",
		secs, committed.Load(), compactions.Load(), compactErrs.Load(), partitions, restarts)
	t.Logf("RFC k8s Get/List at revision 0 (linearizable): %s", &zeroLin)
	t.Logf("RFC serializable Get at revision 0: %s", &zeroSer)
	t.Logf("RFC k8s Get just above the committed revision: %s; refuted %d", &near, nearRefuted.Load())
	t.Logf("RFC positive control (k8s Get at a committed revision): %s", &past)
	if past.compacted.Load() == 0 {
		t.Errorf("positive control: no compacted error seen")
	}
}
