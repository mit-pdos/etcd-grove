//go:build rangefuturerev

// Package rangefuturerev tries to refute, against a real 3-member etcd cluster at etc/goose.py's
// etcd pin, the strengthened error case of the view's Range registration proposed in
// notes/axiom-review/k8s-rangeerr-packet.md: a linearizable Range that fails with
// ErrGRPCFutureRev ("etcdserver: mvcc: required revision is a future revision") had a
// linearization point at which the cluster's revision was below the revision asked.
//
// The refutation it looks for: a future-revision error on a request whose revision `ask` was
// already committed before the request started (a Put that returned revision >= ask before the
// request was sent). Then the cluster's revision is >= ask at every point of the request's
// window, and no linearization point below `ask` exists.
//
// It drives the clients k8s uses (go.etcd.io/etcd/client/v3/kubernetes: Get and List, both
// linearizable) on every member, with a follower partitioned and healed, members stopped and
// restarted (the leader among them), and compactions, all concurrent with a writer. As the
// control it sends the same requests serializable (k8s never does), where a lagging member
// does answer with the error at a committed revision.
//
// Not compiled in the examples module (its go.mod lacks the integration framework's
// dependencies): run it in a checkout of the etcd fork at etc/goose.py's etcd revision, as a
// package of etcd's tests module:
//
//	export PATH=$PATH:/usr/local/go/bin GOTOOLCHAIN=go1.27.3 TMPDIR=<scratch>
//	(clone https://github.com/upamanyus/etcd into $TMPDIR/etcd, check out 18ab647b02772b34e5fd61b3f3c9417bfffab059)
//	mkdir $TMPDIR/etcd/tests/integration/rangefuturerev
//	cp rangefuturerev_test.go $TMPDIR/etcd/tests/integration/rangefuturerev/
//	cd $TMPDIR/etcd/tests && go test -tags rangefuturerev ./integration/rangefuturerev -count=1 -v
//
// RFR_STRESS_SECONDS sets the stress test's length (default 60).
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

	"go.uber.org/zap"

	"go.etcd.io/etcd/api/v3/v3rpc/rpctypes"
	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/client/v3/kubernetes"
	"go.etcd.io/etcd/tests/v3/framework/integration"
)

func newKube(t *testing.T, eps []string) *kubernetes.Client {
	c, err := integration.NewClient(t, clientv3.Config{Endpoints: eps, Logger: zap.NewNop(), DialTimeout: 5 * time.Second})
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { c.Close() })
	kc := &kubernetes.Client{Client: c}
	kc.Kubernetes = kc
	return kc
}

func isFuture(err error) bool { return errors.Is(err, rpctypes.ErrFutureRev) }

// A partitioned follower: k8s's linearizable Get/List at a committed revision it has not applied
// wait (and time out), never answer ErrFutureRev; the same request serializable does.
func TestLaggingFollower(t *testing.T) {
	integration.BeforeTest(t)
	clus := integration.NewCluster(t, &integration.ClusterConfig{Size: 3})
	defer clus.Terminate(t)
	lead := clus.WaitLeader(t)
	f := (lead + 1) % 3
	g := (lead + 2) % 3
	ctx := t.Context()

	kLead := newKube(t, []string{clus.Members[lead].GRPCURL})
	kF := newKube(t, []string{clus.Members[f].GRPCURL})
	if _, err := kLead.Put(ctx, "/k/a", "0"); err != nil {
		t.Fatal(err)
	}
	time.Sleep(500 * time.Millisecond) // f applies it
	clus.Members[f].InjectPartition(t, clus.Members[lead], clus.Members[g])
	var ask int64
	for i := 0; i < 20; i++ {
		r, err := kLead.Put(ctx, "/k/a", strconv.Itoa(i))
		if err != nil {
			t.Fatal(err)
		}
		ask = r.Header.Revision
	}
	t.Logf("RFR committed revision %d before the reads (follower %d partitioned)", ask, f)

	// Serializable (k8s never sends it): the lagging member answers the error at a committed revision.
	_, serr := kF.KV.Get(ctx, "/k/a", clientv3.WithRev(ask), clientv3.WithSerializable())
	t.Logf("RFR serializable Get rev %d on the lagging follower: %v (future: %v)", ask, serr, isFuture(serr))
	if !isFuture(serr) {
		t.Errorf("control: expected the serializable read to fail with the future-revision error")
	}

	// k8s's Get and List (linearizable).
	for _, op := range []string{"Get", "List"} {
		c, cancel := context.WithTimeout(ctx, 3*time.Second)
		var err error
		if op == "Get" {
			_, err = kF.Kubernetes.Get(c, "/k/a", kubernetes.GetOptions{Revision: ask})
		} else {
			_, err = kF.Kubernetes.List(c, "/k/", kubernetes.ListOptions{Revision: ask})
		}
		cancel()
		t.Logf("RFR k8s %s rev %d on the lagging follower: %v (future: %v)", op, ask, err, isFuture(err))
		if isFuture(err) {
			t.Errorf("REFUTED: linearizable %s at committed revision %d failed with ErrFutureRev", op, ask)
		}
	}

	clus.Members[f].RecoverPartition(t, clus.Members[lead], clus.Members[g])
	c, cancel := context.WithTimeout(ctx, 10*time.Second)
	defer cancel()
	r, err := kF.Kubernetes.Get(c, "/k/a", kubernetes.GetOptions{Revision: ask})
	t.Logf("RFR after healing: k8s Get rev %d: resp rev %d, err %v", ask, r.Revision, err)
	if err != nil {
		t.Errorf("after healing: %v", err)
	}
}

type counts struct {
	ok, future, compacted, other atomic.Int64
}

func (c *counts) String() string {
	return fmt.Sprintf("ok %d, future %d, compacted %d, other errors %d",
		c.ok.Load(), c.future.Load(), c.compacted.Load(), c.other.Load())
}

// Concurrent: a writer, readers on every member asking committed revisions (k8s's linearizable
// Get and List, and serializable controls) and far-future ones (the error's positive control),
// and a nemesis partitioning followers, restarting members (the leader too) and compacting.
func TestStress(t *testing.T) {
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
	var committed atomic.Int64 // a revision some Put returned (committed before it is read)
	var wg sync.WaitGroup

	wg.Add(1)
	go func() {
		defer wg.Done()
		for i := 0; ctx.Err() == nil; i++ {
			c, cc := context.WithTimeout(ctx, 2*time.Second)
			r, err := writer.Put(c, fmt.Sprintf("/k/%d", i%50), strconv.Itoa(i))
			cc()
			if err == nil {
				for {
					old := committed.Load()
					if r.Header.Revision <= old || committed.CompareAndSwap(old, r.Header.Revision) {
						break
					}
				}
			}
		}
	}()

	var lin, ser, far counts
	var violations atomic.Int64
	reader := func(kc *kubernetes.Client, seed int64) {
		defer wg.Done()
		rnd := rand.New(rand.NewSource(seed))
		for ctx.Err() == nil {
			lo := committed.Load()
			if lo == 0 {
				time.Sleep(10 * time.Millisecond)
				continue
			}
			ask := lo - rnd.Int63n(3)
			if ask < 1 {
				ask = 1
			}
			c, cc := context.WithTimeout(ctx, 2*time.Second)
			var err error
			var hdr int64
			switch rnd.Intn(4) {
			case 0:
				var r kubernetes.GetResponse
				r, err = kc.Kubernetes.Get(c, fmt.Sprintf("/k/%d", rnd.Intn(50)), kubernetes.GetOptions{Revision: ask})
				hdr = r.Revision
			case 1:
				var r kubernetes.ListResponse
				r, err = kc.Kubernetes.List(c, "/k/", kubernetes.ListOptions{Revision: ask, Limit: 5})
				hdr = r.Revision
			case 2: // control: serializable, k8s never sends it
				_, err = kc.KV.Get(c, "/k/1", clientv3.WithRev(ask), clientv3.WithSerializable())
				tally(&ser, err)
				cc()
				continue
			case 3: // positive control: a revision far ahead
				_, err = kc.Kubernetes.Get(c, "/k/1", kubernetes.GetOptions{Revision: lo + 1_000_000})
				tally(&far, err)
				cc()
				continue
			}
			cc()
			tally(&lin, err)
			if isFuture(err) {
				violations.Add(1)
				t.Errorf("REFUTED: linearizable read at revision %d (committed before the request) failed with ErrFutureRev", ask)
			}
			if err == nil && hdr < ask {
				t.Errorf("linearizable read at revision %d answered with header revision %d", ask, hdr)
			}
		}
	}
	for i, m := range clus.Members {
		for j := 0; j < 2; j++ {
			wg.Add(1)
			go reader(newKube(t, []string{m.GRPCURL}), int64(10*i+j))
		}
	}
	wg.Add(1)
	go reader(newKube(t, eps), 99)

	// The nemesis.
	var partitions, restarts, compactions int
	rnd := rand.New(rand.NewSource(7))
	for ctx.Err() == nil {
		switch rnd.Intn(3) {
		case 0: // partition a follower, heal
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
		case 1: // stop and restart a member, the leader half the time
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
		case 2: // compact behind the committed revision
			if lo := committed.Load(); lo > 20 {
				c, cc := context.WithTimeout(ctx, 2*time.Second)
				if _, err := writer.Compact(c, lo-int64(rnd.Intn(20))); err == nil {
					compactions++
				}
				cc()
			}
		}
		time.Sleep(time.Duration(100+rnd.Intn(400)) * time.Millisecond)
	}
	wg.Wait()
	t.Logf("RFR stress %ds: final committed revision %d; nemesis: %d partitions, %d restarts, %d compactions",
		secs, committed.Load(), partitions, restarts, compactions)
	t.Logf("RFR k8s Get/List (linearizable) at committed revisions: %s; violations %d", &lin, violations.Load())
	t.Logf("RFR serializable control at committed revisions: %s", &ser)
	t.Logf("RFR positive control (k8s Get far ahead): %s", &far)
	if far.future.Load() == 0 {
		t.Errorf("positive control: no future-revision error seen")
	}
}

func tally(c *counts, err error) {
	switch {
	case err == nil:
		c.ok.Add(1)
	case isFuture(err):
		c.future.Add(1)
	case errors.Is(err, rpctypes.ErrCompacted):
		c.compacted.Add(1)
	default:
		c.other.Add(1)
	}
}
