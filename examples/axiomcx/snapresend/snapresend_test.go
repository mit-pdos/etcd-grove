// Package snapresend shows that a real etcd cluster saves a snapshot database again after its file was
// taken: the case that snap.Snapshotter.SaveDBFrom's axiom left out (notes/axiom-review/savedbfrom-relink.md).
//
// Three members run in process. A partition leaves member 2 behind the leader's compacted log, so the leader
// sends it a snapshot. Member 2 saves it and hands it to raft, but for the next 300 ms nothing that member 2 sends gets
// through: the 204 answer and raft's own acknowledgement are lost (proxies in front of the peer listeners cut
// its connections). The leader reports the send failed and, with no write in between, sends a snapshot of the
// same index. By then member 2 has renamed the first file onto its backend's path.
package snapresend

import (
	"context"
	"fmt"
	"math/rand/v2"
	"net"
	"net/http"
	"net/http/httputil"
	"net/url"
	"os"
	"path/filepath"
	"strings"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/server/v3/embed"
)

// freeURL returns a free port below the range that the kernel takes ports from for outgoing connections and
// for port 0, so that nothing takes it before etcd listens there, or while the member restarts.
func freeURL(t *testing.T) url.URL {
	for i := 0; i < 100; i++ {
		l, err := net.Listen("tcp", fmt.Sprintf("127.0.0.1:%d", 20000+rand.IntN(12000)))
		if err != nil {
			continue
		}
		l.Close()
		return url.URL{Scheme: "http", Host: l.Addr().String()}
	}
	t.Fatal("no free port")
	return url.URL{}
}

func config(dir string, i int, listen, advertise, client url.URL, cluster string) *embed.Config {
	cfg := embed.NewConfig()
	cfg.Name = fmt.Sprintf("m%d", i)
	cfg.Dir = dir
	cfg.LogLevel = "info"
	cfg.ListenPeerUrls = []url.URL{listen}
	cfg.AdvertisePeerUrls = []url.URL{advertise}
	cfg.ListenClientUrls = []url.URL{client}
	cfg.AdvertiseClientUrls = []url.URL{client}
	cfg.InitialCluster = cluster
	cfg.SnapshotCount = 10
	cfg.SnapshotCatchUpEntries = 5
	return cfg
}

func wait(t *testing.T, what string, f func() bool) {
	t.Helper()
	for end := time.Now().Add(60 * time.Second); time.Now().Before(end); time.Sleep(5 * time.Millisecond) {
		if f() {
			return
		}
	}
	t.Fatal("timeout: " + what)
}

func snapFiles(dir string) (r []string) {
	es, _ := os.ReadDir(filepath.Join(dir, "member", "snap"))
	for _, e := range es {
		if strings.HasSuffix(e.Name(), ".snap.db") {
			r = append(r, e.Name())
		}
	}
	return r
}

func TestSnapshotSavedAgainAfterItsFileWasTaken(t *testing.T) {
	var listen, adv, client [3]url.URL
	var dirs [3]string
	var names []string
	for i := range listen {
		listen[i], client[i], dirs[i] = freeURL(t), freeURL(t), t.TempDir()
	}
	const lag = 2

	// Proxies in front of the peer listeners. While `cut` is set they pass nothing that member 2 sends: raft's
	// streams that others read from it, its own posts to them, and its answer to a snapshot.
	var cut, isolated atomic.Bool // isolated: nothing passes to member 2 either
	var lagID atomic.Value        // member 2's id, as the X-Server-From header has it
	lagID.Store("")
	var posts, answered atomic.Int32
	var mu sync.Mutex
	var present []bool // at each snapshot's arrival: does member 2's snapshot directory hold a .snap.db file?
	var conns sync.Map // the open streams
	type stream struct {
		cancel  context.CancelFunc
		fromLag bool   // member 2 sends on it
		reader  string // the id of the member that reads it
	}
	closeStreams := func(toLagToo bool) {
		conns.Range(func(_, c any) bool {
			if s := c.(stream); s.fromLag || toLagToo && s.reader == lagID.Load().(string) {
				s.cancel()
			}
			return true
		})
	}
	for i := range listen {
		rp := httputil.NewSingleHostReverseProxy(&listen[i])
		rp.FlushInterval = -1
		rp.ErrorHandler = func(w http.ResponseWriter, r *http.Request, err error) { panic(http.ErrAbortHandler) }
		rp.ModifyResponse = func(r *http.Response) error {
			if i != lag || r.Request.URL.Path != "/raft/snapshot" || r.StatusCode != http.StatusNoContent {
				return nil
			}
			if answered.Add(1) == 1 {
				time.AfterFunc(300*time.Millisecond, func() { cut.Store(false) })
				return fmt.Errorf("the answer is lost")
			}
			return nil
		}
		pl, err := net.Listen("tcp", "127.0.0.1:0")
		if err != nil {
			t.Fatal(err)
		}
		srv := &http.Server{Handler: http.HandlerFunc(func(w http.ResponseWriter, r *http.Request) {
			byLag := r.Header.Get("X-Server-From") == lagID.Load().(string)
			if (i == lag || byLag) && isolated.Load() {
				panic(http.ErrAbortHandler)
			}
			switch {
			case i == lag && r.URL.Path == "/raft/snapshot":
				mu.Lock()
				present = append(present, len(snapFiles(dirs[lag])) > 0)
				mu.Unlock()
				if posts.Add(1) == 1 {
					cut.Store(true)
					closeStreams(false)
				}
			case strings.HasPrefix(r.URL.Path, "/raft/stream"):
				ctx, cancel := context.WithCancel(r.Context())
				defer cancel()
				key := new(int)
				conns.Store(key, stream{cancel, i == lag, r.Header.Get("X-Server-From")})
				defer conns.Delete(key)
				if (i == lag || byLag) && isolated.Load() || i == lag && cut.Load() {
					panic(http.ErrAbortHandler)
				}
				r = r.WithContext(ctx)
			case byLag && r.URL.Path == "/raft" && cut.Load():
				panic(http.ErrAbortHandler)
			}
			rp.ServeHTTP(w, r)
		})}
		go srv.Serve(pl)
		defer srv.Close()
		adv[i] = url.URL{Scheme: "http", Host: pl.Addr().String()}
	}

	for i := range adv {
		names = append(names, fmt.Sprintf("m%d=%s", i, adv[i].String()))
	}
	cluster := strings.Join(names, ",")
	var es [3]*embed.Etcd
	start := func(i int) {
		e, err := embed.StartEtcd(config(dirs[i], i, listen[i], adv[i], client[i], cluster))
		if err != nil {
			t.Fatal(err)
		}
		es[i] = e
	}
	for i := range es {
		start(i)
	}
	defer func() {
		for _, e := range es {
			e.Close()
		}
	}()
	for _, e := range es {
		<-e.Server.ReadyNotify()
	}

	lagID.Store(es[lag].Server.MemberID().String())

	if l := es[lag].Server; l.Leader() == l.MemberID() { // the lagging member must be a follower
		ctx, cancel := context.WithTimeout(context.Background(), 20*time.Second)
		defer cancel()
		if err := l.MoveLeader(ctx, uint64(l.MemberID()), uint64(es[0].Server.MemberID())); err != nil {
			t.Fatal(err)
		}
	}

	c, err := clientv3.New(clientv3.Config{Endpoints: []string{client[0].String()}})
	if err != nil {
		t.Fatal(err)
	}
	defer c.Close()
	put := func(k string) {
		ctx, cancel := context.WithTimeout(context.Background(), 20*time.Second)
		defer cancel()
		if _, err := c.Put(ctx, k, "v"); err != nil {
			t.Fatal(err)
		}
	}

	put("before")
	wait(t, "member 2 is up to date", func() bool { return es[lag].Server.AppliedIndex() >= es[0].Server.AppliedIndex() })
	time.Sleep(time.Second)
	isolated.Store(true)
	closeStreams(true)
	for i := 0; i < 60; i++ {
		put(fmt.Sprintf("k%d", i))
	}
	isolated.Store(false)
	wait(t, "a second snapshot is answered", func() bool { return answered.Load() >= 2 })

	files := snapFiles(dirs[lag])
	// Server.AppliedIndex is not set by an applied snapshot, only by the entries after it: write one
	put("after")
	target := es[0].Server.AppliedIndex()
	wait(t, "member 2 follows", func() bool { return es[lag].Server.AppliedIndex() >= target })
	mu.Lock()
	t.Logf("snapshots sent %d, answered %d; a .snap.db file present at each arrival: %v; now: %v; applied %d",
		posts.Load(), answered.Load(), present, files, es[lag].Server.AppliedIndex())
	mu.Unlock()
	if len(files) == 0 {
		t.Fatal("no file: the second save did not link the taken index's name again")
	}

	// the leftover does no harm: the member restarts and follows, and a later snapshot of its own releases it
	es[lag].Close()
	start(lag)
	<-es[lag].Server.ReadyNotify()
	for i := 0; i < 60; i++ {
		put(fmt.Sprintf("l%d", i))
	}
	target = es[0].Server.AppliedIndex()
	wait(t, "member 2 follows after its restart", func() bool { return es[lag].Server.AppliedIndex() >= target })
	time.Sleep(time.Second)
	t.Logf("after a restart and 60 writes: .snap.db files %v", snapFiles(dirs[lag]))
}
