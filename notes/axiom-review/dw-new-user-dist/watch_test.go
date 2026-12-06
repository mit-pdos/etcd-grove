package watchdec

import (
	"bytes"
	"context"
	"fmt"
	"net"
	"net/url"
	"sync"
	"testing"
	"time"
	"unsafe"

	"go.etcd.io/etcd/api/v3/mvccpb"
	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/server/v3/embed"
	"go.uber.org/zap"
	"google.golang.org/grpc"
	"google.golang.org/protobuf/proto"
)

func freePort(t *testing.T) string {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	a := l.Addr().String()
	l.Close()
	return a
}

type snap struct {
	ev                    *mvccpb.Event
	typ                   mvccpb.Event_EventType
	kv, pkv               *mvccpb.KeyValue
	key, val, pkey, pval  []byte
	cr, mr, ver, lease    int64
}

func takeSnap(e *mvccpb.Event) snap {
	s := snap{ev: e, typ: e.Type, kv: e.Kv, pkv: e.PrevKv}
	s.key = append([]byte(nil), e.Kv.Key...)
	s.val = append([]byte(nil), e.Kv.Value...)
	s.cr, s.mr, s.ver, s.lease = e.Kv.CreateRevision, e.Kv.ModRevision, e.Kv.Version, e.Kv.Lease
	if e.PrevKv != nil {
		s.pkey = append([]byte(nil), e.PrevKv.Key...)
		s.pval = append([]byte(nil), e.PrevKv.Value...)
	}
	return s
}

func (s snap) check(t *testing.T, tag string) {
	e := s.ev
	if e.Type != s.typ || e.Kv != s.kv || e.PrevKv != s.pkv {
		t.Errorf("%s: event fields changed", tag)
	}
	if !bytes.Equal(e.Kv.Key, s.key) || !bytes.Equal(e.Kv.Value, s.val) ||
		e.Kv.CreateRevision != s.cr || e.Kv.ModRevision != s.mr || e.Kv.Version != s.ver || e.Kv.Lease != s.lease {
		t.Errorf("%s: Kv content changed (aliasing?)", tag)
	}
	if e.PrevKv != nil && (!bytes.Equal(e.PrevKv.Key, s.pkey) || !bytes.Equal(e.PrevKv.Value, s.pval)) {
		t.Errorf("%s: PrevKv content changed (aliasing?)", tag)
	}
}

func rng(b []byte) (uintptr, uintptr) {
	if cap(b) == 0 {
		return 0, 0
	}
	p := uintptr(unsafe.Pointer(unsafe.SliceData(b)))
	return p, p + uintptr(cap(b))
}

func TestWatchEventsDecodedFresh(t *testing.T) {
	cfg := embed.NewConfig()
	cfg.Dir = t.TempDir()
	cfg.Logger = "zap"
	cfg.LogLevel = "error"
	cu, _ := url.Parse("http://" + freePort(t))
	pu, _ := url.Parse("http://" + freePort(t))
	cfg.ListenClientUrls = []url.URL{*cu}
	cfg.AdvertiseClientUrls = []url.URL{*cu}
	cfg.ListenPeerUrls = []url.URL{*pu}
	cfg.AdvertisePeerUrls = []url.URL{*pu}
	cfg.InitialCluster = cfg.Name + "=" + pu.String()
	e, err := embed.StartEtcd(cfg)
	if err != nil {
		t.Fatal(err)
	}
	defer e.Close()
	select {
	case <-e.Server.ReadyNotify():
	case <-time.After(20 * time.Second):
		t.Fatal("not ready")
	}
	ep := cu.Host
	ctx := context.Background()
	lg := zap.NewNop()
	root, err := clientv3.New(clientv3.Config{Endpoints: []string{ep}, Logger: lg, DialTimeout: 5 * time.Second,
		DialOptions: []grpc.DialOption{grpc.WithNoProxy()}})
	if err != nil {
		t.Fatal(err)
	}
	must := func(_ any, err error) {
		t.Helper()
		if err != nil {
			t.Fatal(err)
		}
	}
	must(root.UserAdd(ctx, "root", "rootpw"))
	must(root.UserGrantRole(ctx, "root", "root"))
	must(root.UserAdd(ctx, "alice", "alicepw"))
	must(root.RoleAdd(ctx, "rw"))
	must(root.RoleGrantPermission(ctx, "rw", "k/", clientv3.GetPrefixRangeEnd("k/"), clientv3.PermissionType(clientv3.PermReadWrite)))
	must(root.UserGrantRole(ctx, "alice", "rw"))
	must(root.AuthEnable(ctx))
	root.Close()

	// New with a user name and password, auth on (the axiom's call).
	cl, err := clientv3.New(clientv3.Config{Endpoints: []string{ep}, Logger: lg, Username: "alice", Password: "alicepw",
		DialTimeout: 5 * time.Second, DialOptions: []grpc.DialOption{grpc.WithNoProxy()}})
	if err != nil {
		t.Fatal(err)
	}
	defer cl.Close()
	wctx, cancel := context.WithCancel(ctx)
	defer cancel()
	wch := cl.Watch(wctx, "k/", clientv3.WithPrefix(), clientv3.WithPrevKV())
	wch2 := cl.Watch(wctx, "k/", clientv3.WithPrefix()) // a second watcher on the same stream

	const N = 300
	put := func(base int) {
		for i := 0; i < N; i++ {
			v := bytes.Repeat([]byte{byte('a' + (base+i)%26)}, 1+(i*997)%60000)
			if _, err := cl.Put(ctx, fmt.Sprintf("k/%d", i%17), string(v)); err != nil {
				t.Error(err)
				return
			}
		}
	}
	var snaps []snap
	var mu sync.Mutex
	stop := make(chan struct{})
	var wg sync.WaitGroup
	// readers hammer the delivered events concurrently (Marshal/Size/reads): under -race a later write by
	// the client to a delivered event would be reported.
	for g := 0; g < 4; g++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for {
				select {
				case <-stop:
					return
				default:
				}
				mu.Lock()
				ss := append([]snap(nil), snaps...)
				mu.Unlock()
				for _, s := range ss {
					if _, err := proto.Marshal(s.ev); err != nil {
						t.Error(err)
					}
					_ = proto.Size(s.ev.Kv)
					_ = len(s.ev.Kv.Key) + int(s.ev.Kv.ModRevision)
				}
			}
		}()
	}
	go put(0)
	seen := map[*mvccpb.Event]bool{}
	kvs := map[*mvccpb.KeyValue]bool{}
	type iv struct{ lo, hi uintptr }
	var ivs []iv
	recv := func(ch clientv3.WatchChan, want int, keep bool) {
		got := 0
		for got < want {
			wr, ok := <-ch
			if !ok {
				t.Fatal("watch closed")
			}
			if err := wr.Err(); err != nil {
				t.Fatal(err)
			}
			for _, ev := range wr.Events {
				got++
				if len(ev.ProtoReflect().GetUnknown()) != 0 || len(ev.Kv.ProtoReflect().GetUnknown()) != 0 ||
					(ev.PrevKv != nil && len(ev.PrevKv.ProtoReflect().GetUnknown()) != 0) {
					t.Errorf("unknown fields in a decoded event")
				}
				if !keep {
					continue
				}
				if seen[ev] {
					t.Errorf("event pointer delivered twice")
				}
				seen[ev] = true
				for _, k := range []*mvccpb.KeyValue{ev.Kv, ev.PrevKv} {
					if k == nil {
						continue
					}
					if kvs[k] {
						t.Errorf("KeyValue pointer shared")
					}
					kvs[k] = true
					for _, b := range [][]byte{k.Key, k.Value} {
						lo, hi := rng(b)
						if lo != 0 {
							ivs = append(ivs, iv{lo, hi})
						}
					}
				}
				mu.Lock()
				snaps = append(snaps, takeSnap(ev))
				mu.Unlock()
			}
		}
	}
	recv(wch, N, true)
	recv(wch2, N, true)
	// more traffic (grpc buffers reused), then re-check every event delivered so far.
	go put(7)
	recv(wch, N, false)
	recv(wch2, N, false)
	close(stop)
	wg.Wait()
	for i, s := range snaps {
		s.check(t, fmt.Sprintf("event %d", i))
	}
	// byte arrays of distinct key-values do not overlap
	for i := range ivs {
		for j := i + 1; j < len(ivs); j++ {
			if ivs[i].lo < ivs[j].hi && ivs[j].lo < ivs[i].hi {
				t.Errorf("byte arrays overlap: %d %d", i, j)
				break
			}
		}
	}
	t.Logf("checked %d events, %d key-values, %d byte arrays", len(snaps), len(kvs), len(ivs))
}
