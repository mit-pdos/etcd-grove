package wtest

// Q1 (recv) and Q3 end to end: the REAL etcd server (fork pin d60ae05, embedded, so -race covers its sendLoop,
// mvcc's notify/newWatcherBatch and grpc's marshal), the REAL grpc-go transport, raw etcdserverpb Watch
// streams (the generated GenericClientStream.Recv the model's Recv is about), several connections, several
// watchers per stream (with and without prev_kv, one fragmenting), concurrent puts and deletes on shared keys
// so that mvcc shares Kv objects between the watchers' event copies and across streams.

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

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/api/v3/mvccpb"
	clientv3 "go.etcd.io/etcd/client/v3"
	"go.etcd.io/etcd/server/v3/embed"
	"go.uber.org/zap"
	"google.golang.org/grpc"
	"google.golang.org/grpc/credentials/insecure"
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

type evSnap struct {
	ev       *mvccpb.Event
	typ      mvccpb.Event_EventType
	kv, pkv  *mvccpb.KeyValue
	kvb, pkb []byte // proto encodings at receipt
}

func snapEv(e *mvccpb.Event) evSnap {
	s := evSnap{ev: e, typ: e.Type, kv: e.Kv, pkv: e.PrevKv}
	s.kvb, _ = proto.Marshal(e.Kv)
	if e.PrevKv != nil {
		s.pkb, _ = proto.Marshal(e.PrevKv)
	}
	return s
}

func (s evSnap) stable() bool {
	e := s.ev
	if e.Type != s.typ || e.Kv != s.kv || e.PrevKv != s.pkv {
		return false
	}
	b, _ := proto.Marshal(e.Kv)
	if !bytes.Equal(b, s.kvb) {
		return false
	}
	if e.PrevKv != nil {
		b, _ = proto.Marshal(e.PrevKv)
		if !bytes.Equal(b, s.pkb) {
			return false
		}
	}
	return true
}

func span(b []byte) (uintptr, uintptr) {
	if cap(b) == 0 {
		return 0, 0
	}
	p := uintptr(unsafe.Pointer(unsafe.SliceData(b)))
	return p, p + uintptr(cap(b))
}

func TestRealEtcdWatchE2E(t *testing.T) {
	cfg := embed.NewConfig()
	cfg.Dir = t.TempDir()
	cfg.Logger = "zap"
	cfg.LogLevel = "error"
	cfg.MaxRequestBytes = 8 * 1024 // small, so the fragmenting watcher's batches fragment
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
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()
	cl, err := clientv3.New(clientv3.Config{Endpoints: []string{ep}, Logger: zap.NewNop(), DialTimeout: 5 * time.Second})
	if err != nil {
		t.Fatal(err)
	}
	defer cl.Close()

	const S = 4 // connections, one raw watch stream each
	type watcher struct{ prev, frag bool }
	ws := []watcher{{false, false}, {true, false}, {true, true}}
	var streams []pb.Watch_WatchClient
	for i := 0; i < S; i++ {
		conn, err := grpc.NewClient("passthrough:///"+ep, grpc.WithTransportCredentials(insecure.NewCredentials()))
		if err != nil {
			t.Fatal(err)
		}
		defer conn.Close()
		st, err := pb.NewWatchClient(conn).Watch(ctx)
		if err != nil {
			t.Fatal(err)
		}
		for _, w := range ws {
			if err := st.Send(&pb.WatchRequest{RequestUnion: &pb.WatchRequest_CreateRequest{CreateRequest: &pb.WatchCreateRequest{
				Key: []byte("k/"), RangeEnd: []byte("k0"), PrevKv: w.prev, Fragment: w.frag}}}); err != nil {
				t.Fatal(err)
			}
		}
		streams = append(streams, st)
	}

	var mu sync.Mutex
	var snaps []evSnap
	seenEv := map[*mvccpb.Event]bool{}
	seenKv := map[*mvccpb.KeyValue]bool{}
	seenHdr := map[*pb.ResponseHeader]bool{}
	type iv struct{ lo, hi uintptr }
	var ivs []iv
	var nResp, nEv, nFrag, nPrev int
	errs := make(chan string, 100)
	fail := func(f string, a ...any) {
		select {
		case errs <- fmt.Sprintf(f, a...):
		default:
		}
	}
	recvAll := func(st pb.Watch_WatchClient, stop <-chan struct{}, keep bool) {
		for {
			r, err := st.Recv()
			if err != nil {
				return
			}
			mu.Lock()
			nResp++
			if r.Header == nil {
				fail("nil header")
			} else if seenHdr[r.Header] {
				fail("header pointer shared between decoded replies")
			}
			seenHdr[r.Header] = true
			if len(r.ProtoReflect().GetUnknown()) != 0 || (r.Header != nil && len(r.Header.ProtoReflect().GetUnknown()) != 0) {
				fail("outer/header unknown fields")
			}
			if r.Fragment {
				nFrag++
			}
			for _, ev := range r.Events {
				nEv++
				if ev.Kv == nil {
					fail("nil Kv")
					continue
				}
				if len(ev.ProtoReflect().GetUnknown()) != 0 || len(ev.Kv.ProtoReflect().GetUnknown()) != 0 ||
					(ev.PrevKv != nil && len(ev.PrevKv.ProtoReflect().GetUnknown()) != 0) {
					fail("event/kv unknown fields")
				}
				if ev.PrevKv != nil {
					nPrev++
				}
				if seenEv[ev] {
					fail("event pointer delivered twice")
				}
				seenEv[ev] = true
				for _, k := range []*mvccpb.KeyValue{ev.Kv, ev.PrevKv} {
					if k == nil {
						continue
					}
					if seenKv[k] {
						fail("KeyValue pointer shared between decoded events")
					}
					seenKv[k] = true
					for _, b := range [][]byte{k.Key, k.Value} {
						if lo, hi := span(b); lo != 0 && keep {
							ivs = append(ivs, iv{lo, hi})
						}
					}
				}
				if keep {
					snaps = append(snaps, snapEv(ev))
				}
			}
			mu.Unlock()
			select {
			case <-stop:
				return
			default:
			}
		}
	}
	// readers hammering delivered events (marshal = size-cache writes, reads of every field), under -race
	hstop := make(chan struct{})
	var hw sync.WaitGroup
	for g := 0; g < 3; g++ {
		hw.Add(1)
		go func() {
			defer hw.Done()
			for {
				select {
				case <-hstop:
					return
				default:
				}
				mu.Lock()
				ss := append([]evSnap(nil), snaps...)
				mu.Unlock()
				for i := len(ss) - 1; i >= 0 && i >= len(ss)-50; i-- {
					_, _ = proto.Marshal(ss[i].ev)
					_ = proto.Size(ss[i].ev.Kv)
				}
				time.Sleep(time.Millisecond)
			}
		}()
	}
	write := func(seed, n int) {
		var wg sync.WaitGroup
		for g := 0; g < 4; g++ {
			wg.Add(1)
			go func(g int) {
				defer wg.Done()
				for i := 0; i < n; i++ {
					k := fmt.Sprintf("k/%d", (seed+i*7+g)%13)
					var err error
					if i%9 == 8 {
						_, err = cl.Delete(ctx, k)
					} else {
						v := bytes.Repeat([]byte{byte('a' + (seed+i+g)%26)}, 1+(i*389+g*1000)%6000)
						_, err = cl.Put(ctx, k, string(v))
					}
					if err != nil {
						fail("write: %v", err)
						return
					}
				}
			}(g)
		}
		wg.Wait()
		// a multi-key txn: one revision, several events in one batch (fragments under 8 KiB)
		var ops []clientv3.Op
		for j := 0; j < 10; j++ {
			ops = append(ops, clientv3.OpPut(fmt.Sprintf("k/t%d", j), string(bytes.Repeat([]byte{'x'}, 600))))
		}
		if _, err := cl.Txn(ctx).Then(ops...).Commit(); err != nil {
			fail("txn: %v", err)
		}
	}
	stop1 := make(chan struct{})
	var rw sync.WaitGroup
	for _, st := range streams {
		rw.Add(1)
		go func(st pb.Watch_WatchClient) { defer rw.Done(); recvAll(st, stop1, true) }(st)
	}
	write(0, 150)
	time.Sleep(2 * time.Second)
	mu.Lock()
	first := len(snaps)
	mu.Unlock()
	// more traffic (grpc buffers and the server's pools reused), then re-check everything delivered so far
	write(5, 150)
	time.Sleep(2 * time.Second)
	cancel()
	rw.Wait()
	close(hstop)
	hw.Wait()
	close(errs)
	for m := range errs {
		t.Error(m)
	}
	bad := 0
	for i := 0; i < first; i++ {
		if !snaps[i].stable() {
			bad++
		}
	}
	if bad != 0 {
		t.Errorf("%d events changed after later receives", bad)
	}
	overl := 0
	for i := range ivs {
		for j := i + 1; j < len(ivs); j++ {
			if ivs[i].lo < ivs[j].hi && ivs[j].lo < ivs[i].hi {
				overl++
			}
		}
	}
	if overl != 0 {
		t.Errorf("%d overlapping byte arrays", overl)
	}
	t.Logf("%d replies (%d fragments), %d events (%d with prev_kv), %d key-values, %d byte arrays; %d events re-checked",
		nResp, nFrag, nEv, nPrev, len(seenKv), len(ivs), first)
	if nFrag == 0 || nPrev == 0 {
		t.Errorf("coverage: fragments %d, prev_kv %d", nFrag, nPrev)
	}
}
