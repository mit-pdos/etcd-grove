package wtest

// Q2 (send, F10 at every level) and Q3 (shared frozen events across concurrent Sends), over a REAL
// grpc-go v1.84.0 connection with protobuf-go v1.36.12, using etcd's generated etcdserverpb/mvccpb at the
// fork pin. The server here is a stand-in Watch handler (not etcd's) that Sends exactly the message the
// test builds: it is the "provable sender" the model must constrain.

import (
	"context"
	"fmt"
	"net"
	"sync"
	"testing"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/api/v3/mvccpb"
	"google.golang.org/grpc"
	"google.golang.org/grpc/credentials/insecure"
	"google.golang.org/protobuf/encoding/protowire"
	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/reflect/protoreflect"
)

type fixedSrv struct {
	pb.UnimplementedWatchServer
	mk      func() []*pb.WatchResponse
	sendErr chan error
}

func (s *fixedSrv) Watch(st pb.Watch_WatchServer) error {
	if _, err := st.Recv(); err != nil {
		return err
	}
	for _, r := range s.mk() {
		if err := st.Send(r); err != nil {
			if s.sendErr != nil {
				s.sendErr <- err
			}
			return err
		}
	}
	<-st.Context().Done()
	return nil
}

func startSrv(t *testing.T, s pb.WatchServer) (pb.WatchClient, func()) {
	lis, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	gs := grpc.NewServer()
	pb.RegisterWatchServer(gs, s)
	go gs.Serve(lis)
	conn, err := grpc.NewClient("passthrough:///"+lis.Addr().String(),
		grpc.WithTransportCredentials(insecure.NewCredentials()))
	if err != nil {
		t.Fatal(err)
	}
	return pb.NewWatchClient(conn), func() { conn.Close(); gs.Stop() }
}

func openStream(t *testing.T, wc pb.WatchClient, ctx context.Context) pb.Watch_WatchClient {
	st, err := wc.Watch(ctx)
	if err != nil {
		t.Fatal(err)
	}
	if err := st.Send(&pb.WatchRequest{RequestUnion: &pb.WatchRequest_CreateRequest{
		CreateRequest: &pb.WatchCreateRequest{Key: []byte("a")}}}); err != nil {
		t.Fatal(err)
	}
	return st
}

// base builds the reference reply every producer of the model could send: all unknown fields empty.
func base() *pb.WatchResponse {
	return &pb.WatchResponse{
		Header:  &pb.ResponseHeader{ClusterId: 1, MemberId: 2, Revision: 10, RaftTerm: 3, LeaderId: 2},
		WatchId: 5,
		Events: []*mvccpb.Event{{
			Type:   mvccpb.PUT,
			Kv:     &mvccpb.KeyValue{Key: []byte("a"), CreateRevision: 9, ModRevision: 10, Version: 2, Value: []byte("v")},
			PrevKv: &mvccpb.KeyValue{Key: []byte("a"), CreateRevision: 9, ModRevision: 9, Version: 1, Value: []byte("u")},
		}},
	}
}

func varRec(num protowire.Number, v uint64) []byte {
	b := protowire.AppendTag(nil, num, protowire.VarintType)
	return protowire.AppendVarint(b, v)
}

func bytesRec(num protowire.Number, v []byte) []byte {
	b := protowire.AppendTag(nil, num, protowire.BytesType)
	return protowire.AppendBytes(b, v)
}

func setUF(m proto.Message, b []byte) { m.ProtoReflect().SetUnknown(protoreflect.RawFields(b)) }

type injCase struct {
	name   string
	level  string // the model's level
	inject func(r *pb.WatchResponse)
	differ func(got *pb.WatchResponse) bool // the client decodes something other than the sender's fields
}

func injCases() []injCase {
	extraEv, _ := proto.Marshal(&mvccpb.Event{Type: mvccpb.DELETE, Kv: &mvccpb.KeyValue{Key: []byte("zzz"), ModRevision: 77}})
	kvOverride, _ := proto.Marshal(&mvccpb.KeyValue{ModRevision: 12345})
	return []injCase{
		{"outer watch_id", "WatchResponse.unknownFields",
			func(r *pb.WatchResponse) { setUF(r, varRec(2, 999)) },
			func(g *pb.WatchResponse) bool { return g.WatchId == 999 }},
		{"outer created", "WatchResponse.unknownFields",
			func(r *pb.WatchResponse) { setUF(r, varRec(3, 1)) },
			func(g *pb.WatchResponse) bool { return g.Created }},
		{"outer canceled", "WatchResponse.unknownFields",
			func(r *pb.WatchResponse) { setUF(r, varRec(4, 1)) },
			func(g *pb.WatchResponse) bool { return g.Canceled }},
		{"outer extra event", "WatchResponse.unknownFields",
			func(r *pb.WatchResponse) { setUF(r, bytesRec(11, extraEv)) },
			func(g *pb.WatchResponse) bool { return len(g.Events) == 2 && string(g.Events[1].Kv.Key) == "zzz" }},
		{"header revision", "ResponseHeader.unknownFields (hc.uf)",
			func(r *pb.WatchResponse) { setUF(r.Header, varRec(3, 777)) },
			func(g *pb.WatchResponse) bool { return g.Header.Revision == 777 }},
		{"event type", "Event.unknownFields (evCOf ev).uf",
			func(r *pb.WatchResponse) { setUF(r.Events[0], varRec(1, 1)) },
			func(g *pb.WatchResponse) bool { return g.Events[0].Type == mvccpb.DELETE }},
		{"event kv merge", "Event.unknownFields (evCOf ev).uf",
			func(r *pb.WatchResponse) { setUF(r.Events[0], bytesRec(2, kvOverride)) },
			func(g *pb.WatchResponse) bool { return g.Events[0].Kv.ModRevision == 12345 }},
		{"kv mod_revision", "KeyValue.unknownFields (kvCOf ev.kv).uf",
			func(r *pb.WatchResponse) { setUF(r.Events[0].Kv, varRec(3, 555)) },
			func(g *pb.WatchResponse) bool { return g.Events[0].Kv.ModRevision == 555 }},
		{"prev_kv mod_revision", "KeyValue.unknownFields (kvCOf pk).uf",
			func(r *pb.WatchResponse) { setUF(r.Events[0].PrevKv, varRec(3, 444)) },
			func(g *pb.WatchResponse) bool { return g.Events[0].PrevKv.ModRevision == 444 }},
	}
}

// TestBaseRoundTrip: a reply with no unknown fields at any level decodes to exactly its fields (proto.Equal),
// with no unknown fields at any level, a non-nil header and Kv, and a nil PrevKv where the sender's is nil.
func TestBaseRoundTrip(t *testing.T) {
	r2 := base()
	r2.Events = append(r2.Events, &mvccpb.Event{Type: mvccpb.DELETE, Kv: &mvccpb.KeyValue{Key: []byte("b"), ModRevision: 10}})
	empty := &pb.WatchResponse{Header: &pb.ResponseHeader{}, WatchId: -1}               // all-zero header, no events
	zeroKv := &pb.WatchResponse{Header: &pb.ResponseHeader{}, Events: []*mvccpb.Event{{Kv: &mvccpb.KeyValue{}, PrevKv: &mvccpb.KeyValue{}}}}
	sent := []*pb.WatchResponse{base(), r2, empty, zeroKv}
	wc, stop := startSrv(t, &fixedSrv{mk: func() []*pb.WatchResponse { return sent }})
	defer stop()
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()
	st := openStream(t, wc, ctx)
	var dec []*pb.WatchResponse
	for i, s := range sent {
		g, err := st.Recv()
		dec = append(dec, g)
		if err != nil {
			t.Fatal(err)
		}
		if !proto.Equal(g, s) {
			t.Errorf("reply %d: decoded %v, sent %v", i, g, s)
		}
		if g.Header == nil {
			t.Errorf("reply %d: nil header", i)
		}
		checkNoUF(t, fmt.Sprintf("reply %d", i), g)
		for j, e := range g.Events {
			if e.Kv == nil {
				t.Errorf("reply %d ev %d: nil Kv", i, j)
			}
			if (e.PrevKv == nil) != (s.Events[j].PrevKv == nil) {
				t.Errorf("reply %d ev %d: PrevKv presence differs", i, j)
			}
		}
	}
	t.Logf("empty reply decoded Events==nil: %v; zero Kv/PrevKv decoded non-nil: %v %v",
		dec[2].Events == nil, dec[3].Events[0].Kv != nil, dec[3].Events[0].PrevKv != nil)
}

func checkNoUF(t *testing.T, tag string, g *pb.WatchResponse) {
	t.Helper()
	if len(g.ProtoReflect().GetUnknown()) != 0 {
		t.Errorf("%s: outer unknown fields", tag)
	}
	if g.Header != nil && len(g.Header.ProtoReflect().GetUnknown()) != 0 {
		t.Errorf("%s: header unknown fields", tag)
	}
	for j, e := range g.Events {
		if len(e.ProtoReflect().GetUnknown()) != 0 {
			t.Errorf("%s ev %d: event unknown fields", tag, j)
		}
		if e.Kv != nil && len(e.Kv.ProtoReflect().GetUnknown()) != 0 {
			t.Errorf("%s ev %d: kv unknown fields", tag, j)
		}
		if e.PrevKv != nil && len(e.PrevKv.ProtoReflect().GetUnknown()) != 0 {
			t.Errorf("%s ev %d: prev_kv unknown fields", tag, j)
		}
	}
}

// TestInjectEveryLevel: the F10 regression. A sender's unknown-field record at each level overrides (or adds to)
// what the client decodes, so the receiver's model (built from the sender's visible fields) would be false; each
// such sender is excluded by a conjunct of watchRespMsg (the level named in the log line).
func TestInjectEveryLevel(t *testing.T) {
	for _, c := range injCases() {
		c := c
		t.Run(c.name, func(t *testing.T) {
			wc, stop := startSrv(t, &fixedSrv{mk: func() []*pb.WatchResponse {
				r := base()
				c.inject(r)
				return []*pb.WatchResponse{r}
			}})
			defer stop()
			ctx, cancel := context.WithCancel(context.Background())
			defer cancel()
			st := openStream(t, wc, ctx)
			g, err := st.Recv()
			if err != nil {
				t.Fatal(err)
			}
			if !c.differ(g) {
				t.Fatalf("injection had no effect: %v", g)
			}
			// the decoded message carries no unknown fields at that level: the record was absorbed as a field
			t.Logf("OVERRIDDEN [%s]: the client decodes %v", c.level, g)
		})
	}
}

// TestUTF8CancelReason: a proto3 string with invalid UTF-8 makes the server's Send fail (marshal error), no
// panic; the model's Send post allows an error.
func TestUTF8CancelReason(t *testing.T) {
	errc := make(chan error, 1)
	wc, stop := startSrv(t, &fixedSrv{sendErr: errc, mk: func() []*pb.WatchResponse {
		r := base()
		r.CancelReason = "\xff\xfe"
		return []*pb.WatchResponse{r}
	}})
	defer stop()
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()
	st := openStream(t, wc, ctx)
	_, rerr := st.Recv()
	serr := <-errc
	t.Logf("server Send error: %v; client Recv error: %v", serr, rerr)
	if serr == nil {
		t.Fatal("expected a Send error")
	}
}

// sharedSrv: every stream Sends replies whose events (and their Kv/PrevKv) are the SAME frozen objects, and
// half of the replies are the very same *WatchResponse, concurrently on many streams (what a persistent `send`
// allows; mvcc's store shares Kv objects between watchers' event copies).
type sharedSrv struct {
	pb.UnimplementedWatchServer
	shared *pb.WatchResponse
	evs    []*mvccpb.Event
	n      int
}

func (s *sharedSrv) Watch(st pb.Watch_WatchServer) error {
	if _, err := st.Recv(); err != nil {
		return err
	}
	for i := 0; i < s.n; i++ {
		var r *pb.WatchResponse
		if i%2 == 0 {
			r = s.shared
		} else {
			r = &pb.WatchResponse{Header: s.shared.Header, WatchId: int64(i), Events: s.evs}
		}
		if err := st.Send(r); err != nil {
			return err
		}
	}
	<-st.Context().Done()
	return nil
}

func TestConcurrentSendsSharedFrozenEvents(t *testing.T) {
	kv := &mvccpb.KeyValue{Key: []byte("shared"), CreateRevision: 1, ModRevision: 2, Version: 1, Value: make([]byte, 3000)}
	evs := []*mvccpb.Event{}
	for i := 0; i < 20; i++ {
		evs = append(evs, &mvccpb.Event{Type: mvccpb.PUT, Kv: kv, PrevKv: kv})
	}
	evs = append(evs, evs[0]) // the same event twice in one reply
	shared := &pb.WatchResponse{Header: &pb.ResponseHeader{Revision: 2}, WatchId: 1, Events: evs}
	want, _ := proto.Marshal(shared)
	const N, S = 200, 8
	srv := &sharedSrv{shared: shared, evs: evs, n: N}
	ctx, cancel := context.WithCancel(context.Background())
	defer cancel()
	var conns []pb.WatchClient
	var stops []func()
	for i := 0; i < S; i++ { // separate connections, so separate transports marshal concurrently
		wc, stop := startSrv(t, srv)
		conns = append(conns, wc)
		stops = append(stops, stop)
	}
	defer func() {
		for _, s := range stops {
			s()
		}
	}()
	var wg sync.WaitGroup
	for i := 0; i < S; i++ {
		wg.Add(1)
		go func(wc pb.WatchClient) {
			defer wg.Done()
			st := openStream(t, wc, ctx)
			for j := 0; j < N; j++ {
				g, err := st.Recv()
				if err != nil {
					t.Error(err)
					return
				}
				if len(g.Events) != len(evs) {
					t.Errorf("events %d", len(g.Events))
				}
				for _, e := range g.Events {
					if string(e.Kv.Key) != "shared" || len(e.Kv.Value) != 3000 || e.PrevKv.ModRevision != 2 {
						t.Errorf("bad decoded event")
					}
				}
				if j%2 == 0 {
					b, _ := proto.Marshal(g)
					if string(b) != string(want) {
						t.Errorf("decoded differs from sent")
					}
				}
				// decoded events are distinct objects even where the sender shared one
				if g.Events[0] == g.Events[len(g.Events)-1] || g.Events[0].Kv == g.Events[0].PrevKv {
					t.Errorf("decoded aliasing")
				}
			}
		}(conns[i])
	}
	// and concurrently, other readers marshal/size the same frozen objects (what protobuf's invariant allows)
	stop := make(chan struct{})
	var wg2 sync.WaitGroup
	for g := 0; g < 4; g++ {
		wg2.Add(1)
		go func() {
			defer wg2.Done()
			for {
				select {
				case <-stop:
					return
				default:
				}
				_ = proto.Size(shared)
				_, _ = proto.Marshal(evs[0])
			}
		}()
	}
	wg.Wait()
	close(stop)
	wg2.Wait()
	t.Logf("%d streams x %d replies sharing %d event pointers / 1 KeyValue: ok", S, N, len(evs))
}
