package gotest

// Review of the Watch request model's pinned send (#81, grpc lead 12; branch grpc-wr/2026-12-05;
// notes/axiom-review/wr-watch-request-pin.md).
//
// The model (Proof/go_etcd_io/etcd/server/v3/etcdserver/api/v3rpc/InvWatchStream.lean):
//   send = watchReqSend / createReqSend: unknownFields nil at the outer WatchRequest and at the
//          create, cancel or progress member; the oneof case; create's eight wire fields; cancel's
//          WatchId; an `other` request has a nil oneof.
//   recv = watchReqRecv: the oneof case, create's fields, cancel's WatchId (the store, watchReqTree:
//          no unknown fields at any level).
//   wireLen = watchReqWireLen: create: len key + len range end + 10 * len filters + 256; else 256.
//
// The client encodes with grpc's default codec (protobuf-go v2 proto.Marshal); the server decodes
// with etcd's codec (server/etcdserver/api/v3rpc/codec.go: golang/protobuf's proto.Unmarshal), as
// in the F10 sweep (notes/axiom-review/f10-sweep-gotest/).

import (
	"bytes"
	"context"
	"fmt"
	"io"
	"math"
	"math/rand"
	"net"
	"reflect"
	"sync"
	"testing"

	protov1 "github.com/golang/protobuf/proto" //nolint:staticcheck
	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"google.golang.org/grpc"
	"google.golang.org/grpc/credentials/insecure"
	"google.golang.org/grpc/encoding"
	gproto "google.golang.org/grpc/encoding/proto"
	"google.golang.org/protobuf/encoding/protowire"
	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/reflect/protoreflect"
)

// etcd's server codec, verbatim (v3rpc/codec.go, minus the metrics).
type etcdCodec struct{}

func (etcdCodec) Marshal(v any) ([]byte, error) { return protov1.Marshal(v.(protov1.Message)) }
func (etcdCodec) Unmarshal(data []byte, v any) error {
	return protov1.Unmarshal(data, v.(protov1.Message))
}
func (etcdCodec) String() string { return "proto" }

// ---- The model ----

type kind int

const (
	kCreate kind = iota
	kCancel
	kProgress
	kOther
)

// createM is CreateReqM's wire part (sr and bound are ghost, not on the wire).
type createM struct {
	key, rangeEnd    []byte
	startRev         int64
	progressNotify   bool
	filters          []int32 // List w32
	prevKv, fragment bool
	watchId          int64
}

type reqM struct {
	k  kind
	c  createM
	id int64 // cancel
}

const wireSlack = 256

func wireLen(m reqM) int {
	if m.k == kCreate {
		return len(m.c.key) + len(m.c.rangeEnd) + 10*len(m.c.filters) + wireSlack
	}
	return wireSlack
}

// build: a Go message the NEW send admits at m (every level's unknownFields nil). nilEmpty picks,
// for an empty key, range end or filters, a nil slice or a non-nil empty one: send admits both
// (`ks ↦*□ []`).
func build(m reqM, nilEmpty bool) *pb.WatchRequest {
	sl := func(b []byte) []byte {
		if len(b) == 0 {
			if nilEmpty {
				return nil
			}
			return []byte{}
		}
		return append([]byte(nil), b...)
	}
	switch m.k {
	case kCreate:
		var fs []pb.WatchCreateRequest_FilterType
		if len(m.c.filters) > 0 || !nilEmpty {
			fs = make([]pb.WatchCreateRequest_FilterType, len(m.c.filters))
			for i, f := range m.c.filters {
				fs[i] = pb.WatchCreateRequest_FilterType(f)
			}
		}
		return &pb.WatchRequest{RequestUnion: &pb.WatchRequest_CreateRequest{CreateRequest: &pb.WatchCreateRequest{
			Key: sl(m.c.key), RangeEnd: sl(m.c.rangeEnd), StartRevision: m.c.startRev,
			ProgressNotify: m.c.progressNotify, Filters: fs, PrevKv: m.c.prevKv,
			WatchId: m.c.watchId, Fragment: m.c.fragment}}}
	case kCancel:
		return &pb.WatchRequest{RequestUnion: &pb.WatchRequest_CancelRequest{CancelRequest: &pb.WatchCancelRequest{WatchId: m.id}}}
	case kProgress:
		return &pb.WatchRequest{RequestUnion: &pb.WatchRequest_ProgressRequest{ProgressRequest: &pb.WatchProgressRequest{}}}
	}
	return &pb.WatchRequest{}
}

// ufNilAt: the Go field `unknownFields` of the struct p points to is a nil slice (the model's
// `structFieldRef T "unknownFields" p ↦□ slice.nil`). Read by reflection, a plain read.
func ufNilAt(p any) bool {
	f := reflect.ValueOf(p).Elem().FieldByName("unknownFields")
	if !f.IsValid() {
		panic("no unknownFields field")
	}
	return f.IsNil() && f.Len() == 0 && f.Cap() == 0
}

// sendPins: the unknown-field cells the new send pins, at the levels the message has.
func sendPins(r *pb.WatchRequest) bool {
	if !ufNilAt(r) {
		return false
	}
	switch u := r.RequestUnion.(type) {
	case *pb.WatchRequest_CreateRequest:
		return ufNilAt(u.CreateRequest)
	case *pb.WatchRequest_CancelRequest:
		return ufNilAt(u.CancelRequest)
	case *pb.WatchRequest_ProgressRequest:
		return ufNilAt(u.ProgressRequest)
	}
	return true
}

// recvIs: the decoded message is what watchReqRecv (and the store watchReqTree) claim at m.
func recvIs(t *testing.T, got *pb.WatchRequest, m reqM) {
	t.Helper()
	if err := checkRecv(got, m); err != nil {
		t.Fatal(err)
	}
}

func checkRecv(got *pb.WatchRequest, m reqM) error {
	if !sendPins(got) { // the store has no unknown fields at any level
		return fmt.Errorf("decoded message has unknown fields")
	}
	switch m.k {
	case kCreate:
		u, ok := got.RequestUnion.(*pb.WatchRequest_CreateRequest)
		if !ok || u == nil || u.CreateRequest == nil {
			return fmt.Errorf("not a create: %T", got.RequestUnion)
		}
		c := u.CreateRequest
		fs := make([]int32, len(c.Filters))
		for i, f := range c.Filters {
			fs[i] = int32(f)
		}
		if !bytes.Equal(c.Key, m.c.key) || !bytes.Equal(c.RangeEnd, m.c.rangeEnd) ||
			c.StartRevision != m.c.startRev || c.ProgressNotify != m.c.progressNotify ||
			!reflect.DeepEqual(fs, append([]int32{}, m.c.filters...)) || c.PrevKv != m.c.prevKv ||
			c.WatchId != m.c.watchId || c.Fragment != m.c.fragment {
			return fmt.Errorf("create decoded %v, model %+v", c, m.c)
		}
		// the store (createReqTree, bytesTree): an empty key, range end or filters decodes as nil
		if (len(m.c.key) == 0 && c.Key != nil) || (len(m.c.rangeEnd) == 0 && c.RangeEnd != nil) ||
			(len(m.c.filters) == 0 && c.Filters != nil) {
			return fmt.Errorf("empty slice decoded non-nil")
		}
	case kCancel:
		u, ok := got.RequestUnion.(*pb.WatchRequest_CancelRequest)
		if !ok || u == nil || u.CancelRequest == nil || u.CancelRequest.WatchId != m.id {
			return fmt.Errorf("cancel decoded %v, model %d", got.RequestUnion, m.id)
		}
	case kProgress:
		u, ok := got.RequestUnion.(*pb.WatchRequest_ProgressRequest)
		if !ok || u == nil || u.ProgressRequest == nil {
			return fmt.Errorf("progress decoded %v", got.RequestUnion)
		}
	case kOther:
		if got.RequestUnion != nil {
			return fmt.Errorf("other decoded %v", got.RequestUnion)
		}
	}
	return nil
}

func encodeDecode(t *testing.T, r *pb.WatchRequest) ([]byte, *pb.WatchRequest) {
	t.Helper()
	b, err := encoding.GetCodecV2(gproto.Name).Marshal(r) // the client's codec
	if err != nil {
		t.Fatal(err)
	}
	flat := b.Materialize()
	got := &pb.WatchRequest{}
	if err := (etcdCodec{}).Unmarshal(flat, got); err != nil {
		t.Fatal(err)
	}
	return flat, got
}

// ---- 1. F10 excluded ----

func rec(n protowire.Number, typ protowire.Type, v []byte, x uint64) []byte {
	b := protowire.AppendTag(nil, n, typ)
	if typ == protowire.VarintType {
		return protowire.AppendVarint(b, x)
	}
	return protowire.AppendBytes(b, v)
}

type inj struct {
	name  string
	m     reqM
	level func(r *pb.WatchRequest) protoreflect.Message
	uf    []byte
}

var baseCreate = reqM{k: kCreate, c: createM{key: []byte("a"), rangeEnd: []byte("z"), startRev: 3, watchId: 1}}

func outer(r *pb.WatchRequest) protoreflect.Message { return r.ProtoReflect() }
func member(r *pb.WatchRequest) protoreflect.Message {
	switch u := r.RequestUnion.(type) {
	case *pb.WatchRequest_CreateRequest:
		return u.CreateRequest.ProtoReflect()
	case *pb.WatchRequest_CancelRequest:
		return u.CancelRequest.ProtoReflect()
	case *pb.WatchRequest_ProgressRequest:
		return u.ProgressRequest.ProtoReflect()
	}
	panic("no member")
}

func injections() []inj {
	cancel7 := rec(2, protowire.BytesType, rec(1, protowire.VarintType, nil, 7), 0)
	return []inj{
		// the sweep's records (a declared field of the level), and targeted ones
		{"outer(create) +cancel_request{watch_id:7}", baseCreate, outer, cancel7},
		{"outer(create) +create_request{key:\"injected\"}", baseCreate, outer,
			rec(1, protowire.BytesType, rec(1, protowire.BytesType, []byte("injected"), 0), 0)},
		{"outer(cancel) +create_request{}", reqM{k: kCancel, id: 1}, outer, rec(1, protowire.BytesType, nil, 0)},
		{"outer(progress) +cancel_request{watch_id:7}", reqM{k: kProgress}, outer, cancel7},
		{"outer(other) +create_request{}", reqM{k: kOther}, outer, rec(1, protowire.BytesType, nil, 0)},
		{"create +key \"injected\"", baseCreate, member, rec(1, protowire.BytesType, []byte("injected"), 0)},
		{"create +start_revision 4", baseCreate, member, rec(3, protowire.VarintType, nil, 4)},
		{"create +filters [NODELETE]", baseCreate, member, rec(5, protowire.VarintType, nil, 1)},
		{"create +prev_kv true", baseCreate, member, rec(6, protowire.VarintType, nil, 1)},
		{"create +watch_id 9", baseCreate, member, rec(7, protowire.VarintType, nil, 9)},
		{"cancel +watch_id 2", reqM{k: kCancel, id: 1}, member, rec(1, protowire.VarintType, nil, 2)},
		// an empty level: nothing to override, but uncounted bytes (field 100, undeclared)
		{"progress +field100 (1 MiB, undeclared)", reqM{k: kProgress}, member,
			rec(100, protowire.BytesType, make([]byte, 1<<20), 0)},
		{"outer(other) +field100 (1 MiB, undeclared)", reqM{k: kOther}, outer,
			rec(100, protowire.BytesType, make([]byte, 1<<20), 0)},
	}
}

// TestF10Excluded: each injected message violates the new send's pin at its level (so no sender
// holds `send` of it), and is the F10 defect without the pin (decoded unlike m, or larger than
// wireLen m). The same message without the injection is admitted and decodes to m.
func TestF10Excluded(t *testing.T) {
	for _, c := range injections() {
		r := build(c.m, true)
		if !sendPins(r) {
			t.Fatalf("%s: base not admitted", c.name)
		}
		_, got := encodeDecode(t, r)
		recvIs(t, got, c.m)

		c.level(r).SetUnknown(protoreflect.RawFields(c.uf))
		if sendPins(r) {
			t.Errorf("%s: injected message still satisfies the pins", c.name)
			continue
		}
		flat, got := encodeDecode(t, r)
		changed := !decodesTo(got, c.m)
		over := len(flat) > wireLen(c.m)
		t.Logf("%-46s pin violated (unknownFields %d bytes); unpinned: decoded unlike m=%v, size %d > wireLen %d = %v",
			c.name, len(c.uf), changed, len(flat), wireLen(c.m), over)
		if !changed && !over {
			t.Errorf("%s: injection harmless?", c.name)
		}
	}
}

func decodesTo(got *pb.WatchRequest, m reqM) bool { return checkRecv(got, m) == nil }

// ---- 2. Admitted messages decode to m, within wireLen ----

func randBytes(r *rand.Rand, max int) []byte {
	n := r.Intn(max + 1)
	if r.Intn(4) == 0 {
		n = 0
	}
	b := make([]byte, n)
	r.Read(b)
	return b
}

func randI64(r *rand.Rand) int64 {
	switch r.Intn(5) {
	case 0:
		return 0
	case 1:
		return math.MaxInt64
	case 2:
		return math.MinInt64
	case 3:
		return -1
	}
	return int64(r.Uint64())
}

func randI32(r *rand.Rand) int32 {
	switch r.Intn(5) {
	case 0:
		return 0
	case 1:
		return 1
	case 2:
		return math.MinInt32
	case 3:
		return math.MaxInt32
	}
	return int32(r.Uint32())
}

func randM(r *rand.Rand) reqM {
	switch r.Intn(4) {
	case 0:
		return reqM{k: kCancel, id: randI64(r)}
	case 1:
		return reqM{k: kProgress}
	case 2:
		return reqM{k: kOther}
	}
	var fs []int32
	for i, n := 0, r.Intn(20); i < n; i++ {
		fs = append(fs, randI32(r))
	}
	return reqM{k: kCreate, c: createM{key: randBytes(r, 300), rangeEnd: randBytes(r, 300),
		startRev: randI64(r), progressNotify: r.Intn(2) == 0, filters: fs, prevKv: r.Intn(2) == 0,
		watchId: randI64(r), fragment: r.Intn(2) == 0}}
}

// TestAdmittedDecodesToModel: random admitted messages (every case, extreme scalars, any int32
// filter values, nil and non-nil empty slices) decode on the server to m, within wireLen m.
func TestAdmittedDecodesToModel(t *testing.T) {
	r := rand.New(rand.NewSource(1))
	minSlack := math.MaxInt
	for i := 0; i < 200000; i++ {
		m := randM(r)
		msg := build(m, r.Intn(2) == 0)
		flat, got := encodeDecode(t, msg)
		recvIs(t, got, m)
		if proto.Size(msg) != len(flat) {
			t.Fatalf("proto.Size %d != encoded %d", proto.Size(msg), len(flat))
		}
		if s := wireLen(m) - len(flat); s < minSlack {
			minSlack = s
		}
		if len(flat) > wireLen(m) {
			t.Fatalf("size %d > wireLen %d at %+v", len(flat), wireLen(m), m)
		}
	}
	t.Logf("200000 random admitted messages: decoded = m, min wireLen - size = %d", minSlack)
}

// TestSizeExtremes: the worst cases of watchReqWireLen.
func TestSizeExtremes(t *testing.T) {
	big := func(n int) []byte { return bytes.Repeat([]byte{0xff}, n) }
	fsN := func(n int, v int32) []int32 {
		f := make([]int32, n)
		for i := range f {
			f[i] = v
		}
		return f
	}
	all := createM{startRev: math.MinInt64, progressNotify: true, prevKv: true, watchId: math.MinInt64, fragment: true}
	cases := []struct {
		name string
		m    reqM
	}{
		{"create, every field max, empty key", reqM{k: kCreate, c: all}},
		{"create, 1 filter MinInt32", reqM{k: kCreate, c: func() createM { c := all; c.filters = fsN(1, math.MinInt32); return c }()}},
		{"create, 1 filter -1", reqM{k: kCreate, c: func() createM { c := all; c.filters = fsN(1, -1); return c }()}},
		{"create, 2^20 filters MinInt32", reqM{k: kCreate, c: func() createM { c := all; c.filters = fsN(1<<20, math.MinInt32); return c }()}},
		{"create, key+end 2^24 each, 2^16 filters", reqM{k: kCreate, c: func() createM {
			c := all
			c.key, c.rangeEnd, c.filters = big(1<<24), big(1<<24), fsN(1<<16, math.MinInt32)
			return c
		}()}},
		{"create, key 2^28", reqM{k: kCreate, c: func() createM { c := all; c.key = big(1 << 28); return c }()}},
		{"cancel MinInt64", reqM{k: kCancel, id: math.MinInt64}},
		{"cancel -1", reqM{k: kCancel, id: -1}},
		{"progress", reqM{k: kProgress}},
		{"other", reqM{k: kOther}},
	}
	for _, c := range cases {
		msg := build(c.m, true)
		sz := proto.Size(msg)
		flat, got := encodeDecode(t, msg)
		recvIs(t, got, c.m)
		t.Logf("%-42s proto.Size %10d  encoded %10d  wireLen %10d  slack %d", c.name, sz, len(flat), wireLen(c.m), wireLen(c.m)-sz)
		if sz > wireLen(c.m) || len(flat) != sz {
			t.Errorf("%s: bound violated", c.name)
		}
	}
}

// ---- 3. send persistent across grpc's Send; a real gRPC Watch stream with etcd's codec ----

type watchSrv struct {
	pb.UnimplementedWatchServer
	got chan *pb.WatchRequest
}

func (s *watchSrv) Watch(st pb.Watch_WatchServer) error {
	for {
		r, err := st.Recv()
		if err == io.EOF {
			return nil
		}
		if err != nil {
			return err
		}
		s.got <- r
	}
}

// TestGrpcSendKeepsPins: admitted messages, shared read-only between 8 client streams Sending them
// concurrently while another goroutine reads every pinned cell (run under -race: a write by grpc or
// protobuf-go to a field send holds `↦□` would be reported); after Send the pins still hold; the
// server (etcd's codec, as v3rpc.Server) decodes each to m.
func TestGrpcSendKeepsPins(t *testing.T) {
	lis, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	gs := grpc.NewServer(grpc.CustomCodec(etcdCodec{})) //nolint:staticcheck // as etcd's v3rpc.Server
	s := &watchSrv{got: make(chan *pb.WatchRequest, 4096)}
	pb.RegisterWatchServer(gs, s)
	go gs.Serve(lis)
	defer gs.Stop()
	cc, err := grpc.NewClient(lis.Addr().String(), grpc.WithTransportCredentials(insecure.NewCredentials()))
	if err != nil {
		t.Fatal(err)
	}
	defer cc.Close()

	r := rand.New(rand.NewSource(2))
	var ms []reqM
	var msgs []*pb.WatchRequest
	for i := 0; i < 64; i++ {
		m := randM(r)
		ms = append(ms, m)
		msgs = append(msgs, build(m, i%2 == 0))
	}
	const streams = 8
	stop := make(chan struct{})
	var rd sync.WaitGroup
	rd.Add(1)
	go func() { // a reader of every pinned cell and field, concurrent with the Sends
		defer rd.Done()
		for {
			select {
			case <-stop:
				return
			default:
			}
			for _, x := range msgs {
				if !sendPins(x) {
					panic("pin lost during Send")
				}
				if c := x.GetCreateRequest(); c != nil {
					_ = len(c.Key) + len(c.RangeEnd) + len(c.Filters) + int(c.StartRevision) + int(c.WatchId)
				}
				_ = x.GetCancelRequest().GetWatchId()
			}
		}
	}()
	var wg sync.WaitGroup
	for k := 0; k < streams; k++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			st, err := pb.NewWatchClient(cc).Watch(context.Background())
			if err != nil {
				t.Error(err)
				return
			}
			for _, x := range msgs {
				if err := st.Send(x); err != nil {
					t.Error(err)
					return
				}
			}
			_ = st.CloseSend()
		}()
	}
	wg.Wait()
	// the server decodes each to its model (per stream, in order; streams interleave)
	byKey := map[string]reqM{}
	for i, x := range msgs {
		b, _ := proto.MarshalOptions{Deterministic: true}.Marshal(x)
		byKey[string(b)] = ms[i]
	}
	for i := 0; i < streams*len(msgs); i++ {
		got := <-s.got
		b, _ := proto.MarshalOptions{Deterministic: true}.Marshal(got)
		m, ok := byKey[string(b)]
		if !ok {
			t.Fatalf("server decoded a message no client sent: %v", got)
		}
		recvIs(t, got, m)
	}
	close(stop)
	rd.Wait()
	for _, x := range msgs {
		if !sendPins(x) {
			t.Fatal("pin lost after Send")
		}
	}
	t.Logf("%d streams x %d shared admitted messages over real gRPC (etcd's server codec): pins kept, decoded = m", streams, len(msgs))
}
