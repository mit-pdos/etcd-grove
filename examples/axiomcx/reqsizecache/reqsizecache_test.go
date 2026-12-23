// Package reqsizecache is the Go evidence for the size caches of etcd's decoded requests (etcd-grove#91,
// `proto.MarshalIRR`, 2026-12-23): each of the 13 request types whose gRPC registration
// (`grpcReqModelOf`, client/v3/PerType*.lean) says what a handler receives is sent through a real gRPC
// server and decoded by its codec (grpc's own and etcd's `v3rpc.codec`, copied below), and then
//   - every message's `sizeCache` is 0 when the handler gets it, nested ones included;
//   - `proto.Size`, called twice, and `proto.Marshal`, alone and inside an `InternalRaftRequest` with a
//     header, store in every message the same value: the size of that message computed on its own copy,
//     plus one (protobuf-go v1.36.12's encoding, internal/impl/encode.go);
//   - the same under concurrent `Size` and `Marshal` calls (run with -race);
//   - after the writes the server makes before Marshal, and for options an in-process client reuses.
package reqsizecache

import (
	"bytes"
	"context"
	"fmt"
	"net"
	"reflect"
	"sync"
	"testing"
	"unsafe"

	oldproto "github.com/golang/protobuf/proto" //nolint:staticcheck // etcd's codec uses it
	"go.etcd.io/etcd/api/v3/authpb"
	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"google.golang.org/grpc"
	"google.golang.org/grpc/credentials/insecure"
	"google.golang.org/protobuf/encoding/protowire"
	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/types/known/emptypb"
)

// etcdCodec is server/v3/etcdserver/api/v3rpc/codec.go's codec, without its metrics.
type etcdCodec struct{}

func (etcdCodec) Marshal(v any) ([]byte, error) { return oldproto.Marshal(v.(oldproto.Message)) }
func (etcdCodec) Unmarshal(data []byte, v any) error {
	return oldproto.Unmarshal(data, v.(oldproto.Message))
}
func (etcdCodec) String() string { return "proto" }

// uf gives m an unknown field.
func uf[M proto.Message](m M) M {
	b := protowire.AppendTag(nil, 9000, protowire.BytesType)
	m.ProtoReflect().SetUnknown(protowire.AppendBytes(b, []byte("unknown")))
	return m
}

func putOp(p *pb.PutRequest) *pb.RequestOp {
	return &pb.RequestOp{Request: &pb.RequestOp_RequestPut{RequestPut: p}}
}

func txnOp(t *pb.TxnRequest) *pb.RequestOp {
	return &pb.RequestOp{Request: &pb.RequestOp_RequestTxn{RequestTxn: t}}
}

func bigTxn(depth int) *pb.TxnRequest {
	t := uf(&pb.TxnRequest{
		Compare: []*pb.Compare{
			uf(&pb.Compare{Key: []byte("k"), RangeEnd: []byte{0}, Target: pb.Compare_VALUE, TargetUnion: &pb.Compare_Value{Value: []byte("v")}}),
			{}, // an empty message
		},
		Success: []*pb.RequestOp{
			uf(putOp(uf(&pb.PutRequest{Key: []byte("a"), Value: make([]byte, 300)}))),
			{Request: &pb.RequestOp_RequestRange{RequestRange: uf(&pb.RangeRequest{Key: []byte("a"), RangeEnd: []byte("b"), Limit: 7})}},
			{Request: &pb.RequestOp_RequestDeleteRange{RequestDeleteRange: uf(&pb.DeleteRangeRequest{Key: []byte("d")})}},
			putOp(&pb.PutRequest{}), // an empty sub-message
			{},                      // no request at all
		},
	})
	if depth > 0 {
		t.Failure = []*pb.RequestOp{txnOp(bigTxn(depth - 1)), txnOp(&pb.TxnRequest{})}
	}
	return t
}

func requests() map[string][]proto.Message {
	return map[string][]proto.Message{
		"Put":         {&pb.PutRequest{}, uf(&pb.PutRequest{Key: []byte("k"), Value: make([]byte, 1000), Lease: 5, PrevKv: true})},
		"Range":       {&pb.RangeRequest{}, uf(&pb.RangeRequest{Key: []byte("k"), RangeEnd: []byte{0}, Revision: 1 << 40})},
		"DeleteRange": {&pb.DeleteRangeRequest{}, uf(&pb.DeleteRangeRequest{Key: []byte("k"), RangeEnd: []byte("z"), PrevKv: true})},
		"Txn":         {&pb.TxnRequest{}, bigTxn(0), bigTxn(40)},
		"Compaction":  {&pb.CompactionRequest{}, uf(&pb.CompactionRequest{Revision: 9, Physical: true})},
		"LeaseGrant":  {&pb.LeaseGrantRequest{}, uf(&pb.LeaseGrantRequest{TTL: 10})},
		"LeaseRevoke": {&pb.LeaseRevokeRequest{}, uf(&pb.LeaseRevokeRequest{ID: -1})},
		"AuthEnable":  {&pb.AuthEnableRequest{}, uf(&pb.AuthEnableRequest{})},
		"UserAdd": {
			&pb.AuthUserAddRequest{Name: "u", Password: "p"}, // nil Options
			&pb.AuthUserAddRequest{Name: "u", Options: &authpb.UserAddOptions{}},
			uf(&pb.AuthUserAddRequest{Name: "u", Password: "p", Options: uf(&authpb.UserAddOptions{NoPassword: true})}),
		},
		"UserChangePassword": {&pb.AuthUserChangePasswordRequest{}, uf(&pb.AuthUserChangePasswordRequest{Name: "u", Password: "p"})},
		"UserGrantRole":      {&pb.AuthUserGrantRoleRequest{}, uf(&pb.AuthUserGrantRoleRequest{User: "u", Role: "r"})},
		"RoleAdd":            {&pb.AuthRoleAddRequest{}, uf(&pb.AuthRoleAddRequest{Name: "r"})},
		"RoleGrantPermission": {
			&pb.AuthRoleGrantPermissionRequest{Name: "r"}, // nil Perm
			&pb.AuthRoleGrantPermissionRequest{Name: "r", Perm: &authpb.Permission{}},
			uf(&pb.AuthRoleGrantPermissionRequest{Name: "r", Perm: uf(&authpb.Permission{PermType: authpb.READWRITE, Key: []byte("k"), RangeEnd: []byte{0}})}),
		},
	}
}

// inRaft is the InternalRaftRequest etcd's server proposes for r, with its header.
func inRaft(r proto.Message) *pb.InternalRaftRequest {
	i := &pb.InternalRaftRequest{Header: &pb.RequestHeader{ID: 77, Username: "u", AuthRevision: 3}}
	switch r := r.(type) {
	case *pb.PutRequest:
		i.Put = r
	case *pb.RangeRequest:
		i.Range = r
	case *pb.DeleteRangeRequest:
		i.DeleteRange = r
	case *pb.TxnRequest:
		i.Txn = r
	case *pb.CompactionRequest:
		i.Compaction = r
	case *pb.LeaseGrantRequest:
		i.LeaseGrant = r
	case *pb.LeaseRevokeRequest:
		i.LeaseRevoke = r
	case *pb.AuthEnableRequest:
		i.AuthEnable = r
	case *pb.AuthUserAddRequest:
		i.AuthUserAdd = r
	case *pb.AuthUserChangePasswordRequest:
		i.AuthUserChangePassword = r
	case *pb.AuthUserGrantRoleRequest:
		i.AuthUserGrantRole = r
	case *pb.AuthRoleAddRequest:
		i.AuthRoleAdd = r
	case *pb.AuthRoleGrantPermissionRequest:
		i.AuthRoleGrantPermission = r
	default:
		panic(fmt.Sprintf("%T", r))
	}
	return i
}

type level struct {
	path  string
	msg   proto.Message
	cache *int32
}

// levels lists every non-nil message reachable from m, with its sizeCache cell.
func levels(m proto.Message) []level {
	var out []level
	var walk func(path string, v reflect.Value)
	walk = func(path string, v reflect.Value) {
		switch v.Kind() {
		case reflect.Interface:
			if !v.IsNil() {
				walk(path, v.Elem())
			}
		case reflect.Slice:
			if k := v.Type().Elem().Kind(); k == reflect.Ptr {
				for i := 0; i < v.Len(); i++ {
					walk(fmt.Sprintf("%s[%d]", path, i), v.Index(i))
				}
			}
		case reflect.Ptr:
			if v.IsNil() || v.Elem().Kind() != reflect.Struct {
				return
			}
			s := v.Elem()
			if c := s.FieldByName("sizeCache"); c.IsValid() {
				out = append(out, level{path, v.Interface().(proto.Message), (*int32)(unsafe.Pointer(c.UnsafeAddr()))})
			}
			for i := 0; i < s.NumField(); i++ {
				if s.Type().Field(i).IsExported() {
					walk(path+"."+s.Type().Field(i).Name, s.Field(i))
				}
			}
		}
	}
	walk("", reflect.ValueOf(m))
	return out
}

// check: every message of m caches its own size (computed on a copy), plus one.
func check(t *testing.T, when string, m proto.Message) {
	t.Helper()
	for _, l := range levels(m) {
		if want := int32(proto.Size(proto.Clone(l.msg)) + 1); *l.cache != want {
			t.Errorf("%s: %T%s: cache %d, want %d", when, l.msg, l.path, *l.cache, want)
		}
	}
}

// decode sends m to a real gRPC server and returns the request its handler gets.
func decode(t *testing.T, conn *grpc.ClientConn, got chan proto.Message, m proto.Message) proto.Message {
	t.Helper()
	name := string(m.ProtoReflect().Descriptor().Name())
	if err := conn.Invoke(context.Background(), "/t.T/"+name, m, &emptypb.Empty{}); err != nil {
		t.Fatal(err)
	}
	r := <-got
	if !proto.Equal(m, r) {
		t.Fatalf("%s: decoded a different message", name)
	}
	if n, w := len(levels(r)), len(levels(m)); n != w {
		t.Fatalf("%s: decoded %d messages of %d", name, n, w)
	}
	for _, l := range levels(r) {
		if *l.cache != 0 {
			t.Errorf("%T%s: cache %d after decoding", l.msg, l.path, *l.cache)
		}
	}
	return r
}

func serve(t *testing.T, opts ...grpc.ServerOption) (*grpc.ClientConn, chan proto.Message) {
	got := make(chan proto.Message, 1)
	desc := &grpc.ServiceDesc{ServiceName: "t.T", HandlerType: (*any)(nil)}
	for _, ms := range requests() {
		ty := reflect.TypeOf(ms[0]).Elem()
		desc.Methods = append(desc.Methods, grpc.MethodDesc{
			MethodName: string(ms[0].ProtoReflect().Descriptor().Name()),
			// as the generated handlers: in := new(T); dec(in)
			Handler: func(_ any, _ context.Context, dec func(any) error, _ grpc.UnaryServerInterceptor) (any, error) {
				in := reflect.New(ty).Interface().(proto.Message)
				if err := dec(in); err != nil {
					return nil, err
				}
				got <- in
				return &emptypb.Empty{}, nil
			},
		})
	}
	lis, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	s := grpc.NewServer(opts...)
	s.RegisterService(desc, struct{}{})
	go s.Serve(lis)
	t.Cleanup(s.Stop)
	conn, err := grpc.NewClient(lis.Addr().String(), grpc.WithTransportCredentials(insecure.NewCredentials()))
	if err != nil {
		t.Fatal(err)
	}
	t.Cleanup(func() { conn.Close() })
	return conn, got
}

func forAll(t *testing.T, f func(t *testing.T, dec func() proto.Message)) {
	codecs := map[string][]grpc.ServerOption{
		"grpc": nil,
		"etcd": {grpc.CustomCodec(etcdCodec{})}, //nolint:staticcheck // as v3rpc.Server
	}
	for cn, opts := range codecs {
		conn, got := serve(t, opts...)
		for name, ms := range requests() {
			for i, m := range ms {
				t.Run(fmt.Sprintf("%s/%s/%d", cn, name, i), func(t *testing.T) {
					f(t, func() proto.Message { return decode(t, conn, got, m) })
				})
			}
		}
	}
}

func TestSequential(t *testing.T) {
	forAll(t, func(t *testing.T, dec func() proto.Message) {
		r := dec()
		n1 := proto.Size(r)
		check(t, "Size", r)
		n2 := proto.Size(r)
		check(t, "second Size", r)
		b, err := proto.Marshal(r)
		if err != nil {
			t.Fatal(err)
		}
		check(t, "Marshal after Size", r)
		if n1 != n2 || len(b) != n1 {
			t.Errorf("sizes %d, %d, Marshal %d bytes", n1, n2, len(b))
		}
		// Marshal first, on a fresh decoding
		r = dec()
		if b, err = proto.Marshal(r); err != nil || len(b) != n1 {
			t.Errorf("Marshal alone: %d bytes, want %d (%v)", len(b), n1, err)
		}
		check(t, "Marshal alone", r)
		// inside the InternalRaftRequest, as the server proposes it
		i := inRaft(dec())
		if b, err = proto.Marshal(i); err != nil {
			t.Fatal(err)
		}
		check(t, "Marshal of the InternalRaftRequest", i)
		if n := proto.Size(i); n != len(b) {
			t.Errorf("InternalRaftRequest: Size %d, Marshal %d bytes", n, len(b))
		}
		var back pb.InternalRaftRequest
		if err := proto.Unmarshal(b, &back); err != nil || !proto.Equal(&back, i) {
			t.Errorf("InternalRaftRequest does not round-trip: %v", err)
		}
	})
}

func TestConcurrent(t *testing.T) {
	forAll(t, func(t *testing.T, dec func() proto.Message) {
		i := inRaft(dec())
		r := proto.Clone(i).(*pb.InternalRaftRequest)
		wantOuter := proto.Size(r)
		inner := levels(i)[2:] // the outer message, its header, then the request
		if len(inner) == 0 {
			t.Fatal("no request")
		}
		req := inner[0].msg
		wantReq := proto.Size(proto.Clone(req))
		var wg sync.WaitGroup
		for g := 0; g < 8; g++ {
			wg.Add(1)
			go func() {
				defer wg.Done()
				for k := 0; k < 20; k++ {
					if g%2 == 0 {
						if n := proto.Size(req); n != wantReq {
							t.Errorf("concurrent Size %d, want %d", n, wantReq)
						}
					} else if b, err := proto.Marshal(i); err != nil || len(b) != wantOuter {
						t.Errorf("concurrent Marshal %d bytes, want %d (%v)", len(b), wantOuter, err)
					}
				}
			}()
		}
		wg.Wait()
		check(t, "concurrent", i)
	})
}

// sameAsFresh: i's encoding is that of a message of the same content built anew (never sized), its caches are
// right, and it round-trips.
func sameAsFresh(t *testing.T, when string, i *pb.InternalRaftRequest) {
	t.Helper()
	fresh := proto.Clone(i).(*pb.InternalRaftRequest)
	for _, l := range levels(fresh) {
		if *l.cache != 0 {
			t.Fatalf("%s: the fresh copy%s has a cached size", when, l.path)
		}
	}
	b, err := proto.Marshal(i)
	if err != nil {
		t.Fatal(err)
	}
	check(t, when, i)
	want, err := proto.Marshal(fresh)
	if err != nil {
		t.Fatal(err)
	}
	if !bytes.Equal(b, want) {
		t.Errorf("%s: %d bytes, a fresh message's %d", when, len(b), len(want))
	}
	var back pb.InternalRaftRequest
	if err := proto.Unmarshal(b, &back); err != nil || !proto.Equal(&back, i) {
		t.Errorf("%s: does not round-trip: %v", when, err)
	}
}

// TestServerWrites: the three requests the server writes between decoding and Marshal (v3_server.go's
// LeaseGrant, UserAdd, UserChangePassword), decoded by gRPC. The server sizes none of them before the write;
// Marshal is right even if something had (sized).
func TestServerWrites(t *testing.T) {
	conn, got := serve(t, grpc.CustomCodec(etcdCodec{})) //nolint:staticcheck // as v3rpc.Server
	const hash = "a much longer string than the password it replaces, as a bcrypt hash is"
	for _, sized := range []bool{false, true} {
		when := fmt.Sprintf("after the server's write (sized before: %v)", sized)
		dec := func(m proto.Message) proto.Message {
			r := decode(t, conn, got, m)
			if sized {
				proto.Size(r)
			}
			return r
		}
		g := dec(uf(&pb.LeaseGrantRequest{TTL: 1})).(*pb.LeaseGrantRequest)
		g.ID = 1 << 60
		sameAsFresh(t, when, inRaft(g))
		for _, o := range []*authpb.UserAddOptions{nil, {}, uf(&authpb.UserAddOptions{})} {
			u := dec(uf(&pb.AuthUserAddRequest{Name: "u", Password: "p", Options: o})).(*pb.AuthUserAddRequest)
			u.HashedPassword, u.Password = hash, ""
			sameAsFresh(t, when, inRaft(u))
		}
		c := dec(uf(&pb.AuthUserChangePasswordRequest{Name: "u", Password: "p"})).(*pb.AuthUserChangePasswordRequest)
		c.HashedPassword, c.Password = hash, ""
		sameAsFresh(t, when, inRaft(c))
	}
}

// TestReusedUserAddOptions: the in-process client's UserAddWithOptions (client/v3/auth.go) puts the caller's
// options object itself in the request, so the caller may change it and use it again, one call after the other:
// each Marshal is right although the object starts with the size cached by the one before.
func TestReusedUserAddOptions(t *testing.T) {
	o := &authpb.UserAddOptions{}
	cache := func() int32 { return *levels(o)[0].cache }
	var before int32
	for k := 0; k < 6; k++ {
		o.NoPassword = k%2 == 0
		if k > 0 && cache() != before {
			t.Fatal("the cache changed between the calls")
		}
		stale := cache()
		sameAsFresh(t, fmt.Sprintf("reused options, call %d", k), inRaft(&pb.AuthUserAddRequest{Name: "u", Options: o}))
		before = cache()
		if before == stale {
			t.Errorf("call %d: the options had no stale size to replace", k)
		}
	}
}
