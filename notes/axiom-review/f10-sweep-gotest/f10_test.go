package gotest

// F10 class sweep (notes/axiom-review/f10-sweep.md; #81, coordinator-E #85 7443916736).
//
// For every message type of the 34 registered grpc models (PerType{KV,KVRest,Txn,Lease,Auth}.lean,
// PerTypeLeaseKeepAlive.lean, PerTypeWatch.lean), and for every populated message level of a
// representative message (the outer message, its header, nested requests, list elements, oneof
// payloads), this test sets that level's unknown fields to ONE well-formed record whose field number
// is a field the level declares, encodes the message with the sender's codec and decodes it with the
// receiver's:
//
//   - a request: the client's codec is grpc's default (protobuf-go v2 `proto.Marshal`), the server's
//     etcd's own (server/etcdserver/api/v3rpc/codec.go: golang/protobuf's `proto.Unmarshal`);
//   - a reply: the server marshals with etcd's codec, the client decodes with grpc's default.
//
// The decoded message differs from the sent one with its unknown fields dropped (the model `m` a
// field-by-field `send` holds): a scalar takes the later value, a repeated field gains an element,
// an absent message field or another oneof case becomes present. So a model whose `send` leaves a
// level's `unknownFields` unconstrained claims `recv` at an `m` the receiver does not decode.
// TestTxnEndToEnd runs one case through a real grpc server with etcd's codec.

import (
	"context"
	"fmt"
	"net"
	"testing"

	protov1 "github.com/golang/protobuf/proto" //nolint:staticcheck
	"go.etcd.io/etcd/api/v3/authpb"
	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/api/v3/mvccpb"
	"google.golang.org/grpc"
	"google.golang.org/grpc/credentials/insecure"
	"google.golang.org/grpc/encoding"
	gproto "google.golang.org/grpc/encoding/proto"
	"google.golang.org/protobuf/encoding/prototext"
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

// A step of a path from the root to a level: a field, and an index if the field is a list.
type step struct {
	fd  protoreflect.FieldDescriptor
	idx int
}

func at(m protoreflect.Message, path []step) protoreflect.Message {
	for _, s := range path {
		v := m.Get(s.fd)
		if s.fd.IsList() {
			m = v.List().Get(s.idx).Message()
		} else {
			m = v.Message()
		}
	}
	return m
}

// Every populated message level of m, as paths from m.
func levels(m protoreflect.Message, path []step, out *[][]step) {
	*out = append(*out, append([]step(nil), path...))
	m.Range(func(fd protoreflect.FieldDescriptor, v protoreflect.Value) bool {
		if fd.Kind() != protoreflect.MessageKind || fd.IsMap() {
			return true
		}
		if fd.IsList() {
			for i := 0; i < v.List().Len(); i++ {
				levels(v.List().Get(i).Message(), append(path, step{fd, i}), out)
			}
		} else {
			levels(v.Message(), append(path, step{fd, 0}), out)
		}
		return true
	})
}

// One well-formed record of a field the level declares, with a value other than the level's: a
// populated scalar if there is one (its value changed), else a declared field not populated (a
// scalar at a non-default value, a message field present and empty).
func record(m protoreflect.Message) (protoreflect.FieldDescriptor, []byte) {
	var pick protoreflect.FieldDescriptor
	m.Range(func(fd protoreflect.FieldDescriptor, v protoreflect.Value) bool {
		if fd.Kind() != protoreflect.MessageKind && fd.Kind() != protoreflect.GroupKind {
			pick = fd
			return false
		}
		return true
	})
	if pick == nil {
		fs := m.Descriptor().Fields()
		for i := 0; i < fs.Len(); i++ {
			if !m.Has(fs.Get(i)) {
				pick = fs.Get(i)
				break
			}
		}
	}
	if pick == nil { // every declared field populated, all messages: a repeated one gains an element
		fs := m.Descriptor().Fields()
		for i := 0; i < fs.Len(); i++ {
			if fs.Get(i).IsList() && fs.Get(i).Kind() == protoreflect.MessageKind {
				pick = fs.Get(i)
				break
			}
		}
	}
	if pick == nil { // a singular message present: a record of it, merged into it at the receiver
		fs := m.Descriptor().Fields()
		for i := 0; i < fs.Len(); i++ {
			fd := fs.Get(i)
			if !fd.IsList() && fd.Kind() == protoreflect.MessageKind && m.Has(fd) {
				if _, inner := record(m.Get(fd).Message()); inner != nil {
					b := protowire.AppendTag(nil, fd.Number(), protowire.BytesType)
					return fd, protowire.AppendBytes(b, inner)
				}
			}
		}
	}
	if pick == nil {
		return nil, nil
	}
	n := pick.Number()
	switch pick.Kind() {
	case protoreflect.BoolKind, protoreflect.EnumKind, protoreflect.Int32Kind, protoreflect.Int64Kind,
		protoreflect.Uint32Kind, protoreflect.Uint64Kind:
		var cur uint64
		if !pick.IsList() && m.Has(pick) {
			switch pick.Kind() {
			case protoreflect.BoolKind:
				if m.Get(pick).Bool() {
					cur = 1
				}
			case protoreflect.EnumKind:
				cur = uint64(m.Get(pick).Enum())
			case protoreflect.Int32Kind, protoreflect.Int64Kind:
				cur = uint64(m.Get(pick).Int())
			default:
				cur = m.Get(pick).Uint()
			}
		}
		nv := cur + 1
		if pick.Kind() == protoreflect.BoolKind {
			nv = 1 - cur
		}
		b := protowire.AppendTag(nil, n, protowire.VarintType)
		return pick, protowire.AppendVarint(b, nv)
	case protoreflect.StringKind, protoreflect.BytesKind:
		b := protowire.AppendTag(nil, n, protowire.BytesType)
		return pick, protowire.AppendBytes(b, []byte("injected"))
	case protoreflect.MessageKind:
		b := protowire.AppendTag(nil, n, protowire.BytesType)
		return pick, protowire.AppendBytes(b, nil)
	}
	return nil, nil
}

func clearUF(m protoreflect.Message) {
	m.SetUnknown(nil)
	m.Range(func(fd protoreflect.FieldDescriptor, v protoreflect.Value) bool {
		if fd.Kind() == protoreflect.MessageKind && !fd.IsMap() {
			if fd.IsList() {
				for i := 0; i < v.List().Len(); i++ {
					clearUF(v.List().Get(i).Message())
				}
			} else {
				clearUF(v.Message())
			}
		}
		return true
	})
}

func pathStr(p []step) string {
	s := "."
	for _, x := range p {
		if x.fd.IsList() {
			s += fmt.Sprintf("%s[%d].", x.fd.Name(), x.idx)
		} else {
			s += string(x.fd.Name()) + "."
		}
	}
	return s
}

type tcase struct {
	name string
	req  bool // a request (client v2 -> server etcd codec); else a reply
	msg  proto.Message
}

func hdr() *pb.ResponseHeader {
	return &pb.ResponseHeader{ClusterId: 1, MemberId: 2, Revision: 5, RaftTerm: 3}
}

func kv() *mvccpb.KeyValue {
	return &mvccpb.KeyValue{Key: []byte("k"), CreateRevision: 2, ModRevision: 4, Version: 2, Value: []byte("v"), Lease: 7}
}

func txnReq() *pb.TxnRequest {
	inner := &pb.TxnRequest{
		Compare: []*pb.Compare{{Result: pb.Compare_EQUAL, Target: pb.Compare_VERSION, Key: []byte("b"),
			TargetUnion: &pb.Compare_Version{Version: 1}}},
		Success: []*pb.RequestOp{{Request: &pb.RequestOp_RequestRange{RequestRange: &pb.RangeRequest{Key: []byte("b")}}}},
	}
	return &pb.TxnRequest{
		Compare: []*pb.Compare{{Result: pb.Compare_GREATER, Target: pb.Compare_MOD, Key: []byte("a"),
			TargetUnion: &pb.Compare_ModRevision{ModRevision: 3}}},
		Success: []*pb.RequestOp{
			{Request: &pb.RequestOp_RequestPut{RequestPut: &pb.PutRequest{Key: []byte("a"), Value: []byte("1")}}},
			{Request: &pb.RequestOp_RequestTxn{RequestTxn: inner}},
		},
		Failure: []*pb.RequestOp{{Request: &pb.RequestOp_RequestDeleteRange{RequestDeleteRange: &pb.DeleteRangeRequest{Key: []byte("a")}}}},
	}
}

func cases() []tcase {
	return []tcase{
		// requests
		{"PutRequest", true, &pb.PutRequest{Key: []byte("k"), Value: []byte("v"), Lease: 7}},
		{"RangeRequest", true, &pb.RangeRequest{Key: []byte("a"), RangeEnd: []byte("z"), Limit: 10}},
		{"DeleteRangeRequest", true, &pb.DeleteRangeRequest{Key: []byte("a"), RangeEnd: []byte("z")}},
		{"CompactionRequest", true, &pb.CompactionRequest{Revision: 4}},
		{"TxnRequest", true, txnReq()},
		{"LeaseGrantRequest", true, &pb.LeaseGrantRequest{TTL: 10, ID: 7}},
		{"LeaseRevokeRequest", true, &pb.LeaseRevokeRequest{ID: 7}},
		{"LeaseTimeToLiveRequest", true, &pb.LeaseTimeToLiveRequest{ID: 7, Keys: true}},
		{"LeaseLeasesRequest", true, &pb.LeaseLeasesRequest{}},
		{"LeaseKeepAliveRequest", true, &pb.LeaseKeepAliveRequest{ID: 7}},
		{"AuthEnableRequest", true, &pb.AuthEnableRequest{}},
		{"AuthenticateRequest", true, &pb.AuthenticateRequest{Name: "u", Password: "p"}},
		{"AuthUserAddRequest", true, &pb.AuthUserAddRequest{Name: "u", Password: "p",
			Options: &authpb.UserAddOptions{NoPassword: false}}},
		{"AuthUserGrantRoleRequest", true, &pb.AuthUserGrantRoleRequest{User: "u", Role: "r"}},
		{"AuthRoleAddRequest", true, &pb.AuthRoleAddRequest{Name: "r"}},
		{"AuthRoleGrantPermissionRequest", true, &pb.AuthRoleGrantPermissionRequest{Name: "r",
			Perm: &authpb.Permission{PermType: authpb.Permission_READ, Key: []byte("a"), RangeEnd: []byte("b")}}},
		{"WatchRequest/create", true, &pb.WatchRequest{RequestUnion: &pb.WatchRequest_CreateRequest{
			CreateRequest: &pb.WatchCreateRequest{Key: []byte("a"), RangeEnd: []byte("z"), StartRevision: 3, WatchId: 1}}}},
		{"WatchRequest/cancel", true, &pb.WatchRequest{RequestUnion: &pb.WatchRequest_CancelRequest{
			CancelRequest: &pb.WatchCancelRequest{WatchId: 1}}}},
		{"WatchRequest/progress", true, &pb.WatchRequest{RequestUnion: &pb.WatchRequest_ProgressRequest{
			ProgressRequest: &pb.WatchProgressRequest{}}}},
		// replies
		{"PutResponse", false, &pb.PutResponse{Header: hdr(), PrevKv: kv()}},
		{"RangeResponse", false, &pb.RangeResponse{Header: hdr(), Kvs: []*mvccpb.KeyValue{kv()}, Count: 1}},
		{"DeleteRangeResponse", false, &pb.DeleteRangeResponse{Header: hdr(), Deleted: 1, PrevKvs: []*mvccpb.KeyValue{kv()}}},
		{"CompactionResponse", false, &pb.CompactionResponse{Header: hdr()}},
		{"TxnResponse", false, &pb.TxnResponse{Header: hdr(), Succeeded: true, Responses: []*pb.ResponseOp{
			{Response: &pb.ResponseOp_ResponseRange{ResponseRange: &pb.RangeResponse{Header: hdr(), Kvs: []*mvccpb.KeyValue{kv()}, Count: 1}}},
			{Response: &pb.ResponseOp_ResponseTxn{ResponseTxn: &pb.TxnResponse{Header: hdr(), Succeeded: false}}},
		}}},
		{"LeaseGrantResponse", false, &pb.LeaseGrantResponse{Header: hdr(), ID: 7, TTL: 10}},
		{"LeaseRevokeResponse", false, &pb.LeaseRevokeResponse{Header: hdr()}},
		{"LeaseTimeToLiveResponse", false, &pb.LeaseTimeToLiveResponse{Header: hdr(), ID: 7, TTL: 5, GrantedTTL: 10,
			Keys: [][]byte{[]byte("k")}}},
		{"LeaseLeasesResponse", false, &pb.LeaseLeasesResponse{Header: hdr(), Leases: []*pb.LeaseStatus{{ID: 1}, {ID: 2}}}},
		{"LeaseKeepAliveResponse", false, &pb.LeaseKeepAliveResponse{Header: hdr(), ID: 7, TTL: 10}},
		{"AuthEnableResponse", false, &pb.AuthEnableResponse{Header: hdr()}},
		{"AuthenticateResponse", false, &pb.AuthenticateResponse{Header: hdr(), Token: "tok"}},
		{"AuthUserAddResponse", false, &pb.AuthUserAddResponse{Header: hdr()}},
		{"AuthUserGrantRoleResponse", false, &pb.AuthUserGrantRoleResponse{Header: hdr()}},
		{"AuthRoleAddResponse", false, &pb.AuthRoleAddResponse{Header: hdr()}},
		{"AuthRoleGrantPermissionResponse", false, &pb.AuthRoleGrantPermissionResponse{Header: hdr()}},
		{"WatchResponse", false, &pb.WatchResponse{Header: hdr(), WatchId: 1, Created: false,
			Events: []*mvccpb.Event{{Type: mvccpb.PUT, Kv: kv(), PrevKv: kv()}}}},
	}
}

func roundTrip(t *testing.T, req bool, sent proto.Message) proto.Message {
	var b []byte
	var err error
	if req {
		b, err = proto.Marshal(sent) // grpc's default codec (encoding/proto: proto.MarshalOptions{}.MarshalAppend)
	} else {
		b, err = etcdCodec{}.Marshal(sent)
	}
	if err != nil {
		t.Fatal(err)
	}
	got := sent.ProtoReflect().New().Interface()
	if req {
		err = etcdCodec{}.Unmarshal(b, got)
	} else {
		err = proto.Unmarshal(b, got)
	}
	if err != nil {
		t.Fatal(err)
	}
	return got
}

func show(fd protoreflect.FieldDescriptor, v protoreflect.Value) string {
	switch {
	case fd.IsList():
		return fmt.Sprintf("%d elements", v.List().Len())
	case fd.Kind() == protoreflect.MessageKind:
		return "{" + prototext.MarshalOptions{}.Format(v.Message().Interface()) + "}"
	case fd.Kind() == protoreflect.BytesKind:
		return fmt.Sprintf("%q", v.Bytes())
	}
	return v.String()
}

// TestUnknownKnownField: every level of every message, attacked one at a time.
func TestUnknownKnownField(t *testing.T) {
	for _, c := range cases() {
		var ls [][]step
		levels(c.msg.ProtoReflect(), nil, &ls)
		for _, p := range ls {
			sent := proto.Clone(c.msg)
			lvl := at(sent.ProtoReflect(), p)
			fd, rec := record(lvl)
			if fd == nil {
				t.Logf("%-32s %-40s empty message: no declared field to inject", c.name, pathStr(p))
				continue
			}
			lvl.SetUnknown(protoreflect.RawFields(rec))
			got := roundTrip(t, c.req, sent)
			model := proto.Clone(sent)
			clearUF(model.ProtoReflect()) // what a field-by-field send holds: m
			clearUF(got.ProtoReflect())
			if proto.Equal(model, got) {
				t.Errorf("%s %s: field %s injected, decoded unchanged", c.name, pathStr(p), fd.Name())
				continue
			}
			t.Logf("%-32s %-48s unknown %-14s -> decoded %s", c.name, pathStr(p), fd.Name(),
				show(fd, at(got.ProtoReflect(), p).Get(fd)))
		}
	}
}

type kvSrv struct {
	pb.UnimplementedKVServer
	got chan *pb.TxnRequest
}

func (s *kvSrv) Txn(ctx context.Context, r *pb.TxnRequest) (*pb.TxnResponse, error) {
	s.got <- r
	return &pb.TxnResponse{Header: hdr()}, nil
}

// TestTxnEndToEnd: the nested Txn's inner compare's version, injected at that level by the
// client, arrives changed at a real grpc server running etcd's codec.
func TestTxnEndToEnd(t *testing.T) {
	lis, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	gs := grpc.NewServer(grpc.CustomCodec(etcdCodec{})) //nolint:staticcheck // as etcd's v3rpc.Server
	s := &kvSrv{got: make(chan *pb.TxnRequest, 1)}
	pb.RegisterKVServer(gs, s)
	go gs.Serve(lis)
	defer gs.Stop()
	cc, err := grpc.NewClient(lis.Addr().String(), grpc.WithTransportCredentials(insecure.NewCredentials()))
	if err != nil {
		t.Fatal(err)
	}
	defer cc.Close()
	r := txnReq()
	cmp := r.Success[1].GetRequestTxn().Compare[0]
	cmp.ProtoReflect().SetUnknown(protoreflect.RawFields(protowire.AppendVarint(protowire.AppendTag(nil, 4, protowire.VarintType), 9)))
	if _, err := pb.NewKVClient(cc).Txn(context.Background(), r); err != nil {
		t.Fatal(err)
	}
	got := <-s.got
	v := got.Success[1].GetRequestTxn().Compare[0].GetVersion()
	t.Logf("sent inner compare version %d (model), server decoded %d", cmp.GetVersion(), v)
	if v == cmp.GetVersion() {
		t.Fatal("expected the injected version")
	}
}

// TestTxnSizeAmplifiedByUnknownFields: `ProtoMsg.wireLen`'s bound (`txnWireLen`) does not count a
// nested level's unknown fields, and `txnReqAt` holds the nested requests read-only, so they may
// be shared. 2^20 `RequestOp`s pointing to one put whose unknown fields hold one 2^28-byte record
// of an undeclared field (valid wire format) have a `txnWireLen` near 2^28 (key, value and slack
// per operation: below `grpcMsgMax = 2^32`, so `Invoke`'s premise holds), while `proto.Size`
// counts the shared put at each reference (2^48 and more). grpc's codec allocates `proto.Size`
// bytes before its size check: the allocation panics (above Go's `maxAlloc`).
func TestTxnSizeAmplifiedByUnknownFields(t *testing.T) {
	const n = 1 << 20
	const ufLen = 1 << 28
	payload := make([]byte, ufLen-16)
	uf := protowire.AppendTag(nil, 100, protowire.BytesType) // field 100: undeclared in PutRequest
	uf = protowire.AppendBytes(uf, payload)
	put := &pb.PutRequest{Key: []byte("k"), Value: []byte("v")}
	put.ProtoReflect().SetUnknown(protoreflect.RawFields(uf))
	op := &pb.RequestOp{Request: &pb.RequestOp_RequestPut{RequestPut: put}}
	ops := make([]*pb.RequestOp, n)
	for i := range ops {
		ops[i] = op
	}
	req := &pb.TxnRequest{Success: ops}
	sz := proto.Size(req)
	t.Logf("proto.Size = %d (about 2^%d); the model counts key+value+256 per operation: %d in all",
		sz, bits(sz), n*(1+1+256))
	defer func() {
		r := recover()
		t.Logf("grpc's proto codec Marshal: recovered %v", r)
		if r == nil {
			t.Fatal("expected a panic")
		}
	}()
	_, _ = encoding.GetCodecV2(gproto.Name).Marshal(req)
}

func bits(n int) int {
	b := 0
	for ; n > 1; n >>= 1 {
		b++
	}
	return b
}
