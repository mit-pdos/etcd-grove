package leasemodels

// Review s11l (grpc lead 11, #81): the six old trusted Lease models (PerTypeLease.lean regs).
// The reply models' `send` (leaseGrantRespMsg, leaseTTLRespMsg, leaseLeasesRespMsg) holds the
// program fields read-only, field by field, and nothing of either level's `unknownFields`; the
// registration claims the client then decodes `recv` at the same model. A reply whose unknown
// fields hold well-formed records of KNOWN field numbers (set with SetUnknown) is marshaled by the
// server after the known fields, and the client's decoder applies them: last-wins for a scalar,
// merge for the header, append for a repeated field. The server uses etcd's own codec
// (server/etcdserver/api/v3rpc/codec.go: golang/protobuf's proto.Marshal), the client grpc's default.

import (
	"context"
	"net"
	"strings"
	"sync/atomic"
	"testing"

	protov1 "github.com/golang/protobuf/proto" //nolint:staticcheck
	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"google.golang.org/grpc"
	"google.golang.org/grpc/credentials/insecure"
	"google.golang.org/protobuf/encoding/protowire"
	"google.golang.org/protobuf/proto"
	"google.golang.org/protobuf/reflect/protoreflect"
)

// etcd's server codec, verbatim (v3rpc/codec.go, minus the metrics).
type codec struct{}

func (c *codec) Marshal(v any) ([]byte, error)      { return protov1.Marshal(v.(protov1.Message)) }
func (c *codec) Unmarshal(data []byte, v any) error { return protov1.Unmarshal(data, v.(protov1.Message)) }
func (c *codec) String() string                     { return "proto" }

type leaseSrv struct {
	pb.UnimplementedLeaseServer
	grant  func() *pb.LeaseGrantResponse
	ttl    func() *pb.LeaseTimeToLiveResponse
	leases func() *pb.LeaseLeasesResponse
}

func (s *leaseSrv) LeaseGrant(ctx context.Context, r *pb.LeaseGrantRequest) (*pb.LeaseGrantResponse, error) {
	return s.grant(), nil
}
func (s *leaseSrv) LeaseTimeToLive(ctx context.Context, r *pb.LeaseTimeToLiveRequest) (*pb.LeaseTimeToLiveResponse, error) {
	return s.ttl(), nil
}
func (s *leaseSrv) LeaseLeases(ctx context.Context, r *pb.LeaseLeasesRequest) (*pb.LeaseLeasesResponse, error) {
	return s.leases(), nil
}

func serve(t *testing.T, s *leaseSrv) (pb.LeaseClient, func()) {
	lis, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		t.Fatal(err)
	}
	gs := grpc.NewServer(grpc.CustomCodec(&codec{})) //nolint:staticcheck // as etcd's v3rpc.Server
	pb.RegisterLeaseServer(gs, s)
	go gs.Serve(lis)
	cc, err := grpc.NewClient(lis.Addr().String(), grpc.WithTransportCredentials(insecure.NewCredentials()))
	if err != nil {
		t.Fatal(err)
	}
	return pb.NewLeaseClient(cc), func() { cc.Close(); gs.Stop() }
}

func varintRec(num protowire.Number, v uint64) []byte {
	b := protowire.AppendTag(nil, num, protowire.VarintType)
	return protowire.AppendVarint(b, v)
}

func setUF(m proto.Message, b []byte) { m.ProtoReflect().SetUnknown(protoreflect.RawFields(b)) }

// Server's reply, at the model m = {hdr.revision = 5, id = 7, ttl = 10, err = ""}: every field of
// leaseGrantRespMsg holds (they are never written after construction). Its unknown fields carry
// ID = 0 (field 2), TTL = 99 (field 3); its header's, Revision = 1 (field 3).
func grantReply() *pb.LeaseGrantResponse {
	h := &pb.ResponseHeader{ClusterId: 1, MemberId: 2, Revision: 5, RaftTerm: 3}
	setUF(h, varintRec(3, 1))
	r := &pb.LeaseGrantResponse{Header: h, ID: 7, TTL: 10}
	setUF(r, append(varintRec(2, 0), varintRec(3, 99)...))
	return r
}

func TestGrantUnknownOverridesRecv(t *testing.T) {
	cl, stop := serve(t, &leaseSrv{grant: grantReply})
	defer stop()
	out, err := cl.LeaseGrant(context.Background(), &pb.LeaseGrantRequest{TTL: 10})
	if err != nil {
		t.Fatal(err)
	}
	t.Logf("client decoded: ID=%d TTL=%d Header.Revision=%d", out.ID, out.TTL, out.Header.Revision)
	// What a program proved against recv = leaseGrantRespMsg out m would assert:
	if out.ID != 7 || out.TTL != 10 || out.Header.Revision != 5 {
		panic("recv: the decoded reply is not the model the server's send held")
	}
}

func TestTTLUnknownOverridesRecv(t *testing.T) {
	cl, stop := serve(t, &leaseSrv{ttl: func() *pb.LeaseTimeToLiveResponse {
		r := &pb.LeaseTimeToLiveResponse{Header: &pb.ResponseHeader{Revision: 5}, ID: 7, TTL: 10, GrantedTTL: 10}
		setUF(r, varintRec(2, 8)) // ID = 8
		return r
	}})
	defer stop()
	out, err := cl.LeaseTimeToLive(context.Background(), &pb.LeaseTimeToLiveRequest{ID: 7})
	if err != nil {
		t.Fatal(err)
	}
	t.Logf("client decoded: ID=%d (asked 7)", out.ID)
	if out.ID != 7 {
		panic("recv: TimeToLive reply about another lease than the one the server's send held")
	}
}

func TestLeasesUnknownDuplicates(t *testing.T) {
	cl, stop := serve(t, &leaseSrv{leases: func() *pb.LeaseLeasesResponse {
		st, _ := proto.Marshal(&pb.LeaseStatus{ID: 1})
		uf := protowire.AppendTag(nil, 2, protowire.BytesType)
		uf = protowire.AppendBytes(uf, st)
		r := &pb.LeaseLeasesResponse{Header: &pb.ResponseHeader{Revision: 5}, Leases: []*pb.LeaseStatus{{ID: 1}}}
		setUF(r, uf)
		return r
	}})
	defer stop()
	out, err := cl.LeaseLeases(context.Background(), &pb.LeaseLeasesRequest{})
	if err != nil {
		t.Fatal(err)
	}
	ids := []int64{}
	for _, l := range out.Leases {
		ids = append(ids, l.ID)
	}
	t.Logf("client decoded leases: %v (server's send: [1])", ids)
	// examples/etcd/lease's Main checks that a LeaseLeases reply lists no lease twice.
	if len(ids) != 1 {
		panic("recv: ps.length = m.ids.length fails; lease listed twice")
	}
}

// F7's other half: malformed unknown bytes. protobuf-go's marshal copies them without checking;
// the client's decode fails: an error, not a panic.
func TestMalformedUnknownIsAnError(t *testing.T) {
	cl, stop := serve(t, &leaseSrv{grant: func() *pb.LeaseGrantResponse {
		r := &pb.LeaseGrantResponse{Header: &pb.ResponseHeader{}, ID: 7}
		setUF(r, []byte{0x80})
		return r
	}})
	defer stop()
	_, err := cl.LeaseGrant(context.Background(), &pb.LeaseGrantRequest{TTL: 10})
	t.Logf("client error: %v", err)
	if err == nil {
		t.Fatal("expected an error")
	}
}

// Keys elements: leaseTTLRespMsg holds `Keys ↦□ ks` but not ks's elements; a handler may keep
// writing them (another goroutine) while grpc marshals the reply. Run with -race for the report;
// without -race it tries for a torn []byte header (nil pointer with a large length) in the marshal.
func TestTTLKeysElementRace(t *testing.T) {
	big := []byte(strings.Repeat("k", 1<<20))
	var stopping atomic.Bool
	cl, stop := serve(t, &leaseSrv{ttl: func() *pb.LeaseTimeToLiveResponse {
		kbs := [][]byte{big}
		r := &pb.LeaseTimeToLiveResponse{Header: &pb.ResponseHeader{}, ID: 7, Keys: kbs}
		go func() { // the handler's goroutine keeps the elements it owns
			for i := 0; i < 20000 && !stopping.Load(); i++ {
				if i%2 == 0 {
					kbs[0] = nil
				} else {
					kbs[0] = big
				}
			}
		}()
		return r
	}})
	defer stop()
	defer stopping.Store(true)
	for i := 0; i < 2000; i++ {
		if _, err := cl.LeaseTimeToLive(context.Background(), &pb.LeaseTimeToLiveRequest{ID: 7, Keys: true}); err != nil {
			t.Fatal(err)
		}
	}
}
