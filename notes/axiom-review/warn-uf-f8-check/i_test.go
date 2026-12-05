package cx

import (
	"os"
	"os/exec"
	"runtime/debug"
	"strconv"
	"testing"
	"time"

	"go.etcd.io/etcd/api/v3/authpb"
	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/api/v3/membershippb"
	"go.etcd.io/etcd/server/v3/etcdserver/txn"
	"go.uber.org/zap"
	"google.golang.org/protobuf/reflect/protoreflect"
)

// varint encodes v minimally.
func varint(v uint64) []byte {
	var b []byte
	for v >= 0x80 {
		b = append(b, byte(v)|0x80)
		v >>= 7
	}
	return append(b, byte(v))
}

// pad10 writes v as a 10-byte (non-minimal) varint, as IsVarint allows (v < 2^63 here).
func pad10(v uint64) []byte {
	b := make([]byte, 10)
	for i := 0; i < 9; i++ {
		b[i] = byte(v&0x7f) | 0x80
		v >>= 7
	}
	b[9] = byte(v)
	return b
}

// edgeUf: bytes ufWire admits at a level declaring no field 500..504: every wire type, the
// extremes of IsVarint/TagOk, groups nested 10001 deep (outer tag minimal, inner tags verbatim).
func edgeUf() protoreflect.RawFields {
	var b []byte
	// 500 varint 2^64-1 (10 bytes, last 0x01)
	b = append(b, varint(500*8+0)...)
	b = append(b, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0x01)
	// 501 fixed64, 502 fixed32
	b = append(b, varint(501*8+1)...)
	b = append(b, 1, 2, 3, 4, 5, 6, 7, 8)
	b = append(b, varint(502*8+5)...)
	b = append(b, 1, 2, 3, 4)
	// 503 LEN, length 3 as a 10-byte varint
	b = append(b, varint(503*8+2)...)
	b = append(b, pad10(3)...)
	b = append(b, 'a', 0xff, 'c')
	// 504 group: inner field number 2^31-1 varint, its tag a 10-byte varint; then 10000 nested groups of
	// field 1 (10001 deep with the outer); end tags denormalized at the innermost and the outer.
	b = append(b, varint(504*8+3)...)
	b = append(b, pad10(uint64(1<<31-1)*8+0)...)
	b = append(b, 0x07)
	for i := 0; i < 10000; i++ {
		b = append(b, 0x0b)
	}
	for i := 0; i < 10000; i++ {
		if i == 0 {
			b = append(b, 0x8c, 0x80, 0x80, 0x00)
		} else {
			b = append(b, 0x0c)
		}
	}
	b = append(b, pad10(504*8+4)...)
	return protoreflect.RawFields(b)
}

func setUf(m interface{ ProtoReflect() protoreflect.Message }) {
	m.ProtoReflect().SetUnknown(edgeUf())
}

// I1: the edge-case unknown fields at every level each branch formats with prototext.
func TestI1EdgeUfEveryLevel(t *testing.T) {
	// LeaseGrant branch: the header.
	h := &pb.RequestHeader{ID: 1}
	setUf(h)
	warnFailed(&pb.InternalRaftRequest{Header: h, LeaseGrant: &pb.LeaseGrantRequest{TTL: 1}})

	// Txn branch, nested: Compare (non-Value), RequestOp with range and delete members, a nested txn's.
	mk := func() *pb.TxnRequest {
		c := &pb.Compare{Key: []byte("k"), TargetUnion: &pb.Compare_Version{Version: 1}}
		setUf(c)
		rr := &pb.RangeRequest{Key: []byte("k")}
		setUf(rr)
		op1 := &pb.RequestOp{Request: &pb.RequestOp_RequestRange{RequestRange: rr}}
		setUf(op1)
		dr := &pb.DeleteRangeRequest{Key: []byte("k")}
		setUf(dr)
		op2 := &pb.RequestOp{Request: &pb.RequestOp_RequestDeleteRange{RequestDeleteRange: dr}}
		setUf(op2)
		tr := &pb.TxnRequest{Compare: []*pb.Compare{c}, Success: []*pb.RequestOp{op1}, Failure: []*pb.RequestOp{op2}}
		setUf(tr)
		return tr
	}
	inner := mk()
	outer := mk()
	op3 := &pb.RequestOp{Request: &pb.RequestOp_RequestTxn{RequestTxn: inner}}
	setUf(op3)
	outer.Success = append(outer.Success, op3, op3) // aliased operation
	outer.Failure = append(outer.Failure, outer.Success[0])
	warnFailed(&pb.InternalRaftRequest{Header: h, Txn: outer})

	// Default branch: every nested level of the four requests with nested messages, at once.
	lc := &pb.LeaseCheckpoint{ID: 1}
	setUf(lc)
	lcr := &pb.LeaseCheckpointRequest{Checkpoints: []*pb.LeaseCheckpoint{lc, lc}}
	setUf(lcr)
	perm := &authpb.Permission{Key: []byte("k")}
	setUf(perm)
	gp := &pb.AuthRoleGrantPermissionRequest{Name: "r", Perm: perm}
	setUf(gp)
	at := &membershippb.Attributes{Name: "n"}
	setUf(at)
	ma := &membershippb.ClusterMemberAttrSetRequest{Member_ID: 1, MemberAttributes: at}
	setUf(ma)
	rng := &pb.RangeRequest{Key: []byte("k")}
	setUf(rng)
	r := &pb.InternalRaftRequest{Header: h, LeaseCheckpoint: lcr, AuthRoleGrantPermission: gp,
		ClusterMemberAttrSet: ma, Range: rng, Compaction: &pb.CompactionRequest{Revision: 1}}
	setUf(r)
	warnFailed(r)
	txn.WarnOfExpensiveRequest(zap.NewNop(), -time.Hour, time.Now(), &pb.InternalRaftStringer{Request: r}, r, nil) // resp aliasing the request
	t.Log("ok")
}

// I2: a transaction nested `depth` deep (every premise: decoded shape, no unknown fields; the pre does not
// bound the depth, irrUfValid has no `marshals`). Child process: SetMaxStack from the environment.
func deepTxn(depth int) *pb.TxnRequest {
	t := &pb.TxnRequest{}
	for i := 0; i < depth; i++ {
		t = &pb.TxnRequest{Success: []*pb.RequestOp{{Request: &pb.RequestOp_RequestTxn{RequestTxn: t}}}}
	}
	return t
}

func TestI2Child(t *testing.T) {
	ds := os.Getenv("I2_DEPTH")
	if ds == "" {
		t.Skip("child only")
	}
	d, _ := strconv.Atoi(ds)
	if ms := os.Getenv("I2_MAXSTACK"); ms != "" {
		m, _ := strconv.Atoi(ms)
		debug.SetMaxStack(m)
	}
	r := &pb.InternalRaftRequest{Txn: deepTxn(d)}
	warnFailed(r)
	t.Log("ok")
}

func TestI2DeepTxnStack(t *testing.T) {
	run := func(depth, maxStack int) bool {
		cmd := exec.Command(os.Args[0], "-test.run", "^TestI2Child$", "-test.v")
		cmd.Env = append(os.Environ(), "I2_DEPTH="+strconv.Itoa(depth), "I2_MAXSTACK="+strconv.Itoa(maxStack))
		out, err := cmd.CombinedOutput()
		ok := err == nil
		if !ok {
			s := string(out)
			if len(s) > 300 {
				s = s[:300]
			}
			t.Logf("depth %d maxstack %d: FAILED: %s", depth, maxStack, s)
		} else {
			t.Logf("depth %d maxstack %d: ok", depth, maxStack)
		}
		return ok
	}
	const ms = 8 << 20
	lo, hi := 1, 1<<20
	for hi-lo > 64 {
		mid := (lo + hi) / 2
		if run(mid, ms) {
			lo = mid
		} else {
			hi = mid
		}
	}
	t.Logf("8 MiB stack overflows between depth %d and %d: ~%d bytes/level; default 1 GB limit ~ depth %d",
		lo, hi, ms/hi, (1000000000/(ms/hi)))
}

// I1 sanity: the bytes are really formatted (the header's String shows them).
func TestI1Sanity(t *testing.T) {
	h := &pb.RequestHeader{ID: 1}
	setUf(h)
	s := (&pb.InternalRaftStringer{Request: &pb.InternalRaftRequest{Header: h, LeaseGrant: &pb.LeaseGrantRequest{TTL: 1}}}).String()
	t.Logf("len %d, prefix %.120q", len(s), s)
}
