package statsrev

import (
	"fmt"
	"sync"
	"testing"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"google.golang.org/protobuf/encoding/protowire"
	"google.golang.org/protobuf/proto"
)

func try(t *testing.T, name string, f func() string) {
	defer func() {
		if r := recover(); r != nil {
			t.Errorf("%s: PANIC %v", name, r)
		}
	}()
	s := f()
	if len(s) > 80 {
		s = s[:80] + "..."
	}
	t.Logf("%s: ok %q", name, s)
}

func setUF(m proto.Message, uf []byte) { m.ProtoReflect().SetUnknown(uf) }

// ufWire-shaped inputs: well-formed, minimal outer tags, routed (incl. known number, wrong wire type).
func TestDelRangeUfWire(t *testing.T) {
	cases := map[string][]byte{}
	cases["known-num-wrong-type"] = protowire.AppendVarint(protowire.AppendTag(nil, 1, protowire.VarintType), 5)
	b := protowire.AppendTag(nil, (1<<29)-1, protowire.Fixed32Type)
	b = append(b, 1, 2, 3, 4)
	b = protowire.AppendTag(b, 99, protowire.Fixed64Type)
	b = append(b, 1, 2, 3, 4, 5, 6, 7, 8)
	cases["fixed"] = b
	b = protowire.AppendTag(nil, 7, protowire.BytesType)
	b = append(b, 0x82, 0x00, 0xff, 0xfe)
	cases["nonmin-len-badutf8"] = b
	in := []byte{}
	in = protowire.AppendVarint(in, uint64((1<<31)-1)<<3|0)
	in = protowire.AppendVarint(in, 3)
	in = append(in, 0x88, 0x80, 0x00, 0x01)
	g := protowire.AppendTag(nil, 9, protowire.StartGroupType)
	g = append(g, in...)
	g = append(g, 0xcc, 0x00)
	cases["group-inner"] = g
	d := 10001
	var deep []byte
	for i := 0; i < d; i++ {
		deep = protowire.AppendTag(deep, 5, protowire.StartGroupType)
	}
	for i := 0; i < d; i++ {
		deep = protowire.AppendTag(deep, 5, protowire.EndGroupType)
	}
	cases["deep10001"] = deep
	for name, uf := range cases {
		m := &pb.DeleteRangeRequest{Key: []byte("k\xff")}
		setUF(m, uf)
		wire, err := proto.Marshal(m)
		if err != nil {
			t.Fatalf("%s marshal %v", name, err)
		}
		m2 := &pb.DeleteRangeRequest{}
		if err := proto.Unmarshal(wire, m2); err != nil {
			t.Logf("%s: decoder rejects (%v)", name, err)
		}
		try(t, name, m.String)
		try(t, name+"/decoded", m2.String)
	}
	m := &pb.DeleteRangeRequest{}
	wire, _ := proto.Marshal(&pb.DeleteRangeRequest{Key: []byte("a"), RangeEnd: []byte("b"), PrevKv: true})
	_ = proto.Unmarshal(wire, m)
	var wg sync.WaitGroup
	for i := 0; i < 32; i++ {
		wg.Add(1)
		go func() { defer wg.Done(); _ = m.String(); _ = proto.Size(m) }()
	}
	wg.Wait()
	for name, uf := range map[string][]byte{"0x80": {0x80}, "num0": {0x00, 0x00}, "wt6": {0x0e}, "wt4": {0x0c}, "trunc-len": {0x0a, 0x05, 1}} {
		m := &pb.DeleteRangeRequest{}
		setUF(m, uf)
		func() {
			defer func() {
				if r := recover(); r != nil {
					t.Logf("malformed %s: panics (excluded): %v", name, fmt.Sprint(r))
				}
			}()
			t.Logf("malformed %s: %q", name, m.String())
		}()
	}
}

func TestLoggablePut(t *testing.T) {
	for _, p := range []*pb.PutRequest{
		{}, {Key: []byte("\xff\x00"), Value: make([]byte, 1<<20), Lease: -1, IgnoreLease: true, IgnoreValue: true, PrevKv: true},
	} {
		lp := pb.NewLoggablePutRequest(p)
		try(t, "loggable", lp.String)
	}
	var wg sync.WaitGroup
	lp := pb.NewLoggablePutRequest(&pb.PutRequest{Key: []byte("k")})
	for i := 0; i < 32; i++ {
		wg.Add(1)
		go func() { defer wg.Done(); _ = lp.String() }()
	}
	wg.Wait()
}
