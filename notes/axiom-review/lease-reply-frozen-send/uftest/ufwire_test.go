package uftest

// Review s11rb (grpc lead 11, #81): F10 after (b). The new `send` of the three lease replies pins each
// level's unknown fields to `ufWire <schema>` (UfWire.lean): whole fields, minimal top-level tags, each
// field's number undeclared at the level or declared with a wire type the level's decoder refuses
// (`Routed`). This file
//   (1) mirrors `Routed`/minimal-tag of `ufWire` in Go (`ufWireOK`, the top-level shape only; values are
//       checked by protowire.ConsumeFieldValue) and shows every s11l injection, and a LeaseStatus-level
//       one, is NOT ufWire-admissible at its level, while still overriding the client's decode in Go;
//   (2) sends ufWire-admissible unknown fields at every level (outer, header, LeaseStatus): undeclared
//       numbers, declared numbers with each refused wire type (I64, LEN, SGROUP, I32, VARINT where LEN
//       is declared), deep groups; and checks the client's decoded known fields are exactly the
//       model's, and the bytes stay unknown at the same level.

import (
	"bytes"
	"context"
	"testing"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"google.golang.org/protobuf/encoding/protowire"
	"google.golang.org/protobuf/proto"
)

type schema map[protowire.Number][]protowire.Type

var (
	hdrSchema    = schema{1: {0}, 2: {0}, 3: {0}, 4: {0}, 5: {0}}
	grantSchema  = schema{1: {2}, 2: {0}, 3: {0}, 4: {2}}
	ttlSchema    = schema{1: {2}, 2: {0}, 3: {0}, 4: {0}, 5: {2}}
	leasesSchema = schema{1: {2}, 2: {2}}
	statusSchema = schema{1: {0}}
)

// ufWireOK: every top-level record is a whole field with a minimal tag, number in [1, 2^29), and is Routed.
func ufWireOK(s schema, b []byte) bool {
	for len(b) > 0 {
		num, wt, n := protowire.ConsumeTag(b)
		if n < 0 || num < 1 || num >= 1<<29 {
			return false
		}
		if !bytes.Equal(b[:n], protowire.AppendTag(nil, num, wt)) {
			return false
		}
		for _, w := range s[num] {
			if w == wt {
				return false // declared with this wire type: not Routed
			}
		}
		m := protowire.ConsumeFieldValue(num, wt, b[n:])
		if m < 0 {
			return false
		}
		b = b[n+m:]
	}
	return true
}

func TestInjectionsNotUfWire(t *testing.T) {
	cases := []struct {
		name string
		s    schema
		uf   []byte
	}{
		{"Grant outer: ID=0, TTL=99", grantSchema, append(varintRec(2, 0), varintRec(3, 99)...)},
		{"Grant header: Revision=1", hdrSchema, varintRec(3, 1)},
		{"TTL outer: ID=8", ttlSchema, varintRec(2, 8)},
		{"Leases outer: extra LeaseStatus{1}", leasesSchema, func() []byte {
			st, _ := proto.Marshal(&pb.LeaseStatus{ID: 1})
			return protowire.AppendBytes(protowire.AppendTag(nil, 2, protowire.BytesType), st)
		}()},
		{"LeaseStatus: ID=2", statusSchema, varintRec(1, 2)},
		{"TTL outer: extra key", ttlSchema, protowire.AppendBytes(protowire.AppendTag(nil, 5, protowire.BytesType), []byte("x"))},
		{"TTL header via merge", ttlSchema, protowire.AppendBytes(protowire.AppendTag(nil, 1, protowire.BytesType), varintRec(3, 1))},
	}
	for _, c := range cases {
		ok := ufWireOK(c.s, c.uf)
		t.Logf("%-40s ufWire-admissible=%v", c.name, ok)
		if ok {
			t.Errorf("%s: admissible", c.name)
		}
	}
}

// The LeaseStatus-level injection, in Go: the client decodes another ID.
func TestLeaseStatusUnknownOverridesRecv(t *testing.T) {
	cl, stop := serve(t, &leaseSrv{leases: func() *pb.LeaseLeasesResponse {
		st := &pb.LeaseStatus{ID: 1}
		setUF(st, varintRec(1, 2))
		return &pb.LeaseLeasesResponse{Header: &pb.ResponseHeader{Revision: 5}, Leases: []*pb.LeaseStatus{st}}
	}})
	defer stop()
	out, err := cl.LeaseLeases(context.Background(), &pb.LeaseLeasesRequest{})
	if err != nil {
		t.Fatal(err)
	}
	t.Logf("client decoded LeaseStatus.ID=%d (server's send: 1; ufWire excludes the record)", out.Leases[0].ID)
	if out.Leases[0].ID != 2 {
		t.Fatalf("expected the injected record to win")
	}
}

func tagged(num protowire.Number, wt protowire.Type) []byte { return protowire.AppendTag(nil, num, wt) }

// admissible builds ufWire-admissible bytes at a level: for every number 1..maxDecl+1, every wire type the
// schema does not declare for it, one record; plus a nested group 50 deep at number 1.
func admissible(s schema, maxDecl protowire.Number) []byte {
	var b []byte
	for num := protowire.Number(1); num <= maxDecl+1; num++ {
		for _, wt := range []protowire.Type{protowire.VarintType, protowire.Fixed64Type, protowire.BytesType,
			protowire.StartGroupType, protowire.Fixed32Type} {
			declared := false
			for _, w := range s[num] {
				if w == wt {
					declared = true
				}
			}
			if declared {
				continue
			}
			b = append(b, tagged(num, wt)...)
			switch wt {
			case protowire.VarintType:
				b = protowire.AppendVarint(b, 12345)
			case protowire.Fixed64Type:
				b = protowire.AppendFixed64(b, 0x0102030405060708)
			case protowire.BytesType:
				// a LEN value that would itself parse as a record of a declared field (ID=1 / Revision=1)
				b = protowire.AppendBytes(b, varintRec(1, 1))
			case protowire.StartGroupType:
				// a group holding records of every declared number (kept verbatim, never applied)
				b = append(b, varintRec(2, 77)...)
				b = append(b, varintRec(3, 77)...)
				b = append(b, tagged(num, protowire.EndGroupType)...)
			case protowire.Fixed32Type:
				b = protowire.AppendFixed32(b, 0x01020304)
			}
		}
	}
	// deep group at number 1 with SGROUP (no level here declares SGROUP)
	for i := 0; i < 50; i++ {
		b = append(b, tagged(1, protowire.StartGroupType)...)
	}
	b = append(b, varintRec(2, 99)...)
	for i := 0; i < 50; i++ {
		b = append(b, tagged(1, protowire.EndGroupType)...)
	}
	return b
}

func TestAdmissibleUnknownsKeepModel(t *testing.T) {
	ufHdr := admissible(hdrSchema, 5)
	ufGrant := admissible(grantSchema, 4)
	ufTTL := admissible(ttlSchema, 5)
	ufLeases := admissible(leasesSchema, 2)
	ufStatus := admissible(statusSchema, 1)
	for name, c := range map[string]struct {
		s  schema
		uf []byte
	}{"hdr": {hdrSchema, ufHdr}, "grant": {grantSchema, ufGrant}, "ttl": {ttlSchema, ufTTL},
		"leases": {leasesSchema, ufLeases}, "status": {statusSchema, ufStatus}} {
		if !ufWireOK(c.s, c.uf) {
			t.Fatalf("%s: test bytes not admissible", name)
		}
		t.Logf("%-6s uf: %d admissible bytes", name, len(c.uf))
	}
	hdr := func() *pb.ResponseHeader {
		h := &pb.ResponseHeader{ClusterId: 1, MemberId: 2, Revision: 5, RaftTerm: 3, LeaderId: 4}
		setUF(h, ufHdr)
		return h
	}
	checkHdr := func(h *pb.ResponseHeader) {
		if h == nil || h.ClusterId != 1 || h.MemberId != 2 || h.Revision != 5 || h.RaftTerm != 3 || h.LeaderId != 4 {
			t.Fatalf("header decoded %v", h)
		}
		if !bytes.Equal(h.ProtoReflect().GetUnknown(), ufHdr) {
			t.Fatalf("header unknown bytes not kept verbatim")
		}
	}
	keys := [][]byte{[]byte("a"), {}, []byte("bb"), {0xff, 0xfe}}
	cl, stop := serve(t, &leaseSrv{
		grant: func() *pb.LeaseGrantResponse {
			r := &pb.LeaseGrantResponse{Header: hdr(), ID: 7, TTL: 10, Error: "e"}
			setUF(r, ufGrant)
			return r
		},
		ttl: func() *pb.LeaseTimeToLiveResponse {
			r := &pb.LeaseTimeToLiveResponse{Header: hdr(), ID: 7, TTL: 10, GrantedTTL: 11, Keys: keys}
			setUF(r, ufTTL)
			return r
		},
		leases: func() *pb.LeaseLeasesResponse {
			s1 := &pb.LeaseStatus{ID: 1}
			setUF(s1, ufStatus)
			s2 := &pb.LeaseStatus{ID: 9}
			setUF(s2, ufStatus)
			r := &pb.LeaseLeasesResponse{Header: hdr(), Leases: []*pb.LeaseStatus{s1, s2}}
			setUF(r, ufLeases)
			return r
		},
	})
	defer stop()
	ctx := context.Background()
	g, err := cl.LeaseGrant(ctx, &pb.LeaseGrantRequest{TTL: 10})
	if err != nil {
		t.Fatal(err)
	}
	checkHdr(g.Header)
	if g.ID != 7 || g.TTL != 10 || g.Error != "e" || !bytes.Equal(g.ProtoReflect().GetUnknown(), ufGrant) {
		t.Fatalf("grant decoded %v", g)
	}
	t.Logf("Grant: ID=%d TTL=%d Error=%q, header and outer unknowns kept verbatim", g.ID, g.TTL, g.Error)
	r, err := cl.LeaseTimeToLive(ctx, &pb.LeaseTimeToLiveRequest{ID: 7, Keys: true})
	if err != nil {
		t.Fatal(err)
	}
	checkHdr(r.Header)
	if r.ID != 7 || r.TTL != 10 || r.GrantedTTL != 11 || len(r.Keys) != len(keys) ||
		!bytes.Equal(r.ProtoReflect().GetUnknown(), ufTTL) {
		t.Fatalf("ttl decoded %v", r)
	}
	for i := range keys {
		if !bytes.Equal(r.Keys[i], keys[i]) {
			t.Fatalf("key %d: %q vs %q", i, r.Keys[i], keys[i])
		}
	}
	t.Logf("TTL: ID=%d TTL=%d GrantedTTL=%d Keys=%q, unknowns kept verbatim", r.ID, r.TTL, r.GrantedTTL, r.Keys)
	l, err := cl.LeaseLeases(ctx, &pb.LeaseLeasesRequest{})
	if err != nil {
		t.Fatal(err)
	}
	checkHdr(l.Header)
	if len(l.Leases) != 2 || l.Leases[0].ID != 1 || l.Leases[1].ID != 9 || !bytes.Equal(l.ProtoReflect().GetUnknown(), ufLeases) {
		t.Fatalf("leases decoded %v", l)
	}
	for _, s := range l.Leases {
		if !bytes.Equal(s.ProtoReflect().GetUnknown(), ufStatus) {
			t.Fatalf("status unknowns not kept")
		}
	}
	t.Logf("Leases: IDs=[%d %d], every level's unknowns kept verbatim", l.Leases[0].ID, l.Leases[1].ID)
}

// Each refused wire type, one at a time, at a declared number: the decoder keeps it unknown (no error).
func TestDeclaredWrongWireTypeKeptUnknown(t *testing.T) {
	for _, wt := range []protowire.Type{protowire.Fixed64Type, protowire.BytesType, protowire.StartGroupType, protowire.Fixed32Type} {
		b := tagged(2, wt)
		switch wt {
		case protowire.Fixed64Type:
			b = protowire.AppendFixed64(b, 8)
		case protowire.BytesType:
			b = protowire.AppendBytes(b, []byte{8})
		case protowire.StartGroupType:
			b = append(b, tagged(2, protowire.EndGroupType)...)
		case protowire.Fixed32Type:
			b = protowire.AppendFixed32(b, 8)
		}
		full := append(varintRec(2, 7), b...)
		var m pb.LeaseTimeToLiveResponse
		err := proto.Unmarshal(full, &m)
		t.Logf("ID field with wire type %d: err=%v ID=%d unknown=%x", wt, err, m.ID, m.ProtoReflect().GetUnknown())
		if err != nil || m.ID != 7 || !bytes.Equal(m.ProtoReflect().GetUnknown(), b) {
			t.Fatalf("wire type %d not kept unknown", wt)
		}
	}
	// keys (5, LEN declared) with VARINT; header (1, LEN declared) with VARINT; LeaseStatus ID with LEN
	for _, c := range []struct {
		name string
		b    []byte
		msg  proto.Message
	}{
		{"TTL keys VARINT", varintRec(5, 3), &pb.LeaseTimeToLiveResponse{}},
		{"TTL header VARINT", varintRec(1, 3), &pb.LeaseTimeToLiveResponse{}},
		{"Leases leases VARINT", varintRec(2, 3), &pb.LeaseLeasesResponse{}},
		{"LeaseStatus ID LEN", protowire.AppendBytes(tagged(1, protowire.BytesType), []byte{1}), &pb.LeaseStatus{}},
		{"Grant error VARINT", varintRec(4, 3), &pb.LeaseGrantResponse{}},
	} {
		err := proto.Unmarshal(c.b, c.msg)
		t.Logf("%-22s err=%v decoded=%v unknown=%x", c.name, err, c.msg, c.msg.ProtoReflect().GetUnknown())
		if err != nil || !bytes.Equal(c.msg.ProtoReflect().GetUnknown(), c.b) {
			t.Fatalf("%s not kept unknown", c.name)
		}
	}
}
