// The model of github.com/golang/protobuf v1.5.4's MessageV2 and Merge (models/golang-protobuf) against
// the real v1.5.4 (run.sh runs this file in both builds and compares their transcripts): for etcd's
// `*etcdserverpb.RangeResponse` (a protoc-gen-go v2 message, as clientv3's GetStreamToGetResponse
// merges), MessageV2 returns the same pointer, and v1's Merge equals v2's Merge on chunked responses
// (none, one, disjoint and overlapping key-values, `More` set in a middle or the last chunk, `Count`
// set in several, headers in several with overlapping fields, unknown fields), the source unchanged;
// and the result is the fold the Lean proof states (`rangeRespMergeC`, PbRangeResponse.lean: key-values
// concatenated, `More` or-ed, `Count` and each header field the last non-zero one, unknown fields
// concatenated). (v3.7.4's ResponseHeader has no LeaderId, which the pinned fork's adds: a scalar
// merged as the others.)
package pbv1test

import (
	"bytes"
	"fmt"
	"os"
	"path/filepath"
	"strings"
	"testing"

	protov1 "github.com/golang/protobuf/proto"
	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"go.etcd.io/etcd/api/v3/mvccpb"
	protov2 "google.golang.org/protobuf/proto"
)

var transcript strings.Builder

func logf(format string, args ...any) { fmt.Fprintf(&transcript, format+"\n", args...) }

func TestMain(m *testing.M) {
	code := m.Run()
	if d := os.Getenv("PBV1_OUT"); d != "" {
		if err := os.WriteFile(filepath.Join(d, "merge.txt"), []byte(transcript.String()), 0o644); err != nil {
			panic(err)
		}
	}
	os.Exit(code)
}

func TestMessageV2Identity(t *testing.T) {
	r := &pb.RangeResponse{Count: 3}
	m := protov1.MessageV2(r)
	p, ok := m.(*pb.RangeResponse)
	if !ok || p != r {
		t.Fatalf("MessageV2(*RangeResponse) is not the same pointer: %T %p %p", m, m, r)
	}
	if protov1.MessageV2(nil) != nil {
		t.Fatalf("MessageV2(nil) != nil")
	}
	var nilr *pb.RangeResponse
	if q, ok := protov1.MessageV2(nilr).(*pb.RangeResponse); !ok || q != nil {
		t.Fatalf("MessageV2 of a typed nil *RangeResponse is not that typed nil")
	}
	logf("MessageV2: same pointer, nil, typed nil")
}

func kv(k, v string, rev int64) *mvccpb.KeyValue {
	return &mvccpb.KeyValue{Key: []byte(k), Value: []byte(v), CreateRevision: rev, ModRevision: rev + 1,
		Version: 1, Lease: rev % 3}
}

func withUnknown(r *pb.RangeResponse, b []byte) *pb.RangeResponse {
	r.ProtoReflect().SetUnknown(b)
	return r
}

// cases: each a list of chunks, as a streamed range sends them
func cases() map[string][]*pb.RangeResponse {
	return map[string][]*pb.RangeResponse{
		"none": {},
		"one": {{Header: &pb.ResponseHeader{Revision: 7, ClusterId: 1}, Kvs: []*mvccpb.KeyValue{kv("a", "1", 2)},
			Count: 1}},
		"disjoint, header/count/more on the last": {
			{Kvs: []*mvccpb.KeyValue{kv("a", "1", 2), kv("b", "2", 3)}},
			{Kvs: []*mvccpb.KeyValue{kv("c", "3", 4)}},
			{Kvs: []*mvccpb.KeyValue{kv("d", "4", 5)}, Header: &pb.ResponseHeader{Revision: 9, MemberId: 2,
				RaftTerm: 3}, Count: 4, More: false}},
		"overlapping key-values": {
			{Kvs: []*mvccpb.KeyValue{kv("a", "1", 2), kv("b", "2", 3)}},
			{Kvs: []*mvccpb.KeyValue{kv("b", "2", 3), kv("a", "x", 8)}}},
		"more in a middle chunk": {
			{Kvs: []*mvccpb.KeyValue{kv("a", "1", 2)}},
			{Kvs: []*mvccpb.KeyValue{kv("b", "2", 3)}, More: true},
			{Kvs: []*mvccpb.KeyValue{kv("c", "3", 4)}, More: false}},
		"more on the last": {
			{Kvs: []*mvccpb.KeyValue{kv("a", "1", 2)}},
			{More: true, Count: 10, Header: &pb.ResponseHeader{Revision: 5}}},
		"count and headers in several": {
			{Header: &pb.ResponseHeader{Revision: 4, ClusterId: 1, RaftTerm: 6}, Count: 2},
			{Header: &pb.ResponseHeader{Revision: 0, MemberId: 3}, Count: 0},
			{Header: &pb.ResponseHeader{Revision: 6, ClusterId: 0, RaftTerm: 2}, Count: 5},
			{Count: 0}},
		"empty chunks": {{}, {}, {Kvs: []*mvccpb.KeyValue{{}}}},
		"unknown fields": {
			withUnknown(&pb.RangeResponse{Count: 1}, []byte{0x50, 0x01}),
			withUnknown(&pb.RangeResponse{Kvs: []*mvccpb.KeyValue{kv("z", "", 1)}}, []byte{0x58, 0x02})},
	}
}

func last(xs []int64) int64 {
	var r int64
	for _, x := range xs {
		if x != 0 {
			r = x
		}
	}
	return r
}

func lastU(xs []uint64) uint64 {
	var r uint64
	for _, x := range xs {
		if x != 0 {
			r = x
		}
	}
	return r
}

// expected: the fold the Lean proof states (rangeRespMergeC from the empty response)
func expected(chunks []*pb.RangeResponse) *pb.RangeResponse {
	out := &pb.RangeResponse{}
	var counts []int64
	var cl, mem, term []uint64
	var revs []int64
	var uf []byte
	hdr := false
	for _, c := range chunks {
		out.Kvs = append(out.Kvs, c.Kvs...)
		out.More = out.More || c.More
		counts = append(counts, c.Count)
		if h := c.Header; h != nil {
			hdr = true
			cl, mem, term = append(cl, h.ClusterId), append(mem, h.MemberId), append(term, h.RaftTerm)
			revs = append(revs, h.Revision)
		}
		uf = append(uf, c.ProtoReflect().GetUnknown()...)
	}
	out.Count = last(counts)
	if hdr {
		out.Header = &pb.ResponseHeader{ClusterId: lastU(cl), MemberId: lastU(mem), Revision: last(revs),
			RaftTerm: lastU(term)}
	}
	if len(uf) > 0 {
		out.ProtoReflect().SetUnknown(uf)
	}
	return out
}

func enc(t *testing.T, m protov2.Message) []byte {
	b, err := protov2.MarshalOptions{Deterministic: true}.Marshal(m)
	if err != nil {
		t.Fatal(err)
	}
	return b
}

func TestMergeChunks(t *testing.T) {
	cs := cases()
	names := make([]string, 0, len(cs))
	for n := range cs {
		names = append(names, n)
	}
	sortStrings(names)
	for _, n := range names {
		chunks := cs[n]
		before := make([][]byte, len(chunks))
		for i, c := range chunks {
			before[i] = enc(t, c)
		}
		v1 := &pb.RangeResponse{}
		for _, c := range chunks {
			protov1.Merge(v1, c)
		}
		v2 := &pb.RangeResponse{}
		for _, c := range chunks {
			protov2.Merge(v2, c)
		}
		b1, b2 := enc(t, v1), enc(t, v2)
		if !bytes.Equal(b1, b2) || !protov2.Equal(v1, v2) {
			t.Fatalf("%s: v1 Merge %x != v2 Merge %x", n, b1, b2)
		}
		if be := enc(t, expected(chunks)); !bytes.Equal(b1, be) {
			t.Fatalf("%s: merged %x != the stated fold %x", n, b1, be)
		}
		for i, c := range chunks {
			if !bytes.Equal(enc(t, c), before[i]) {
				t.Fatalf("%s: chunk %d changed by the merge", n, i)
			}
		}
		if len(chunks) > 0 && len(v1.Kvs) > 0 && len(chunks[0].Kvs) > 0 && v1.Kvs[0] == chunks[0].Kvs[0] {
			t.Fatalf("%s: the merged key-value aliases the chunk's", n)
		}
		logf("%s: %d chunks, merged %x", n, len(chunks), b1)
	}
}

func sortStrings(xs []string) {
	for i := 1; i < len(xs); i++ {
		for j := i; j > 0 && xs[j] < xs[j-1]; j-- {
			xs[j], xs[j-1] = xs[j-1], xs[j]
		}
	}
}
