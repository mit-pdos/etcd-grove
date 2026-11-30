package walpb

// TestRecordTyp0 is the evidence for the codec law `WalCodec.Ok.enc_typ0`
// (Proof/go_etcd_io/etcd/server/v3/storage/WalEncDecode.lean, proved for `walCodec` in
// Proof/go_etcd_io/etcd/server/v3/storage/wal/Codec.lean; design
// notes/axiom-review/w1-typebytes-design.md §27): a record the WAL writes (`recOf r`: Type 1-6 and
// Crc set, Data nil only for a CRC record without data), marshalled, with its second byte (the Type
// field's value; the first is its tag 0x08) set to 0, is accepted by proto.Unmarshal, reads as the
// same record with Type 0, and is itself an encoding: proto.Marshal of what Unmarshal returned gives
// the same bytes back, and they equal recEnc(recOf {r with typ := 0}) (Data present). So a torn head
// whose Type byte came back 0 is not a place where Unmarshal fails, and Repair reads past it.
//
// Every shape: each record type 1-6; Crc 0, small, one needing 5 varint bytes; Data nil, empty
// non-nil, short, and long (a two-byte length varint). The one shape `enc_typ0` excludes, the CRC
// record without data (type 4, Data nil), is accepted by Go as well (checked below); the law leaves
// it out only because `recOf` never builds a Type-0 record with Data absent (its zeroed bytes are a
// RecC encoding, `08 00 10 <crc>`, but no `recOf r'`), and no torn head is one: CRC records start a
// segment, which Create and cut fsync before renaming it in.
//
// Run: GOWORK=off go test ./stdlib/walpb -run TestRecordTyp0 (from examples/).
import (
	"bytes"
	"testing"

	"go.etcd.io/etcd/server/v3/storage/wal/walpb"
	"google.golang.org/protobuf/proto"
)

func TestRecordTyp0(t *testing.T) {
	long := bytes.Repeat([]byte{0xab}, 300)
	datas := []struct {
		name string
		d    []byte
	}{{"nil", nil}, {"empty", []byte{}}, {"short", []byte{1, 2, 3}}, {"long", long}}
	crcs := []uint32{0, 7, 0xfedcba98}
	n, nLean := 0, 0
	for typ := uint64(1); typ <= 6; typ++ {
		for _, crc := range crcs {
			for _, dd := range datas {
				crc := crc
				m := &walpb.Record{Type: new(int64(typ)), Crc: &crc, Data: dd.d}
				b, err := proto.Marshal(m)
				if err != nil {
					t.Fatalf("Marshal: %v", err)
				}
				// recEnc's layout: the Type field first, tag 0x08, then the one-byte value.
				if b[0] != 0x08 || b[1] != byte(typ) {
					t.Fatalf("type %d crc %d data %s: encoding starts %x", typ, crc, dd.name, b[:2])
				}
				torn := bytes.Clone(b)
				torn[1] = 0
				var d walpb.Record
				if err := proto.Unmarshal(torn, &d); err != nil {
					t.Fatalf("type %d crc %d data %s: Unmarshal(%x) failed: %v", typ, crc, dd.name, torn, err)
				}
				// The same record with Type 0 (decRec reads it as {r with typ := 0}: dec_typ0).
				if d.Type == nil || *d.Type != 0 || d.Crc == nil || *d.Crc != crc ||
					(d.Data == nil) != (dd.d == nil) || !bytes.Equal(d.Data, dd.d) ||
					len(d.ProtoReflect().GetUnknown()) != 0 {
					t.Fatalf("type %d crc %d data %s: decoded %v", typ, crc, dd.name, &d)
				}
				// An encoding: re-marshalling gives the torn bytes back.
				re, err := proto.Marshal(&d)
				if err != nil || !bytes.Equal(re, torn) {
					t.Fatalf("type %d crc %d data %s: Marshal(Unmarshal(torn)) = %x, torn %x", typ, crc, dd.name, re, torn)
				}
				// The Lean statement, for the shapes the WAL writes (recOf r: Data absent exactly
				// for a CRC record without data): torn = recEnc(recOf {r with typ := 0}), Data
				// present. It holds for all of them but the excluded one (CRC, Data absent).
				isRecOf := (dd.d == nil) == (typ == 4 && len(dd.d) == 0)
				if isRecOf {
					zero := uint64(0)
					data := dd.d
					if data == nil {
						data = []byte{}
					}
					want := recEnc(recC{typ: &zero, crc: &crc, data: data})
					excluded := typ == 4 && dd.d == nil
					if !excluded && !bytes.Equal(torn, want) {
						t.Fatalf("type %d crc %d data %s: torn %x, recEnc(recOf {r with typ := 0}) %x", typ, crc, dd.name, torn, want)
					}
					if excluded && bytes.Equal(torn, want) {
						t.Fatalf("excluded shape unexpectedly equals recOf's encoding")
					}
					if !excluded {
						nLean++
					}
				}
				n++
			}
		}
	}
	t.Logf("%d shapes accepted by Unmarshal and re-marshalled; %d recOf shapes equal recEnc(recOf {r with typ := 0})", n, nLean)
}
