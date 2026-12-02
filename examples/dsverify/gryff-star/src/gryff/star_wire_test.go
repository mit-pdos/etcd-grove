package gryff

// The EPaxos* messages' codecs (gryffproto/starproto.go) and PrepareReply's initial attributes:
// what Marshal writes, Unmarshal reads back, also through a reader without ReadByte.

import (
	"bytes"
	"io"
	"reflect"
	"testing"

	"gryff/src/fastrpc"
	"gryff/src/gryffproto"
	"gryff/src/state"
)

type onlyReader struct{ r io.Reader }

func (o onlyReader) Read(p []byte) (int, error) { return o.r.Read(p) }

func TestStarMessagesRoundTrip(t *testing.T) {
	base := gryffproto.ValTag{V: 7, T: gryffproto.Tag{Ts: 3, Cid: 50, Rmwc: 1}}
	cmds := []state.Command{cas(1, 0, 7), cas(2, 5, 6)}
	msgs := []fastrpc.Serializable{
		&gryffproto.Validate{LeaderId: 1, Replica: 2, Instance: 3, Ballot: 33, Command: cmds, Seq: 4,
			Deps: [5]int32{-1, 0, 2, -1, 9}, Base: base},
		&gryffproto.ValidateOK{AcceptorId: 1, Replica: 2, Instance: 3, Ballot: 33,
			IReplica: []int32{0, 4}, IInstance: []int32{7, 1 << 20}, IStatus: []int32{1, 4}},
		&gryffproto.ValidateOK{AcceptorId: 0, Replica: 1, Instance: 2, Ballot: -1,
			IReplica: []int32{}, IInstance: []int32{}, IStatus: []int32{}},
		&gryffproto.Waiting{Replica: 4, Instance: 1 << 20, K: 2},
		&gryffproto.PrepareReply{AcceptorId: 1, Replica: 2, Instance: 3, OK: 1, Ballot: 33, VBallot: 0,
			Status: 2, Command: cmds, Seq: 4, Deps: [5]int32{-1, 0, 2, -1, 9}, Base: base,
			InitSeq: 3, InitDeps: [5]int32{-1, 0, 1, -1, 9}, InitBase: gryffproto.ValTag{V: 1, T: gryffproto.Tag{Ts: 1}}},
	}
	for _, m := range msgs {
		for _, wrap := range []bool{false, true} {
			var buf bytes.Buffer
			m.Marshal(&buf)
			buf.WriteByte(0xAB) // a following message's first byte stays unread
			got := m.New()
			var r io.Reader = &buf
			if wrap {
				r = onlyReader{&buf}
			}
			if err := got.Unmarshal(r); err != nil {
				t.Fatalf("%T: %v", m, err)
			}
			if !reflect.DeepEqual(got, m) {
				t.Fatalf("%T: round trip gave %+v, want %+v", m, got, m)
			}
			if !wrap && (buf.Len() != 1 || buf.Bytes()[0] != 0xAB) {
				t.Fatalf("%T: Unmarshal read %d bytes past the message", m, 1-buf.Len())
			}
		}
	}
}
