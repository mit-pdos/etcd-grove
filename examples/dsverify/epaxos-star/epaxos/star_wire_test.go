package epaxos

import (
	"bytes"
	"reflect"
	"testing"

	fastrpc "github.com/imdea-software/swiftpaxos-epaxos/rpc"
	"github.com/imdea-software/swiftpaxos-epaxos/state"
)

// roundTrip marshals m and unmarshals the bytes into a fresh value of its type.
func roundTrip(t *testing.T, m fastrpc.Serializable) fastrpc.Serializable {
	var buf bytes.Buffer
	m.Marshal(&buf)
	n := len(buf.Bytes())
	got := m.New()
	if err := got.Unmarshal(&buf); err != nil {
		t.Fatalf("%T: unmarshal of %d bytes: %v", m, n, err)
	}
	if buf.Len() != 0 {
		t.Fatalf("%T: %d bytes left after unmarshal", m, buf.Len())
	}
	return got
}

// TestStarMessagesRoundTrip: EPaxos*'s messages (RecoverOK = PrepareReply with the initial
// dependencies, Validate, ValidateOK, Waiting) decode to what was encoded, with empty and
// non-empty slices and negative values.
func TestStarMessagesRoundTrip(t *testing.T) {
	cmds := []state.Command{
		{Op: state.PUT, K: 7, V: state.Value("abc")},
		{Op: state.GET, K: -3, V: state.NIL()},
	}
	msgs := []fastrpc.Serializable{
		&PrepareReply{1, 2, 3, 40, 5, ACCEPTED, cmds, 9, []int32{-1, 0, 7}, 8, []int32{-1, -1, 6}},
		&PrepareReply{1, 2, 3, 40, -1, NONE, []state.Command{}, -1, []int32{}, -1, []int32{}},
		&Validate{4, 2, 3, 40, cmds, 9, []int32{-1, 5, 2}},
		&Validate{4, 2, 3, 40, []state.Command{}, 0, []int32{}},
		&ValidateOK{0, 2, 3, 40, []int32{1, 4}, []int32{0, 12}, []int32{int32(COMMITTED), int32(PREACCEPTED)}},
		&ValidateOK{0, 2, 3, 40, []int32{}, []int32{}, []int32{}},
		&Waiting{2, 3, 2},
		&Waiting{-1, 1 << 30, 0},
	}
	for _, m := range msgs {
		got := roundTrip(t, m)
		if !reflect.DeepEqual(got, m) {
			t.Fatalf("%T: got %+v, want %+v", m, got, m)
		}
	}
}
