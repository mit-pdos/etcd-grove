// Package alarmmemberstring: the Go check of the trust-boundary axiom `AlarmMember.String.implOk`
// (Proof/go_etcd_io/etcd/api/v3/etcdserverpb/AlarmMember__String.lean; notes/axiom-review/pinN8-small.md,
// the row added by d4-status-srv, 2026-12-21; coordinator-E's condition, #101 7912796679).
//
// The axiom: on a frozen `*AlarmMember` (`alarmMemRoC`: a valid message, any memberID and alarm, no
// unknown fields or the decoder's), `m.String()` returns some string. Go's body is
// `protoimpl.X.MessageStringOf(m)` (api/etcdserverpb/rpc.pb.go:4008 at the fork's pin), protobuf-go
// v1.36.12's `prototext.MarshalOptions{Multiline: false}.Format(m)` (encoding/prototext/encode.go:92-101).
// The test calls it, at the examples module's pins (the fork's api, protobuf-go v1.36.12), on the zero
// value, maximal and minimal field values, alarm values outside the enum, random values, values
// with unknown fields, and on messages after a marshal/unmarshal round trip and after a `String()`
// raced with other `String()` calls, and checks that it returns (no panic) a string.
package alarmmemberstring

import (
	"math"
	"math/rand"
	"sync"
	"testing"

	pb "go.etcd.io/etcd/api/v3/etcdserverpb"
	"google.golang.org/protobuf/encoding/protowire"
	"google.golang.org/protobuf/proto"
)

func str(t *testing.T, m *pb.AlarmMember) string {
	t.Helper()
	defer func() {
		if r := recover(); r != nil {
			t.Fatalf("String() panicked on %#v: %v", m, r)
		}
	}()
	return m.String()
}

func TestAlarmMemberStringFixed(t *testing.T) {
	alarms := []pb.AlarmType{pb.AlarmType_NONE, pb.AlarmType_NOSPACE, pb.AlarmType_CORRUPT,
		3, 4, 100, math.MaxInt32, math.MinInt32, -1}
	ids := []uint64{0, 1, math.MaxUint32, math.MaxUint64 - 1, math.MaxUint64}
	n := 0
	for _, a := range alarms {
		for _, id := range ids {
			s := str(t, &pb.AlarmMember{MemberID: id, Alarm: a})
			_ = s
			n++
		}
	}
	// the zero value
	_ = str(t, &pb.AlarmMember{})
	t.Logf("%d fixed members formatted", n+1)
}

func TestAlarmMemberStringRandom(t *testing.T) {
	r := rand.New(rand.NewSource(20261221))
	for i := 0; i < 100000; i++ {
		m := &pb.AlarmMember{MemberID: r.Uint64(), Alarm: pb.AlarmType(int32(r.Uint32()))}
		_ = str(t, m)
	}
}

// Unknown fields, as a decoder keeps them (the frozen message's `uf`), and the round trip.
func TestAlarmMemberStringDecoded(t *testing.T) {
	r := rand.New(rand.NewSource(7912796679))
	for i := 0; i < 20000; i++ {
		m := &pb.AlarmMember{MemberID: r.Uint64(), Alarm: pb.AlarmType(int32(r.Uint32()))}
		b, err := proto.Marshal(m)
		if err != nil {
			t.Fatal(err)
		}
		// an unknown varint field 15 and an unknown bytes field 16
		b = protowire.AppendTag(b, 15, protowire.VarintType)
		b = protowire.AppendVarint(b, r.Uint64())
		b = protowire.AppendTag(b, 16, protowire.BytesType)
		b = protowire.AppendBytes(b, []byte{'a', 0xff, 'c'})
		var d pb.AlarmMember
		if err := proto.Unmarshal(b, &d); err != nil {
			t.Fatal(err)
		}
		_ = str(t, &d)
	}
}

// Concurrent `String()` on one shared (frozen) member: the reflective formatter's lazy state.
func TestAlarmMemberStringConcurrent(t *testing.T) {
	m := &pb.AlarmMember{MemberID: math.MaxUint64, Alarm: pb.AlarmType_CORRUPT}
	var wg sync.WaitGroup
	for g := 0; g < 16; g++ {
		wg.Add(1)
		go func() {
			defer wg.Done()
			for i := 0; i < 1000; i++ {
				_ = str(t, m)
			}
		}()
	}
	wg.Wait()
}
