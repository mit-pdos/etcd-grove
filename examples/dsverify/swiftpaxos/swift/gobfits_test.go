package swift

// The trust-boundary axiom encoding.gob.wireFits_of (SwiftPaxos/Proof/encoding/gob/Vocab.lean):
// an *MSync whose size measure (SyncWire.cEnc, the lab codec's length: 8 bytes per integer, a
// byte for a map's presence, 8 for a count) is under 2^33 - 2^12 bytes fits gob's message limit
// (tooBig = 2^33 on 64-bit: Go 1.27.3, encoding/gob/decoder.go:19, encoder.go:71). Review and
// derivation: notes/axiom-review/gob-wirefits-2-33.md.
//
// TestGobFitsMeasure checks the derivation's claim (gob's value message is at most the measure
// plus 13 bytes) on small values of every shape. TestGobFitsLimit (SWIFT_GOB_BIG=1; about 40 GB of
// memory, a few minutes) encodes the worst-case MSync of MaxClients = 130 clients of MaxOps = 1000
// commands each (measure under 2^33 - 2^12: gob accepts it, and it decodes) and of 131 clients
// (gob refuses it: "message too big").

import (
	"bytes"
	"encoding/gob"
	"math"
	"math/rand"
	"os"
	"runtime"
	"strings"
	"testing"

	"github.com/imdea-software/swiftpaxos/state"
)

// syncMeasure is SyncWire.cEnc's length (Spec/.../swift/Wire.lean) for m.
func syncMeasure(m *MSync) int {
	n := 8 + 8 // Replica, Ballot (cI32)
	n++        // Phases' presence byte
	if m.Phases != nil {
		n += 8 + 24*len(m.Phases)
	}
	n++
	if m.Cmds != nil {
		n += 8
		for _, c := range m.Cmds {
			n += 16 + 8 + 8 + 8 + len(c.V)
		}
	}
	n++
	if m.Deps != nil {
		n += 8
		for _, d := range m.Deps {
			n += 16 + 8 + 16*len(d)
		}
	}
	return n
}

// recWriter keeps the length of the last Write: gob's writeMessage writes each message (its
// length's count, then its contents) in one Write, and the value message is the last.
type recWriter struct {
	buf    *bytes.Buffer // nil: discard
	writes int
	last   int
}

func (w *recWriter) Write(p []byte) (int, error) {
	w.writes++
	w.last = len(p)
	if w.buf != nil {
		w.buf.Write(p)
	}
	return len(p), nil
}

// gobUintLen is the length of gob's encoding of an unsigned count (encoder.go, encodeUint).
func gobUintLen(x uint64) int {
	if x <= 0x7f {
		return 1
	}
	n := 1
	for ; x > 0; x >>= 8 {
		n++
	}
	return n
}

// valueMsgLen encodes m with a fresh encoder (as MSync.Marshal does) and returns its value
// message's length (without its count), or Encode's error.
func valueMsgLen(m *MSync, buf *bytes.Buffer) (int, error) {
	w := &recWriter{buf: buf}
	if err := gob.NewEncoder(w).Encode(m); err != nil {
		return 0, err
	}
	// the last Write is count ++ message; the message's length is under 2^33, so its count's
	// length is gobUintLen of it: find the l with l + gobUintLen(l) = last.
	for c := 1; c <= 9; c++ {
		if l := w.last - c; l >= 0 && gobUintLen(uint64(l)) == c {
			return l, nil
		}
	}
	panic("bad message")
}

// worstSync is an MSync of nc clients of ops commands each, every field at gob's longest
// encoding: ids and integers of the largest magnitude (5-byte int32s, 9-byte int64s), Op 255 (2
// bytes), values of MaxVal - 1 bytes (all sharing one backing array: gob encodes each), two
// dependencies per entry.
func worstSync(nc, ops int, v []byte) *MSync {
	m := &MSync{Replica: math.MinInt32, Ballot: math.MinInt32,
		Phases: make(map[CommandId]int, nc*ops), Cmds: make(map[CommandId]state.Command, nc*ops),
		Deps: make(map[CommandId]Dep, nc*ops)}
	for c := 0; c < nc; c++ {
		for s := 0; s < ops; s++ {
			id := CommandId{ClientId: math.MinInt32 + int32(c), SeqNum: math.MinInt32 + int32(s)}
			m.Phases[id] = math.MinInt64
			m.Cmds[id] = state.Command{Op: 255, K: math.MinInt64, V: v}
			m.Deps[id] = Dep{{math.MinInt32, math.MinInt32}, {math.MinInt32 + 1, math.MinInt32}}
		}
	}
	return m
}

func randSync(rnd *rand.Rand, e int) *MSync {
	i32 := func() int32 {
		switch rnd.Intn(3) {
		case 0:
			return 0
		case 1:
			return int32(rnd.Intn(200) - 100)
		}
		return int32(rnd.Uint32())
	}
	m := &MSync{Replica: i32(), Ballot: i32()}
	if rnd.Intn(4) > 0 {
		m.Phases = map[CommandId]int{}
	}
	if rnd.Intn(4) > 0 {
		m.Cmds = map[CommandId]state.Command{}
	}
	if rnd.Intn(4) > 0 {
		m.Deps = map[CommandId]Dep{}
	}
	for j := 0; j < e; j++ {
		id := CommandId{ClientId: i32(), SeqNum: i32()}
		if m.Phases != nil {
			m.Phases[id] = int(rnd.Uint64())
		}
		if m.Cmds != nil {
			v := make([]byte, rnd.Intn(300))
			m.Cmds[id] = state.Command{Op: state.Operation(rnd.Intn(256)), K: state.Key(rnd.Uint64()), V: v}
		}
		if m.Deps != nil {
			d := make(Dep, rnd.Intn(4))
			for k := range d {
				d[k] = CommandId{ClientId: i32(), SeqNum: i32()}
			}
			m.Deps[id] = d
		}
	}
	return m
}

// TestGobFitsMeasure: gob's value message is at most the measure plus 13 bytes.
func TestGobFitsMeasure(t *testing.T) {
	check := func(name string, m *MSync) {
		l, err := valueMsgLen(m, nil)
		if err != nil {
			t.Fatalf("%s: %v", name, err)
		}
		if me := syncMeasure(m); l > me+13 {
			t.Fatalf("%s: value message %d bytes, measure %d: over measure + 13", name, l, me)
		}
	}
	check("zero", &MSync{})
	check("empty maps", &MSync{Phases: map[CommandId]int{}, Cmds: map[CommandId]state.Command{},
		Deps: map[CommandId]Dep{}})
	v := make([]byte, 1<<16-1)
	for _, e := range [][2]int{{1, 1}, {1, 2}, {2, 5}, {3, 100}, {13, 1000}} {
		m := worstSync(e[0], e[1], v)
		l, _ := valueMsgLen(m, nil)
		t.Logf("worst case, %d entries: value message %d bytes, measure %d (measure - message %d)",
			e[0]*e[1], l, syncMeasure(m), syncMeasure(m)-l)
		check("worst", m)
	}
	rnd := rand.New(rand.NewSource(1))
	for i := 0; i < 2000; i++ {
		check("random", randSync(rnd, rnd.Intn(20)))
	}
}

// TestGobFitsLimit: MaxClients = 130 clients' worst-case MSync is accepted, 131 clients' refused.
func TestGobFitsLimit(t *testing.T) {
	if os.Getenv("SWIFT_GOB_BIG") != "1" {
		t.Skip("SWIFT_GOB_BIG=1 to run (about 40 GB of memory)")
	}
	const maxOps = 1000
	v := make([]byte, 1<<16-1)
	{
		m := worstSync(130, maxOps, v)
		me := syncMeasure(m)
		if me != 43+65655*130*maxOps || me >= 1<<33-1<<12 {
			t.Fatalf("130 clients: measure %d", me)
		}
		var buf bytes.Buffer
		l, err := valueMsgLen(m, &buf)
		if err != nil {
			t.Fatalf("130 clients (measure %d): gob refuses: %v", me, err)
		}
		t.Logf("130 clients: measure %d < 2^33 - 2^12 = %d, value message %d bytes: accepted",
			me, 1<<33-1<<12, l)
		m = nil
		runtime.GC()
		var d MSync
		if err := gob.NewDecoder(&buf).Decode(&d); err != nil {
			t.Fatalf("130 clients: decode: %v", err)
		}
		if len(d.Cmds) != 130*maxOps || len(d.Phases) != 130*maxOps || len(d.Deps) != 130*maxOps {
			t.Fatalf("130 clients: decoded %d/%d/%d entries", len(d.Phases), len(d.Cmds), len(d.Deps))
		}
		for _, c := range d.Cmds {
			if len(c.V) != len(v) || c.Op != 255 || c.K != math.MinInt64 {
				t.Fatalf("130 clients: decoded command %v", c.Op)
			}
		}
		t.Logf("130 clients: decoded, %d entries", len(d.Cmds))
	}
	runtime.GC()
	{
		m := worstSync(131, maxOps, v)
		me := syncMeasure(m)
		_, err := valueMsgLen(m, nil)
		if err == nil || !strings.Contains(err.Error(), "message too big") {
			t.Fatalf("131 clients (measure %d): gob gives %v, not message too big", me, err)
		}
		t.Logf("131 clients: measure %d >= 2^33 - 2^12, gob refuses: %v", me, err)
	}
}
