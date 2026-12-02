package gryffnet

// The register the clients operate on, as a porcupine model, and its codec over remote's wire.

import (
	"encoding/binary"

	"github.com/anishathalye/porcupine"
	"github.com/mit-pdos/etcd-grove/examples/lib/remote"
)

// The register's operations (In.Op).
const (
	OpRead  uint64 = 0
	OpWrite uint64 = 1
	OpCAS   uint64 = 2
)

// In is a register operation: Read; Write(A); CAS(A, B) (if the value is A, set it to B). An Op
// other than OpWrite and OpCAS is a Read; fields an operation does not use are zero.
type In struct {
	Op uint64
	A  int64
	B  int64
}

// Out is an operation's output: Unknown (its outcome is unknown), or a Read's value V; a Write's
// and a CAS's output is Out{} (Gryff's RMWReply does not say whether the swap happened: later
// reads find its effect, if any).
type Out struct {
	Unknown bool
	V       int64
}

// apply is the register's step from value v: the next value and the output.
func apply(v int64, in In) (int64, Out) {
	if in.Op == OpWrite {
		return in.A, Out{}
	}
	if in.Op == OpCAS {
		if v == in.A {
			return in.B, Out{}
		}
		return v, Out{}
	}
	return v, Out{V: v}
}

// isWrite reports whether in changes the register (a Write or a CAS): only those are left pending
// when their outcome is unknown.
func isWrite(in In) bool {
	return in.Op == OpWrite || in.Op == OpCAS
}

// Cfg is a configuration: the register's value, and the operations of unknown outcome that may
// still take effect (each at most once).
type Cfg struct {
	V    int64
	Pend []In
}

// State is the model's state: the configurations the history may have reached are those
// reachable from Cfgs by pending operations taking effect (reach).
type State struct {
	Cfgs []Cfg
}

// without is p without its element at index i, in a new slice.
func without(p []In, i int) []In {
	q := make([]In, 0, len(p))
	for j := 0; j < len(p); j++ {
		if j != i {
			q = append(q, p[j])
		}
	}
	return q
}

// with is p with x added at the end, in a new slice.
func with(p []In, x In) []In {
	q := make([]In, len(p)+1)
	copy(q, p)
	q[len(p)] = x
	return q
}

// sameCfg reports whether a and b are the same configuration (the same pending list, in order).
func sameCfg(a Cfg, b Cfg) bool {
	if a.V != b.V || len(a.Pend) != len(b.Pend) {
		return false
	}
	for i := 0; i < len(a.Pend); i++ {
		if a.Pend[i] != b.Pend[i] {
			return false
		}
	}
	return true
}

// hasCfg reports whether c is in cs.
func hasCfg(cs []Cfg, c Cfg) bool {
	for i := 0; i < len(cs); i++ {
		if sameCfg(cs[i], c) {
			return true
		}
	}
	return false
}

// reach is the configurations reachable from c by pending operations taking effect (c included).
// Each takes effect at most once, so the search ends.
func reach(c Cfg) []Cfg {
	out := []Cfg{c}
	for k := 0; k < len(out); k++ {
		x := out[k]
		for i := 0; i < len(x.Pend); i++ {
			v, _ := apply(x.V, x.Pend[i])
			y := Cfg{V: v, Pend: without(x.Pend, i)}
			if !hasCfg(out, y) {
				out = append(out, y)
			}
		}
	}
	return out
}

// step is the model's step: an operation of unknown outcome that writes is pending in every
// configuration (one that reads does nothing); an answered operation is one at a configuration
// reachable from the state's whose output is the answer.
func step(s State, in In, o Out) (bool, State) {
	if o.Unknown {
		if !isWrite(in) {
			return true, s
		}
		cs := make([]Cfg, 0, len(s.Cfgs))
		for i := 0; i < len(s.Cfgs); i++ {
			cs = append(cs, Cfg{V: s.Cfgs[i].V, Pend: with(s.Cfgs[i].Pend, in)})
		}
		return true, State{Cfgs: cs}
	}
	cs := make([]Cfg, 0)
	for i := 0; i < len(s.Cfgs); i++ {
		r := reach(s.Cfgs[i])
		for j := 0; j < len(r); j++ {
			v, want := apply(r[j].V, in)
			y := Cfg{V: v, Pend: r[j].Pend}
			if want == o && !hasCfg(cs, y) {
				cs = append(cs, y)
			}
		}
	}
	return len(cs) > 0, State{Cfgs: cs}
}

// equal reports whether a and b are the same state (as values: the same configurations, in order).
func equal(a State, b State) bool {
	if len(a.Cfgs) != len(b.Cfgs) {
		return false
	}
	for i := 0; i < len(a.Cfgs); i++ {
		if !sameCfg(a.Cfgs[i], b.Cfgs[i]) {
			return false
		}
	}
	return true
}

// Model is the int64 register from 0 whose compare-and-swap does not report its outcome, with
// pending operations (a write or compare-and-swap of unknown outcome may take effect at any later
// time, once, or never), as a porcupine model. Inputs are Ins, outputs Outs.
func Model() porcupine.Model {
	return porcupine.Model{
		Init: func() any { return State{Cfgs: []Cfg{Cfg{V: 0, Pend: nil}}} },
		Step: func(state, input, output any) (bool, any) {
			ok, s := step(state.(State), input.(In), output.(Out))
			return ok, s
		},
		Equal: func(a, b any) bool { return equal(a.(State), b.(State)) },
	}
}

// Codec is the register's codec: an input as 24 bytes (Op, A, B), an output as 9 (1 if unknown,
// else 0; V), each 64-bit field 8 bytes little-endian (of its two's complement). Every input has
// its own encoding (remote's Check needs DecIn to give back the input EncIn encoded).
func Codec() remote.Codec {
	return remote.Codec{
		EncIn: func(in any) []byte {
			x := in.(In)
			b := make([]byte, 24)
			binary.LittleEndian.PutUint64(b[0:8], x.Op)
			binary.LittleEndian.PutUint64(b[8:16], uint64(x.A))
			binary.LittleEndian.PutUint64(b[16:24], uint64(x.B))
			return b
		},
		DecIn: func(b []byte) (any, bool) {
			if len(b) != 24 {
				return nil, false
			}
			return In{Op: binary.LittleEndian.Uint64(b[0:8]), A: int64(binary.LittleEndian.Uint64(b[8:16])),
				B: int64(binary.LittleEndian.Uint64(b[16:24]))}, true
		},
		EncOut: func(out any) []byte {
			o := out.(Out)
			b := make([]byte, 9)
			if o.Unknown {
				b[0] = 1
			}
			binary.LittleEndian.PutUint64(b[1:9], uint64(o.V))
			return b
		},
		DecOut: func(b []byte) (any, bool) {
			if len(b) != 9 || b[0] > 1 {
				return nil, false
			}
			return Out{Unknown: b[0] == 1, V: int64(binary.LittleEndian.Uint64(b[1:9]))}, true
		},
		IsRead:    func(in any) bool { return !isWrite(in.(In)) },
		Unknown:   func(in any) any { return Out{Unknown: true} },
		IsUnknown: func(out any) bool { return out.(Out).Unknown },
	}
}
