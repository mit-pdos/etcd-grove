package n1b4pinrereview

// A Go transcription of Lean's `ufWire` (Proof/google_golang_org/protobuf/proto/UfWire.lean at
// 6b84692f7d), written from the Lean text, NOT from protobuf-go: varintEnc, IsVarint, TagOk,
// WVal, WFields, Routed. The parse is deterministic: WVal has no constructor of wire type 4, so the
// first end-group tag at a level closes the group.

import (
	"errors"
	"fmt"
)

type fieldSchema [][2]any // (num, []wt)

var permSchema = map[uint64][]uint64{1: {0}, 2: {2}, 3: {2}}
var userOptsSchema = map[uint64][]uint64{1: {0}}

func varintEnc(n uint64) []byte {
	var out []byte
	for n >= 128 {
		out = append(out, byte(n%128+128))
		n /= 128
	}
	return append(out, byte(n))
}

// IsVarint prefix: returns its length and value, or -1.
// 1 ≤ len ≤ 10, every byte but the last ≥ 128, last < 128, value < 2^64.
func readVarint(b []byte) (int, uint64, bool) {
	var v uint64
	for i := 0; i < len(b) && i < 10; i++ {
		x := uint64(b[i])
		if i == 9 {
			// value < 2^64: the tenth byte contributes x*2^63
			if x >= 128 {
				return -1, 0, false
			}
			if x > 1 {
				return -1, 0, false
			}
		}
		v |= (x & 0x7f) << (7 * uint(i))
		if x < 128 {
			return i + 1, v, true
		}
	}
	return -1, 0, false
}

var errUF = errors.New("not ufWire")

// WVal d num wt: returns consumed length.
func wval(d int, num, wt uint64, b []byte) (int, error) {
	switch wt {
	case 0:
		n, _, ok := readVarint(b)
		if !ok {
			return 0, fmt.Errorf("%w: varint", errUF)
		}
		return n, nil
	case 1:
		if len(b) < 8 {
			return 0, fmt.Errorf("%w: i64", errUF)
		}
		return 8, nil
	case 5:
		if len(b) < 4 {
			return 0, fmt.Errorf("%w: i32", errUF)
		}
		return 4, nil
	case 2:
		n, l, ok := readVarint(b)
		if !ok || uint64(len(b)-n) < l {
			return 0, fmt.Errorf("%w: len", errUF)
		}
		return n + int(l), nil
	case 3:
		if d < 1 {
			return 0, fmt.Errorf("%w: group depth", errUF)
		}
		// WFields (d-1) body, then etag with TagOk false num 4
		pos := 0
		for {
			n, tv, ok := readVarint(b[pos:])
			if !ok {
				return 0, fmt.Errorf("%w: inner tag", errUF)
			}
			inum, iwt := tv>>3, tv&7
			if inum < 1 || inum >= 1<<31 {
				return 0, fmt.Errorf("%w: inner tag num", errUF)
			}
			pos += n
			if iwt == 4 {
				if inum != num {
					return 0, fmt.Errorf("%w: end tag num", errUF)
				}
				return pos, nil
			}
			m, err := wval(d-1, inum, iwt, b[pos:])
			if err != nil {
				return 0, err
			}
			pos += m
		}
	default:
		return 0, fmt.Errorf("%w: wire type %d", errUF, wt)
	}
}

func routed(s map[uint64][]uint64, num, wt uint64) bool {
	for _, w := range s[num] {
		if w == wt {
			return false
		}
	}
	return true
}

// ufWire s uf
func ufWire(s map[uint64][]uint64, uf []byte) error {
	pos := 0
	for pos < len(uf) {
		n, tv, ok := readVarint(uf[pos:])
		if !ok {
			return fmt.Errorf("%w: tag", errUF)
		}
		num, wt := tv>>3, tv&7
		if num < 1 || num >= 1<<29 {
			return fmt.Errorf("%w: top tag num %d", errUF, num)
		}
		if string(uf[pos:pos+n]) != string(varintEnc(tv)) {
			return fmt.Errorf("%w: top tag not minimal", errUF)
		}
		pos += n
		m, err := wval(10001, num, wt, uf[pos:])
		if err != nil {
			return err
		}
		if !routed(s, num, wt) {
			return fmt.Errorf("%w: field %d wt %d is declared", errUF, num, wt)
		}
		pos += m
	}
	return nil
}
