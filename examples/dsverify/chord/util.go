package chord

import (
	"bytes"
	"fmt"
	"math/rand"
	"time"
)

// Generates a random stabilization time, uniform in [StabilizeMin, StabilizeMax)
// (StabilizeMin when the interval is empty or its length overflows).
// Rewritten from rand.Float64 to rand.Int63n, which Goose translates (notes/chord-plain-plan.md).
func randStabilize(conf *Config) time.Duration {
	min := conf.StabilizeMin
	d := conf.StabilizeMax - min
	if d <= 0 {
		return min
	}
	return min + time.Duration(rand.Int63n(int64(d)))
}

// Checks if a key is STRICTLY between two ID's exclusively
func between(id1, id2, key []byte) bool {
	// Check for ring wrap around
	if bytes.Compare(id1, id2) == 1 {
		return bytes.Compare(id1, key) == -1 ||
			bytes.Compare(id2, key) == 1
	}

	// Handle the normal case
	return bytes.Compare(id1, key) == -1 &&
		bytes.Compare(id2, key) == 1
}

// Checks if a key is between two ID's, right inclusive
func betweenRightIncl(id1, id2, key []byte) bool {
	// Check for ring wrap around
	if bytes.Compare(id1, id2) == 1 {
		return bytes.Compare(id1, key) == -1 ||
			bytes.Compare(id2, key) >= 0
	}

	return bytes.Compare(id1, key) == -1 &&
		bytes.Compare(id2, key) >= 0
}

// Computes the offset by (n + 2^exp) % (2^mod), as the minimal big-endian bytes of the result
// (no leading zero byte; empty for zero), as math/big's Int.Bytes gave it upstream.
//
// The fork computes it on byte arrays instead of math/big (notes/chord-plain-plan.md, Q2), with
// the same result for every id, exp >= 0 and mod >= 0 (TestPowerOffsetMatchesBig).
func powerOffset(id []byte, exp int, mod int) []byte {
	// The width: room for id, 2^exp and 2^mod, so nothing is lost before the mod.
	w := len(id)
	if exp/8+1 > w {
		w = exp/8 + 1
	}
	if mod/8+1 > w {
		w = mod/8 + 1
	}
	sum := make([]byte, w)
	copy(sum[w-len(id):], id)

	// Add 2^exp: the bit exp%8 of the byte exp/8 from the right, with carry.
	carry := uint(1) << uint(exp%8)
	for k := w - 1 - exp/8; k >= 0 && carry != 0; k-- {
		v := uint(sum[k]) + carry
		sum[k] = byte(v)
		carry = v >> 8
	}

	// Mod 2^mod: clear every bit at or above mod.
	maskBits(sum, mod)
	return trimLeadingZeros(sum)
}

// maskBits clears every bit of the big-endian number b at position bits or above.
func maskBits(b []byte, bits int) {
	w := len(b)
	for k := 0; k < w; k++ {
		pos := (w - 1 - k) * 8 // the position of the byte's lowest bit
		if pos >= bits {
			b[k] = 0
		} else if pos+8 > bits {
			b[k] = b[k] & byte((uint(1)<<uint(bits-pos))-1)
		}
	}
}

// trimLeadingZeros returns b without its leading zero bytes.
func trimLeadingZeros(b []byte) []byte {
	k := 0
	for k < len(b) && b[k] == 0 {
		k++
	}
	return b[k:]
}

// max returns the max of two ints
func max(a, b int) int {
	if a >= b {
		return a
	} else {
		return b
	}
}

// min returns the min of two ints
func min(a, b int) int {
	if a <= b {
		return a
	} else {
		return b
	}
}

// Returns the vnode nearest a key
func nearestVnodeToKey(vnodes []*Vnode, key []byte) *Vnode {
	for i := len(vnodes) - 1; i >= 0; i-- {
		if bytes.Compare(vnodes[i].Id, key) == -1 {
			return vnodes[i]
		}
	}
	// Return the last vnode
	return vnodes[len(vnodes)-1]
}

// Merges errors together
func mergeErrors(err1, err2 error) error {
	if err1 == nil {
		return err2
	} else if err2 == nil {
		return err1
	} else {
		return fmt.Errorf("%s\n%s", err1, err2)
	}
}
