package chord

import (
	"bytes"
)

// The iterator reads copies of the vnode's successors and fingers (FindSuccessors's), never the
// vnode's own lists, which stabilization and RPCs change concurrently.
type closestPreceedingVnodeIterator struct {
	key           []byte
	vn            *localVnode
	successors    []*Vnode
	finger        []*Vnode
	finger_idx    int
	successor_idx int
	yielded       map[string]struct{}
}

func (cp *closestPreceedingVnodeIterator) init(vn *localVnode, successors, finger []*Vnode,
	key []byte) {
	cp.key = key
	cp.vn = vn
	cp.successors = successors
	cp.finger = finger
	cp.successor_idx = len(successors) - 1
	cp.finger_idx = len(finger) - 1
	cp.yielded = make(map[string]struct{})
}

func (cp *closestPreceedingVnodeIterator) Next() *Vnode {
	// Try to find each node
	var successor_node *Vnode
	var finger_node *Vnode

	// Scan to find the next successor
	vn := cp.vn
	var i int
	for i = cp.successor_idx; i >= 0; i-- {
		if cp.successors[i] == nil {
			continue
		}
		if _, ok := cp.yielded[cp.successors[i].String()]; ok {
			continue
		}
		if between(vn.Id, cp.key, cp.successors[i].Id) {
			successor_node = cp.successors[i]
			break
		}
	}
	cp.successor_idx = i

	// Scan to find the next finger
	for i = cp.finger_idx; i >= 0; i-- {
		if cp.finger[i] == nil {
			continue
		}
		if _, ok := cp.yielded[cp.finger[i].String()]; ok {
			continue
		}
		if between(vn.Id, cp.key, cp.finger[i].Id) {
			finger_node = cp.finger[i]
			break
		}
	}
	cp.finger_idx = i

	// Determine which node is better
	if successor_node != nil && finger_node != nil {
		// Determine the closer node
		hb := cp.vn.ring.config.hashBits
		closest := closest_preceeding_vnode(successor_node,
			finger_node, cp.key, hb)
		if closest == successor_node {
			cp.successor_idx--
		} else {
			cp.finger_idx--
		}
		cp.yielded[closest.String()] = struct{}{}
		return closest

	} else if successor_node != nil {
		cp.successor_idx--
		cp.yielded[successor_node.String()] = struct{}{}
		return successor_node

	} else if finger_node != nil {
		cp.finger_idx--
		cp.yielded[finger_node.String()] = struct{}{}
		return finger_node
	}

	return nil
}

// Returns the closest preceeding Vnode to the key
func closest_preceeding_vnode(a, b *Vnode, key []byte, bits int) *Vnode {
	w := distanceWidth(a.Id, key, bits)
	if w2 := distanceWidth(b.Id, key, bits); w2 > w {
		w = w2
	}
	a_dist := distance(a.Id, key, bits, w)
	b_dist := distance(b.Id, key, bits, w)
	if bytes.Compare(a_dist, b_dist) <= 0 {
		return a
	} else {
		return b
	}
}

// distanceWidth is a width in bytes that holds a, b and 2^bits.
func distanceWidth(a, b []byte, bits int) int {
	w := bits/8 + 1
	if len(a) > w {
		w = len(a)
	}
	if len(b) > w {
		w = len(b)
	}
	return w
}

// Computes the forward distance from a to b modulus a ring size, (b - a) % 2^bits, as a big-endian
// number of w bytes (w at least distanceWidth(a, b, bits)), so that two distances of the same w
// compare with bytes.Compare.
//
// The fork computes it on byte arrays instead of math/big (notes/chord-plain-plan.md, Q2), with
// the same value for every a, b and bits >= 0 (TestDistanceMatchesBig).
func distance(a, b []byte, bits int, w int) []byte {
	dist := make([]byte, w)
	borrow := 0
	for k := 0; k < w; k++ {
		// the byte k from the right of b and of a (zero beyond their length)
		bk, ak := 0, 0
		if k < len(b) {
			bk = int(b[len(b)-1-k])
		}
		if k < len(a) {
			ak = int(a[len(a)-1-k])
		}
		v := bk - ak - borrow
		borrow = 0
		if v < 0 {
			v += 256
			borrow = 1
		}
		dist[w-1-k] = byte(v)
	}
	// dist is now (b - a) mod 2^(8w); since bits < 8w, the mod 2^bits is its low bits.
	maskBits(dist, bits)
	return dist
}
