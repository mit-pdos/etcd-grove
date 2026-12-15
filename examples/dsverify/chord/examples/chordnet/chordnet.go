// Package chordnet is the chord case study's self-checking workload (notes/chord-plain-plan.md):
// Chord rings made by armon/go-chord over its TCP transport (Go's net package), whose every machine
// runs a Chord node and checks the lookups it makes itself. A deployment d (Deployment: 1 to
// MaxNodes nodes, at the addresses d gives) has one machine per node, each running Node, which
// receives d and first checks it (WellFormed), returning at once if it fails.
//
// Node i's program (Node): a TCP transport at d.Nodes[i] (chord.InitTCPTransport), then a ring
// (node 0 creates one, chord.Create; every other node joins one through another node of d,
// chord.Join, retrying until a join succeeds), then rounds forever: a lookup of a random key for 1
// to NumSuccessors successors (Ring.Lookup), checked by LookupOk (it panics if the check fails);
// and now and then (one round in ChurnEvery, when d has another node) the node leaves the ring
// (Ring.Leave) and joins it again through another node.
//
// What a lookup is checked for (LookupOk), when it returns no error: it returns 1 to n vnodes, n
// the number asked for, none nil, each a vnode of the deployment (its host is a node's address and
// its id is the id go-chord gives that host's vnode of some index below NumVnodes, VnodeId), in
// clockwise order on the identifier ring from the key's hash (SHA-1, go-chord's), each strictly
// after the one before it: so no vnode twice. It is not checked that they are the key's true
// successors: under faults and churn Chord's ring need not be correct (Zave, "Reasoning about
// identifier spaces: how to make Chord correct", 2017), and nothing makes it correct in a bounded
// time.
//
// Faults (lost, late, cut connections, refused dials, machines that crash and restart) come from
// the network and the machines; nothing here makes any. Time is not modeled in the theorem: the
// stabilization intervals, sleeps and timeouts only shape the tests' runs.
package chordnet

import (
	"bytes"
	"crypto/sha1"
	"math/rand"
	"time"

	"github.com/armon/go-chord"
	"github.com/mit-pdos/etcd-grove/examples/lib/scw"
)

// Deployment is the system's deployment: Nodes[i] is node i's address, where its TCP transport
// listens and the host name its vnodes carry (go-chord dials a vnode at its Host).
type Deployment struct {
	Nodes []string
}

// The workload's constants.
const (
	// MaxNodes bounds a deployment's size.
	MaxNodes uint64 = 1000
	// NumVnodes and NumSuccessors are go-chord's defaults (chord.DefaultConfig).
	NumVnodes     uint64 = 8
	NumSuccessors uint64 = 8
	// StabilizeMinMs and StabilizeMaxMs bound a vnode's stabilization interval (go-chord's default
	// is 15 to 45 seconds; shorter here, so that the tests' runs see the ring change).
	StabilizeMinMs uint64 = 50
	StabilizeMaxMs uint64 = 150
	// TimeoutMs is the TCP transport's timeout for one call.
	TimeoutMs uint64 = 1000
	// RoundMs bounds the random wait before a round.
	RoundMs uint64 = 20
	// ChurnEvery: a round leaves and rejoins the ring with probability 1/ChurnEvery.
	ChurnEvery uint64 = 200
	// KeyRange: the keys looked up are "k0" .. "k<KeyRange-1>".
	KeyRange uint64 = 1 << 20
)

// WellFormed says whether d is a deployment the system runs: 1 to MaxNodes nodes, every address
// valid (scw.AddrOk) and distinct from the others (one listener per address).
func WellFormed(d Deployment) bool {
	n := uint64(len(d.Nodes))
	if n < 1 || MaxNodes < n {
		return false
	}
	seen := make(map[string]bool)
	for _, a := range d.Nodes {
		if !scw.AddrOk(a) || seen[a] {
			return false
		}
		seen[a] = true
	}
	return true
}

// Config is node i's go-chord configuration: go-chord's defaults (chord.DefaultConfig: SHA-1 ids,
// NumVnodes vnodes, NumSuccessors successors, no delegate) at host d.Nodes[i], with the shorter
// stabilization interval.
func Config(d Deployment, i uint64) *chord.Config {
	conf := chord.DefaultConfig(d.Nodes[i])
	conf.StabilizeMin = time.Duration(StabilizeMinMs) * time.Millisecond
	conf.StabilizeMax = time.Duration(StabilizeMaxMs) * time.Millisecond
	return conf
}

// VnodeId is the id go-chord gives host's vnode of index idx (localVnode.genId): the SHA-1 hash
// of the host name followed by idx as two big-endian bytes.
func VnodeId(host string, idx uint64) []byte {
	h := sha1.New()
	h.Write([]byte(host))
	h.Write([]byte{byte(idx >> 8), byte(idx)})
	return h.Sum(nil)
}

// equalBytes reports whether a and b hold the same bytes.
func equalBytes(a []byte, b []byte) bool {
	if len(a) != len(b) {
		return false
	}
	for i := 0; i < len(a); i++ {
		if a[i] != b[i] {
			return false
		}
	}
	return true
}

// IsVnode reports whether vn is a vnode of the deployment d: its host is a node's address and its
// id is VnodeId of that host and an index below NumVnodes.
func IsVnode(d Deployment, vn *chord.Vnode) bool {
	for _, a := range d.Nodes {
		if vn.Host == a {
			for idx := uint64(0); idx < NumVnodes; idx++ {
				if equalBytes(vn.Id, VnodeId(a, idx)) {
					return true
				}
			}
			return false
		}
	}
	return false
}

// Before reports whether id a comes strictly before id b going clockwise around the identifier ring
// from h (where h itself comes first): the ids are compared as big-endian numbers, as go-chord does.
func Before(h []byte, a []byte, b []byte) bool {
	if bytes.Equal(a, b) {
		return false
	}
	if bytes.Equal(a, h) {
		return true
	}
	// a is strictly between h and b, clockwise (go-chord's between(h, b, a))
	if bytes.Compare(h, b) == 1 {
		return bytes.Compare(h, a) == -1 || bytes.Compare(b, a) == 1
	}
	return bytes.Compare(h, a) == -1 && bytes.Compare(b, a) == 1
}

// LookupOk is the check of a lookup of key for n successors that returned res and no error: 1 to n
// vnodes, none nil, each a vnode of d (IsVnode), each strictly after the one before it clockwise
// from the key's hash (Before).
func LookupOk(d Deployment, n uint64, key []byte, res []*chord.Vnode) bool {
	if len(res) < 1 || n < uint64(len(res)) {
		return false
	}
	for _, vn := range res {
		if vn == nil || !IsVnode(d, vn) {
			return false
		}
	}
	h := sha1.Sum(key)
	for j := 1; j < len(res); j++ {
		if !Before(h[:], res[j-1].Id, res[j].Id) {
			return false
		}
	}
	return true
}

// digit is n's last decimal digit.
func digit(n uint64) string {
	return string([]byte{byte('0' + n%10)})
}

// digits is n in decimal.
func digits(n uint64) string {
	if n < 10 {
		return digit(n)
	}
	return digits(n/10) + digit(n)
}

// ms is a random duration of 0 to max milliseconds.
func ms(max uint64) time.Duration {
	return time.Duration(rand.Intn(int(max)+1)) * time.Millisecond
}

// join is node i's ring: a new one if create is set, otherwise one joined through another node
// of d, chosen at random, retrying until a join succeeds.
func join(d Deployment, i uint64, trans chord.Transport, create bool) *chord.Ring {
	if create {
		r, _ := chord.Create(Config(d, i), trans)
		return r
	}
	for {
		j := uint64(rand.Intn(len(d.Nodes)))
		if j != i {
			r, err := chord.Join(Config(d, i), trans, d.Nodes[j])
			if err == nil {
				return r
			}
		}
		time.Sleep(ms(RoundMs))
	}
}

// Node is the program of the machine of d's node i (0 <= i < len(d.Nodes)): it returns at once if
// d is not well formed (WellFormed), i is not a node's index, or its transport cannot listen at
// d.Nodes[i]; otherwise it runs the node's rounds (the package comment) and never returns.
func Node(d Deployment, i uint64) {
	if !WellFormed(d) || uint64(len(d.Nodes)) <= i {
		return
	}
	trans, err := chord.InitTCPTransport(d.Nodes[i], time.Duration(TimeoutMs)*time.Millisecond)
	if err != nil {
		return
	}
	r := join(d, i, trans, i == 0)
	for {
		time.Sleep(ms(RoundMs))
		if 1 < len(d.Nodes) && rand.Intn(int(ChurnEvery)) == 0 {
			r.Leave()
			r = join(d, i, trans, false)
			continue
		}
		n := uint64(1 + rand.Intn(int(NumSuccessors)))
		key := []byte("k" + digits(uint64(rand.Intn(int(KeyRange)))))
		res, err := r.Lookup(int(n), key)
		if err == nil && !LookupOk(d, n, key, res) {
			panic("chordnet: a lookup returned a vnode list that is not the deployment's, in order")
		}
	}
}
