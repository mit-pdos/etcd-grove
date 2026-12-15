package chordnet

import (
	"bytes"
	"crypto/sha1"
	"fmt"
	"math/rand"
	"net"
	"os"
	"strconv"
	"sync"
	"sync/atomic"
	"testing"
	"time"

	"github.com/armon/go-chord"
)

// A test deployment's machines listen on loopback addresses (127.0.0.0/8 is all loopback on
// Linux): 127.<a>.<b>.<c>:<p> for random a, b, c and a port p in 1024-32767 (outside Linux's
// ephemeral range, which AddrOk refuses), each one that can be listened on now.
func freeAddr(seen map[string]bool) string {
	for {
		a := fmt.Sprintf("127.%d.%d.%d:%d", 1+rand.Intn(254), rand.Intn(256), 1+rand.Intn(254),
			1024+rand.Intn(32768-1024))
		if seen[a] {
			continue
		}
		l, err := net.Listen("tcp", a)
		if err != nil {
			continue
		}
		l.Close()
		seen[a] = true
		return a
	}
}

func randomDeployment(n int) Deployment {
	seen := map[string]bool{}
	var d Deployment
	for i := 0; i < n; i++ {
		d.Nodes = append(d.Nodes, freeAddr(seen))
	}
	return d
}

// TestWellFormed: WellFormed accepts deployments within the bounds and refuses malformed ones.
func TestWellFormed(t *testing.T) {
	d := Deployment{Nodes: []string{"127.0.0.1:7401", "127.0.0.1:7402"}}
	if !WellFormed(d) {
		t.Fatalf("%v refused", d)
	}
	for name, b := range map[string]Deployment{
		"no node":           {},
		"a repeated node":   {Nodes: []string{"127.0.0.1:7401", "127.0.0.1:7401"}},
		"an ephemeral port": {Nodes: []string{"127.0.0.1:40000"}},
		"a host name":       {Nodes: []string{"localhost:7401"}},
	} {
		if WellFormed(b) {
			t.Errorf("%s: passed", name)
		}
	}
}

// TestVnodeId: VnodeId is go-chord's id (a one-node ring's vnodes are exactly the host's
// VnodeIds).
func TestVnodeId(t *testing.T) {
	d := randomDeployment(1)
	trans, err := chord.InitTCPTransport(d.Nodes[0], time.Second)
	if err != nil {
		t.Fatal(err)
	}
	defer trans.Shutdown()
	r, err := chord.Create(Config(d, 0), trans)
	if err != nil {
		t.Fatal(err)
	}
	defer r.Shutdown()
	vns, err := trans.ListVnodes(d.Nodes[0])
	if err != nil || uint64(len(vns)) != NumVnodes {
		t.Fatalf("ListVnodes: %v %v", vns, err)
	}
	for _, vn := range vns {
		if !IsVnode(d, vn) {
			t.Errorf("%s/%x is not one of the deployment's vnodes", vn.Host, vn.Id)
		}
	}
	if IsVnode(d, &chord.Vnode{Id: VnodeId(d.Nodes[0], NumVnodes), Host: d.Nodes[0]}) {
		t.Errorf("index NumVnodes accepted")
	}
}

// keyHash is go-chord's hash of a looked-up key (Ring.Lookup).
func keyHash(key []byte) []byte {
	h := sha1.Sum(key)
	return h[:]
}

// dist is the clockwise distance from a to b on the 160-bit ring, (b - a) mod 2^160, as 20
// big-endian bytes.
func dist(a, b []byte) []byte {
	out := make([]byte, 20)
	borrow := 0
	for i := 19; i >= 0; i-- {
		x := int(b[i]) - int(a[i]) - borrow
		borrow = 0
		if x < 0 {
			x += 256
			borrow = 1
		}
		out[i] = byte(x)
	}
	return out
}

// stats of a stress run, beyond LookupOk: lookups whose list is not in clockwise order from the
// key (strictly: no repeats), and lookups whose first vnode is not the key's successor among the
// vnodes of the nodes that are in the ring.
type stats struct {
	lookups, errs, unordered, repeats, churns, okLookups int64
	firstUnordered                                       atomic.Value
}

// node is Node's loop with the stress run's extra checks (stats); it stops when stop is closed.
// A LookupOk failure fails the test.
func node(t *testing.T, d Deployment, i uint64, churn bool, st *stats, stop chan struct{},
	wg *sync.WaitGroup) {
	defer wg.Done()
	// CHORD_TIMEOUT_US (microseconds) shortens the transport's call timeout, so that calls to live
	// nodes time out: the network faults the theorem's model allows (a call may fail at any time),
	// which go-chord takes for failed nodes.
	timeout := time.Duration(TimeoutMs) * time.Millisecond
	if us := envInt("CHORD_TIMEOUT_US", 0); us > 0 {
		timeout = time.Duration(us) * time.Microsecond
	}
	trans, err := chord.InitTCPTransport(d.Nodes[i], timeout)
	if err != nil {
		t.Errorf("node %d: %v", i, err)
		return
	}
	r := join(d, i, trans, i == 0)
	for {
		select {
		case <-stop:
			r.Shutdown()
			return
		default:
		}
		time.Sleep(ms(RoundMs))
		if churn && 1 < len(d.Nodes) && rand.Intn(int(ChurnEvery)) == 0 {
			atomic.AddInt64(&st.churns, 1)
			r.Leave()
			r = join(d, i, trans, false)
			continue
		}
		n := uint64(1 + rand.Intn(int(NumSuccessors)))
		key := []byte("k" + digits(uint64(rand.Intn(int(KeyRange)))))
		res, err := r.Lookup(int(n), key)
		atomic.AddInt64(&st.lookups, 1)
		if err != nil {
			atomic.AddInt64(&st.errs, 1)
			continue
		}
		atomic.AddInt64(&st.okLookups, 1)
		if !LookupOk(d, n, key, res) {
			t.Errorf("node %d: Lookup(%d, %q) = %v: not LookupOk", i, n, key, res)
			continue
		}
		seenV := map[string]bool{}
		for _, v := range res {
			if seenV[v.String()] {
				atomic.AddInt64(&st.repeats, 1)
				break
			}
			seenV[v.String()] = true
		}
		kh := keyHash(key)
		for j := 1; j < len(res); j++ {
			if bytes.Compare(dist(kh, res[j-1].Id), dist(kh, res[j].Id)) >= 0 {
				atomic.AddInt64(&st.unordered, 1)
				var s string
				for _, v := range res {
					s += fmt.Sprintf(" %s/%x", v.Host, dist(kh, v.Id)[:3])
				}
				st.firstUnordered.CompareAndSwap(nil, fmt.Sprintf("Lookup(%d, %q):%s", n, key, s))
				break
			}
		}
	}
}

func envInt(name string, def int) int {
	if v, err := strconv.Atoi(os.Getenv(name)); err == nil {
		return v
	}
	return def
}

// TestStress: CHORD_NODES nodes (default 5) in this process over loopback TCP for CHORD_SECS
// seconds (default 10), with churn unless CHORD_NOCHURN is set, and spurious call timeouts if
// CHORD_TIMEOUT_US is set: every lookup must pass LookupOk; the order of the lists is reported.
func TestStress(t *testing.T) {
	d := randomDeployment(envInt("CHORD_NODES", 5))
	st := &stats{}
	stop := make(chan struct{})
	var wg sync.WaitGroup
	for i := range d.Nodes {
		wg.Add(1)
		go node(t, d, uint64(i), os.Getenv("CHORD_NOCHURN") == "", st, stop, &wg)
	}
	time.Sleep(time.Duration(envInt("CHORD_SECS", 10)) * time.Second)
	close(stop)
	// A node may be joining forever (the ring may have fallen apart): do not wait for it.
	done := make(chan struct{})
	go func() { wg.Wait(); close(done) }()
	select {
	case <-done:
	case <-time.After(5 * time.Second):
		t.Logf("some node did not stop (joining)")
	}
	t.Logf("lookups %d, errors %d, answered %d, unordered %d, repeats %d, churns %d", st.lookups,
		st.errs, st.okLookups, st.unordered, st.repeats, st.churns)
	if f := st.firstUnordered.Load(); f != nil {
		t.Logf("first unordered: %s", f)
	}
}

// TestLookupOkOrder: LookupOk accepts a deployment's vnodes in clockwise order from the key's hash
// and refuses them repeated or out of that order.
func TestLookupOkOrder(t *testing.T) {
	d := Deployment{Nodes: []string{"127.0.0.1:7401", "127.0.0.1:7402"}}
	var vns []*chord.Vnode
	for _, a := range d.Nodes {
		for idx := uint64(0); idx < NumVnodes; idx++ {
			vns = append(vns, &chord.Vnode{Id: VnodeId(a, idx), Host: a})
		}
	}
	key := []byte("k42")
	h := keyHash(key)
	// The deployment's vnodes sorted clockwise from h.
	for i := 1; i < len(vns); i++ {
		for j := i; j > 0 && bytes.Compare(dist(h, vns[j].Id), dist(h, vns[j-1].Id)) < 0; j-- {
			vns[j], vns[j-1] = vns[j-1], vns[j]
		}
	}
	ok := vns[:4]
	if !LookupOk(d, 4, key, ok) {
		t.Fatalf("ordered list refused")
	}
	if LookupOk(d, 4, key, []*chord.Vnode{vns[0], vns[1], vns[1], vns[2]}) {
		t.Errorf("repeated vnode accepted")
	}
	if LookupOk(d, 4, key, []*chord.Vnode{vns[0], vns[2], vns[1], vns[3]}) {
		t.Errorf("out of order accepted")
	}
	if LookupOk(d, 2, key, []*chord.Vnode{vns[len(vns)-1], vns[0]}) {
		t.Errorf("a list wrapping past the key accepted")
	}
	if !Before(h, h, vns[0].Id) || Before(h, vns[0].Id, h) {
		t.Errorf("the key's hash itself is not first")
	}
}
