package netscw

import (
	"math/rand"
	"net"
	"sync"

	"github.com/anishathalye/porcupine"
)

// Check is the checker's machine. It runs rounds, forever: in each, a random number of clients
// (any number, at least one), forked at once, each running a random number of random
// transactions, concurrently; once all of them are done, porcupine checks the round's history
// against bbolt's model, and Check panics unless the history is linearizable, that is, unless
// the transactions are strictly serializable and every acknowledged commit survived the server's
// crashes (Model).
//
// Each round's transactions name only the round's own top-level buckets (roundPrefix), so a
// round's history is checked from the empty database: a transaction of an earlier round whose
// outcome is unknown, which may still commit at any later time, touches none of them.
func Check(d Deployment) {
	if !WellFormed(d) {
		return
	}
	for r := uint64(0); ; r++ {
		checkRound(d, r)
	}
}

// checkRound runs round r's clients, waits for them, and panics unless porcupine accepts their
// history; it returns the history.
func checkRound(d Deployment, r uint64) []porcupine.Operation {
	h := &history{}
	prefix := roundPrefix(r)
	var wg sync.WaitGroup
	for {
		wg.Add(1)
		go func() {
			client(d, h, prefix)
			wg.Done()
		}()
		if rand.Intn(4) == 0 {
			break
		}
	}
	wg.Wait()
	if !porcupine.CheckOperations(Model(), h.ops) {
		panic("netscw: bbolt's transactions are not strictly serializable, or lost an acknowledged commit")
	}
	return h.ops
}

// roundPrefix is the prefix of round r's top-level bucket names: "R" and r's 8 bytes, big-endian.
// A name of another round is outside [prefix, prefix+"\xff").
func roundPrefix(r uint64) string {
	b := []byte{'R'}
	for i := 7; i >= 0; i-- {
		b = append(b, byte(r>>(8*i)))
	}
	return string(b)
}

// never is the return time of an operation whose outcome is unknown: porcupine may place it
// anywhere after its call, after every other operation included.
const never = int64(1<<63 - 1)

// history is a round's history: its operations, timed by a logical clock (each reading one more
// than the one before).
type history struct {
	mu    sync.Mutex
	clock int64
	ops   []porcupine.Operation
}

func (h *history) now() int64 {
	h.mu.Lock()
	h.clock++
	t := h.clock
	h.mu.Unlock()
	return t
}

// add records the transaction txn, called at call, with outcome out, returned at ret.
func (h *history) add(txn Txn, call int64, out Outcome, ret int64) {
	h.mu.Lock()
	h.ops = append(h.ops, porcupine.Operation{Input: txn, Call: call, Output: out, Return: ret})
	h.mu.Unlock()
}

// client runs a random number of transactions (at least one), one after the other, each at random
// one of the four kinds. Its own reads (seen) give the values its conditional Puts expect.
func client(d Deployment, h *history, prefix string) {
	var seen []string
	for {
		switch rand.Intn(4) {
		case 0:
			oneShot(d, h, prefix, &seen, true) // db.Update
		case 1:
			oneShot(d, h, prefix, &seen, false) // db.View
		case 2:
			interactive(d, h, prefix, &seen, true) // db.Begin(true), operations, Commit or Rollback
		default:
			interactive(d, h, prefix, &seen, false) // db.Begin(false), operations, Commit or Rollback
		}
		if rand.Intn(8) == 0 {
			return
		}
	}
}

// remember adds the values r read to seen.
func remember(seen *[]string, r Result) {
	if r.Found && r.Val != "" {
		*seen = append(*seen, r.Val)
	}
	for _, p := range r.Pairs {
		if !p.Bucket {
			*seen = append(*seen, p.Val)
		}
	}
}

// roundTrip sends the request b on c and reads the answer.
func roundTrip(c net.Conn, b []byte) (dec, bool) {
	if !send(c, b) {
		return dec{}, false
	}
	return recv(c)
}

// oneShot runs a random list of operations (possibly none) as one Update (writable) or one View,
// over a connection of its own, and records it. If the server is not reached, nothing is sent and
// nothing recorded; if the answer is not a success, the outcome is unknown.
func oneShot(d Deployment, h *history, prefix string, seen *[]string, writable bool) {
	txn := Txn{Writable: writable, Commit: writable}
	for rand.Intn(4) != 0 {
		txn.Ops = append(txn.Ops, randomOp(prefix, *seen))
	}
	c, err := net.DialTimeout("tcp", d.Server, ioTimeout)
	if err != nil {
		return
	}
	defer c.Close()
	var e enc
	if writable {
		e.byte1(reqUpdate)
	} else {
		e.byte1(reqView)
	}
	e.u64(uint64(len(txn.Ops)))
	for _, op := range txn.Ops {
		e.op(op)
	}
	call := h.now()
	a, ok := roundTrip(c, e.b)
	end := a.byte1()
	n := a.u64()
	var rs []Result
	for i := uint64(0); i < n && a.ok; i++ {
		rs = append(rs, a.result())
	}
	ret := h.now()
	if !ok || !a.ok || end != codeOK {
		h.add(txn, call, Outcome{}, never)
		return
	}
	for _, r := range rs {
		remember(seen, r)
	}
	h.add(txn, call, Outcome{Known: true, Results: rs, End: end}, ret)
}

// interactive runs a session over a connection of its own: Begin (writable or read-only), then a
// random number of random operations, each a round trip, chosen as it goes (a conditional Put may
// expect a value the session just read), then, at random, Commit or Rollback; and records it. If
// the server is not reached, nothing is recorded; if any answer is missing, or the end of a
// writable session that commits is not a success, the outcome is unknown.
func interactive(d Deployment, h *history, prefix string, seen *[]string, writable bool) {
	c, err := net.DialTimeout("tcp", d.Server, ioTimeout)
	if err != nil {
		return
	}
	defer c.Close()
	txn := Txn{Writable: writable, Session: true}
	call := h.now()
	var b enc
	b.byte1(reqBegin)
	b.bool1(writable)
	a, ok := roundTrip(c, b.b)
	if !ok || a.byte1() != codeOK || !a.ok {
		h.add(txn, call, Outcome{}, never)
		return
	}
	var rs []Result
	for rand.Intn(4) != 0 {
		op := randomOp(prefix, *seen)
		txn.Ops = append(txn.Ops, op)
		var e enc
		e.byte1(reqOp)
		e.op(op)
		a, ok := roundTrip(c, e.b)
		r := a.result()
		if !ok || !a.ok {
			h.add(txn, call, Outcome{}, never)
			return
		}
		rs = append(rs, r)
		remember(seen, r)
	}
	txn.Commit = rand.Intn(2) == 0
	var e enc
	e.byte1(reqEnd)
	e.bool1(txn.Commit)
	a, ok = roundTrip(c, e.b)
	end := a.byte1()
	ret := h.now()
	if !ok || !a.ok || (writable && txn.Commit && end != codeOK) {
		h.add(txn, call, Outcome{}, never)
		return
	}
	h.add(txn, call, Outcome{Known: true, Results: rs, End: end}, ret)
}

// The names: a few, so that transactions conflict, and the key "" now and then (bbolt refuses it
// as a key or a bucket's name).
var names = []string{"a", "b", "c"}

// name is a random name in a bucket: one of names, or, one time in eight, "".
func name() string {
	if rand.Intn(8) == 0 {
		return ""
	}
	return names[rand.Intn(len(names))]
}

// topName is a random top-level bucket's name of the round: the prefix and one of names, or, one
// time in eight, "".
func topName(prefix string) string {
	if rand.Intn(8) == 0 {
		return ""
	}
	return prefix + names[rand.Intn(len(names))]
}

// randomPath is a path of a random length from min to 2: a top-level bucket of the round, then
// names.
func randomPath(prefix string, min int) []string {
	n := rand.Intn(3)
	if n < min {
		n = min
	}
	var p []string
	if n > 0 {
		p = append(p, prefix+names[rand.Intn(len(names))])
	}
	for i := 1; i < n; i++ {
		p = append(p, names[rand.Intn(len(names))])
	}
	return p
}

// Value sizes: a value is of 1 to smallValue bytes, or, one time in two, of 1 to largeValue bytes,
// several of bbolt's pages (an entry larger than a page goes on overflow pages).
const (
	smallValue = 8
	largeValue = 4 * 4096
)

// randomValue is a value of a random size, one letter repeated (never empty: so that bbolt's nil
// means "no value").
func randomValue() string {
	size := 1 + rand.Intn(smallValue)
	if rand.Intn(2) == 0 {
		size = 1 + rand.Intn(largeValue)
	}
	ch := byte('a' + rand.Intn(4))
	b := make([]byte, size)
	for i := range b {
		b[i] = ch
	}
	return string(b)
}

// scanBound is a random bound of a scan at path's bucket: a name; at the root, a name of the
// round's (prefix and one of names, or "" or "\xff" after the prefix: the round's whole range).
func scanBound(prefix string, path []string) string {
	if len(path) > 0 {
		return name()
	}
	ends := []string{"", "\xff"}
	if rand.Intn(2) == 0 {
		return prefix + ends[rand.Intn(2)]
	}
	return prefix + names[rand.Intn(len(names))]
}

// randomOp is a random operation of one of the eight kinds, on a random bucket of the round (a key
// operation's in a bucket, the others' also at the root), with random names, values and bounds. A
// conditional Put expects, one time in two, a value from seen (if any), else no value.
func randomOp(prefix string, seen []string) Op {
	op := Op{Kind: byte(rand.Intn(8))}
	if onKey(op.Kind) {
		op.Path = randomPath(prefix, 1)
	} else {
		op.Path = randomPath(prefix, 0)
	}
	if len(op.Path) == 0 {
		op.Key = topName(prefix)
	} else {
		op.Key = name()
	}
	switch op.Kind {
	case opPut:
		op.Val = randomValue()
	case opCondPut:
		op.Val = randomValue()
		op.ExpectFound = len(seen) > 0 && rand.Intn(2) == 0
		if op.ExpectFound {
			op.Expect = seen[rand.Intn(len(seen))]
		}
	case opScan:
		// at the root, always bounded by the round's range
		op.Key = scanBound(prefix, op.Path)
		op.HasHi = len(op.Path) == 0 || rand.Intn(2) == 0
		if op.HasHi {
			op.Hi = scanBound(prefix, op.Path)
		}
		op.Reverse = rand.Intn(2) == 0
	}
	return op
}
