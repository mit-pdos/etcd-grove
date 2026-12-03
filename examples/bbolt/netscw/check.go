package netscw

import (
	"math/rand"
	"net"
	"sync"

	"github.com/anishathalye/porcupine"
)

// Check is the checker's machine. It runs rounds, forever. In each, a random number of clients
// (any number, at least one), forked at once, run a random number of random transactions each,
// concurrently; once all of them are done, an audit reads the whole database (a View, tried again
// until it is answered); then porcupine checks the round's history, the audit included, against
// bbolt's model started from the database the previous round's audit read (empty before the first
// round), and Check panics unless the history is linearizable: unless the transactions are
// strictly serializable and every acknowledged commit, of this round or an earlier one, survived
// the server's crashes (Model).
//
// A writable transaction whose outcome is unknown may still commit at any later time (its Commit
// may be in flight to a server that has not crashed): it stays in every later round's history,
// pending (called before the round, never answered), so that porcupine may put it anywhere, after
// the round's audit included (where it does nothing the round sees).
func Check(d Deployment) {
	if !WellFormed(d) {
		return
	}
	r := round{start: emptyTree()}
	for {
		r, _ = checkRound(d, r)
	}
}

// round is what a round starts from: the database as the previous round's audit read it, and the
// earlier rounds' writable transactions whose outcome is unknown.
type round struct {
	start   *tree
	pending []Txn
}

// checkRound runs a round from r: its clients, then the audit; it panics unless porcupine accepts
// the round's history, and returns what the next round starts from and the history.
func checkRound(d Deployment, r round) (round, []porcupine.Operation) {
	h := &history{}
	for _, txn := range r.pending {
		h.add(txn, 0, Outcome{}, never)
	}
	var wg sync.WaitGroup
	for {
		wg.Add(1)
		go func() {
			client(d, h)
			wg.Done()
		}()
		if rand.Intn(4) == 0 {
			break
		}
	}
	wg.Wait()
	end := audit(d, h)
	if !porcupine.CheckOperations(modelFrom(r.start), h.ops) {
		panic("netscw: bbolt's transactions are not strictly serializable, or lost an acknowledged commit")
	}
	next := round{start: end}
	for _, o := range h.ops {
		txn, out := o.Input.(Txn), o.Output.(Outcome)
		if !out.Known && txn.Writable && txn.Commit {
			next.pending = append(next.pending, txn)
		}
	}
	return next, h.ops
}

// audit reads the whole database by a View of one dump of the root, tried again until it is
// answered (each try recorded), and returns what it read.
func audit(d Deployment, h *history) *tree {
	for {
		out := oneShot(d, h, Txn{Ops: []Op{{Kind: opDump}}})
		if out.Known {
			return treeOf(out.Results[0].Dump)
		}
	}
}

// never is the return time of an operation whose outcome is unknown: porcupine may place it
// anywhere after its call, after every other operation included.
const never = int64(1<<63 - 1)

// history is a round's history: its operations, timed by a logical clock (each reading one more
// than the one before; the earlier rounds' pending transactions are called at 0, before all).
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
func client(d Deployment, h *history) {
	var seen []string
	for {
		switch rand.Intn(4) {
		case 0:
			randomOneShot(d, h, &seen, true) // db.Update
		case 1:
			randomOneShot(d, h, &seen, false) // db.View
		case 2:
			session(d, h, &seen, true) // db.Begin(true), operations, Commit or Rollback
		default:
			session(d, h, &seen, false) // db.Begin(false), operations, Commit or Rollback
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

// dial connects to the server, trying again until it answers (while it is down, after a crash): a
// transaction waits for the server, so a round's transactions go on across the server's restarts.
func dial(d Deployment) net.Conn {
	for {
		c, err := net.DialTimeout("tcp", d.Server, ioTimeout)
		if err == nil {
			return c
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

// randomOneShot runs a random list of operations (possibly none) as one Update (writable) or one
// View (oneShot).
func randomOneShot(d Deployment, h *history, seen *[]string, writable bool) {
	txn := Txn{Writable: writable, Commit: writable}
	for rand.Intn(4) != 0 {
		txn.Ops = append(txn.Ops, randomOp(*seen))
	}
	out := oneShot(d, h, txn)
	for _, r := range out.Results {
		remember(seen, r)
	}
}

// oneShot runs txn (an Update if writable, else a View) over a connection of its own, records it
// and returns its outcome: unknown unless the answer is a success.
func oneShot(d Deployment, h *history, txn Txn) Outcome {
	c := dial(d)
	defer c.Close()
	var e enc
	if txn.Writable {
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
	if !ok || !a.ok || end != codeOK || uint64(len(txn.Ops)) != n {
		h.add(txn, call, Outcome{}, never)
		return Outcome{}
	}
	out := Outcome{Known: true, Results: rs, End: end}
	h.add(txn, call, out, ret)
	return out
}

// session runs a session over a connection of its own: Begin (writable or read-only), then a random
// number of random operations, each a round trip, chosen as it goes (a conditional Put may expect a
// value the session just read), then, at random, Commit or Rollback; and records it. If any answer
// is missing, or the end of a writable session that commits is not a success, the outcome is
// unknown.
func session(d Deployment, h *history, seen *[]string, writable bool) {
	c := dial(d)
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
		op := randomOp(*seen)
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

// letters are the names: a few, so that transactions conflict.
const letters = "abc"

// letter is one of the names, at random.
func letter() string {
	i := rand.Intn(len(letters))
	return letters[i : i+1]
}

// name is a random key or bucket name: a letter, or, one time in eight, "" (bbolt refuses it as a
// key or a bucket's name).
func name() string {
	if rand.Intn(8) == 0 {
		return ""
	}
	return letter()
}

// randomPath is a path of buckets of a random length from min to 2, of letters.
func randomPath(min int) []string {
	n := rand.Intn(3)
	if n < min {
		n = min
	}
	var p []string
	for i := 0; i < n; i++ {
		p = append(p, letter())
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

// randomOp is a random operation of one of the nine kinds, on a random bucket (a key operation's
// below the root, the others' also at the root), with random names, values and bounds. A
// conditional Put expects, one time in two, a value from seen (if any), else no value.
func randomOp(seen []string) Op {
	op := Op{Kind: byte(rand.Intn(9)), Key: name()}
	if onKey(op.Kind) {
		op.Path = randomPath(1)
	} else {
		op.Path = randomPath(0)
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
		op.HasHi = rand.Intn(2) == 0
		if op.HasHi {
			op.Hi = name()
		}
		op.Reverse = rand.Intn(2) == 0
	}
	return op
}
