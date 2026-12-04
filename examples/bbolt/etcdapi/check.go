package etcdapi

import (
	"math/rand"
	"net"
	"sync"

	"github.com/anishathalye/porcupine"
)

// Check is the checker's machine. It runs rounds, forever. In each, a random number of clients
// (any number, at least one), forked at once, run a random number of random requests each,
// concurrently; once all of them are done, an audit reads the whole database (a View reading it as
// etcd's Hash does, tried again until it is answered); then porcupine checks the round's history,
// the audit included, against bbolt's model started from the database the previous round's audit
// read (empty before the first round), and Check panics unless the history is linearizable: unless
// the transactions are strictly serializable and every acknowledged commit, of this round or an
// earlier one, survived the server's crashes and defragmentations (modelFrom).
//
// A writable transaction whose outcome is unknown may still commit at any later time (its Commit
// may be in flight to a server that has not crashed): it stays in every later round's history,
// pending (called before the round, never answered), so that porcupine may put it anywhere, after
// the round's audit included (where it does nothing the round sees).
func Check(d Deployment) {
	if !WellFormed(d) {
		return
	}
	r := round{start: state{}}
	for {
		r, _ = checkRound(d, r)
	}
}

// round is what a round starts from: the database as the previous round's audit read it, and the
// earlier rounds' writable transactions whose outcome is unknown.
type round struct {
	start   state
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
		panic("etcdapi: bbolt's transactions are not strictly serializable, or lost an acknowledged commit")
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

// audit reads the whole database by a View of one opHash, tried again until it is answered (each
// try recorded), and returns what it read.
func audit(d Deployment, h *history) state {
	for {
		out := oneShot(d, h, Txn{Ops: []Op{{Kind: opHash}}, How: howView})
		if out.Known {
			return stateOf(out.Results[0].Dump)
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

// client runs a random number of requests (at least one), one after the other, each at random one
// of the seven kinds.
func client(d Deployment, h *history) {
	for {
		switch rand.Intn(7) {
		case 0:
			randomOneShot(d, h, Txn{Writable: true, Commit: rand.Intn(2) == 0, How: howOneShot})
		case 1:
			randomOneShot(d, h, Txn{How: howOneShot})
		case 2:
			randomOneShot(d, h, Txn{How: howView})
		case 3:
			randomOneShot(d, h, Txn{How: howShared})
		case 4:
			session(d, h, true)
		case 5:
			session(d, h, false)
		default:
			defrag(d, h)
		}
		if rand.Intn(8) == 0 {
			return
		}
	}
}

// dial connects to the server, trying again until it answers (while it is down, after a crash): a
// request waits for the server, so a round's requests go on across the server's restarts.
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

// randomOneShot runs txn with a random list of operations (possibly none) appended, in one round trip.
func randomOneShot(d Deployment, h *history, txn Txn) {
	for rand.Intn(4) != 0 {
		txn.Ops = append(txn.Ops, randomOp(txn.Writable))
	}
	oneShot(d, h, txn)
}

// failed says whether one of the results rs is an operation's failure of the environment.
func failed(rs []Result) bool {
	for _, r := range rs {
		if r.Code == codeErr {
			return true
		}
	}
	return false
}

// oneShot runs txn (How: howOneShot, howView or howShared) in one round trip over a connection of
// its own, records it and returns its outcome: unknown unless the answer is a success.
func oneShot(d Deployment, h *history, txn Txn) Outcome {
	c := dial(d)
	defer c.Close()
	var e enc
	switch txn.How {
	case howOneShot:
		e.byte1(reqTxn)
		e.bool1(txn.Writable)
		e.bool1(txn.Commit)
	case howView:
		e.byte1(reqView)
	default:
		e.byte1(reqShared)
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
	if !ok || !a.ok || end != codeOK || uint64(len(txn.Ops)) != n || failed(rs) {
		h.add(txn, call, Outcome{}, never)
		return Outcome{}
	}
	out := Outcome{Known: true, Results: rs}
	h.add(txn, call, out, ret)
	return out
}

// session runs a session over a connection of its own: Begin (writable or read-only), then a random
// number of random operations, each a round trip, then, for a writable one, at random Commit or
// Rollback, for a read-only one Rollback; and records it. If any answer is missing or an operation
// failed, or the end of a writable session that commits is not a success, the outcome is unknown.
func session(d Deployment, h *history, writable bool) {
	c := dial(d)
	defer c.Close()
	txn := Txn{Writable: writable, How: howSession}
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
		op := randomOp(writable)
		txn.Ops = append(txn.Ops, op)
		var e enc
		e.byte1(reqOp)
		e.op(op)
		a, ok := roundTrip(c, e.b)
		r := a.result()
		if !ok || !a.ok || r.Code == codeErr {
			h.add(txn, call, Outcome{}, never)
			return
		}
		rs = append(rs, r)
	}
	txn.Commit = writable && rand.Intn(2) == 0
	var e enc
	e.byte1(reqEnd)
	e.bool1(txn.Commit)
	a, ok = roundTrip(c, e.b)
	end := a.byte1()
	ret := h.now()
	if !ok || !a.ok || (txn.Commit && end != codeOK) {
		h.add(txn, call, Outcome{}, never)
		return
	}
	h.add(txn, call, Outcome{Known: true, Results: rs}, ret)
}

// defragLimitMax bounds the defragmentation's limit (etcd's defragLimit, 10000: the entries copied
// per transaction of the temporary database) the checker chooses at random, from 0.
const defragLimitMax = 4

// defrag asks the server to defragment its database (etcd's Maintenance.Defragment), with a random
// limit, over a connection of its own, and records it as a read-only transaction with no operation
// (it changes no data): its outcome is known if it is answered with success.
func defrag(d Deployment, h *history) {
	c := dial(d)
	defer c.Close()
	var e enc
	e.byte1(reqDefrag)
	e.u64(uint64(rand.Intn(defragLimitMax + 1)))
	txn := Txn{How: howDefrag}
	call := h.now()
	a, ok := roundTrip(c, e.b)
	end := a.byte1()
	ret := h.now()
	if !ok || !a.ok || end != codeOK {
		h.add(txn, call, Outcome{}, never)
		return
	}
	h.add(txn, call, Outcome{Known: true}, ret)
}

// buckets are the top-level buckets' names: a few, so that transactions conflict.
const buckets = "abc"

// bucket is one of the buckets' names, at random.
func bucket() string {
	i := rand.Intn(len(buckets))
	return buckets[i : i+1]
}

// keyLetters are the letters of the keys.
const keyLetters = "abcd"

// key is a random key: one or two letters of keyLetters.
func key() string {
	i := rand.Intn(len(keyLetters))
	k := keyLetters[i : i+1]
	if rand.Intn(2) == 0 {
		j := rand.Intn(len(keyLetters))
		k = k + keyLetters[j:j+1]
	}
	return k
}

// Value sizes: a value is of 1 to smallValue bytes, or, one time in two, of 1 to largeValue bytes,
// several of bbolt's pages (an entry larger than a page goes on overflow pages).
const (
	smallValue = 8
	largeValue = 4 * 4096
)

// randomValue is a value of a random size, one letter repeated (never empty, as etcd's values).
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

// randomOp is a random operation for a transaction, writable or read-only: in a writable one any
// kind but opSnapshot, in a read-only one a read (opSnapshot included); on a random bucket, with
// random keys, values, range ends and limits.
func randomOp(writable bool) Op {
	// the reads are the kinds up to opSnapshot, the writes those after it
	kind := byte(rand.Intn(int(opSnapshot) + 1))
	if writable {
		kind = byte(rand.Intn(int(opDeleteBucket)))
		if kind >= opSnapshot {
			kind++
		}
	}
	op := Op{Kind: kind, Bucket: bucket(), Key: key()}
	switch kind {
	case opPut:
		op.Val = randomValue()
	case opRange:
		if rand.Intn(2) == 0 {
			op.End = key()
		}
		op.Limit = uint64(rand.Intn(4))
	}
	return op
}
