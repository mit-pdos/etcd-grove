package etcdapi

import (
	"net"
	"time"
)

// The wire format. Each message is a frame: its length (8 bytes, little-endian), then its bytes,
// at most maxFrame of them. A request's first byte is its kind:
//
//   - reqTxn, reqView, reqShared: a transaction of one round trip, of the operations that follow
//     (reqTxn: Begin(writable), the operations, then Commit or Rollback; reqView: db.View; reqShared:
//     Begin(false), the operations on concurrent goroutines, Rollback); the answer is the end's code,
//     then each operation's result;
//   - reqBegin: a session's db.Begin(writable); the answer is its code. The connection's later
//     requests are the session's: reqOp (one operation; the answer is its result), then reqEnd
//     (Commit or Rollback; the answer is its code), after which the server closes the connection;
//   - reqDefrag: a defragmentation; the answer is its code.
//
// A connection carries one request of the first kinds, one session or one defragmentation.
const (
	reqTxn byte = iota
	reqView
	reqShared
	reqBegin
	reqOp
	reqEnd
	reqDefrag
)

// maxFrame is the largest frame either side reads: a larger length ends the connection.
const maxFrame = 1 << 26

// ioTimeout bounds each read and write of a frame, on both sides: a session's transaction is
// rolled back once its client sends nothing for that long.
const ioTimeout = 5 * time.Second

// enc is a message being written.
type enc struct{ b []byte }

func (e *enc) u64(x uint64) {
	for i := 0; i < 8; i++ {
		e.b = append(e.b, byte(x>>(8*i)))
	}
}

func (e *enc) byte1(x byte) { e.b = append(e.b, x) }

func (e *enc) bool1(x bool) {
	if x {
		e.byte1(1)
	} else {
		e.byte1(0)
	}
}

func (e *enc) str(s string) {
	e.u64(uint64(len(s)))
	e.b = append(e.b, s...)
}

// dec is a message being read; ok is false once a read went past its end.
type dec struct {
	b  []byte
	ok bool
}

func (d *dec) u64() uint64 {
	if len(d.b) < 8 {
		d.ok = false
		return 0
	}
	x := uint64(0)
	for i := 0; i < 8; i++ {
		x |= uint64(d.b[i]) << (8 * i)
	}
	d.b = d.b[8:]
	return x
}

func (d *dec) byte1() byte {
	if len(d.b) < 1 {
		d.ok = false
		return 0
	}
	x := d.b[0]
	d.b = d.b[1:]
	return x
}

func (d *dec) bool1() bool { return d.byte1() != 0 }

func (d *dec) str() string {
	n := d.u64()
	if uint64(len(d.b)) < n {
		d.ok = false
		return ""
	}
	s := string(d.b[:n])
	d.b = d.b[n:]
	return s
}

func (e *enc) op(o Op) {
	e.byte1(o.Kind)
	e.str(o.Bucket)
	e.str(o.Key)
	e.str(o.Val)
	e.str(o.End)
	e.u64(o.Limit)
}

func (d *dec) op() Op {
	var o Op
	o.Kind = d.byte1()
	o.Bucket = d.str()
	o.Key = d.str()
	o.Val = d.str()
	o.End = d.str()
	o.Limit = d.u64()
	return o
}

func (e *enc) pairs(ps []Pair) {
	e.u64(uint64(len(ps)))
	for _, p := range ps {
		e.str(p.Key)
		e.str(p.Val)
	}
}

func (d *dec) pairs() []Pair {
	var ps []Pair
	n := d.u64()
	for i := uint64(0); i < n && d.ok; i++ {
		var p Pair
		p.Key = d.str()
		p.Val = d.str()
		ps = append(ps, p)
	}
	return ps
}

func (e *enc) result(r Result) {
	e.byte1(r.Code)
	e.bool1(r.Found)
	e.str(r.Val)
	e.pairs(r.Pairs)
	e.u64(uint64(len(r.Dump)))
	for _, b := range r.Dump {
		e.str(b.Name)
		e.pairs(b.Pairs)
	}
}

func (d *dec) result() Result {
	var r Result
	r.Code = d.byte1()
	r.Found = d.bool1()
	r.Val = d.str()
	r.Pairs = d.pairs()
	n := d.u64()
	for i := uint64(0); i < n && d.ok; i++ {
		var b Bkt
		b.Name = d.str()
		b.Pairs = d.pairs()
		r.Dump = append(r.Dump, b)
	}
	return r
}

// readFull reads len(buf) bytes from c into buf (io.ReadFull's loop); false on an error first.
func readFull(c net.Conn, buf []byte) bool {
	n := 0
	for n < len(buf) {
		k, err := c.Read(buf[n:])
		n += k
		if err != nil {
			return n == len(buf)
		}
	}
	return true
}

// send writes the frame of b to c, within ioTimeout.
func send(c net.Conn, b []byte) bool {
	var e enc
	e.u64(uint64(len(b)))
	e.b = append(e.b, b...)
	c.SetWriteDeadline(time.Now().Add(ioTimeout))
	_, err := c.Write(e.b)
	return err == nil
}

// recv reads a frame from c, within ioTimeout.
func recv(c net.Conn) (dec, bool) {
	c.SetReadDeadline(time.Now().Add(ioTimeout))
	var hdr [8]byte
	if !readFull(c, hdr[:]) {
		return dec{}, false
	}
	h := dec{b: hdr[:], ok: true}
	n := h.u64()
	if n > maxFrame {
		return dec{}, false
	}
	b := make([]byte, n)
	if !readFull(c, b) {
		return dec{}, false
	}
	return dec{b: b, ok: true}, true
}
