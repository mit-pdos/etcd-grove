package netscw

import (
	"net"
	"time"
)

// The wire format. Each message is a frame: its length (8 bytes, little-endian), then its bytes,
// at most maxFrame of them. A request's first byte is its kind:
//
//   - reqUpdate, reqView: a one-shot transaction (db.Update, db.View) of the operations that
//     follow; the answer is the transaction's code, then each operation's result;
//   - reqBegin: a session's db.Begin(writable); the answer is its code. The connection's later
//     requests are the session's: reqOp (one operation; the answer is its result), then reqEnd
//     (Commit or Rollback; the answer is its code), after which the server closes the connection.
//
// A connection carries one one-shot transaction or one session.
const (
	reqUpdate byte = iota
	reqView
	reqBegin
	reqOp
	reqEnd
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
	e.u64(uint64(len(o.Path)))
	for _, p := range o.Path {
		e.str(p)
	}
	e.str(o.Key)
	e.str(o.Val)
	e.str(o.Expect)
	e.bool1(o.ExpectFound)
	e.str(o.Hi)
	e.bool1(o.HasHi)
	e.bool1(o.Reverse)
}

func (d *dec) op() Op {
	var o Op
	o.Kind = d.byte1()
	n := d.u64()
	for i := uint64(0); i < n && d.ok; i++ {
		o.Path = append(o.Path, d.str())
	}
	o.Key = d.str()
	o.Val = d.str()
	o.Expect = d.str()
	o.ExpectFound = d.bool1()
	o.Hi = d.str()
	o.HasHi = d.bool1()
	o.Reverse = d.bool1()
	return o
}

func (e *enc) result(r Result) {
	e.byte1(r.Code)
	e.bool1(r.Found)
	e.str(r.Val)
	e.u64(uint64(len(r.Pairs)))
	for _, p := range r.Pairs {
		e.pair(p)
	}
	e.u64(uint64(len(r.Dump)))
	for _, en := range r.Dump {
		e.u64(uint64(len(en.Path)))
		for _, p := range en.Path {
			e.str(p)
		}
		e.pair(en.Item)
	}
}

func (e *enc) pair(p Pair) {
	e.str(p.Key)
	e.bool1(p.Bucket)
	e.str(p.Val)
}

func (d *dec) pair() Pair {
	var p Pair
	p.Key = d.str()
	p.Bucket = d.bool1()
	p.Val = d.str()
	return p
}

func (d *dec) result() Result {
	var r Result
	r.Code = d.byte1()
	r.Found = d.bool1()
	r.Val = d.str()
	n := d.u64()
	for i := uint64(0); i < n && d.ok; i++ {
		r.Pairs = append(r.Pairs, d.pair())
	}
	m := d.u64()
	for i := uint64(0); i < m && d.ok; i++ {
		var en Entry
		k := d.u64()
		for j := uint64(0); j < k && d.ok; j++ {
			en.Path = append(en.Path, d.str())
		}
		en.Item = d.pair()
		r.Dump = append(r.Dump, en)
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
