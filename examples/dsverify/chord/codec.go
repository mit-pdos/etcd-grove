package chord

import (
	"errors"
	"net"

	"github.com/tchajed/marshal"
)

/*
The TCP transport's wire format. The fork replaces upstream's gob encoding with this explicit one
(notes/chord-plain-plan.md, Q1): the same requests and replies, every field always sent, and an
error reply's message sent as a string (upstream's gob could not encode the error values of
fmt.Errorf, so the server dropped such a connection: nonissues/go-chord-gob-error-replies-dropped.md).

A message travels as one frame: its length as an 8-byte little-endian word, then its body, at most
maxFrame bytes. Within a body, an integer is an 8-byte little-endian word, a byte string or a string
its length then its bytes, a *Vnode a presence word (0 for nil) then, if present, its Id and Host,
and a list of vnodes its length then each vnode. An error is a presence word (0 for nil) then, if
present, its message.

A request body is the request type, then its arguments: tcpPing and tcpGetPredReq a vnode,
tcpListReq a host, tcpNotifyReq, tcpClearPredReq and tcpSkipSucReq the target and a vnode,
tcpFindSucReq the target, the count and the key. A reply body is its results, then an error:
tcpPing a boolean (an integer, 0 or 1), tcpGetPredReq a vnode, tcpListReq, tcpNotifyReq and
tcpFindSucReq a list of vnodes, tcpClearPredReq and tcpSkipSucReq nothing.

Decoding never panics: a body too short or too long for what it must hold, a length past the end of
the body or a presence word other than 0 or 1 is an error, which ends the connection.
*/

// maxFrame bounds the length of a frame's body.
const maxFrame uint64 = 1 << 20

// errDecode is the error of a malformed frame or body.
var errDecode = errors.New("chord: malformed message")

// --- encoding ---

func putInt(b []byte, x uint64) []byte {
	return marshal.WriteInt(b, x)
}

func putBytes(b []byte, s []byte) []byte {
	return marshal.WriteLenPrefixedBytes(b, s)
}

func putString(b []byte, s string) []byte {
	return marshal.WriteLenPrefixedBytes(b, []byte(s))
}

func putBool(b []byte, x bool) []byte {
	if x {
		return putInt(b, 1)
	}
	return putInt(b, 0)
}

func putVnode(b []byte, vn *Vnode) []byte {
	if vn == nil {
		return putInt(b, 0)
	}
	b1 := putInt(b, 1)
	b2 := putBytes(b1, vn.Id)
	return putString(b2, vn.Host)
}

func putVnodes(b []byte, vns []*Vnode) []byte {
	b1 := putInt(b, uint64(len(vns)))
	for _, vn := range vns {
		b1 = putVnode(b1, vn)
	}
	return b1
}

func putError(b []byte, err error) []byte {
	if err == nil {
		return putInt(b, 0)
	}
	b1 := putInt(b, 1)
	return putString(b1, err.Error())
}

// --- decoding ---

// A decoder reads a body from the front; ok is false once a read has failed, and every later read
// then fails too (returning zero values).
type decoder struct {
	b  []byte
	ok bool
}

func newDecoder(b []byte) *decoder {
	return &decoder{b: b, ok: true}
}

func (d *decoder) getInt() uint64 {
	if !d.ok || uint64(len(d.b)) < 8 {
		d.ok = false
		return 0
	}
	x, rest := marshal.ReadInt(d.b)
	d.b = rest
	return x
}

func (d *decoder) getBytes() []byte {
	n := d.getInt()
	if !d.ok || uint64(len(d.b)) < n {
		d.ok = false
		return nil
	}
	s, rest := marshal.ReadBytesCopy(d.b, n)
	d.b = rest
	return s
}

func (d *decoder) getString() string {
	return string(d.getBytes())
}

func (d *decoder) getBool() bool {
	x := d.getInt()
	if x > 1 {
		d.ok = false
		return false
	}
	return x == 1
}

func (d *decoder) getVnode() *Vnode {
	if !d.getBool() {
		return nil
	}
	id := d.getBytes()
	host := d.getString()
	if !d.ok {
		return nil
	}
	return &Vnode{Id: id, Host: host}
}

func (d *decoder) getVnodes() []*Vnode {
	n := d.getInt()
	// every vnode takes at least 8 bytes: a bound on n before allocating
	if !d.ok || uint64(len(d.b))/8 < n {
		d.ok = false
		return nil
	}
	vns := make([]*Vnode, 0, n)
	for i := uint64(0); i < n; i++ {
		vns = append(vns, d.getVnode())
	}
	if !d.ok {
		return nil
	}
	return vns
}

func (d *decoder) getError() error {
	if !d.getBool() {
		return nil
	}
	msg := d.getString()
	if !d.ok {
		return nil
	}
	return errors.New(msg)
}

// done reports whether every read succeeded and the body was read to its end.
func (d *decoder) done() bool {
	return d.ok && len(d.b) == 0
}

// --- frames ---

// readFull reads exactly len(buf) bytes from c into buf, or returns an error.
func readFull(c net.Conn, buf []byte) error {
	n := 0
	for n < len(buf) {
		k, err := c.Read(buf[n:])
		if err != nil {
			return err
		}
		n += k
	}
	return nil
}

// readFrame reads the next frame from c and returns its body.
func readFrame(c net.Conn) ([]byte, error) {
	hdr := make([]byte, 8)
	if err := readFull(c, hdr); err != nil {
		return nil, err
	}
	n, _ := marshal.ReadInt(hdr)
	if n > maxFrame {
		return nil, errDecode
	}
	body := make([]byte, n)
	if err := readFull(c, body); err != nil {
		return nil, err
	}
	return body, nil
}

// writeFrame writes body to c as one frame. On an error some prefix of the frame may have been
// sent, so c must not be used again.
func writeFrame(c net.Conn, body []byte) error {
	if uint64(len(body)) > maxFrame {
		return errDecode
	}
	f := make([]byte, 0, 8+len(body))
	f = putInt(f, uint64(len(body)))
	f = marshal.WriteBytes(f, body)
	_, err := c.Write(f)
	return err
}
