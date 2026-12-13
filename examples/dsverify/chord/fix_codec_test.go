package chord

import (
	"bytes"
	"math/rand"
	"net"
	"reflect"
	"strings"
	"testing"
	"time"
)

// The fork's wire format (codec.go, notes/chord-plain-plan.md Q1) in place of gob.

func TestCodecRoundTrip(t *testing.T) {
	vns := []*Vnode{{Id: []byte{1, 2, 3}, Host: "a:1"}, nil, {Id: []byte{}, Host: ""}}
	b := putInt(nil, 7)
	b = putVnode(b, vns[0])
	b = putVnode(b, nil)
	b = putVnodes(b, vns)
	b = putBytes(b, []byte("key"))
	b = putString(b, "host")
	b = putBool(b, true)
	b = putError(b, nil)
	b = putError(b, errDecode)

	d := newDecoder(b)
	if d.getInt() != 7 {
		t.Fatal("int")
	}
	if !reflect.DeepEqual(d.getVnode(), vns[0]) || d.getVnode() != nil {
		t.Fatal("vnode")
	}
	got := d.getVnodes()
	if len(got) != 3 || !reflect.DeepEqual(got[0], vns[0]) || got[1] != nil ||
		got[2].Host != "" || len(got[2].Id) != 0 {
		t.Fatalf("vnodes %v", got)
	}
	if !bytes.Equal(d.getBytes(), []byte("key")) || d.getString() != "host" || !d.getBool() {
		t.Fatal("bytes, string, bool")
	}
	if d.getError() != nil {
		t.Fatal("nil error")
	}
	if err := d.getError(); err == nil || err.Error() != errDecode.Error() {
		t.Fatalf("error %v", err)
	}
	if !d.done() {
		t.Fatal("not done")
	}
}

// Decoding arbitrary bytes, and every prefix of a valid body, never panics, and fails on a
// truncated body.
func TestCodecMalformed(t *testing.T) {
	b := putVnodes(putVnode(putInt(nil, 3), &Vnode{Id: []byte{9}, Host: "h"}),
		[]*Vnode{{Id: []byte{1}, Host: "x"}})
	b = putError(b, errDecode)
	for n := 0; n < len(b); n++ {
		d := newDecoder(b[:n])
		d.getInt()
		d.getVnode()
		d.getVnodes()
		d.getError()
		if d.done() {
			t.Fatalf("prefix of %d bytes decoded", n)
		}
	}
	r := rand.New(rand.NewSource(1))
	for i := 0; i < 100000; i++ {
		junk := make([]byte, r.Intn(64))
		for j := range junk {
			if r.Intn(2) == 0 {
				junk[j] = byte(r.Intn(3))
			} else {
				junk[j] = byte(r.Intn(256))
			}
		}
		d := newDecoder(junk)
		d.getVnodes()
		d.getVnode()
		d.getBool()
		d.getError()
		d.done()
	}
}

// An error reply reaches the caller (upstream's gob could not encode it and dropped the
// connection: nonissues/go-chord-gob-error-replies-dropped.md).
func TestErrorReplyDelivered(t *testing.T) {
	trans, err := InitTCPTransport("127.0.0.1:0", time.Second)
	if err != nil {
		t.Fatal(err)
	}
	defer trans.Shutdown()
	addr := trans.sock.Addr().String()
	other, err := InitTCPTransport("127.0.0.1:0", time.Second)
	if err != nil {
		t.Fatal(err)
	}
	defer other.Shutdown()

	_, err = other.GetPredecessor(&Vnode{Id: []byte{1}, Host: addr})
	if err == nil || !strings.Contains(err.Error(), "Target VN not found") {
		t.Fatalf("GetPredecessor of an unknown vnode: %v", err)
	}
	// the connection stays usable
	ok, err := other.Ping(&Vnode{Id: []byte{1}, Host: addr})
	if ok || err == nil || !strings.Contains(err.Error(), "Target VN not found") {
		t.Fatalf("Ping of an unknown vnode: %v, %v", ok, err)
	}
}

// A malformed request ends the connection without a panic.
func TestMalformedRequest(t *testing.T) {
	trans, err := InitTCPTransport("127.0.0.1:0", time.Second)
	if err != nil {
		t.Fatal(err)
	}
	defer trans.Shutdown()
	c, err := net.Dial("tcp", trans.sock.Addr().String())
	if err != nil {
		t.Fatal(err)
	}
	defer c.Close()
	writeFrame(c, putInt(putInt(nil, tcpFindSucReq), 5))
	c.SetReadDeadline(time.Now().Add(2 * time.Second))
	if _, err := readFrame(c); err == nil {
		t.Fatal("reply to a malformed request")
	}
}
