// Package sha256stream checks the streaming hash operations used by Snapshot
// against go1.27.3's one-shot sha256.Sum256 on the same bytes.
package sha256stream

import (
	"bytes"
	"crypto/sha256"
	"fmt"
	"hash"
	"io"
	"reflect"
	"syscall"
	"testing"
)

func TestNew(t *testing.T) {
	h := sha256.New()
	v := reflect.ValueOf(h)
	if v.Kind() != reflect.Pointer || v.IsNil() {
		t.Fatalf("New returned %T (%v), want a non-nil pointer", h, h)
	}
	// This is the receiver type named by Sha256Stream.receiver.
	typ := v.Type().Elem()
	if typ.PkgPath() != "crypto/internal/fips140/sha256" || typ.Name() != "Digest" {
		t.Fatalf("New receiver is *%s.%s", typ.PkgPath(), typ.Name())
	}
	// These interfaces would select other paths through File.WriteTo or io.Copy.
	if _, ok := h.(syscall.Conn); ok {
		t.Fatalf("%T implements syscall.Conn", h)
	}
	if _, ok := h.(io.ReaderFrom); ok {
		t.Fatalf("%T implements io.ReaderFrom", h)
	}
}

func write(t *testing.T, h hash.Hash, p []byte) {
	t.Helper()
	before := bytes.Clone(p)
	n, err := h.Write(p)
	if n != len(p) || err != nil {
		t.Fatalf("Write(%d bytes) = (%d, %v)", len(p), n, err)
	}
	if !bytes.Equal(p, before) {
		t.Fatalf("Write changed its %d-byte input", len(p))
	}
}

func checkSum(t *testing.T, h hash.Hash, msg []byte) []byte {
	t.Helper()
	want := sha256.Sum256(msg)
	got := h.Sum(nil)
	if len(got) != 32 || !bytes.Equal(got, want[:]) {
		t.Fatalf("after %d bytes Sum(nil) = %x, want %x", len(msg), got, want)
	}
	return got
}

func TestStreaming(t *testing.T) {
	const chunk = 32 << 10 // Snapshot's copy buffer.
	for _, size := range []int{0, 1, 55, 56, 63, 64, 65, 4096, chunk - 1, chunk, chunk + 1, 1 << 20} {
		t.Run(fmt.Sprint(size), func(t *testing.T) {
			msg := make([]byte, size)
			for i := range msg {
				msg[i] = byte(3 + i*37 + i>>8 + i>>16)
			}
			h := sha256.New()
			checkSum(t, h, nil)
			write(t, h, nil)
			buf := make([]byte, chunk)
			write(t, h, buf[:0])
			checkSum(t, h, nil)

			// Reuse the buffer immediately, even for a short final write.
			for off := 0; off < size; {
				n := copy(buf, msg[off:])
				write(t, h, buf[:n])
				clear(buf)
				off += n
			}
			checkSum(t, h, msg)

			// Split the same message at unaligned offsets. Check each prefix
			// while a second digest of the complete message remains live.
			other := sha256.New()
			off := 0
			for _, n := range []int{1, 0, 62, 2, 127, chunk - 1, 4096, size} {
				end := min(off+n, size)
				write(t, other, msg[off:end])
				off = end
				checkSum(t, other, msg[:off])
			}
			first := checkSum(t, h, msg)
			saved := checkSum(t, h, msg)
			for i := range first {
				first[i] ^= 0xff
			}
			want := sha256.Sum256(msg)
			if !bytes.Equal(saved, want[:]) {
				t.Fatal("two Sum(nil) results share storage")
			}
			write(t, h, nil)
			checkSum(t, h, msg)

			// Resume after Sum. Earlier results must still belong to the caller.
			suffix := []byte("next chunk")
			write(t, h, suffix)
			checkSum(t, h, append(msg, suffix...))
			checkSum(t, other, msg)
			if !bytes.Equal(saved, want[:]) {
				t.Fatal("continuing the stream changed an earlier Sum(nil)")
			}
		})
	}
}
