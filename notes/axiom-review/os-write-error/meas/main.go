// Measurements of real os.(*File).Write after an error, on the stock-ext4 configuration (axiom review
// os-write-error, 2026-12-04). Usage: oswmeas enospc DIR | oswmeas multichunk DIR
package main

import (
	"bytes"
	"errors"
	"fmt"
	"io"
	"os"
	"syscall"
)

const maxBytes = int64(0xffffffff000)

func fill(n int, c byte) []byte { return bytes.Repeat([]byte{c}, n) }

func must(err error) {
	if err != nil {
		panic(err)
	}
}

func cur(f *os.File) int64 {
	c, err := f.Seek(0, io.SeekCurrent)
	must(err)
	return c
}

func size(f *os.File) int64 {
	st, err := f.Stat()
	must(err)
	return st.Size()
}

func check(c bool, msg string, a ...any) {
	if !c {
		fmt.Printf("FAIL: "+msg+"\n", a...)
		os.Exit(1)
	}
}

// enospc: Writes of 1 MiB + 100 bytes until one fails with ENOSPC; the failing Write's write(2)s
// (strace) are a short one then ENOSPC. Then: the offset is off + n, a Write(10) fails with no move,
// and after space is freed a Write lands exactly at off + n (no gap, no overlap).
func enospc(dir string) {
	f, err := os.Create(dir + "/f")
	must(err)
	chunk := 1<<20 + 100
	for i := 0; ; i++ {
		off := cur(f)
		n, err := f.Write(fill(chunk, byte('a'+i%26)))
		c := cur(f)
		if err == nil {
			check(n == chunk && c == off+int64(n), "success Write: n=%d off=%d cur=%d", n, off, c)
			continue
		}
		fmt.Printf("Write #%d (%d bytes at %d) = (%d, %v); Seek(0,cur) = %d; size %d\n", i, chunk, off, n, err, c, size(f))
		check(errors.Is(err, syscall.ENOSPC), "want ENOSPC")
		check(n < chunk, "n < len")
		check(c == off+int64(n), "offset off+n: got %d want %d", c, off+int64(n))
		check(size(f) >= c, "size >= off+n")
		got := make([]byte, n)
		_, err = f.ReadAt(got, off)
		must(err)
		check(bytes.Equal(got, fill(n, byte('a'+i%26))), "landed prefix")
		rb := make([]byte, 16)
		rn, rerr := f.Read(rb)
		fmt.Printf("then Read(16) at %d = (%d, %v); Seek(0,cur) = %d\n", c, rn, rerr, cur(f))
		_, err = f.Seek(c, io.SeekStart)
		must(err)
		m, err2 := f.Write(fill(10, 'Z'))
		c2 := cur(f)
		fmt.Printf("then Write(10) = (%d, %v); Seek(0,cur) = %d\n", m, err2, c2)
		check(c2 == c+int64(m), "second Write offset")
		if err2 == nil {
			zb := make([]byte, 11)
			_, err = f.ReadAt(zb, c-1)
			must(err)
			fmt.Printf("bytes at %d..%d: %q\n", c-1, c+10, zb)
			check(zb[0] == byte('a'+i%26) && bytes.Equal(zb[1:11], fill(10, 'Z')), "Z lands exactly at off+n")
		}
		if err2 != nil {
			must(os.Remove(dir + "/filler"))
			m3, err3 := f.Write(fill(10, 'Y'))
			c3 := cur(f)
			fmt.Printf("after freeing: Write(10) = (%d, %v); Seek(0,cur) = %d\n", m3, err3, c3)
			check(err3 == nil && m3 == 10 && c3 == c2+10, "Write after freeing")
			yb := make([]byte, 12)
			_, err = f.ReadAt(yb, c2-1)
			must(err)
			fmt.Printf("bytes at %d..%d: %q\n", c2-1, c2+11, yb)
			check(yb[0] == byte('a'+i%26) && bytes.Equal(yb[1:11], fill(10, 'Y')), "Y lands exactly at off+n")
		}
		break
	}
	f.Close()
	fmt.Println("enospc: OK")
}

// multichunk: one Write of 1 GiB + 8192 bytes at maxBytes - 1 GiB - 4196: Go's loop issues
// write(2) of 1 GiB (all), of 8192 (4196: cut at s_maxbytes), of 3996 (EFBIG).
func multichunk(dir string) {
	f, err := os.Create(dir + "/g")
	must(err)
	l := 1<<30 + 8192
	off := maxBytes - (1 << 30) - 4196
	_, err = f.Seek(off, io.SeekStart)
	must(err)
	n, err := f.Write(fill(l, 'm'))
	c := cur(f)
	fmt.Printf("Write(%d at max-%d) = (%d, %v); Seek(0,cur) = %d (max %d); size %d\n", l, maxBytes-off, n, err, c, maxBytes, size(f))
	check(errors.Is(err, syscall.EFBIG), "want EFBIG")
	check(int64(n) == maxBytes-off && c == off+int64(n), "n = max-off, offset off+n")
	f.Close()
	fmt.Println("multichunk: OK")
}

func main() {
	switch os.Args[1] {
	case "enospc":
		enospc(os.Args[2])
	case "multichunk":
		multichunk(os.Args[2])
	}
}
