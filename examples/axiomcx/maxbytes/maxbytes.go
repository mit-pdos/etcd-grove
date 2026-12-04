// Package maxbytes is the counterexample to the draft `http.MaxBytesReader_spec`
// (Proof/go_etcd_io/etcd/server/v3/lease/leasehttp/HttpDraft.lean, #85, 2026-12-04;
// notes/axiom-review/http-maxbytes.md).
//
// The draft says the limited reader keeps Perennial's reader contract `io.readerOk`, whose
// post leaves the bytes of `p` past the `n` it returns unchanged (`p ↦* (ys ++ xs.drop
// ys.length)`). go1.27.3's `maxBytesReader.Read` (net/http/request.go:1234) truncates `p` to
// `l.n+1` bytes, lets the wrapped reader fill all of them, and past the limit returns
// `n = l.n`: the byte `p[l.n]` holds the wrapped reader's extra byte. (Go's own `io.Reader`
// contract allows it, io/io.go:59: "it may use all of p as scratch space during the call".)
//
// Main serves one request whose handler reads its body through `http.MaxBytesReader(w,
// r.Body, 3)` into a 10-byte buffer of 0xAA and checks `p[3]`; the draft proves the check
// (whatever the body: the limited reader delivers at most 3 bytes in all, so `p[3]` is
// untouched), Go fails it for a body of 4 bytes or more. The handler reports the failure by a
// panic in a forked goroutine (a handler's own panic is recovered by `Serve`, which the
// boundary's `handlerDone` allows; a forked goroutine's is not, and `wp_fork` excludes it).
package maxbytes

import (
	"net"
	"net/http"
	"strings"
)

func handle(w http.ResponseWriter, r *http.Request) {
	lr := http.MaxBytesReader(w, r.Body, 3)
	p := make([]byte, 10)
	for i := range p {
		p[i] = 0xAA
	}
	n, _ := lr.Read(p)
	if n > 3 {
		panic("unreachable: n > limit")
	}
	if p[3] != 0xAA {
		go func() { panic("claim: maxBytesReader left p[3] unchanged") }()
		<-make(chan struct{}) // block: the forked panic kills the process
	}
	w.WriteHeader(200)
}

func Main() {
	l, err := net.Listen("tcp", "127.0.0.1:0")
	if err != nil {
		return
	}
	go http.Serve(l, http.HandlerFunc(handle))
	resp, err := http.Post("http://"+l.Addr().String(), "text/plain", strings.NewReader("abcdef"))
	if err == nil {
		resp.Body.Close()
	}
}
