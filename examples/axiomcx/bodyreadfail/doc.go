// Package bodyreadfail is the Go check behind the review of the net/http server request body's
// specs after a failed Read (#85 hashkv3, 2026-12-05; Proof/net/http/Boundary.lean's bodyFailed,
// bodyRead_spec, ReqBodyClose_spec, readerOkUntil, MaxBytesReader_spec, prefixReaderOk,
// ReadAll_spec and bodyStreamRead_spec; review notes/axiom-review/http-bodyread-failed.md).
//
// The package has only tests (bodyreadfail_test.go, h2_test.go): each runs a real go1.27.3
// net/http server (HTTP/1 over a raw TCP client, so that the bytes on the wire are the test's;
// HTTP/2 over h2c with hand-written frames, and over TLS with Go's client) and records what a
// handler's Read, Close, http.MaxBytesReader and io.ReadAll return, in every case the review
// attacks: a Content-Length body short, exact or closed early; a chunked body valid, truncated,
// malformed or with a bad trailer; Expect: 100-continue; the server closing the body when the
// response header is written before the handler finished reading; read deadlines; HTTP/2
// END_STREAM short of the declared Content-Length, RST_STREAM, no Content-Length.
//
// Run: GOTOOLCHAIN=go1.27.3 go test ./axiomcx/bodyreadfail/ (from examples/).
package bodyreadfail
