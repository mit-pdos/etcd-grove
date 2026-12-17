// Package requesttoolarge is the Go check behind the trust-boundary axiom
// `http.requestTooLarge_typedOk` (Proof/net/http/Axioms.lean; etcd-grove#94 pinB4, 2026-12-16): what
// `(*response).requestTooLarge` (go1.27.3 `net/http/server.go:566-572`) does to the response's header
// map, which `maxBytesReader.Read` (`request.go:1256-1269`, translated) calls when a read goes past the
// limit. The axiom: from `respHdrs w hs`, it returns with `respHdrs w hs'`, where `hs'` is `hs` (the
// header already written: `if !w.wroteHeader` false) or `hs` with `Connection: close` set (`hdrSet`, a
// `Header.Set`: one value, replacing any). Its other effects (`closeAfterReply`, `requestBodyLimitHit`)
// are on fields `respHdrs` does not describe.
//
// The test runs a real go1.27.3 server and, in each handler, reads a body past an
// `http.MaxBytesReader` limit, recording the header map before and after, and what reaches the wire:
// both paths of `requestTooLarge` (header not written: `Connection: close` set, an earlier
// `Connection` value replaced; header written: the map unchanged).
//
// Run: GOTOOLCHAIN=go1.27.3 go test ./axiomcx/requesttoolarge/ (from examples/).
package requesttoolarge
