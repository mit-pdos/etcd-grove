# #94 pinC (helper http): the net/http model's translate closure (2026-12-16, zeldovich-proving-2)

The pin gate's `closure` rows of net/http's interim axioms (`Net/Proof/net/http/`): `Serve.wp_proof`,
`ServeMux.ServeHTTP.wp_proof`, `ReadResponse.wp_proof_resp`, `wp_init_first`, `wp_initialize'`. Each row
is a names-only function that a translated body the axiom's classes pin calls (`etc/PinCheck.lean`, "The
translate-closure rule"). Fixed per function: its real body translated where its own closure stays
inside what is pinned, else an `opaque` body (goose `trusted`, `Net/TrustedCode/net/http.lean`) at that
frontier. No axiom statement changed and no binder was added: every package these bodies call is an
import of net/http's (`Net/Code/net/http.toml`), so its `Assumptions` comes with
`net.http.Assumptions` (`import_<pkg>_Assumption`), which every one of the five axioms takes. No spec
change, no ledger entry.

The model (`models/net/http`) has the same body as go1.27.3's `net/http` for every function translated
here (compared function by function; `server.go` and `transfer.go` differ elsewhere, at the MODEL
lines, so their line numbers shift: the go1.27.3 line is given).

## Translated (the real body)

| function | go1.27.3 | via (the pinned body calling it) | its callees, all pinned |
|---|---|---|---|
| `StatusText` | `net/http/status.go:81` | `conn.serve`, `ServeMux.findHandler` | a `switch` of constants |
| `checkWriteHeaderCode` | `server.go:1166` | `response.WriteHeader` | `fmt.Sprintf`, `panic` |
| `relevantCaller` | `server.go:1184` | `response.WriteHeader` | `runtime.Callers`, `CallersFrames`, `Frames.Next`, `strings.HasPrefix` (Perennial) |
| `(Header).Clone` | `header.go:94` | `response.WriteHeader` | map range, `copy` |
| `(Header).Add` | `header.go:30` | `fixLength` | `textproto.MIMEHeader.Add` (below) |
| `(*response).bodyAllowed` | `server.go:1629` | `response.write` | `bodyAllowedForStatus` (translated) |
| `(*response).shouldReuseConnection` | `server.go:1746` | `conn.serve` | `bodyAllowed`, `closedRequestBodyEarly` |
| `(*response).sendExpectationFailed` | `server.go:2280` | `conn.serve` | `response.Header`, `Header.Set`, `response.WriteHeader` (translated) |
| `(*response).closedRequestBodyEarly` | `server.go:1772` | `conn.serve` | `body.didEarlyClose` (below) |
| `(*body).didEarlyClose` | `transfer.go:1049` | `closedRequestBodyEarly` | `sync.Mutex` |
| `(*body).Close` | `transfer.go:1003` | `conn.serve` | `sync.Mutex`, `io.CopyN`, `io.Copy`, `io.Discard` (Perennial) |
| `(*Server).idleTimeout` | `server.go:3768` | `conn.serve` | fields |
| `(*Server).doKeepAlives` | `server.go:3782` | `conn.serve` | `atomic.Bool.Load`, `shuttingDown` (translated) |
| `(*ServeMux).matchingMethods` | `server.go:2893` | `ServeMux.findHandler` | `RWMutex`, `routingNode.matchingMethods` (translated), `strings.HasSuffix`, `maps.Keys`, `slices.Sorted` (Perennial) |
| `Error` | `server.go:2373` | `ServeMux.findHandler` | `ResponseWriter` methods (interface), `Header.Del`/`Set` (translated), `fmt.Fprintln` |
| `NotFoundHandler`, `NotFound` | `server.go:2398`, `:2394` | `serveMux121.handler` | `Error` |
| `RedirectHandler` | `server.go:2524` | `serveMux121.findHandler` | an allocation |
| `cleanPath` | `server.go:2665` | `serveMux121.findHandler` | `path.Clean` (main tree), `strings.HasPrefix` |
| `newLoggingConn` | `server.go:4240` | `Server.newConn` | `sync.Mutex`, map, `fmt.Sprintf` |
| `numLeadingCRorLF` | `server.go:4287` | `conn.readRequest` | a loop |
| `isTokenBoundary` | `header.go:272` | `hasToken` | comparisons |
| `CanonicalHeaderKey` | `header.go:234` | `fixTrailer` | `textproto.CanonicalMIMEHeaderKey` (translated) |
| net/textproto `canonicalMIMEHeaderKey` (with `toLower`, `commonHeader`, `commonHeaderOnce`, `initCommonHeader`) | `net/textproto/reader.go:757` | `CanonicalMIMEHeaderKey` | `validHeaderFieldByte` (translated), `sync.Once.Do`, a map literal; `Net/Code/net/textproto.toml` now imports `sync`, as the main tree's translation of the package does (`Code/net/textproto.toml`) |
| net/textproto `TrimString`, `isASCIISpace` | `net/textproto/textproto.go:127`, `:148` | `fixLength` | loops |
| net/textproto `(MIMEHeader).Add` | `net/textproto/header.go:13` | `Header.Add` | `CanonicalMIMEHeaderKey` |
| net/http/internal/ascii `EqualFold`, `lower` | `net/http/internal/ascii/print.go` | `hasToken`, `parseTransferEncoding` | loops |
| vendor httpguts `ValidHostHeader`, `validHostByte` | `vendor/golang.org/x/net/http/httpguts/httplex.go:209`, `:230` | `conn.readRequest` | an array literal of constants (as `isTokenTable`) |
| net/url `ParseRequestURI` (main tree, `Code/net/url.toml`) | `net/url/url.go:420` | `modelParseRequestURI` | `parse` (translated) |
| bufio `(*Reader).Discard` (main tree, `Code/bufio.toml`) | `bufio/bufio.go:177` | `conn.readRequest` | `Buffered`, `fill`, `readErr` (translated) |

Imports added with them: net/http's `maps` (`matchingMethods`' `maps.Keys`; its fact imported in
`Net/Proof/net/http/PkgInit.lean`) and net/textproto's `sync` (its fact imported in
`Net/Proof/net/textproto/Base.lean`); `etc/gen-init.py`, `etc/gen-driver-boottable.py` and `etc/gen-gryff-boot.py` regenerated the program and boot
tables that list them, and `etc/copy-part.py` KvRaft's copies of the tomls and the TrustedCode file.

## Trusted opaque (the frontier)

`Net/Code/net/http.toml`'s `trusted` gains the eight below; each is `opaque X.impl [GooseExts]
[GoGlobalContext] : val` in `Net/TrustedCode/net/http.lean`, with no axiom of its own (none existed over the
names-only entries), so no `implOk`/witness is needed: the closure walk stops at it.

| function | go1.27.3 | why not translated |
|---|---|---|
| `writeStatusLine` | `server.go:1610` | `strconv.AppendInt` names-only in Perennial (pinned on helper zap's Perennial branch `f802639c9`; once that lands, translate it instead: one line) |
| `(Header).WriteSubset` | `header.go:186` | `writeSubset`: `strings.(*Replacer).Replace` names-only in Perennial; a `sync.Pool` of sorters |
| `(*response).finishRequest` | `server.go:1714` | `chunkWriter.close`/`writeHeader` (Content-Length, Date, sniffing, chunked framing), `multipart.(*Form).RemoveAll` |
| `(*body).readTrailer` | `transfer.go:930` | after a chunked body only (not modelled: stuck); `bytes.HasSuffix` names-only in Perennial |
| `(*Server).setHTTP2Config` | `http2.go:85` | HTTP/2 (`configureHTTP2`), not modelled |
| `stripHostPort` | `server.go:2687` | `net.SplitHostPort` names-only in the part's `net` |
| `parseContentLength` | `transfer.go:1093` | `GODEBUG=httplaxcontentlength` through `internal/godebug`, not translated in the part |
| `foreachHeaderElement` | `server.go:1590` | ranges over `strings.SplitSeq`, names-only in Perennial |

The toml lines, verbatim:

```toml
# (#94 pinC http, 2026-12-16) and trusted opaque bodies (Net/TrustedCode/net/http.lean): functions the
# translated bodies above call whose own closure leaves what is translated (HTTP/2, trailers after a
# chunked body, the response's final flush, GODEBUG, an iterator and a helper that Perennial or the part's
# `net` translate as names only). Each an `opaque` `X.impl`, the same in every instance, to which net/http's
# `Assumptions` pin the table entry; nothing is claimed about it. Until then names-only.
trusted = ["httpmuxgo121", "init.1", "stuck",
           "writeStatusLine", "Header.WriteSubset", "response.finishRequest", "body.readTrailer",
           "Server.setHTTP2Config", "stripHostPort", "parseContentLength", "foreachHeaderElement"]
```

The docstrings are in `Net/TrustedCode/net/http.lean` (the section headed "etcd-grove#94 pinC").

## Rows left to other helpers

- Perennial's: `runtime.Stack`, `slices.Contains[string]`, `sync/atomic.OrUint64`, `strings.trimLeftUnicode`,
  `sync.poolCleanup` (two rows): pinned on helper pstd's Perennial branch (`13cf14c60`); they clear with the
  pin bump, through `net.http.Assumptions`'s imports (no binder to add).
- `ParseRequestURI` reaches `url.parseHost`, whose `netip.ParseAddr`, `netip.Addr.Is4` and
  `internal/godebug.(*Setting).Value`/`IncNonDefault` are helper boot's rows (via `parseHost`, for the bootstrap
  axioms). They become rows of `net.http.Serve.wp_proof` too until boot's pins are reachable from net/url's
  `Assumptions` (net/url's `imports`, or opaque bodies in `TrustedCode/net/url.lean`).
