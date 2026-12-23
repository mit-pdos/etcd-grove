# Probe response on a time encoding error

**Finding on 2026-12-23 (#102).** The old `probing.NewHandler.implOk` was
false of Go. It required every normal return to give back a committed
writer. That conflated the handler returning with the server finishing
the response.

At probing a49e3df8f510, `(*httpHealth).ServeHTTP` discards the error from
`json.NewEncoder(w).Encode(Health{OK: true, Now: time.Now()})`.
A local time zone offset of +24 hours is outside the range of RFC 3339.
`time.Time.MarshalJSON` fails before the encoder calls the writer, so
the handler returns normally with the writer and header map untouched.
This is a mismatch in the assumed handler behavior. It does not show an
etcd crash or a contradiction in Lean.

## Responsibility for the response

The third case of `handlerDoneP` and its concrete counterpart `handlerDone`
requires normal return, an uncommitted writer with no bytes, the empty
header map and protocol permission for both those headers and an empty
200. The probe protocol accepts any body at status 200. A handler whose
protocol requires a particular nonempty response cannot use this case.
The committed and panic cases remain available.

The server assumption `http.Serve_implOk` now has to accept that case.
On Go 1.27.3 the server supplies the missing status on completion.

* HTTP/1.1 uses `(*response).finishRequest` in `net/http/server.go`.
* HTTP/2 uses `(*responseWriter).handlerDone` in
  `net/http/internal/http2/server.go`. It sets the done flag and flushes.
  `writeChunk` supplies 200 when the header has not been written and
  sets END_STREAM for this empty response without trailers.

## Reproduction

Run on the VM at the repository root after generating the etcd translation.

```sh
python3 notes/axiom-review/probe-response/check.py
```

`probe_test.go` runs the pinned handler against real HTTP/1.1 and TLS
HTTP/2 servers. It checks the negotiated version, counts handler calls
to Write and WriteHeader, and reads the response to EOF. The second run
uses a synthetic TZ file built with zic. Neither run writes time.Local.

| TZ | Protocols | Handler writes | Client status | Body bytes |
| --- | --- | ---: | ---: | ---: |
| UTC | HTTP/1.1 and HTTP/2 | 1 | 200 | 51 in this run |
| +24 hours | HTTP/1.1 and HTTP/2 | 0 | 200 | 0 |

The control length depends on the fractional seconds. The codec check
builds the same jsongen methods as goose in a temporary module copy and
compares them with the real encoding/json. All 24 combinations of two
boolean values, two fractional seconds and six timezone offsets agreed
on output bytes and presence of errors, including both signs of 24
hours. The test makes no claim about the error text. The generated
encoder calls the timestamp's own MarshalJSON. The Go checks do not
supply a Lean proof of that method.

## Lean proof and remaining boundary

`probing.NewHandler.wp_linked` checks the translated constructor,
ServeHTTP and generated encoder, using `time.Now.wp_proofLoc`. On a
marshal error, `Encoder.Encode_resp.wp_proofReady` returns the caller's
precise header resource. The older version only guaranteed some
admissible headers. The proof transfers ownership to the writer only
once encoding has succeeded. Both outcomes of Write, including partial
writes, return a committed writer.

One explicit premise remains, `probing.timeMarshalSpec`. For a timestamp
whose location equals the read-only time.Local pointer, a call may
return a non-nil error. On success the result must own a slice containing
a quoted string of plain JSON bytes. No requirement is placed on the
exact value of the timestamp. In Go 1.27.3 see time/time.go lines
1591–1599 and time/format_rfc3339.go lines 18–79. The encoder appends
digits, date/time separators, T, Z and an optional signed offset, all
plain bytes. It rejects unrepresentable years and offsets. In addition
to the zone tests, TestLocalTimestamp checks years -1, 0, 1, 2026,
9999 and 10000 at time.Local in UTC.

Perennial bb63cbb4 lists the method in the method set without a body.
The proof carries the premise explicitly until the method is pinned.
This branch is for review of the intermediate lemmas. The generated
server link still needs the implementation of that premise before the
whole server can build.
