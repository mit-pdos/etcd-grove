# Closing a probe after an HTTP/1.1 upgrade

One `resp.Body.Close()` releases the connection when the probe rejects a
101 upgrade. The worker need not read, write, drain, or call `CloseWrite`.

The references below use Go 1.27.3’s `$GOROOT/src/net/http`.

* `response.go:60–76,346–375` assigns the caller responsibility for closing
  the body. A 101 with a nonempty Upgrade header and an Upgrade token in
  Connection qualifies even for a plain GET. Its body also implements `io.Writer`.
* `transport.go:2532–2566,3180–3187` keeps a writable body out of the idle
  pool and uses `errCallerOwnsConn` to leave the connection open for the caller.
* `transport.go:2732–2734,2781–2819` wraps `pc.conn` in a
  `readWriteCloserBody`. It embeds `io.ReadWriteCloser` and overrides
  `Read` for buffered bytes. Its promoted `Close` calls the connection's
  `Close` directly (`$GOROOT/src/net/net.go:135–139,215–220`).

`TestProbeStatus` checks the plain GET. `TestProbeUpgradeClose` adds
`httptrace` to observe the client socket and keeps the loopback peer open.
The body implemented `io.ReadWriteCloser`. Clearing the socket deadline
succeeded before the single Close and returned `net.ErrClosed` afterward.
Close returned nil. The peer read EOF without receiving any upgraded bytes,
before server or transport cleanup. All 20 runs passed on linux/amd64.

```sh
GOTOOLCHAIN=go1.27.3 go test -race -count 20 notes/axiom-review/probe-worker/probe_test.go
```
