---
upstream: none
checked: 2026-12-24
links: []
blocks-proof: no
---

# transport: `keepaliveListener.Accept` drops the connection, and stops the server's accept loop, when setting keep-alive fails

If `SetKeepAlive` or `SetKeepAlivePeriod` fails on a connection just accepted, `Accept` returns
`nil` and a wrapped error without closing the connection. The error is a `*fmt.wrapError`, which has
no `Temporary` method, so the callers take it for a permanent failure of the listener: cmux's
`Serve` and `net/http`'s `Serve` return, and the member stops accepting on that port.

**Why not an issue:** found by code reading, with no test. On Linux `setsockopt(SO_KEEPALIVE)` and
`TCP_KEEPIDLE`/`TCP_KEEPINTVL` do not fail on a TCP socket the kernel has just accepted, even after
the peer reset it, so nobody has a way to reach it from outside. The upstream search for this entry
was not done: `checked` is the date it was found.

**How:** `client/pkg/transport/keepalive_listener.go:58-70` returns `nil, fmt.Errorf("SetKeepAlive
failed, %w", err)` with `kac` still open. `cMux.handleErr` (cmux v0.1.5 `cmux.go`) goes on only for a
`net.Error` whose `Temporary()` is true, and `(*http.Server).Serve` likewise.

## Proof

No spec is weakened by it. `transport.keepaliveListener.Accept.spec`
(`Spec/go_etcd_io/etcd/client/pkg/v3/transport/keepaliveListener__Accept.lean`) lets `Accept` return
any listener error (`netErrOk`), and says nothing of the dropped connection.

## Fix

Close the connection before returning the error, and return an error the accept loops skip (or
ignore the failure, as `net.ListenConfig` does for its own keep-alive setting).
