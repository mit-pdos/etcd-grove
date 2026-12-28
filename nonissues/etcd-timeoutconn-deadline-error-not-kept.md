---
upstream: none
checked: 2026-12-25
links: []
blocks-proof: no
---
# client/pkg/transport: a timeoutConn does not keep the error of its own SetReadDeadline

With the fix of `issues/etcd-peer-read-timeout-truncated-header.md` (the fork's 886590a69, not upstream), a `timeoutConn` returns the
error of a failed `Read` again until a read deadline is set. `Read` first sets a new deadline itself (`startRead`). If that fails, it
returns the error but does not keep it, so the next `Read` may return bytes. On a connection whose `SetReadDeadline` fails once and
works again, net/http then handles a request with a header missing, as in that issue.

**Why not an issue:** etcd cannot reach it. The peer listener wraps a TCP connection, whose `SetReadDeadline` fails only once the
connection is closed (`internal/poll/fd_poll_runtime.go`, `setDeadlineImpl`), and a closed one returns no byte. The tests, in
[`nonissues/etcd-timeoutconn-deadline-error-not-kept/deadline_error_test.go`](etcd-timeoutconn-deadline-error-not-kept/deadline_error_test.go),
wrap a connection made to fail once. Copied into `client/pkg/transport` at upamanyus/etcd@886590a69, go1.27.3:

```
$ go test ./transport -run TestGap
--- FAIL: TestGapStartReadErrorNotSticky (0.00s)
    first Read: 0 SetReadDeadline failed once
    bytes after a failed Read, no deadline set between: 3 <nil>
--- FAIL: TestGapThroughHTTP (0.10s)
    handler ran: map[User-Agent:[y]]
    the handler ran with a header missing
```

## Proof

no: `rwTimeoutListener.Accept.spec` (`Spec/go_etcd_io/etcd/client/pkg/v3/transport/`) asks that the wrapped listener's connections
fail for good once a read deadline cannot be set (`connDeadlineFinal`, `Proof/net/ListenerDeadline.lean`). It is proved of a
`*net.TCPConn` and of etcd's `keepAliveConn`, so `newListener`, `NewListenerWithOpts` and `NewTimeoutListener` have no such premise.

## Notes

The change that would close it: `startRead` stores the error in `readErr` before it returns it. Go's `net.Conn` does not say what a `Read` does after a
failed `SetReadDeadline`.
