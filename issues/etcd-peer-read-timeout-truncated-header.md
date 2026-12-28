---
upstream: none
checked: 2026-12-24
links:
  - etcd-io/etcd@f85a0b355: related: the commit the test fails at (`main`, 2026-12-22)
  - etcd-io/etcd#22639 pr merged: related, not this bug: made the read timeout work on the client side of peer streams, which exposes it to this bug too (`main` only)
  - etcd-io/etcd#22745 issue open: related, not this bug: a malformed X-PeerURLs header panics in the peer handler
  - golang/go#56390 issue open: related: net/http drops the error when reading a header times out (a plain server, which then fails the request)
  - golang/go#53858 issue open: related: net/textproto drops a reader's errors
  - golang/go#83535 pr open: related: returns the errors of textproto's `skipSpace`, not the one `ReadLine` drops
blocks-proof: yes
---

# peer listener: a request that stalls for 5s inside its header is handled with the rest of the header missing

If a request between two members stalls for more than 5 seconds inside its HTTP header, just before
the end of a header line, the receiving member does not drop it: it handles a request without the
remaining headers, with a wrong or empty body. When the request is a lease keep-alive that a follower
forwards to the leader, the client is told that the lease does not exist, though it has minutes to
live.

**Expected:** a request whose header hits the read timeout should fail, as in a plain Go HTTP server;
a keep-alive should not return `requested lease not found` for a live lease.

**Impact:** rare. It needs peer traffic over plain HTTP, and a stall of more than 5s whose first part
ends exactly at the end of a header line (or between its `\r` and `\n`). A member writes a request's
header at once, so on an ordinary path it arrives whole or not at all: the stall needs a proxy, or a
split of the header into two segments of which the second is lost, at such a place. With peer TLS the
header comes in one record, which is delivered whole (a header over 4 KB aside). Given such a stall
the default configuration is enough. We have not seen it in a real deployment.

What a member does then. We paused each kind of request at every byte, on a real member with the read
timeout set to 0.3s and peer URLs with IP addresses:

- lease keep-alive (`/leases`): **wrong answer.** With the `Content-Length` header lost the body is
  empty, which decodes as a request for lease 0, and the leader answers 404, "lease not found". The
  follower passes that on, so `KeepAliveOnce` fails with `ErrLeaseNotFound` and `KeepAlive` closes its
  channel, which ends a `concurrency.Session` and any lock or election that relies on it (`KeepAlive` by
  reading; the test uses `KeepAliveOnce`). The lease
  itself is not revoked. The leader must answer within the follower's 7s request timeout, so the stall
  must be between 5s and 7s.
- raft messages, snapshots and streams (`/raft`, `/raft/snapshot`, `/raft/stream`): rejected. The
  version header is the last of etcd's own, so a request that lost any of them counts as version
  2.0.0 and gets 412; if only `Accept-Encoding` is lost, the message or snapshot starts with that
  header's text and does not decode (400). Nothing wrong reached raft in any case.
- hash checks (`/members/hashkv`): rejected (400).

The code is the same in v3.5.0, v3.6.0 and the tips of release-3.5, release-3.6 and release-3.7 (read, not run there).

**Reproduction:** `TestLeaseKeepAlivePeerRequestStall` in
[`issues/etcd-peer-read-timeout-truncated-header/peer_read_timeout_test.go`](etcd-peer-read-timeout-truncated-header/peer_read_timeout_test.go),
copied into `tests/integration/embed` at etcd-io/etcd@f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1
(2026-12-22, `main`), go1.27.5 linux/amd64. Three embedded members with the default configuration
send each other their traffic through a TCP proxy, which delivers every byte unchanged and in order
but holds back the rest of one lease renewal for 5.5s, before the `\r\n` that ends its `User-Agent`
line. It failed in 3 runs of 3.

```
$ (cd tests && go test ./integration/embed -run '^TestLeaseKeepAlivePeerRequestStall$')
--- FAIL: TestLeaseKeepAlivePeerRequestStall (5.97s)
    peer_read_timeout_test.go:102:
        	Error:      	Target error should not be in err chain:
        	            	found: "etcdserver: requested lease not found"
        	            	in chain: "etcdserver: requested lease not found"
        	Messages:   	the lease has 594s to live
```

**Cause:** the bug is in etcd's connection wrapper.
[`timeoutConn.Read`](https://github.com/etcd-io/etcd/blob/f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1/client/pkg/transport/timeout_conn.go#L37-L44)
sets a new deadline before every `Read`, also after one that timed out, so the next `Read` succeeds.
Go's [`net.Conn`](https://pkg.go.dev/net#Conn) says a deadline "applies to all future and pending I/O,
not just the immediately following call to Read or Write", and that an idle timeout is made by
"extending the deadline after *successful* Read or Write calls" (our emphasis). net/http's header
parser depends on the error coming back: it reads lines with `bufio.Reader.ReadLine`, which, when a
`Read` fails after part of a line, returns that part as a line, with no error. The parser therefore
takes `User-Agent: Go-http-client/1.1` as complete, and the `\r\n` that arrives later as the blank line that
ends the header. The leader's [lease handler](https://github.com/etcd-io/etcd/blob/f85a0b355cd1fc7a80dd6bc58e0ecde7e41262c1/server/lease/leasehttp/http.go#L78-L83)
decodes the empty body without an error.

## Proof

yes: with the default timeouts, "a handler gets only requests that were sent" is false of the peer port, and a keep-alive of a live
lease can be answered "not found". The fork has the fix (886590a69; `etc/goose.py`'s pin is 49160b19b, the same commit on d927d559c). With it a connection of the peer listener meets
the contract of a served connection (`connReadOk`, `Proof/net/ListenerOk.lean`: a `Read` that failed keeps failing until the server sets
the read deadline again), and the specs of `newListener` and `NewListenerWithOpts` (`Spec/go_etcd_io/etcd/client/pkg/v3/transport/`)
no longer ask for zero timeouts. One failure the fix does not keep: `nonissues/etcd-timeoutconn-deadline-error-not-kept.md`.

## Fix

No upstream branch; in our fork, `goose-lean-timeoutconn/2026-12-25` (886590a69), and the same commit on the snapshot limit, `goose-lean-timeoutconn-on-d927d559/2026-12-27` (49160b19b, the pin). `timeoutConn` keeps the error of a failed `Read` and returns it from every later one, until `SetReadDeadline` or
`SetDeadline` is called, as a `net.Conn` whose deadline has passed does. The same change is in
[`fix.patch`](etcd-peer-read-timeout-truncated-header/fix.patch) (`git apply`, on the commit above):

```diff
diff --git a/client/pkg/transport/timeout_conn.go b/client/pkg/transport/timeout_conn.go
index 80e3293..347f850 100644
--- a/client/pkg/transport/timeout_conn.go
+++ b/client/pkg/transport/timeout_conn.go
@@ -16,16 +16,24 @@ package transport
 
 import (
 	"net"
+	"sync"
 	"time"
 )
 
+// timeoutConn applies a timeout to every Read and Write. Like on a net.Conn
+// whose deadline has passed, a Read that failed keeps failing until a new
+// deadline is set: a reader may drop the error of a Read (bufio.Reader.ReadLine
+// does after part of a line) and rely on the next Read to report it again.
 type timeoutConn struct {
 	net.Conn
 	writeTimeout time.Duration
 	readTimeout  time.Duration
+
+	mu      sync.Mutex
+	readErr error // of the last Read; cleared by SetReadDeadline and SetDeadline
 }
 
-func (c timeoutConn) Write(b []byte) (n int, err error) {
+func (c *timeoutConn) Write(b []byte) (n int, err error) {
 	if c.writeTimeout > 0 {
 		if err := c.SetWriteDeadline(time.Now().Add(c.writeTimeout)); err != nil {
 			return 0, err
@@ -34,11 +42,41 @@ func (c timeoutConn) Write(b []byte) (n int, err error) {
 	return c.Conn.Write(b)
 }
 
-func (c timeoutConn) Read(b []byte) (n int, err error) {
-	if c.readTimeout > 0 {
-		if err := c.SetReadDeadline(time.Now().Add(c.readTimeout)); err != nil {
-			return 0, err
-		}
+func (c *timeoutConn) Read(b []byte) (n int, err error) {
+	if c.readTimeout <= 0 {
+		return c.Conn.Read(b)
+	}
+	if err := c.startRead(); err != nil {
+		return 0, err
+	}
+	n, err = c.Conn.Read(b)
+	if err != nil {
+		c.mu.Lock()
+		c.readErr = err
+		c.mu.Unlock()
+	}
+	return n, err
+}
+
+func (c *timeoutConn) startRead() error {
+	c.mu.Lock()
+	defer c.mu.Unlock()
+	if c.readErr != nil {
+		return c.readErr
 	}
-	return c.Conn.Read(b)
+	return c.Conn.SetReadDeadline(time.Now().Add(c.readTimeout))
+}
+
+func (c *timeoutConn) SetReadDeadline(t time.Time) error {
+	c.mu.Lock()
+	defer c.mu.Unlock()
+	c.readErr = nil
+	return c.Conn.SetReadDeadline(t)
+}
+
+func (c *timeoutConn) SetDeadline(t time.Time) error {
+	c.mu.Lock()
+	defer c.mu.Unlock()
+	c.readErr = nil
+	return c.Conn.SetDeadline(t)
 }
diff --git a/client/pkg/transport/timeout_listener.go b/client/pkg/transport/timeout_listener.go
index 5d74bd7..ed12f00 100644
--- a/client/pkg/transport/timeout_listener.go
+++ b/client/pkg/transport/timeout_listener.go
@@ -37,7 +37,7 @@ func (rwln *rwTimeoutListener) Accept() (net.Conn, error) {
 	if err != nil {
 		return nil, err
 	}
-	return timeoutConn{
+	return &timeoutConn{
 		Conn:         c,
 		writeTimeout: rwln.writeTimeout,
 		readTimeout:  rwln.readTimeout,
```

With it the test passes (3 runs of 3: the leader drops the stalled request, and the follower sends it again), a pause at every byte
of the requests above gives no wrong request, and these pass: with `-race` the tests of `client/pkg/transport`, `rafthttp`, `etcdhttp`,
`lease/...`, `embed` and `etcdserver`; without, `tests/integration/embed` and the lease,
member, cluster, snapshot, TLS, session and lock tests (by name) of `tests/integration`, `clientv3/lease` and `clientv3/concurrency`.

**If a reviewer asks**:

- *Keep-alive?* net/http sets the read deadline before it waits for the next request, which clears the error. A connection was reused
  12 times, also after handlers longer than the timeout.
- *Streams?* After a timeout in a handler net/http does not read again until the next request; a response longer than the timeout
  arrived whole.
- *Hijacking, cmux?* The peer port's handlers hijack no connection (by reading); a hijack also sets the deadline, which clears the
  error. The peer port's cmux has one matcher, `Any`, which reads nothing. The tests above ran through it.
- *The client side?* It uses the same type since #22639, for peer streams only, and has the same bug: a response that pauses at the
  end of a header line lost its remaining headers. The fix covers it. Its connections are not reused.
- *Is it a behavior change?* A request that stalls for more than 5s now always fails. Until now it failed at most places and went
  through at some (between two header lines, or inside the `Host` value).

## Notes

**Whose bug.** What Go documents about `ReadLine`: it "either returns a non-nil line or it returns an error, never both", and "No
indication or error is given if the input ends without a final line end". The second is about the end of the input. Neither says that
the error of a timeout is dropped, or what happens if the caller reads on. So the dropped error follows from the first sentence but is
not spelled out, and no text we found (`bufio`, `io.Reader`, `net.Conn`) says that a caller must not read again after a timeout. What is
documented is the deadline of a `net.Conn`, which the wrapper does not follow. Go has two open reports about dropped errors
(golang/go#56390, golang/go#53858); in the first a commenter calls `ReadLine`'s behavior documented, by the first sentence.
A comment in `net/textproto` ("Bufio will keep err until next read") is wrong, as `bufio` clears the error when it returns it.

**Plain net/http is not affected.** The same pauses against `http.Server` with a `ReadTimeout` on a plain TCP listener gave no wrong
request: the passed deadline stays passed, so the next `Read` fails too. `nonissues/go-nethttp-server-reads-head-after-read-error.md`
is that case.

**Why an issue.** The test uses the peer port as etcd does and gives a client a wrong answer. Were raft's requests the only ones, it
would be a non-issue: they are all rejected, and raft copes with lost messages.

Searched 2026-12-24 (GitHub issues and pull requests): etcd-io/etcd for `timeoutConn`, `rwTimeoutListener`, `timeout_conn.go`,
`SetReadDeadline`, `peer malformed HTTP request`, `rafthttp truncated request`; golang/go for `bufio ReadLine error`, `textproto ReadLine
truncated`, `net/http truncated header timeout`, `readLineSlice`. Nothing in etcd about this bug.
