# Request: `Serve` of `net/http` and of grpc over any listener that meets a contract (repaired)

Etcd's real start-up. Go go1.27.3, grpc v1.84.0, cmux v0.1.5. Branch `p2-su-serve-fix/2026-12-24`, on lean `059f5df185ec028057a01ccd160fb429bddd0420`. This replaces the request on `p2-su-serve-review` (`a0cec0a9792`), whose
http part is withdrawn. `ListenConfig.Listen` is no longer part of it (its own request, `p2-su-listenconfig`).

**Asked for**

1. The net extension's decision D27 (part 1): a read deadline that expired stays expired until it is set again. It only removes behaviours.
2. `http.ServerServe_implOk`, in place of `http.Serve_implOk` (part 2).
3. The third form of the precondition of grpc's `Serve`, `grpcServeTokLis` (part 3).
4. The contract that 2 and 3 name (part 4), the configuration and allow-list lines (part 5), the pin lines (part 7) and the rows (part 6).

All of it is committed on the branch; none of it is approved, and no baseline is updated.

**What it does to `etcd_robust`, `etcd_robust_nocrash` and `k8s_robust`.** Their text does not change, and all three still prove. But their meaning rests on two of the changes (`Closure.lean` beside this file walks every
constant of a statement and prints the path):

* **D27 is in the statements.** They run the programs over the net extension's semantics, and D27 removes executions from it: those in which a `Read` times out and a later one, with no read deadline set in
  between, returns anything but a timeout: bytes, the end of the stream or a reset. So each theorem speaks of fewer executions than before, all of them ones that Go does not have, by part 1. Formally that is a weaker theorem, and needs the sign-off such a change needs.
* The body of `(*http.Server).Serve` is in the statements, through `net/http`'s class of assumptions, as `http.Serve`'s was.
* The contract and `grpcServeTokLis` are not. They are in axioms the theorems rest on: `grpc.Server.Serve.wp_proof` and `http.ServerServe_implOk`, which all three use, the second through `http.Serve`'s translated body.

**State of review.** Four independent reviews. The first refuted the first version (two attacks). The second accepted the repaired one with limits. The third refuted that for http. The fourth read
the repair of the third (`377632d216d`): it found no unsound axiom and no Go execution that D27 removes, and corrected this text and the guard. Since that commit no statement, definition or trusted
code has changed: only docstrings, notes and the guard.

## What changed since the third review

* **The contract** (`connReadOk`). Old: after an error other than `io.EOF`, "nothing changes, and a later `Read` may return bytes". New: a `Read` that failed keeps failing until `SetReadDeadline` or
  `SetDeadline` was called since, and only the server may call these two (`RdSt`, `rdlLaws`, `rdlMethodOk`; `deadlineMethodOk` is `SetWriteDeadline`'s only).
* **TCP** did not meet that over the net extension as it was: the model let a `Read` time out and the next one return bytes. Go does not. Hence D27.
* **The timeout listener.** The old request said that transport's timeout listener meets the contract (`lisServe`). It is not proved, and with a read timeout it is false. What is proved is its
  `Accept`, with no read timeout. **etcd's peer port, as `embed` builds it (5s), is not covered.** It needs a change of `timeoutConn` in the fork (`issues/etcd-peer-read-timeout-truncated-header.md`), which waits
  for a decision; its own semantics there are this contract's.
  (2026-12-25, `p2-su-timeoutconn`: the fork's 886590a69 is that change. The timeout listener now meets the contract with any timeouts, proved, and so does the listener of
  etcd's peer port, TLS and socket options off.)
* **A second limit** of the http axiom: handlers that reach `(*response).EnableFullDuplex` or `(*response).SetReadDeadline` (part 2).
* **The guard** `etc/response-readfrom-check.py` walks elaborated constants instead of searching text, and catches the forms the third and fourth reviews found it to miss (part 5).

## Which listeners meet the contract

Proved, with no axiom of this request: the `*net.TCPListener`, transport's keep-alive and limit listeners over any listener that meets it, and cmux's listeners. Not: a TLS listener (its error types), the timeout
listener (above).

| `embed`'s program text | listener | covered |
|---|---|---|
| `serve.go:207`, client port, http | cmux's `Match(HTTP1())` over limit, keep-alive, TCP | **no**: `HTTP1()` has a spec without a proof, of clients that send the HTTP/2 preface only |
| `serve.go:213`, client port, grpc | cmux's `Match(HTTP2())`, the same mux and address | yes, if the address serves gRPC clients only |
| `serve.go:200`, client port, grpc only | limit, keep-alive, TCP | yes |
| `etcd.go:889`, metrics port | keep-alive, TCP | yes |
| `etcd.go:598-604`, peer port | cmux over **timeout**, keep-alive, TCP | **no** |

"Covered" means that the listener meets the contract. `embed`'s functions are not proved. cmux's `Match` takes a hypothesis on what clients send
(`cmux.sentOk`); for grpc's client, that its bytes start with the HTTP/2 preface, which nothing proves yet.

Rows 207 and 213 are one mux at one address, and an address has one protocol, set once: http's or grpc's. So the two rows cannot both be used for real clients of one address.

## 1. The net extension: D27

The whole diff of the trusted file `GooseLang/Ext/Net/Impl.lean`:

```diff
diff --git a/GooseLang/Ext/Net/Impl.lean b/GooseLang/Ext/Net/Impl.lean
index faf3fbb9895..113ecd887bf 100644
--- a/GooseLang/Ext/Net/Impl.lean
+++ b/GooseLang/Ext/Net/Impl.lean
@@ -8,9 +8,9 @@ example measured on Linux in `examples/net/semantics/` (its `doc.go` indexes the
 relations allow or exclude what the Go example shows; `notes/net-tcp.md` gives the reasons
 (`notes/net-tcp-v3-plan.md` for v3, D14-D21; `notes/dsverify-net-port-plan.md`, phase 2, for v3.3,
 D23-D25; `notes/net-tcp.md`, v3.4, for the network without a plan; `notes/net-sticky-read.md`
-for v3.5).
+for v3.5 and v3.6).
 
-**Version v3.5** (2026-11-23). History: v1 (2026-11-12, every byte ever sent and a `broken` flag),
+**Version v3.6** (2026-12-24). History: v1 (2026-11-12, every byte ever sent and a `broken` flag),
 v2 (observable state only: the unread bytes and a status), v2.1 (a failing `Write` may write
 nothing; id 0 names nothing; the deployment, D13), v3 (Go's error values and D14-D21), v3.1 (a
 `Write` is Go's loop of steps, D2/D15: v3's one-step `Write` could time out only with a deadline set
@@ -22,7 +22,10 @@ v3.4 (no plan and no hosts: any machine may listen at any valid address, D6, D13
 adds behaviours, each starting from a step that was a panic: `notes/net-tcp.md`, v3.4), v3.5 (a
 `sys` read error only once nothing is unread, D1: before it a read could fail `ECONNRESET` and a
 later read return bytes, which Linux never does; it only removes behaviours, those in which a `sys`
-read error came with a byte unread: `notes/net-sticky-read.md`).
+read error came with a byte unread: `notes/net-sticky-read.md`), v3.6 (once a read deadline has
+expired, `Read` returns only `timeout` until the deadline is set again, D27: before it a `timeout`
+could be followed by bytes with no call between, which Go excludes; it only removes behaviours,
+`Tests.lean`'s `isNetStep_v35`: `notes/net-sticky-read.md`).
 
 **State: only what a program can observe.** The global state (`NetGlobal`) is the connections.
 A connection (`NetConn`) has the address it was dialed to, whether it has been accepted, two ends
@@ -31,10 +34,13 @@ end to the other) is the bytes written and not yet read, oldest first, and its s
 writer may write more), `fin` (the writer shut its write side, by `Close` or `CloseWrite`) or
 `cut` (the connection broke: a reset, a kernel timeout, the death of the peer's process or
 machine). An end (`NetEnd`) is whether `Close` was called on it, and whether a read deadline and a
-write deadline are set; and each end has a write lock (`NetConn.lock`, D25), held by a `Write` of
-that end between its first step and its last, which a program sees in the order of the bytes. A
+write deadline are set; each end has a write lock (`NetConn.lock`, D25), held by a `Write` of
+that end between its first step and its last, which a program sees in the order of the bytes; and
+whether its read deadline has expired (`NetConn.exp`, D27), which a program sees in the `Read`s that
+follow a `timeout`. A
 node's local state (`NetLocal`) is its listeners (each the address it was asked to listen at, a
-valid address or a wildcard, and whether it is open). Nothing records past operations.
+valid address or a wildcard, and whether it is open). Nothing records past operations, but for
+how many times an end's read deadline was set or cleared (`NetEnd.rseq`, D27), which no step looks at.
 **Initial states** (D26: `NetLocal.init`, `NetGlobal.init`, the semantics' `initLocal`/`initGlobal`,
 since 2026-11-22): a node's process starts with no listener (a fresh process has no socket: Go's
 `os/exec` passes a child only its standard descriptors, every other fd being close-on-exec,
@@ -72,7 +78,9 @@ call's error (an `*os.SyscallError` around a `syscall.Errno`: `ECONNRESET`, `EPI
   (`fin` or `cut`); after a cut, once nothing is unread, also a `sys` error (v3.5: Linux returns
   an error from `read(2)` only when it copied nothing, and the error ends the socket's receiving,
   so no byte follows it: the sticky tests); with a read deadline set, a `timeout` that changes
-  nothing (`ReadAvail`; not sticky: bytes may follow once the deadline is cleared, as in Linux); until one of these, it waits (a stutter, D22). And at any read,
+  nothing of the connection's (`ReadAvail`), after which every read of `n > 0` bytes is a `timeout`
+  too until the read deadline is set again or cleared (D27; bytes may follow then: the socket was not
+  touched); until one of these, it waits (a stutter, D22). And at any read,
   the connection may break: the direction becomes `cut`, keeping a prefix of its unread bytes,
   and the read answers as on the broken direction (bytes, EOF or an error). EOF does not say the
   writer finished cleanly: a cut that kept every byte reads as EOF, and that is what the death of
@@ -114,7 +122,9 @@ call's error (an `*os.SyscallError` around a `syscall.Errno`: `ECONNRESET`, `EPI
 * D5 `"SetDeadline"` of an end, for reads, writes or both, to a time (`DeadlineOutcome`): `closed`
   on a closed end; otherwise the deadline is set if the time is not Go's zero time (`timeIsZero`,
   Go's `Time.IsZero`) and cleared if it is. Deadline values are not modeled: with a deadline set,
-  any operation of that kind may time out.
+  any operation of that kind may time out. Setting or clearing the read deadline (both, or reads)
+  makes it unexpired, whatever the time (D27); a time in the past expires again at the next `Read`,
+  if the model so chooses (it may also return bytes: more than Go).
 * D6 `"Listen"` of an address `a` (D21 for the wildcards): a panic (D22) unless `a` is valid
   (`listenOk`: `addrOk`, D20, or a wildcard with a valid port, D21). A new open listener at `a`; or
   a `sys` failure (`EADDRINUSE`; `EADDRNOTAVAIL`, an address that is not this machine's), which is
@@ -229,6 +239,15 @@ modeled either, so a program calling them is stuck: no model, no proof).
   the end's handles died with the process.
 * D26 initial states (`NetLocal.init`, `NetGlobal.init`; above): no listener on a machine, no
   connection in the network (`TestFreshProcessNoSocket`; the network's, assumed under D13).
+* D27 an expired read deadline (`NetConn.exp`, `ExpiredOk`, `ReadStep`, `SetDeadlineStep`): once a
+  `Read` of an end returned `timeout`, every later `Read` of it of `n > 0` bytes returns `timeout`,
+  even with bytes unread, until a `SetDeadline` or `SetReadDeadline` of that end succeeds
+  (`TestStickyNotTimeout`, `TestStickyTimeoutFutureDeadline`; `closed` once the end is closed). Go's
+  runtime (`runtime/netpoll.go`, go1.27.3) sets `pd.rd = -1` when the deadline passes
+  (`netpolldeadlineimpl`), a `Read` fails with the timeout while `pd.rd < 0` (`netpollcheckerr`,
+  before `read(2)`), and only `poll_runtime_pollSetDeadline` changes `pd.rd`, for reads; setting the
+  write deadline leaves it. Setting the read deadline again counts (`NetEnd.rseq`): no step looks at
+  the count; it lets a proof say that a deadline was set since a `timeout`.
 * D22 **Steps: every operation may stutter, which is how waiting is modeled; invalid uses panic**
   (`NetStep`, `IsNetStep`). The convention of Perennial's Grove extension (`Perennial/GooseLang/
   Ext/Grove/Impl.lean`, `GroveStep`): any call of the extension may take a step that changes nothing
@@ -254,14 +273,14 @@ modeled either, so a program calling them is stuck: no model, no proof).
   | `Accept` | `#l`, a listener of this node | D7: `closed` if it is closed; if open, `sys` or a pending connection accepted |
   | `LisClose` | `#l`, a listener of this node | D9: `LisCloseOutcome` (success if open, `closed` if not) |
   | `Accept`, `LisClose` | `#l`, no listener `l` of this node (`0` among them) | `Panic` (unreachable: the models check for `0`, and ids are unforgeable) |
-  | `Read` | `(#e, #n)`, `e` an end of a connection | D1: `ReadOutcome`, never empty (`closed`; `n = 0`; else a cut, then bytes or EOF) |
+  | `Read` | `(#e, #n)`, `e` an end of a connection | D1, D27: `ReadOutcome`, never empty (`closed`; `n = 0`; a `timeout` once the read deadline has expired; else a cut, then bytes or EOF) |
   | `Write` | `(#e, (#bs, #true))`, `e` an end of a connection whose write lock is free | D2, D25: `WriteOutcome`, never empty (`closed`; `sys` into `fin` or `cut`; a cut of an open direction); the lock taken unless the step is the last |
   | `Write` | `(#e, (#bs, #true))`, the end's write lock held | none (D25: the step waits for the lock, a stutter; the holder's steps have outcomes) |
   | `Write` | `(#e, (#bs, #false))`, the end's write lock held | D2, D25: `WriteOutcome`, never empty; the lock released if the step is the last |
   | `Write` | `(#e, (#bs, #false))`, the lock free | `Panic` (unreachable: only the holder makes a later step) |
   | `SetSockopt` | `(#e, (#kind, #x))`, `e` an end of a connection | D24: `SockOptOutcome` (one) |
   | `Close`, `CloseWrite` | `#e`, `e` an end of a connection | D3, D4: `CloseOutcome` (one outcome), `CloseWriteOutcome` (on an open end: success or `sys`) |
-  | `SetDeadline` | `(#e, (#kind, (#wall, #ext)))`, `e` an end of a connection | D5: `DeadlineOutcome` (one) |
+  | `SetDeadline` | `(#e, (#kind, (#wall, #ext)))`, `e` an end of a connection | D5, D27: `DeadlineOutcome` (one) |
   | `Read` ... `SetSockopt` | `e` names no end of a connection (`0` among them) | `Panic` (unreachable: as `Accept`'s) |
   | `AnyBool`, `AnyString`, `AnyW64`, `AnyErrno` | `#()` | a value |
   | each of the above | an argument of another shape | `Panic` (unreachable: the models pass these shapes) |
@@ -305,14 +324,17 @@ structure NetEnd where
   rdl : Bool
   /-- A write deadline is set. -/
   wdl : Bool
+  /-- D27. How many times its read deadline was set or cleared (`DeadlineOutcome`). No step depends on
+  it; a proof counts by it. -/
+  rseq : Nat
 deriving DecidableEq, Inhabited
 
 /-- A fresh end. -/
-def NetEnd.fresh : NetEnd := ⟨false, false, false⟩
+def NetEnd.fresh : NetEnd := ⟨false, false, false, 0⟩
 
 /-- A connection: its address, whether it was accepted, its two ends (`false` the dialer, `true`
-the acceptor), its two directions, and each end's write lock (D25: held by a `Write` of the end
-from its first step to its last). -/
+the acceptor), its two directions, each end's write lock (D25: held by a `Write` of the end
+from its first step to its last), and whether each end's read deadline has expired (D27). -/
 structure NetConn where
   addr : GoString
   accepted : Bool
@@ -326,17 +348,22 @@ structure NetConn where
   dLock : Bool
   /-- D25. The acceptor's end's write lock is held. -/
   aLock : Bool
+  /-- D27. The dialer's end's read deadline has expired. -/
+  dExp : Bool
+  /-- D27. The acceptor's end's read deadline has expired. -/
+  aExp : Bool
 deriving Inhabited
 
 /-- A new connection to `a`. -/
 def NetConn.fresh (a : GoString) : NetConn :=
-  ⟨a, false, NetEnd.fresh, NetEnd.fresh, NetDir.fresh, NetDir.fresh, false, false⟩
+  ⟨a, false, NetEnd.fresh, NetEnd.fresh, NetDir.fresh, NetDir.fresh, false, false,
+    false, false⟩
 
 /-- D16. The connection a failed dial of `a` may leave: pending, its dialer's end closed and its
 direction from it shut and empty. -/
 def NetConn.abandoned (a : GoString) : NetConn :=
   ⟨a, false, { NetEnd.fresh with closed := true }, NetEnd.fresh, ⟨[], .fin⟩, NetDir.fresh, false,
-    false⟩
+    false, false, false⟩
 
 /-- The state of the end `s` of `c`. -/
 def NetConn.endSt (c : NetConn) : Bool → NetEnd
@@ -368,6 +395,17 @@ def NetConn.setLock (c : NetConn) : Bool → Bool → NetConn
   | false, b => { c with dLock := b }
   | true, b => { c with aLock := b }
 
+/-- D27. The read deadline of the end `s` of `c` has expired: a `Read` of that end returned `timeout`,
+and its read deadline was not set or cleared since. -/
+def NetConn.exp (c : NetConn) : Bool → Bool
+  | false => c.dExp
+  | true => c.aExp
+
+/-- `c` with whether the read deadline of its end `s` has expired set to `b`. -/
+def NetConn.setExp (c : NetConn) : Bool → Bool → NetConn
+  | false, b => { c with dExp := b }
+  | true, b => { c with aExp := b }
+
 /-- The network. -/
 structure NetGlobal where
   /-- Every connection dialed, by number. -/
@@ -464,6 +502,11 @@ def ReadOutcome (st : NetEnd) (d : NetDir) (n : Nat) (r : ReadRes) (d' : NetDir)
     -- the connection breaks now
     (∃ k, k ≤ d.bytes.length ∧ ReadAvail st ⟨d.bytes.take k, .cut⟩ n r d')
 
+/-- D27. A read of `n` bytes at an end in state `st` may return `r`, `exp` saying whether the end's
+read deadline has expired: if it has, only `timeout` (but on a closed end, and for `n = 0`: D1). -/
+def ExpiredOk (st : NetEnd) (exp : Bool) (n : Nat) (r : ReadRes) : Prop :=
+  exp = true → st.closed = false → st.rdl = true → n ≠ 0 → r = .err .timeout
+
 /-- D2. One step of a `Write`, of the bytes `rs` not yet written, at an end in state `st`, into the
 direction `d` from it: the count `k` it adds, its result `res` (`none`: no failure, the `Write` goes
 on unless it has written everything; else the failure's kind) and the direction after, `d'`. A
@@ -543,13 +586,14 @@ def CloseWriteOutcome (st : NetEnd) (d : NetDir) (res : Option NetErr) (d' : Net
 
 /-- D5. Setting the deadlines of kind `kind` (`0` both, `1` the read deadline, `2` the write
 deadline) of an end in state `st` (`set`: the time is not zero): the result and the end's state
-after. -/
+after. D27: a success that sets or clears the read deadline is counted (`rseq`). -/
 def DeadlineOutcome (st : NetEnd) (kind : w64) (set : Bool) (res : Option NetErr) (st' : NetEnd) :
     Prop :=
   if st.closed then res = some .closed ∧ st' = st
   else res = none ∧
     st' = { st with rdl := if kind = W64 2 then st.rdl else set,
-                    wdl := if kind = W64 1 then st.wdl else set }
+                    wdl := if kind = W64 1 then st.wdl else set,
+                    rseq := if kind = W64 2 then st.rseq else st.rseq + 1 }
 
 /-- Go's `Time.IsZero` (`time.go`): `t.wall == 0 && t.ext == 0`, of a `time.Time`'s two words. -/
 def timeIsZero (wall ext : w64) : Bool := wall == 0 && ext == 0
@@ -652,10 +696,13 @@ def ReadRes.toVal : ReadRes → val
   | .eof => readRes [] 4
   | .err e => readRes [] e.code
 
-/-- `"Read"` of `n` bytes at the end `s` of `c`. -/
+/-- `"Read"` of `n` bytes at the end `s` of `c`. D27: once the end's read deadline has expired, only
+`timeout` (`ExpiredOk`); a `timeout` says it has. -/
 def ReadStep (c : Nat) (s : Bool) (n : w64) (g : NetGlobal) (e' : Expr) (g' : NetGlobal) : Prop :=
   ∃ cn r d', g.conns !! c = some cn ∧ ReadOutcome (cn.endSt s) (cn.out (!s)) n.toNat r d' ∧
-    e' = Val r.toVal ∧ g' = g.setConn c (cn.setOut (!s) d')
+    ExpiredOk (cn.endSt s) (cn.exp s) n.toNat r ∧
+    e' = Val r.toVal ∧
+    g' = g.setConn c ((cn.setOut (!s) d').setExp s (cn.exp s || decide (r = .err .timeout)))
 
 /-- `"Write"` of `bs` at the end `s` of `c`: one step of a `Write` (D2), `bs` the bytes it has not
 written yet, `first` whether it is the `Write`'s first step. D25: a first step takes the end's write
@@ -686,11 +733,14 @@ def CloseWriteStep (c : Nat) (s : Bool) (g : NetGlobal) (e' : Expr) (g' : NetGlo
   ∃ cn res d', g.conns !! c = some cn ∧ CloseWriteOutcome (cn.endSt s) (cn.out s) res d' ∧
     e' = Val (#(errCode res)) ∧ g' = g.setConn c (cn.setOut s d')
 
-/-- `"SetDeadline"` of the deadlines of kind `kind` of the end `s` of `c`. -/
+/-- `"SetDeadline"` of the deadlines of kind `kind` of the end `s` of `c`. D27: a success that sets or
+clears the read deadline (`kind` not `2`) makes it unexpired. -/
 def SetDeadlineStep (c : Nat) (s : Bool) (kind : w64) (set : Bool) (g : NetGlobal) (e' : Expr)
     (g' : NetGlobal) : Prop :=
   ∃ cn res st', g.conns !! c = some cn ∧ DeadlineOutcome (cn.endSt s) kind set res st' ∧
-    e' = Val (#(errCode res)) ∧ g' = g.setConn c (cn.setEnd s st')
+    e' = Val (#(errCode res)) ∧
+    g' = g.setConn c ((cn.setEnd s st').setExp s
+      (if res = none ∧ kind ≠ W64 2 then false else cn.exp s))
 
 /-- A failure's value: no id, and the kind's code. -/
 def failV (e : NetErr) : val := PairV (#(W64 0)) (#e.code)
```

**Why it is true of Go.** `runtime/netpoll.go` (go1.27.3): when a read deadline passes, `netpolldeadlineimpl` sets `pd.rd = -1`; a `Read` fails with the timeout while `pd.rd < 0` (`netpollcheckerr`, before `read(2)`); only
`poll_runtime_pollSetDeadline`, in the modes that set the read deadline, changes `pd.rd`. Tests: `TestStickyNotTimeout`, `TestStickyTimeoutFutureDeadline` (`examples/net/semantics/sticky_test.go`), 200 runs each on Linux 7.0
and 7.3: five timeouts in a row with bytes waiting, across `SetWriteDeadline`; the bytes come once a future read deadline is set.

**It only removes behaviours**: `isNetStep_v35` (`GooseLang/Ext/Net/Tests.lean`) proves that every outcome of the new rules is one of the old, copied there word for word, once the new fields are dropped; and `isNetStep_total`, that every
call still has a step, holds unchanged. Still more than Go: a deadline set in the past may let the next `Read` return bytes.

## 2. `net/http`

**Old** `Proof/net/http/AxiomsCore.lean:602`

```lean
/-- (rafthttp stage 6d, 2026-10-24: the examples' members serving their raft handler) `http.Serve`
of a registered listener with a handler of its address's protocol (`Serve_spec`): it serves each
request on its own goroutine, lending it one of `httpProcSlots` copies of the handler's resource,
and returns an error if it returns. It replaces D21 M5's `net/http.Serve` axiom (on the opaque
`raftHandlerOf`): what that axiom asserted of rafthttp's handlers is now proved (`Transport.Handler`,
`handlerOk`), and the deployment fact (the address served by its member's handler) is the
registration's (`httpListenerAt`, over `httpProtoAtG`; until 2026-12-04 the axiom `register`) and the directory's
(`netOwner`).
(etcd-grove#94 pinH H0, 2026-12-16) Stated over the literal record of the sealed predicates (`httpPredsLit`) and
the opaque bodies, so that the statement names each opaque it speaks of (pin gate G-6); the old statement is the
theorem `Serve_implOk_lit`.
(#102 item 6, 2026-12-24) Of a listener whose state is shared (`httpListenerServe`, exclusive: the right to serve it
once), so that another thread may close it, and only close it: `Serve` then returns `Accept`'s error
(`Serve_sharedSpecOf`: what this claims of Go, and the evidence).
**This axiom's soundness depends on the seal of `Proof/net/ListenerServe.lean`**, which the kernel does not check: it is
enforced by `etc/import-all-check.py` (run by `etc/gates.sh` and CI). A proof that sees inside that module can serve a
listener and accept from it at once, which panics in Go (`notes/axiom-review/http-serve-close.md`).
The postcondition says nothing of the error; in Go it is not nil. Until then of `httpListenerAt`, the
listener's state `Serve`'s own, whose statement follows (`Serve_specOf_of_shared`). -/
axiom Serve_implOk [_root_.Perennial.net.http.Assumptions] (H : HttpNet GF) :
    Serve_implSpecP _root_.Perennial.net.http.Serve.impl (httpPredsLit : HttpPreds GF) H
```

**Old** `Proof/net/http/AxiomsCore.lean:280`

```lean
def Serve_implSpecP (impl : val) (Q : HttpPreds GF) (H : HttpNet GF) : Prop := Serve_sharedSpecOfP impl Q H
```

**Old** `Proof/net/http/Preds.lean:248`

```lean
/-- `Serve_sharedSpecOf` over `Q`. -/
def Serve_sharedSpecOfP (serve : val) (Q : HttpPreds GF) (H : HttpNet GF) : Prop :=
  ∀ (l h : GoInterface) (a : GoString) (Rs : IProp GF),
    ⊢ {{ httpListenerServeP (GF := GF) Q l a (H.proto a) ∗ handlerOkP Q H a iprop(Rs ∗ threadTok) h ∗
          [∗list] _x ∈ List.replicate httpProcSlots (), Rs }}
        (App (App (Val serve) (Val #l)) (Val #h))
      {{ (err : GoInterface), RET #err; True }}
```

**New** `Proof/net/http/AxiomsCore.lean:600`

```lean
/-- **`(*http.Server).Serve(l)`** (go1.27.3 `net/http/server.go:3529`): it serves each request that arrives on a connection
`l` accepts with the server's handler, on the connection's goroutine, and returns an error if it returns.

(real start-up, T2a, 2026-12-24) In place of the axiom `Serve_implOk` of the function `http.Serve`, whose body
(`(&Server{Handler: h}).Serve(l)`) is translated since, so that its specs are theorems (`Serve_sharedOk`, `Serve_ok`). It says
more: the server may have timeouts, an error log and HTTP/2 settings (`httpSrvCfgOk`), and `l` may be any listener that meets
the contract `lisServe` (`httpLisServeP`), which says what this function asks of it and of its connections, by the source
(`Proof/net/ListenerOk.lean`'s header). Why it is true of Go, case by case: `notes/axiom-review/serve-any-listener.md`.

Another thread may close `l`: `Serve` then returns `Accept`'s error (#102 item 6, `Serve_sharedSpecOf`). An `Accept` error
that is temporary is logged and retried.

**Its soundness depends on two seals**, `Proof/net/ListenerServe.lean`'s and `Proof/net/ListenerOk.lean`'s, which the kernel
does not check: `etc/import-all-check.py` does (`etc/gates.sh`, CI). A proof that sees inside could accept from `l` beside
`Serve` (`notes/axiom-review/http-serve-close.md`).

A connection whose `Read` failed must keep failing until the server sets its read deadline again (`RdSt.failed`): the header parser drops a
`Read` error and reads on. etcd's `timeoutConn` with a read timeout meets that since the fork's 886590a69, which keeps the error
(`issues/etcd-peer-read-timeout-truncated-header.md`).

**Limit: it says nothing about a handler that reaches `(*response).EnableFullDuplex` or `(*response).SetReadDeadline`**, after which the server
may read on where a `Read` failed (`examples/stdlib/servelis/failedread_test.go`). Neither has a translation, model or spec, and
`etc/response-readfrom-check.py` fails if one appears.

**Limit: it says nothing about a handler that reaches `(*response).ReadFrom`** (go1.27.3 `server.go:609`: `io.Copy` to the
response writer, `http.ServeContent`). That method ignores a failed write of the header and can then send the body as the
response, on a listener that meets the contract (`connOptOk`, `Proof/net/ListenerOk.lean`; `examples/stdlib/servelis/readfrom_test.go`),
so the client would read a response the handler never made. No proof reaches it today: the method has no translation, model or
spec, and the specs of `io.Copy` exclude such a destination. Any future spec of it, or of `io.Copy` to a response writer, must
revisit the contract; `etc/response-readfrom-check.py` fails if one appears.

**Limit: it says nothing about a server with a nil `ErrorLog` in a program that gave the standard logger a writer that panics**
(`log.SetOutput`). The server then logs through `log.Printf`, for one when a handler panics, which `handlerOk` allows, and the writer's
panic ends the process. The old axiom had the same gap.

**None of these limits is a premise**: `handlerOkP` does not exclude the three methods, nor `httpSrvCfgOk` the logger. What keeps them out is
that no proof can run the calls. For the methods: they have no table entry, model or spec, and `etc/response-readfrom-check.py` fails if
one appears, or a claim about one of the functions it lists as reaching them (a list made by hand from Go's source). For the logger: `log.SetOutput` is not translated, and nothing gives a
proof the standard logger's memory; no check watches this one.

Stated over the literal record of the sealed predicates and the opaque body, so that it names each opaque it speaks of (pin
gate G-6). The postcondition says nothing of the error; in Go it is not nil. -/
axiom ServerServe_implOk [_root_.Perennial.net.http.Assumptions] (H : HttpNet GF) :
    ServerServe_implSpecP _root_.Perennial.net.http.Server.Serve.impl (httpPredsLit : HttpPreds GF) H
```

**New** `Proof/net/http/AxiomsCore.lean:278`

```lean
def ServerServe_implSpecP (impl : val) (Q : HttpPreds GF) (H : HttpNet GF) : Prop := ServerServe_specOfP impl Q H
```

**New** `Proof/net/http/Preds.lean:278`

```lean
/-- **`(*http.Server).Serve(l)`** (`serve`: its body), over `Q`: a server of a configuration as `httpSrvCfgOk` says, not
served yet, serves the listener `l` at `a` (`httpLisServeP`) with its handler, which it calls as `handlerOk` says, at most
`httpProcSlots` calls at once, each lent one of the copies of `Rs` and its goroutine's token; `Serve` returns an error if it
returns. The server is `Serve`'s for good: nobody calls its `Shutdown` or `Close`. -/
def ServerServe_specOfP (serve : val) (Q : HttpPreds GF) (H : HttpNet GF) : Prop :=
  ∀ (s : Loc) (sv : _root_.Perennial.net.http.Server) (l : GoInterface) (a : GoString) (Rs : IProp GF),
    ⊢ {{ s ↦ sv ∗ httpSrvCfgOk sv ∗ httpLisServeP (GF := GF) Q l a (H.proto a) ∗
          handlerOkP Q H a iprop(Rs ∗ threadTok) sv.Handler' ∗
          [∗list] _x ∈ List.replicate httpProcSlots (), Rs }}
        (App (App (Val serve) (Val #s)) (Val #l))
      {{ (err : GoInterface), RET #err; True }}
```

**New** `Proof/net/http/Preds.lean:90`

```lean
/-- **The right to serve the listener `l` at `a` by the HTTP protocol `P`, once**, whatever `l`'s type
(`Proof/net/ListenerOk.lean`: `lisServe`), or `l` a `*net.TCPListener` that others may close (#102's `netListenerServe`).
The second form is a case of the first: `netListenerServe_lisServe_net` (`Proof/net/ListenerTcpLinked.lean`) proves it, in a
linking module, so that the proofs that serve a TCP listener need not take that law. -/
def httpLisServeP (Q : HttpPreds GF) (l : GoInterface) (a : GoString) (P : Proto GF) : IProp GF :=
  iprop(⌜P.srvOk ∧ P.namesOnlyOk⌝ ∗ ∃ (_ : HasExt Net.netExt) (π : Net.NetProtoGS),
    Net.addrProto (Gg := hG.goose_globalGS) (π := π) a (Q.httpCliP P) (Q.httpSrvP P) ∗
    (lisServe l (netAccepted a (fun _ => Q.httpCliP P) (fun _ => Q.httpSrvP P)) ∨
      netListenerServe (hG := hG) l a))
```

**New** `Proof/net/http/Preds.lean:100`

```lean
/-- **A server's configuration that `ServerServe_implOk` is claimed of** (`&http.Server{...}`, not served yet): only
the handler, the four timeouts, the error log and the HTTP/2 settings may be set (etcd's `embed` sets these).

* `ErrorLog`: `nil`, or a logger that discards (`log.New(io.Discard, ...)`, etcd's): `log`'s `output` returns at once
  (go1.27.3 `log/log.go`, `isDiscard`). The server logs through it, and another logger's writer could panic.
* `HTTP2`: `nil`, or settings the server can read. It serves HTTP/2 only over TLS, or if `Protocols` asks for it.
* All else zero: no TLS, no hook (`ConnState`, `BaseContext`, `ConnContext`: Go calls them and panics if one returns
  `nil`), no `TLSNextProto`, and the unexported state of a server that was not used. -/
def httpSrvCfgOk (sv : _root_.Perennial.net.http.Server) : IProp GF :=
  iprop(⌜sv = { (zeroValDef : _root_.Perennial.net.http.Server) with
      Handler' := sv.Handler', ReadTimeout' := sv.ReadTimeout', ReadHeaderTimeout' := sv.ReadHeaderTimeout',
      WriteTimeout' := sv.WriteTimeout', IdleTimeout' := sv.IdleTimeout', ErrorLog' := sv.ErrorLog',
      HTTP2' := sv.HTTP2' }⌝ ∗
    (⌜sv.ErrorLog' = null⌝ ∨
      sync.atomic.ownBool (structFieldRef _root_.Perennial.log.Logger go!"isDiscard" sv.ErrorLog') (DFrac.own 1) true) ∗
    (⌜sv.HTTP2' = null⌝ ∨ ∃ (h2 : _root_.Perennial.net.http.HTTP2Config) (dq : DFrac), sv.HTTP2' ↦{dq} h2))
```

`http.Serve` is translated with its body; its old spec is a theorem (`Serve_sharedOk`, `Serve_ok`).

## 3. grpc

**Old** `Proof/google_golang_org/grpc/InvGrpcRun.lean:302`

```lean
/-- **The right to serve `gs` on `lis` at `a`, for the table `Svc`** (what `gs.Serve(lis)` takes): at
a valid address (`grpcServeTokAt`, which every server until 2026-12-01 makes: `grpcServeTok_at`), or at
a valid address or a wildcard with every address it takes serving `Svc` (`grpcServeTokOn`; D21,
quepaxa-plain plan §9 axiom 10). -/
def grpcServeTok (gs : Loc) (lis : GoInterface) (a : GoString) (Svc : GrpcSvc GF) : IProp GF :=
  iprop(grpcServeTokAt gs lis a Svc ∨ grpcServeTokOn gs lis a Svc)
```

**New** `Proof/google_golang_org/grpc/InvGrpcRun.lean:319`

```lean
/-- **The right to serve `gs` on `lis` at `a`, for the table `Svc`** (what `gs.Serve(lis)` takes): at
a valid address (`grpcServeTokAt`, which every server until 2026-12-01 makes: `grpcServeTok_at`), or at
a valid address or a wildcard with every address it takes serving `Svc` (`grpcServeTokOn`; D21,
quepaxa-plain plan §9 axiom 10); or on a listener of any type that meets the contract `lisServe` (`grpcServeTokLis`). -/
def grpcServeTok (gs : Loc) (lis : GoInterface) (a : GoString) (Svc : GrpcSvc GF) : IProp GF :=
  iprop(grpcServeTokAt gs lis a Svc ∨ grpcServeTokOn gs lis a Svc ∨ grpcServeTokLis gs lis a Svc)
```

**New** `Proof/google_golang_org/grpc/InvGrpcRun.lean:303`

```lean
/-- **The right to serve `gs` on any listener `lis` at `a`, for the table `Svc`** (the contract form of `grpcServeTok`; real
start-up, T2b, 2026-12-24): `lis` need not be a `*net.TCPListener`. `lisServe` (`Proof/net/ListenerOk.lean`, whose header
lists what `Serve` calls on it and on its connections, by the source) says that `Accept` gives connections dialed to an address
that `a` takes, by grpc's protocols for `Svc`, over the same ghost names as the address's fact; any thread may close it
(`lisClosable`). The rest is as in the other two forms: at a valid address (`grpcAddrAt`) under either size premise, or at a
valid address or a wildcard (`grpcLisAt`) with the replies bounded. -/
def grpcServeTokLis (gs : Loc) (lis : GoInterface) (a : GoString) (Svc : GrpcSvc GF) : IProp GF :=
  iprop(∃ (c : GrpcSrvCfg GF) (svcs : List GoString),
    grpcSrvNew gs c.ics c.sics svcs c.regs c.sregs ∗ ⌜grpcSrvNodup c⌝ ∗
    (∃ (_ : HasExt netExt) (π : NetProtoGS) (σ : NetSlotGS),
      lisServe lis (netAccepted (π := π) a (fun _ => grpcCliPI Svc) (fun _ => grpcSrvPI Svc)) ∗
      (((⌜grpcRepliesFit⌝ ∨ grpcRepliesBounded Svc) ∗
          grpcAddrAt (Gg := hG.goose_globalGS) (π := π) (σ := σ) a Svc) ∨
        (grpcRepliesBounded Svc ∗ grpcLisAt (Gg := hG.goose_globalGS) (π := π) (σ := σ) a Svc))) ∗
    grpcServes Svc c.ics c.sics c.regs c.sregs)
```

The axiom's statement is the same text. Its docstring:

```diff
diff --git a/Proof/google_golang_org/grpc/Server__Serve.lean b/Proof/google_golang_org/grpc/Server__Serve.lean
index 6ac10d87078..9a25fd73e07 100644
--- a/Proof/google_golang_org/grpc/Server__Serve.lean
+++ b/Proof/google_golang_org/grpc/Server__Serve.lean
@@ -64,7 +64,10 @@ a `*status.Error` (`rpcEvIs`); the model's file:line are in those definitions' d
 `notes/axiom-review/pinE-grpcerr.md`.
 (2026-12-23, #91) It takes the reflection and clock extensions: the translated body's operations on them have
 no step without them (`notes/specs-only/ledger.md`). Its spec asks for grpc's package initialization since the same
-day. -/
+day. (Real start-up, T2b, 2026-12-24, the contract form `grpcServeTokLis`: `lis` may be a listener of any type that meets
+`lisServe`. grpc uses it only as `Proof/net/ListenerOk.lean`'s header lists. An `Accept` error that is temporary is retried,
+another returned; a close by another thread makes `Accept` fail, and `Serve` return. Case by case:
+`notes/axiom-review/serve-any-listener.md`.) -/
 axiom grpc.Server.Serve.wp_proof [HasExt reflectExt] [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
     [_root_.Perennial.context.Assumptions] [_root_.Perennial.google_golang_org.grpc.Assumptions] : grpc.Server.Serve.spec (GF := GF) (hG := hG)
 
```

## 4. The contract

The header of `Proof/net/ListenerOk.lean` lists every use the two servers make of a listener and its connections, with the clause for each. Case by case, with what was tried: `notes/axiom-review/serve-any-listener.md`.

**New** `Proof/net/ListenerOk.lean:118`

```lean
/-- The method `m() bool` of the interface value `ii`, if its type has one, returns, needing nothing. -/
def boolMethodOk (ii : GoInterfaceOk) (m : GoString) : IProp GF :=
  iprop(⌜methodSet ii.ty !! m = none⌝ ∨
    □ ∀ Φ : val → IProp GF, ▷ (∀ b : Bool, Φ #b) -∗ WP (App (Val #(methods ii.ty m ii.v)) (Val #())) {{ Φ }})
```

**New** `Proof/net/ListenerOk.lean:127`

```lean
/-- **`e` is an error of a listener or a connection** (not `nil`): `Error()`, and `Timeout()` and `Temporary()` if its
type has them, return needing nothing; `fmt` formats it by its `Error()` (`fmtErrorOk`); comparing it with a pointer
error (`io.EOF`) does not panic (`io.ptrTyped`); and an `*net.OpError` can be read. -/
def netErrOk (e : GoInterface) : IProp GF :=
  iprop(∃ ii : GoInterfaceOk, ⌜e = GoInterface.ok ii ∧ io.ptrTyped e⌝ ∗ fmtErrorOk (GF := GF) e ∗
    boolMethodOk ii go!"Timeout" ∗ boolMethodOk ii go!"Temporary" ∗
    (⌜ii.ty = go.GoType.PointerType net.OpError.ty⌝ → ∃ (pe : Loc) (v : net.OpError), ⌜ii.v = #pe⌝ ∗ pe ↦□ v))
```

**New** `Proof/net/ListenerOk.lean:138`

```lean
/-- `nil`, or an error (`netErrOk`). -/
def netErrOrNil (e : GoInterface) : IProp GF := iprop(⌜e = interface.nil⌝ ∨ netErrOk e)
```

**New** `Proof/net/ListenerOk.lean:144`

```lean
/-- **`e` is an error of a connection's `Read`, `Write` or deadline method**, `io.EOF` aside (`connEOF`): an `*net.OpError`
holding one of net's own errors (`net.opErrOk`), as a `*net.TCPConn`'s is. No other type is allowed, since the servers do not
treat all errors alike: grpc takes an `http2.StreamError` that `Read` returns for its framer's, resets that stream and goes on
(the file header). What the error wraps can be walked: net/http gives a handler the error as it is (`(*body).Read`,
`(*response).Write`), and the handler may ask `errors.Is` or `errors.As` of it. -/
def connErrOk (e : GoInterface) : IProp GF :=
  iprop(netErrOk e ∗ ∃ (pe : Loc) (v : net.OpError), ⌜e = interface.mkOk (go.GoType.PointerType net.OpError.ty) #pe⌝ ∗
    pe ↦□ v ∗ net.opErrOk v)
```

**New** `Proof/net/ListenerOk.lean:156`

```lean
/-- `nil`, or an error of a connection (`connErrOk`). -/
def connErrOrNil (e : GoInterface) : IProp GF := iprop(⌜e = interface.nil⌝ ∨ connErrOk e)
```

**New** `Proof/net/ListenerOk.lean:162`

```lean
/-- `e` is the value of `io.EOF`. -/
def connEOF (e : GoInterface) : IProp GF := iprop(globalAddr io.EOF ↦□ e ∗ netErrOk e)
```

**New** `Proof/net/ListenerOk.lean:168`

```lean
/-- **`x` is an address** (a `net.Addr`, not `nil`): `String()` and `Network()` return, needing nothing, and `fmt`
formats it by its `String()` (it is no `error`, `Formatter`, and so on). -/
def netAddrOk (x : GoInterface) : IProp GF :=
  iprop(∃ ii : GoInterfaceOk, ⌜x = GoInterface.ok ii ∧ methodSet ii.ty !! go!"Format" = none ∧
      methodSet ii.ty !! go!"Error" = none ∧ methodSet ii.ty !! go!"String" = some noArgStringSig⌝ ∗
    fmt.stringMethodSpec (GF := GF) ii go!"String" ∗ fmt.stringMethodSpec (GF := GF) ii go!"Network")
```

**New** `Proof/net/ListenerOk.lean:180`

```lean
/-- **The state of a connection's reader**: it may return bytes (`live`); its last `Read` failed, when `SetReadDeadline` and
`SetDeadline` had been called `k` times (`failed k`); it ended, `Read` returned `io.EOF` (`ended`). -/
inductive RdSt where
  | live
  | failed (k : Nat)
  | ended
deriving DecidableEq, Inhabited
```

**New** `Proof/net/ListenerOk.lean:188`

```lean
/-- What `Read` returns (`connReadOk`), into the buffer `p` that held `xs`, from the reader's state `Rd st R`, called when the read
deadline had been set at least `k` times; `S j`: it has been set at least `j` times. -/
def connReadPost (S : Nat → IProp GF) (Rd : RdSt → List w8 → IProp GF) (k : Nat) (st : RdSt) (R : List w8) (p : GoSlice)
    (xs : List w8) (n : w64) (err : GoInterface) : IProp GF :=
  iprop(∃ (ys : List w8) (st' : RdSt), ⌜sint.Z n = ys.length ∧ ys.length ≤ xs.length⌝ ∗
    p ↦* (ys ++ xs.drop ys.length) ∗ Rd st' (R ++ ys) ∗
    (⌜err = interface.nil ∧ ys ≠ [] ∧ st ≠ .ended ∧ st' = .live⌝ ∗ (∀ j, ⌜st = .failed j⌝ → S (j + 1)) ∨
      ⌜ys = [] ∧ (st = .ended → st' = .ended) ∧ (st ≠ .ended → ∃ j, k ≤ j ∧ st' = .failed j)⌝ ∗ connErrOk err ∨
      ⌜ys = [] ∧ st' = .ended⌝ ∗ connEOF err))
```

**New** `Proof/net/ListenerOk.lean:198`

```lean
/-- **`Read` of a connection**, with the reader's state `Rd st R` (`R`: what was read): into a non-empty buffer, one of

* at least one byte and a `nil` error, if it had not ended; if the last `Read` failed, only once `SetReadDeadline` or `SetDeadline` was
  called since (`S (j + 1)`), which contradicts what the holder of the right `D` knows if it did not (`rdlLaws`);
* no byte and an error other than `io.EOF`: it has failed (or had ended);
* no byte and `io.EOF`: it has ended.

**`io.EOF` is final**: once ended no `Read` returns a byte. net/http takes `io.EOF` for the end of a request's body, and
would read what came after it as the next request (the file header). -/
def connReadOk (ii : GoInterfaceOk) (S : Nat → IProp GF) (Rd : RdSt → List w8 → IProp GF) : IProp GF :=
  iprop(□ ∀ (k : Nat) (st : RdSt) (R : List w8) (p : GoSlice) (xs : List w8),
    {{ ⌜0 < xs.length⌝ ∗ S k ∗ Rd st R ∗ p ↦* xs }}
      (App (Val #(methods ii.ty go!"Read" ii.v)) (Val #p))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err); connReadPost S Rd k st R p xs n err }})
```

**New** `Proof/net/ListenerOk.lean:217`

```lean
/-- **The count of a connection's calls of `SetReadDeadline` and `SetDeadline`**: `D k`, exclusive, the right to call them, called `k`
times; `S k`, persistent, called at least `k` times. So who holds `D` and has not called them since a `Read` failed knows that
no `Read` returns a byte. -/
def rdlLaws (D S : Nat → IProp GF) : IProp GF :=
  iprop(□ (∀ k, D k -∗ D k ∗ S k) ∗ □ (∀ k j, D k -∗ S j -∗ ⌜j ≤ k⌝) ∗ □ (∀ k, S k -∗ □ S k) ∗ □ S 0)
```

**New** `Proof/net/ListenerOk.lean:226`

```lean
/-- **`Write` of a connection** `cn`'s acceptor's end, by the protocol `Q`: some first bytes `w` of the buffer are written
(all of them if the error is `nil`). Needs that the whole stream meets the protocol, or that the end is closed. -/
def connWriteOk (ii : GoInterfaceOk) (cn : Nat) (Q : Proto GF) : IProp GF :=
  iprop(□ ∀ (W : List w8) (p : GoSlice) (dq : DFrac) (xs : List w8),
    {{ sendTok (Gg := hG.goose_globalGS) cn true Q W ∗ p ↦*{dq} xs ∗
        (□ Q cn (W ++ xs) ∨ endClosedLb (Gg := hG.goose_globalGS) cn true) }}
      (App (Val #(methods ii.ty go!"Write" ii.v)) (Val #p))
    {{ (n : w64) (err : GoInterface), RET (PairV #n #err);
        ∃ w : List w8, sendTok (Gg := hG.goose_globalGS) cn true Q (W ++ w) ∗ p ↦*{dq} xs ∗
          ⌜w <+: xs ∧ n = W64 w.length ∧ (err = interface.nil → w = xs)⌝ ∗ connErrOrNil err }})
```

**New** `Proof/net/ListenerOk.lean:241`

```lean
/-- The method `m() error` of `ii` returns `nil` or an error, needing nothing; `R` holds then. -/
def errMethodOk (ii : GoInterfaceOk) (m : GoString) (R : IProp GF) : IProp GF :=
  iprop(□ {{ (True : IProp GF) }} (App (Val #(methods ii.ty m ii.v)) (Val #()))
    {{ (err : GoInterface), RET #err; netErrOrNil err ∗ □ R }})
```

**New** `Proof/net/ListenerOk.lean:250`

```lean
/-- The method `m(t time.Time) error` of `ii` (`SetWriteDeadline`) returns `nil` or an error, needing nothing. -/
def deadlineMethodOk (ii : GoInterfaceOk) (m : GoString) : IProp GF :=
  iprop(□ ∀ tm : time.Time, {{ (True : IProp GF) }} (App (Val #(methods ii.ty m ii.v)) (Val #tm))
    {{ (err : GoInterface), RET #err; connErrOrNil err }})
```

**New** `Proof/net/ListenerOk.lean:259`

```lean
/-- The method `m(t time.Time) error` of `ii` that sets the read deadline (`SetReadDeadline`, `SetDeadline`) returns `nil` or an
error; it needs the right to call it (`rdlLaws`). -/
def rdlMethodOk (ii : GoInterfaceOk) (D : Nat → IProp GF) (m : GoString) : IProp GF :=
  iprop(□ ∀ (k : Nat) (tm : time.Time), {{ D k }} (App (Val #(methods ii.ty m ii.v)) (Val #tm))
    {{ (err : GoInterface), RET #err; D (k + 1) ∗ connErrOrNil err }})
```

**New** `Proof/net/ListenerOk.lean:269`

```lean
/-- The method `m() net.Addr` of `ii` returns an address, the same at every call. -/
def addrMethodOk (ii : GoInterfaceOk) (m : GoString) : IProp GF :=
  iprop(∃ x : GoInterface, netAddrOk x ∗
    □ {{ (True : IProp GF) }} (App (Val #(methods ii.ty m ii.v)) (Val #())) {{ RET #x; True }})
```

**New** `Proof/net/ListenerOk.lean:278`

```lean
/-- The optional methods of a connection that have no model here: `ii`'s type has no method `m`, or `ii`'s is the one of
the `*net.TCPConn` that is `cn`'s acceptor's end, promoted. -/
def connPromoted (ii : GoInterfaceOk) (cn : Nat) (m : GoString) : IProp GF :=
  iprop(⌜methodSet ii.ty !! m = none⌝ ∨
    ∃ (t : Loc) (a : GoString) (la ra : GoInterface), net.connAt (GF := GF) t cn true a la ra ∗
      □ ∀ (v : val) (Φ : val → IProp GF), ⌜v.isPanic = false⌝ -∗
        WP (App (Val #(methods (go.GoType.PointerType net.TCPConn.ty) m #t)) (Val v)) {{ Φ }} -∗
        WP (App (Val #(methods ii.ty m ii.v)) (Val v)) {{ Φ }})
```

**New** `Proof/net/ListenerOk.lean:291`

```lean
/-- **What a server finds by type assertion on a connection** (the file header).

**Limit: http's `(*response).ReadFrom`** (go1.27.3 `server.go:609`) ignores the error of the flush that writes the header, then
calls the connection's `ReadFrom`. If the header's `Write` fails and the `ReadFrom` succeeds, the client reads the body's bytes as
the response. A connection that meets this contract can do that, a plain `*net.TCPConn` too: its write deadline has passed when
the header is written, and another goroutine clears it before `ReadFrom` (`deadlineMethodOk`: any thread, any time); or a wrapper's
`Write` sets a past deadline and forwards, and its `ReadFrom` clears it (`examples/stdlib/servelis/readfrom_test.go`). So the
contract is not enough for a handler that reaches `(*response).ReadFrom` (`io.Copy` to its response writer, `http.ServeContent`):
a spec of that method, or of a copy to a response writer, must revisit it.

That `ReadFrom` comes with the `*net.TCPConn`'s `Write` excludes only a `Write` of the type's own that fails by itself. -/
def connOptOk (ii : GoInterfaceOk) (cn : Nat) : IProp GF :=
  iprop((⌜methodSet ii.ty !! go!"CloseWrite" = none⌝ ∨ errMethodOk ii go!"CloseWrite" iprop(True)) ∗
    connPromoted ii cn go!"ReadFrom" ∗ (⌜methodSet ii.ty !! go!"ReadFrom" = none⌝ ∨ connPromoted ii cn go!"Write") ∗
    connPromoted ii cn go!"WriteTo" ∗ connPromoted ii cn go!"SyscallConn" ∗
    ⌜methodSet ii.ty !! go!"ConnectionState" = none ∧ methodSet ii.ty !! go!"HandshakeContext" = none ∧
      methodSet ii.ty !! go!"ReadOnReady" = none ∧ methodSet ii.ty !! go!"PassServerTransport" = none ∧
      ii.ty ≠ go.GoType.PointerType crypto.tls.Conn.ty⌝)
```

**New** `Proof/net/ListenerOk.lean:313`

```lean
/-- **`LocalAddr()` and `RemoteAddr()` of the connection `cn`**: the network connection's own addresses (each a
`*net.TCPAddr`), the same at every call. Both servers hand them on: http gives a handler `RemoteAddr().String()`, which its
boundary says is ASCII, and grpc puts both in the handler's `peer.Peer`, which its boundary says are `*net.TCPAddr`s. -/
def connAddrsOk (ii : GoInterfaceOk) (cn : Nat) : IProp GF :=
  iprop(∃ (t : Loc) (a : GoString) (la ra : GoInterface), net.connAt (GF := GF) t cn true a la ra ∗
    netAddrOk la ∗ netAddrOk ra ∗
    □ {{ (True : IProp GF) }} (App (Val #(methods ii.ty go!"LocalAddr" ii.v)) (Val #())) {{ RET #la; True }} ∗
    □ {{ (True : IProp GF) }} (App (Val #(methods ii.ty go!"RemoteAddr" ii.v)) (Val #())) {{ RET #ra; True }})
```

**New** `Proof/net/ListenerOk.lean:325`

```lean
/-- What was read of the direction towards the acceptor was sent, by the protocol `P` (up to extension, a step later); the
same once it ended. -/
def connReadLaw (cn : Nat) (P : Proto GF) (Rd : RdSt → List w8 → IProp GF) : IProp GF :=
  iprop(□ ∀ e R, Rd e R -∗ Rd e R ∗ ▷ protoPrefix P cn R ∗ sentLb (Gg := hG.goose_globalGS) cn false R)
```

**New** `Proof/net/ListenerOk.lean:334`

```lean
/-- **The methods of `ii`, the acceptor's end of the connection `cn`** (persistent; the file header), its reader's state
`Rd` and its read deadline's count `D`, `S`. The dialer sends by `P`, the acceptor by `Q`. -/
def connMethodsOk (ii : GoInterfaceOk) (cn : Nat) (P Q : Proto GF) (D S : Nat → IProp GF) (Rd : RdSt → List w8 → IProp GF) :
    IProp GF :=
  iprop(rdlLaws D S ∗ connReadOk ii S Rd ∗ connReadLaw cn P Rd ∗ connWriteOk ii cn Q ∗
    errMethodOk ii go!"Close" (endClosedLb (Gg := hG.goose_globalGS) cn true) ∗
    rdlMethodOk ii D go!"SetDeadline" ∗ rdlMethodOk ii D go!"SetReadDeadline" ∗
    deadlineMethodOk ii go!"SetWriteDeadline" ∗
    connAddrsOk ii cn ∗ connOptOk ii cn)
```

**New** `Proof/net/ListenerOk.lean:348`

```lean
/-- **`c` is the acceptor's end of the connection `cn`, new**: nothing read, not ended (`Rd .live []`; a wrapper may have read ahead, its
buffer is then in `Rd`), nothing written, its fresh token, and the right to set its read deadline. -/
def netConnOk (c : GoInterface) (cn : Nat) (P Q : Proto GF) : IProp GF :=
  iprop(∃ (ii : GoInterfaceOk) (D S : Nat → IProp GF) (Rd : RdSt → List w8 → IProp GF), ⌜c = GoInterface.ok ii⌝ ∗
    connMethodsOk ii cn P Q D S Rd ∗ D 0 ∗ Rd .live [] ∗ sendTok (Gg := hG.goose_globalGS) cn true Q [] ∗
    connFresh (Gg := hG.goose_globalGS) cn true)
```

**New** `Proof/net/ListenerOk.lean:355`

```lean
/-- **What a listener at `la` accepts** (`la` an address or a wildcard): a connection dialed to an address `a` that `la`
takes, by `a`'s protocols: the dialer's `P a`, the acceptor's `Q a`. -/
def netAccepted (la : GoString) (P Q : GoString → Proto GF) (c : GoInterface) : IProp GF :=
  iprop(∃ (a : GoString) (cn : Nat), ⌜addrOk a = true ∧ lisAccepts la a⌝ ∗
    netConnAt (extGlobalGS netExt (G := hG.goose_globalGS)) cn a ∗ netConnOk c cn (P a) (Q a))
```

**New** `Proof/net/ListenerOk.lean:361`

```lean
/-- `netAccepted`, of a listener whose connections are `*net.TCPConn`s (the `*net.TCPListener`): what etcd's
`keepaliveListener` needs of the listener it wraps, whose `Accept` asserts the type. -/
def tcpAccepted (la : GoString) (P Q : GoString → Proto GF) (c : GoInterface) : IProp GF :=
  iprop(∃ (a : GoString) (cn : Nat) (t : Loc) (x y : GoInterface), ⌜addrOk a = true ∧ lisAccepts la a⌝ ∗
    ⌜c = interface.mkOk (go.GoType.PointerType net.TCPConn.ty) #t⌝ ∗ net.connAt (GF := GF) t cn true a x y ∗
    netConnOk c cn (P a) (Q a))
```

**New** `Proof/net/ListenerOk.lean:370`

```lean
/-- The methods of the listener `ii` that any thread may call at any time, and what a server asks of its type (the file
header). -/
def lisSharedOk (ii : GoInterfaceOk) : IProp GF :=
  iprop(errMethodOk ii go!"Close" iprop(True) ∗ addrMethodOk ii go!"Addr" ∗
    (□ ∀ Φ : val → IProp GF, Φ #true -∗
      WP (App (Val (GoInstruction (GoOp GoEquals net.Listener.ty)))
        (Val (PairV #(GoInterface.ok ii) #(GoInterface.ok ii)))) {{ Φ }}) ∗
    ⌜methodSet ii.ty !! go!"ServeConnFunc" = none ∧
      (methodSet ii.ty !! go!"SyscallConn" = none ∨ ii.ty = go.GoType.PointerType net.TCPListener.ty)⌝)
```

**New** `Proof/net/ListenerOk.lean:383`

```lean
/-- **`l` is a listener any thread may close**, at any time, any number of times (persistent). -/
def lisClosable (l : GoInterface) : IProp GF :=
  iprop(∃ ii : GoInterfaceOk, ⌜l = GoInterface.ok ii⌝ ∗ lisSharedOk ii)
```

**New** `Proof/net/ListenerOk.lean:390`

```lean
/-- `Accept` of the listener `ii`, one call at a time (`A`): a connection `c` with `C c`, or an error. -/
def lisAcceptOk (ii : GoInterfaceOk) (A : IProp GF) (C : GoInterface → IProp GF) : IProp GF :=
  iprop(□ {{ A }} (App (Val #(methods ii.ty go!"Accept" ii.v)) (Val #()))
    {{ (c : GoInterface) (err : GoInterface), RET (PairV #c #err);
        A ∗ ((⌜err = interface.nil⌝ ∗ C c) ∨ netErrOk err) }})
```

**New** `Proof/net/ListenerOk.lean:400`

```lean
/-- **The right to serve the listener `l`, once** (exclusive), whoever else may close it: what it accepts meets `C`
(`netAccepted la P Q` for a listener of the network).

Sealed, as `netListenerServe` is (`Proof/net/ListenerServe.lean` says why): a server's spec is claimed of a listener no
other thread accepts from, and whoever sees this body can build it with `A` the trivial `True`, keep the persistent
`lisAcceptOk` and accept beside the server. With the seal it comes only from an open TCP listener, whose exclusive state
is consumed (`netListenerOpenOn_lisServe`; its `A` is an exclusive token), and from the wrappers' constructors, which
consume the wrapped listener's. The files that may see the body: `etc/import-all.txt`. -/
@[no_expose] def lisServe (l : GoInterface) (C : GoInterface → IProp GF) : IProp GF :=
  iprop(∃ (ii : GoInterfaceOk) (A : IProp GF), ⌜l = GoInterface.ok ii⌝ ∗ lisSharedOk ii ∗ lisAcceptOk ii A C ∗ A)
```

## 5. Trusted code, configuration, gates

```diff
diff --git a/Code/net/http.toml b/Code/net/http.toml
index 3097d9cb3bd..f7f5f9c35cb 100644
--- a/Code/net/http.toml
+++ b/Code/net/http.toml
@@ -18,16 +18,20 @@
 translate = ["!*", "DefaultTransport", "defaultTransportDialContext", "Method*", "Status*",
   "Header.Set", "Header.Get", "NotFound", "HandlerFunc.ServeHTTP",
   "ErrUseLastResponse", "noBody.Close", "noBody.WriteTo", "MaxBytesReader", "maxBytesReader.Read", "maxBytesReader.Close",
-  "MaxBytesError.Error"]
+  "MaxBytesError.Error", "Serve"]
 # (etcd-grove#94 pinH, 2026-12-16, coordinator-E 7782600396) `context`, `crypto/tls`, `io` and `mime/multipart`
 # imported, so that `Request`'s struct type is translated (its fields `ctx`, `TLS`, `Body`/`GetBody` and
 # `MultipartForm` name them; until then axiomatized, "needs import ...", its points-to a `sorry`): the witnesses of
 # `NewRequest_implOk`/`WithContext_implOk` allocate and copy a request. Also translates the other types whose
 # reasons were only these imports (`Response`, `cancelTimerBody`, `maxBytesReader`, `transferReader`, ...).
+# (real start-up, T2a, 2026-12-24) `Serve` with its body (`(&Server{Handler: handler}).Serve(l)`), and
+# `Server.Serve` trusted in its place, so that a server with etcd's configuration (timeouts, `ErrorLog`,
+# `HTTP2`) is under the one axiom (`ServerServe_implOk`). `log` imported, so that `Server`'s struct type is
+# translated (its `ErrorLog`).
 # DefaultTransport allocates both net.Dialer and Transport. Transport embeds mutexes,
 # atomic.Value and connLRU, whose concrete type needs container/list.
 imports = ["!*", "container/list", "net", "sync", "sync/atomic", "net/textproto", "time", "net/url",
-  "context", "crypto/tls", "io", "mime/multipart"]
+  "context", "crypto/tls", "io", "mime/multipart", "log"]
 
 # translate the definitions of all type declarations goose supports
 translate_types = true
@@ -74,7 +78,7 @@ translate_types = true
 # theorem). What `Read` calls past the limit, `(*response).requestTooLarge` (`server.go:566-572`), stays trusted:
 # `response` cannot be translated, and the claim about it is the axiom `requestTooLarge_implOk`
 # (`notes/axiom-review/pinB-r1.md`). (`noBody.Read` above could now be translated too; not done here.)
-trusted = ["init.0", "init.1", "Error", "NewRequest", "NewServeMux", "Serve",
+trusted = ["init.0", "init.1", "Error", "NewRequest", "NewServeMux", "Server.Serve",
   "Transport.CloseIdleConnections", "ServeMux.Handle", "ServeMux.HandleFunc", "Request.Context",
   "Request.WithContext", "Client.Get", "Client.Do", "response.requestTooLarge", "Transport.RoundTrip",
   "ServeMux.ServeHTTP", "response.Write", "response.WriteHeader", "response.Header", "response.Flush",
diff --git a/TrustedCode/net/http.lean b/TrustedCode/net/http.lean
index 0f7fce8123b..1f54a516271 100644
--- a/TrustedCode/net/http.lean
+++ b/TrustedCode/net/http.lean
@@ -75,9 +75,9 @@ opaque NewRequest.impl [GooseExts] [GoGlobalContext] : val
 made about it is the trust-boundary axiom `NewServeMux_implOk`. -/
 opaque NewServeMux.impl [GooseExts] [GoGlobalContext] : val
 
-/-- `server.go` `func Serve(l net.Listener, handler Handler) error`: `(&Server{Handler: handler}).Serve(l)`. **An `opaque` body, not a model**: pinned by its `_unfold` field of the `Assumptions`; the claim
-made about it is the trust-boundary axiom `Serve_implOk`. -/
-opaque Serve.impl [GooseExts] [GoGlobalContext] : val
+/-- `server.go:3529` (go1.27.3) `func (s *Server) Serve(l net.Listener) error`: the accept loop, a goroutine for each connection. **An `opaque` body, not a model**: pinned by its `_unfold` field of the `Assumptions`; the claim
+made about it is the trust-boundary axiom `ServerServe_implOk`. (Until 2026-12-24 the pinned function was `http.Serve`, which is translated since.) -/
+opaque Server.Serve.impl [GooseExts] [GoGlobalContext] : val
 
 /-- `transport.go` `func (t *Transport) CloseIdleConnections()`: closes the idle connections under `t.idleMu`. **An `opaque` body, not a model**: pinned by its `_unfold` field of the `Assumptions`; the claim
 made about it is the trust-boundary axiom `CloseIdleConnections_implOk`. -/
```

The rest of `Code/net/http/*`, `GeneratedProof/net/http/*`, the `PkgTable`s and `Init` is what goose and `etc/gen-init.py` write from these lines.

```diff
diff --git a/etc/axiom-tok-allow.txt b/etc/axiom-tok-allow.txt
index acd52edfc11..0e27197cb80 100644
--- a/etc/axiom-tok-allow.txt
+++ b/etc/axiom-tok-allow.txt
@@ -31,6 +31,9 @@ entry Perennial.EtcdGrove.goose_adequacy_start 2:*:produced1/consumed0  the firs
 # `grpcRunOkMd`, a program-picked record), as `acceptRun`'s and `acceptRunConns`' did through the same
 # run contract; their two `trunc` lines retired with them, so the ratchet holds one line where it held two.
 trunc Perennial.EtcdGrove.grpc.Server.Serve.wp_proof
+# (real start-up, T2a, 2026-12-24) its walk reaches the listener contract (`lisServe`), whose addresses and errors lie past depth 14;
+# walked at depths 16, 18 and 20 it truncates nothing and has no finding
+trunc Perennial.EtcdGrove.http.ServerServe_implOk
 # (#81 D2, 2026-12-04) `NewServerHandler`'s post `grpcStatsHandlerOk h`, and `InitializeMetrics`' pre, which
 # reaches it through `srvStatsIs`: the walk stops at a universally quantified, program-picked context
 # description `cd` (`isContextDone`/`cd.PDone` in `grpcStatsHandlerOk`'s four triples), as `Server.Serve`'s;
diff --git a/etc/bounds-allow.txt b/etc/bounds-allow.txt
index 96405fc2b36..d8ffc4c4fc3 100644
--- a/etc/bounds-allow.txt
+++ b/etc/bounds-allow.txt
@@ -384,9 +384,10 @@ spec-receipt ^Spec/go_etcd_io/etcd/server/v3/lease/lessor__Attach\.lean$
 # owner: the store's `ReceiptBoundLe` ((C′))
 spec-receipt ^Spec/go_etcd_io/etcd/server/v3/storage/mvcc/store__restore\.lean$
 
-# (#94 pinH H0, 2026-12-16) `Serve_sharedSpecOfP`, the copy over the `HttpPreds` record of `Serve_sharedSpecOf` (Boundary.lean, the stock's one owner, counted in the baseline): the same triple, restated so that `Serve_implOk` names its sealed predicates; `Serve_sharedSpecOfP_lit` proves it equal by `rfl`.
+# (real start-up, T2a, 2026-12-24) `ServerServe_specOfP`, over the `HttpPreds` record: the same stock as `Serve_sharedSpecOf`'s (Boundary.lean, the stock's one owner, counted in the baseline), which `Serve_sharedOk` passes on. Until then `Serve_sharedSpecOfP`.
 stock ^Proof/net/http/Boundary\.lean$ decl=^Serve_sharedSpecOf$  # (#102 item 6, 2026-12-24) `Serve_specOf`'s triple for a listener another thread may close: the same stock, `Serve_specOf`'s proof (`Serve_specOf_of_shared`) passes it on
-stock ^Proof/net/http/Preds\.lean$ decl=^Serve_sharedSpecOfP$
+stock ^Proof/net/http/Preds\.lean$ decl=^ServerServe_specOfP$
+stock ^Proof/net/http/AxiomsCore\.lean$ decl=^ServerServe_ok$  # the same triple of the method's table entry, proved from the axiom
 
 # The two Snapshot pool constructors allocate a level-1 reader pool for
 # a fixed backend. Each slot consumes one rdTok and one bOpen. Both
diff --git a/etc/gates.sh b/etc/gates.sh
index d537725754c..d60929f1db0 100755
--- a/etc/gates.sh
+++ b/etc/gates.sh
@@ -201,6 +201,10 @@ else
 fi
 # its selftests (etc/pin-tests/: the rows G-1/G-2 clear, and the negative cases that stay flagged)
 "${cap[@]}" python3 etc/pin-check.py --selftest > "$tmp/pins.log" 2>&1 && echo "pin selftest: $(tail -1 "$tmp/pins.log" | sed 's/^pin-check: selftest: //')" || { echo "pin selftest: FAILED"; grep "FAIL\|error\|exited" "$tmp/pins.log" | head -20; fail=1; }
+# 3d. nothing says what (*http.response).ReadFrom, EnableFullDuplex and SetReadDeadline do: the listener contract does not
+# cover a handler that reaches them (Proof/net/ListenerOk.lean). A walk over the elaborated entries, axioms and classes of every
+# environment, with its self-tests; reads the .lake/tcb.json above (its axioms must all be walked)
+"${pcap[@]}" python3 etc/response-readfrom-check.py || fail=1
 # its selftests, and the real axioms they name (`real-pass`) in the run above
 "${cap[@]}" python3 etc/axiom-tok-check.py --selftest --reuse-raw "$tmp/atok.jsonl" > "$tmp/atoks.log" 2>&1 || { echo "axiom-tok selftest: FAILED"; grep "FAIL\|error" "$tmp/atoks.log" | head -20; fail=1; }
 # the polarity walk of the axiom reviews (etc/polwalk.py): its self-test only (seconds), on toy axioms; the walk itself is run
diff --git a/etc/import-all-check.py b/etc/import-all-check.py
index 8a8e0400f7a..541ae5372ee 100755
--- a/etc/import-all-check.py
+++ b/etc/import-all-check.py
@@ -6,7 +6,7 @@ A sealed definition (`@[no_expose]`) and a `private` law are visible to any modu
 their file with `import all`; `etc/api-check.py` forbids that outside a package but not inside it.
 Some sealed facts are part of the trust base: the backend's pending flags (`rbSide`, sealed in
 `InvBackend.lean`; `rbSide_idle`, private to `TrackedLemmas.lean`) are cleared only by `Unlock`'s
-proof, which the trusted readers of the tracked buckets rely on; `http.Serve_implOk` is true of Go only
+proof, which the trusted readers of the tracked buckets rely on; `http.ServerServe_implOk` is true of Go only
 of a listener nobody else accepts from, which `Proof/net/ListenerServe.lean`'s seal gives. So this script
 is trusted, for those axioms. It pins who may see inside each such module. It cannot check that the
 allowed importers export no law that gives the sealed facts away (a public theorem of `TrackedLemmas`,
diff --git a/etc/import-all.txt b/etc/import-all.txt
index 493ff595fb5..3ae4f7e83a4 100644
--- a/etc/import-all.txt
+++ b/etc/import-all.txt
@@ -139,15 +139,18 @@ allow Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRestart Proof.go_etcd_io.etc
 allow Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRestart Proof.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__HardStop
 
 # (#102 item 6, 2026-12-24; coordinator-E 8024460968) the right to serve a listener and the right to close it, sealed:
-# `http.Serve_implOk` is true of Go only if no other thread accepts from the served listener, and whoever sees the bodies
-# can build `netListenerServe` over an invariant of its own and accept through it. The two allowed files: `Close` and the
-# exclusivity of the right to serve; the axiom's witness, which reads the listener's Go value.
+# `http.ServerServe_implOk` is true of Go only if no other thread accepts from the served listener, and whoever sees the bodies
+# can build `netListenerServe` over an invariant of its own and accept through it. The allowed file: `Close` and the
+# exclusivity of the right to serve.
 sealed Proof.net.ListenerServe
 allow Proof.net.ListenerServe Proof.net.ListenerServeClose
-allow Proof.net.ListenerServe Proof.net.http.WitSrv
-# an `import all` of one of these two reaches the sealed bodies through it: nobody may
+# (2026-12-24) the law that turns the right to serve into `lisServe`, which is sealed too: it consumes the right, and its
+# `Accept` is by who holds it. The lemma that builds `lisServe` from a caller's updates is private to the file.
+allow Proof.net.ListenerServe Proof.net.ListenerTcpLinked
+# an `import all` of one of these reaches the sealed bodies through it: nobody may
 sealed Proof.net.ListenerServeClose
 sealed Proof.net.http.WitSrv
+sealed Proof.net.ListenerTcpLinked
 
 # (real start-up, 2026-12-24) the right to serve a listener value (`lisServe`, for any `net.Listener`), sealed for the same
 # reason. The allowed files each build it by consuming a listener's: the TCP listener's law, and the constructors of
```

`etc/response-readfrom-check.py` is new and only makes the gates stricter. It walks elaborated constants (`etc/ReadFromCheck.lean`), in every environment the results use, Perennial's included. It fails on:

* a table entry of `*http.response`'s `ReadFrom`, `EnableFullDuplex`, `SetReadDeadline`, `SetDeadline` or `Hijack`; of a function or method that passes its response writer to them (`ServeContent`, `FileServer`,
  `ResponseController`, `ReverseProxy`, `(*bufio.Writer).ReadFrom`, ...); or of a name or type it cannot tell;
* a claim about one of these, about `io.Copy` and its like, or about an unknown method of an unknown type: in an axiom, an `opaque`, a class's field or a declaration with a `sorry`, however it is spelled.

What a statement only asks of its user (the contract's own clauses) is no claim. Twelve findings are allowed, each by its exact declaration with a reason in the script; a stale one fails. The fourth review's 25 probes, of
which the old text search missed 23, are among its 77 self-tests, and all are caught. **Not covered:** an axiom on a function that is not in its list, which is made by hand from go1.27.3, and whose Go body reaches `ReadFrom`; what an
`opaque` predicate means; a premise of a theorem; a negated claim; a `sorry` no result depends on.

## 6. Trust rows

The full build passes. `etc/gates.sh` fails at the trust rows only: `tcb`, 38 collections and `pin`. **74 axioms change fingerprint**, and:

```
tcb: NEW in the trust base: axiom http.ServerServe_implOk
tcb: NEW in the trust base: opaque Perennial.net.http.Server.Serve.impl
tcb: gone from the trust base (update etc/tcb-baseline.txt): axiom http.Serve_implOk
tcb: gone from the trust base (update etc/tcb-baseline.txt): opaque Perennial.net.http.Serve.impl
```

By cause (for each axiom, the definitions it reaches were compared by hash with lean's): "net extension" is D27 alone, "net/http generated" the class and types of the translation (part 5), "grpcServeTok" the new form with
the contract. The 75 rows that D27 moves by itself are in `rows-extension.txt` (measured before parts 2 and 3).

**40: net extension + net/http generated**

```
EtcdServer.leaseTimeToLive.implOk 193657149625632810 4262022435015732805
EtcdServer.leaseTimeToLive.implOk_peerProto 12843284939884407678 16714889001306404017
EtcdServer.monitorClusterVersions.implOk 6337268026997700240 13749473765267396275
EtcdServer.monitorStorageVersion.implOk 474350377116055540 17347156434567291127
Perennial.net.http.ReadResponse.wp_proof_resp 1745771760898444178 7765073655993183827
Perennial.net.http.Serve.wp_proof 15945586030356890147 9305869888729412798
Perennial.net.http.ServeMux.ServeHTTP.wp_proof 413614338830422995 2075879725779048490
bootstrap.wp_proofOne 6815657082660583030 17134858073571366177
bootstrap.wp_proofRestart 10609099238804917318 5259617946159466993
bootstrap.wp_proofUnserved 13224778851197382811 1853505080449573156
bootstrap.wp_proof_dist 5055480188505615090 15497973840294388829
http.ClientGet_implOk 5814865844614668936 4360998116850518319
http.CloseIdleConnections_implOk 16665761717057829270 5796567688033034079
http.Error_implOk 6538480867197856083 9510131459320220846
http.Flush_implOk 2652189255432775493 15689896427828628016
http.HandleFunc_implOk 8747592970925101503 15308040491966920066
http.Handle_implOk 11107775038705978089 2801261431588413284
http.NewRequest_implOk 6007277827789028351 12790544300792159778
http.NewServeMux_implOk 8545020425269532568 9881699733471850521
http.ReqBodyClose_implOk 1319272778470756329 10436050357426531272
http.ReqContext_implOk 14380580897089304657 11315952730416005108
http.RespCloseAny_implOk 8380185000277107222 12316951681246459455
http.RespClose_implOk 11140614294490959366 8468329834813410787
http.RespHeader_implOk 9510834049192111688 12719633493760184981
http.WithContext_implOk 16070133181882472722 15361720209297922195
http.bodyRead_implOk 1667472536216908274 4457632336495448047
http.bodyStreamRead_implOk 7958119029836722060 11104706173254223285
http.mux_handlerOk_okP 367418803936108946 8264292722571988759
http.requestTooLarge_implOk 1555857578431230772 17080348438421117861
http.respRead_implOk 13117594921806382141 18071304320050691580
http.respWriteHeader_implOk 10693027761194224699 4695348344199826606
http.respWrite_implOk 1928188100908996117 17373763426912546644
leasehttp.ClientDo.implOk 13607510879857225727 12127931369540759692
otelgrpc.NewServerHandler.implOk 2851230818501681631 16698529395678797462
probing.NewHandler.implOk 18347810541444183883 18080739221942049716
rafthttp.addPeerToProber.implOk 7752045336628765954 17258960719636524469
storage.NewBackendQuota.wp_proof 11561677301911437554 1582470010711331225
storagefeature.defaultFeatureSupportChecker.CheckClient.implOk 17001767069825181003 9351398834262907490
transport.NewTimeoutTransport.implOk 11137816158578094010 3028626707876975371
v3rpc.logUnaryRequestStats.implOk 17864356087311125203 3574101619837812252
```

**33: net extension**

```
AlarmMember.String.implOk 15783529964891505652 2626714724773220693
Perennial.encoding.gob.Decoder.Decode.implOk 3711808155742290124 12374564063270203062
Perennial.encoding.gob.Encoder.EncodeW.implOk 4686629985992730027 4987504803434092525
Perennial.encoding.gob.NewDecoder.implOk 8880311021165707057 14692439066240704339
Perennial.encoding.gob.NewEncoder.implOk 15045627609289315735 4394536726598896789
Perennial.raxos.msg.pbDecideRequestT_reqReg 8581558407322868207 14448548778545743342
Perennial.raxos.msg.pbDecideResponseT_repReg 273211727280347317 11829547749890921660
Perennial.raxos.msg.pbDecisionsT_reqReg 8287145538462714934 17198538883238042771
Perennial.raxos.msg.pbEmptyT_repReg 13579597550538414580 14425771422364149117
Perennial.raxos.msg.pbProposerMessageT_reqReg 19186446322707045 12892169679775631936
Perennial.raxos.msg.pbRecorderResponseT_repReg 15859401411486753477 9893201328595337780
RangeRequest.String.implOk 5980989481163292013 15851233908379103824
auth.authStore.AuthInfoFromTLS.implOk 15075413939308232766 16044042091065209299
auth.newTokenProviderJWT.implOk 6500512556382501624 9757117865524670153
auth.redactToken.implOk 9062254670330076454 3244262790801269819
bridge.New.wp_proof 6414443737178495962 9179221576152583703
bridge.bridge.Blackhole.wp_proof 6369047951511818993 6698310197501567384
bridge.bridge.DropConnections.wp_proof 10451674513830827831 507366509571397894
bridge.bridge.Unblackhole.wp_proof 1835071583338544369 4159853068813782196
grpc.ClientConn.Invoke.wp_proof 17541209895740511848 2186926864791407425
grpc.ClientConn.NewStream.wp_proof 6539289316462539267 10082655733120938858
grpc.WithKeepaliveParams.wp_proof 1286529530176857351 15986431012191971910
grpc_prometheus.NewServerMetrics.implOk 3888119514242489233 12001636483339834480
grpc_prometheus.ServerMetrics.InitializeMetrics.implOk 7777361375706003256 5886879728005307557
grpc_prometheus.ServerMetrics.StreamServerInterceptor.implOk 3997625729784311470 5643901338254787699
grpc_prometheus.ServerMetrics.UnaryServerInterceptor.implOk 7063795926596824752 6939959275135712005
membership.RaftCluster.String.implOk 16626511724129195254 16095339700375857931
netutil.normalizeHost.implOk 10665481125517251591 10941535379494429474
pbTxnRequestT_reg 13840729192601575774 9009458141272177827
streamKeyFromCtx.implOk 1132776832556162526 7325325370745527859
txn.WarnOfExpensiveRequest.implOk 8761204170492549589 941490984016656776
txn.WarnOfFailedRequest.implOk 15490797020344157899 8339689896087765646
txnRequestStringer.String.implOk 9699837675424183392 872913073016958401
```

**1: net extension + grpcServeTok**

```
grpc.Server.Serve.wp_proof 6778123118267202949 175432495061961514
```

**Signs** (`etc/polwalk.py grpcServeTok lisServe connMethodsOk httpSrvCfgOk rdlLaws`, all 324 axioms): two axioms reach them, `grpc.Server.Serve.wp_proof` and `http.ServerServe_implOk`, at `-` only (received, never
claimed); none inside an invariant.

## 7. Pin findings

```
unpinned grpc.Server.Serve.wp_proof *net.TCPConn.ReadFrom
unpinned grpc.Server.Serve.wp_proof *net.TCPConn.SyscallConn
unpinned grpc.Server.Serve.wp_proof *net.TCPConn.WriteTo
unpinned http.ServerServe_implOk *net.TCPConn.ReadFrom
unpinned http.ServerServe_implOk *net.TCPConn.SyscallConn
unpinned http.ServerServe_implOk *net.TCPConn.WriteTo
```

The contract lets a connection promote the `*net.TCPConn`'s own `ReadFrom`, `WriteTo` and `SyscallConn` (`connPromoted`), so the axioms' statements name those three table entries, and no class pins them: the net model does not
translate them. The contract says of them only that the wrapper's method is the TCP connection's. Proposed: these lines in `etc/pin-baseline.txt`, with that reason; the reviewers' decision.

## 8. The attacks

| # | what the connection does | what the server does | state |
|---|---|---|---|
| 1 | `Read` returns `0, io.EOF` inside a body, then bytes | http parses the rest as a request nobody sent | excluded: `io.EOF` is final |
| 2 | `Read` returns an `http2.StreamError` | grpc resets the stream and goes on: one `Invoke`, two runs | excluded: `connErrOk` |
| 3 | the header's `Write` fails, then `ReadFrom` succeeds | the client reads the body as the response | **a stated limit** |
| 4 | has a `PassServerTransport` that panics | grpc panics | excluded: absent |
| 5 | `Read` times out inside the header, and the next one succeeds with no deadline set by the server | http takes a cut line for a whole one: a request nobody sent | excluded: `RdSt.failed` |
| 6 | on a plain `*net.TCPConn`: the read of a chunked body's trailer times out in full-duplex mode | the server sets a new deadline and reads the connection on | **a stated limit** |

Tests in `examples/stdlib/servelis/` (1 to 3, 5, 6); 4 needs a type inside grpc's module (the test is on `p2-su-serve-review`).

**What to attack.** Is there another place where net/http or grpc swallows a `Read` or `Write` error and goes on, with a deadline set in between? Is a call of `SetReadDeadline` by the server, between a failed `Read` and the
next, possible inside a request (`abortPendingRead`, `startBackgroundRead`, `(*conn).serve`'s idle and header deadlines)? Can a handler reach either limit through a method that has a spec here? Does D27 exclude something a Linux socket does?

## 9. Not proved, or known by reading only

* That the two servers use a listener and a connection only as the contract's header lists: by reading. The Go tests cover the cases found, not the absence of others.
* That Go's runtime behaves as D27 says: by reading its source, and the tests.
* The witness of `ServerServe_implOk` returns an error at once: it shows that the statement has a model, nothing about serving. grpc's axiom has none, as before.
* The seals of `lisServe` and `netListenerServe`: `etc/import-all-check.py`, not Lean.
* The client port's HTTP side (`serve.go:207`): `cmux.HTTP1.spec` has no proof, and says nothing of a client that speaks HTTP/1. An address shared by HTTP/1 and gRPC clients has no protocol here.
* The http axiom's four limits (`ReadFrom`, `EnableFullDuplex`, `SetReadDeadline`, a nil `ErrorLog`) are not premises. The first three are kept out by missing specs and the guard; the fourth by
  missing specs alone.
* `ErrorLog` nil: a program that gives the standard logger a panicking writer (`log.SetOutput`) makes `Serve` panic. The old axiom had the same gap.
* No law yet gives `httpSrvCfgOk`'s `isDiscard` for `log.New(io.Discard, "", 0)`, which `embed` uses.
* `srv.Shutdown` and `srv.Close`, which `embed` calls when it stops: no proof.
