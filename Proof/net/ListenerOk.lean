/-
**The contract of a listening `net.Listener` value and of the connections it accepts** (real start-up,
2026-12-24, `notes/real-startup-plan.md`, piece E). `embed` serves on wrapped listeners: cmux over a timeout
listener over a keep-alive listener over the `*net.TCPListener`, and so on. The specs of the two servers
(`(*http.Server).Serve`, `(*grpc.Server).Serve`) can be stated over what they need of the value, whatever its
type; this file is that statement. No type is named in a premise: a type is asked how it behaves.

* `lisServe l C` (exclusive): the right to serve the listener `l`, once: `Accept`, one call at a time, returns
  an error (`netErrOk`) or a connection `c` with `C c`. It gives `lisClosable l`.
* `lisClosable l` (persistent): any thread may call `l.Close()`, at any time and any number of times, also while
  another serves `l`; and `l.Addr()`; and compare `l` (use it as a map key).
* `netAccepted la P Q` (the `C` of a listener at `la`): `c` is the acceptor's end of a connection `cn` dialed to
  an address `a` that `la` takes, on which the dialer sends by the protocol `P a` and the acceptor by `Q a`;
  nothing read, nothing written, its fresh token.
* `tcpAccepted la P Q`: the same, `c` a `*net.TCPConn` (the `*net.TCPListener`'s, `Proof/net/ListenerTcpLinked.lean`).
* `netConnOk c cn P Q`: that end as a `net.Conn` value: `connMethodsOk`, the methods (persistent), with the reader's state
  `Rd .live []`, the writer's `sendTok` and the right to set the read deadline.
* `netErrOk e` (persistent): `e` is an error the methods above return.

**What the servers call, and where it is here.** Read from go1.27.3 `net/http/server.go`, and from
`models/grpc/{server,model_transport,model_wire}.go` (grpc's server transport as this repository translates it).

Listener:
* `Accept()`: `lisServe`. http and grpc call it from one goroutine. (More than 2^20 - 1 goroutines in `Accept` of
  one listener panic, go1.27.3 `internal/poll/fd_mutex.go:156-159`, which the net extension does not model. So the
  right to serve is exclusive, as in `Proof/net/ListenerServe.lean` of #102, `netListenerServe`.)
* `Close()`: `lisClosable`. http closes it when `Serve` returns and in `Shutdown`, grpc in `Stop`; the program may
  close it too.
* `Addr()` and its `String()` (logs), `Network()`: `lisClosable`, `netAddrOk`.
* `l.(http2ExternalServerConfig)` (http): fails, since the type has no method `ServeConnFunc` (`lisClosable`).
* `lis.(syscall.Conn)` (grpc: `channelz.GetSocketOption(lis)`, v1.84.0 `server.go:933`, called whether or not channelz is
  on; it then calls `Control` on what `SyscallConn` returned): the type has no method `SyscallConn`, or is
  `*net.TCPListener` (`lisClosable`). A wrapper whose own `SyscallConn` returns `nil, nil` makes the real `Serve` panic.
* `s.lis[ls] = true`, `delete(s.lis, ls)` (grpc; http's map is keyed by a pointer): the comparison of `l` with
  itself does not panic (`lisClosable`).
* `Accept`'s error: `err.(net.Error)` and `Temporary()` (http), `err.(interface{ Temporary() bool })` (grpc), `%v`:
  `netErrOk`.

Connection:
* `Read(p)`, `p` not empty, one call at a time, also http's one-byte background read: `connReadOk`. A call returns bytes
  with a `nil` error, or no byte with an error. A wrapper that replays what it read ahead (cmux's
  `bufferedReader`, which returns the recorded error beside the replayed bytes) needs this exclusive form.
  `io.EOF` is final: http's `(*body).readLocked` (`transfer.go`) takes it for the end of a body, `(*body).Close` then finds
  nothing left to drain, and the connection is read on as the next request.
  `ri.(io.Reader)` contracts (`bufio.NewReader`): `connReadOk_readerOk`.
* `Write(p)`, one call at a time: `connWriteOk`. After a `Close` returned (`endClosedLb`), it needs no protocol fact.
* `Close()`: any thread, any number of times.
* `SetWriteDeadline`: any thread, at any time.
* `SetReadDeadline`, `SetDeadline`: only the server (the right `D` of `rdlLaws`, exclusive), also while another of its goroutines is blocked in
  `Read` (http's `abortPendingRead`): `rdlMethodOk`. They are what lets a `Read` succeed after one failed.
* `LocalAddr()`, `RemoteAddr()`, their `String()`, `Network()`: `connAddrsOk`, the network connection's own addresses.
* An error of `Read`, `Write` or a deadline method is an `*net.OpError` of net's own (`connErrOk`), or `io.EOF` (`connEOF`,
  `Read` only): what a `*net.TCPConn` returns. The servers go on after an error of another type, or tell it apart:
  * grpc's `HandleStreams` (`http2_server.go:656-673`): `err.(http2.StreamError)` resets the stream and goes on, so a retry
    runs a handler twice. Any other error closes the transport: a `*http2.StreamError`, one wrapped by `%w` (an assertion,
    not `errors.As`), an `http2.ConnectionError`. The preface and the first frame: every error closes.
  * http's `(*conn).serve`: `isCommonNetReadError` (`io.EOF`, a `Timeout()`, an `*net.OpError` whose `Op` is `"read"`): no reply;
    another error is answered by a 400, and one of http's own unexported types by its status and text.
  * http's `backgroundRead`: a `Timeout()` after `abortPendingRead` is ignored; the other errors cancel the request's context.
  * http gives a handler the error of a read of the body and of a write as it is, and the handler may ask
    `errors.Is`/`errors.As` of it.
* **A `Read` that failed keeps failing until the server calls `SetReadDeadline` or `SetDeadline`** (`RdSt.failed`), as a
  `*net.TCPConn`'s does: an expired deadline stays expired until it is set again, and no byte follows another error.
  http relies on it. Its header parser drops a `Read` error and reads on: `bufio.(*Reader).ReadLine` returns the part of a line it has
  with a `nil` error, and `textproto` drops the errors of its `Peek`s and of `skipSpace` (`net/textproto/reader.go`). If the next
  `Read` succeeded, the rest of the cut line would be the next line (`\r\n`, the end of the header), and the handler would get a request
  nobody sent. As it fails, the parser returns the error: it cannot end a header without reading a `\n`.
  A type that sets a new read deadline of its own before each `Read` does not meet this unless it keeps the error of a failed `Read`, as
  etcd's `timeoutConn` does since the fork's 886590a69.
  http calls the two methods between requests; before it reads a request's header and body; and inside a request, in
  `startBackgroundRead` (`server.go:741`, on the goroutine that read the body to its end, or before the handler if there is no body).
  After an error it calls them only in `abortPendingRead` (the background read's one byte is kept) and before it reads the next
  request, when what it read before is whole: a body whose read failed ends the connection (`(*body).didEarlyClose`, `cw.writeHeader`).
  `startBackgroundRead` runs only once the body has ended, and an `io.EOF` of the connection is final, so no failed `Read` precedes it.
  **Limit:** not in full-duplex mode (`(*response).EnableFullDuplex`), where the failed read of a chunked body's trailer leaves
  `didEarlyClose` false and the connection is read on; and a handler that calls `(*response).SetReadDeadline` is not the server.
  Neither method has a spec, and `etc/response-readfrom-check.py` refuses one.
* After an error of `Write` later ones may succeed: http's `bufio.Writer` and grpc's `bufWriter` keep the first error and
  write no more, and http does not reuse the connection (`checkConnErrorWriter`). **The exception is `ReadFrom`, and this
  contract does not exclude it** (`connOptOk`'s limit).
* The errors of `Close` and of the deadline methods: both servers ignore them.
* Optional methods, by type assertion (`connOptOk`): `closeWriter` (`CloseWrite() error`, http): absent, or it
  returns and may be called at any time; `io.ReaderFrom` (http's `response.ReadFrom`), `io.WriterTo` (`io.Copy`),
  `syscall.Conn` (grpc's socket options): absent, or the `*net.TCPConn`'s own, promoted (they have no model here,
  so nothing more can be said of them). With `ReadFrom`, `Write` is the `*net.TCPConn`'s too (`connOptOk` says what that does
  and does not exclude). cmux's `*MuxConn` and etcd's `timeoutConn` have none of the four;
  etcd's `*keepAliveConn` has all.
* `connectionStater`, `handshakeContexter`, `*tls.Conn` (http): the assertions fail: not a TLS connection.
* `ReadOnReady` (grpc's `readyreader.Reader`, v1.84.0 `internal/transport/http_util.go:432`, by default; the interface is
  internal, but any type can have the method): absent. grpc then reads a `*net.TCPConn` through its `SyscallConn`, any other
  type by `Read`.
* `PassServerTransport` (grpc, v1.84.0 `server.go:1014`): absent. grpc hands the server transport to a raw connection that has
  it, before it handles streams. Only a type inside grpc can name its parameter's type.
-/
module

public import Proof.net.InvNet
public import Perennial.Proof.io.Reader
public import Spec.fmt.ErrorOk
public import Code.crypto.tls

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [π : NetProtoGS]

/-! ### Errors and addresses -/

/-- The method `m() bool` of the interface value `ii`, if its type has one, returns, needing nothing. -/
def boolMethodOk (ii : GoInterfaceOk) (m : GoString) : IProp GF :=
  iprop(⌜methodSet ii.ty !! m = none⌝ ∨
    □ ∀ Φ : val → IProp GF, ▷ (∀ b : Bool, Φ #b) -∗ WP (App (Val #(methods ii.ty m ii.v)) (Val #())) {{ Φ }})

instance boolMethodOk_persistent (ii : GoInterfaceOk) (m : GoString) :
    Persistent (boolMethodOk (GF := GF) ii m) := by
  unfold boolMethodOk; infer_instance

/-- **`e` is an error of a listener or a connection** (not `nil`): `Error()`, and `Timeout()` and `Temporary()` if its
type has them, return needing nothing; `fmt` formats it by its `Error()` (`fmtErrorOk`); comparing it with a pointer
error (`io.EOF`) does not panic (`io.ptrTyped`); and an `*net.OpError` can be read. -/
def netErrOk (e : GoInterface) : IProp GF :=
  iprop(∃ ii : GoInterfaceOk, ⌜e = GoInterface.ok ii ∧ io.ptrTyped e⌝ ∗ fmtErrorOk (GF := GF) e ∗
    boolMethodOk ii go!"Timeout" ∗ boolMethodOk ii go!"Temporary" ∗
    (⌜ii.ty = go.GoType.PointerType net.OpError.ty⌝ → ∃ (pe : Loc) (v : net.OpError), ⌜ii.v = #pe⌝ ∗ pe ↦□ v))

instance netErrOk_persistent (e : GoInterface) : Persistent (netErrOk (GF := GF) e) := by
  unfold netErrOk; infer_instance

/-- `nil`, or an error (`netErrOk`). -/
def netErrOrNil (e : GoInterface) : IProp GF := iprop(⌜e = interface.nil⌝ ∨ netErrOk e)

instance netErrOrNil_persistent (e : GoInterface) : Persistent (netErrOrNil (GF := GF) e) := by
  unfold netErrOrNil; infer_instance

/-- **`e` is an error of a connection's `Read`, `Write` or deadline method**, `io.EOF` aside (`connEOF`): an `*net.OpError`
holding one of net's own errors (`net.opErrOk`), as a `*net.TCPConn`'s is. No other type is allowed, since the servers do not
treat all errors alike: grpc takes an `http2.StreamError` that `Read` returns for its framer's, resets that stream and goes on
(the file header). What the error wraps can be walked: net/http gives a handler the error as it is (`(*body).Read`,
`(*response).Write`), and the handler may ask `errors.Is` or `errors.As` of it. -/
def connErrOk (e : GoInterface) : IProp GF :=
  iprop(netErrOk e ∗ ∃ (pe : Loc) (v : net.OpError), ⌜e = interface.mkOk (go.GoType.PointerType net.OpError.ty) #pe⌝ ∗
    pe ↦□ v ∗ net.opErrOk v)

instance connErrOk_persistent (e : GoInterface) : Persistent (connErrOk (GF := GF) e) := by
  unfold connErrOk; infer_instance

/-- `nil`, or an error of a connection (`connErrOk`). -/
def connErrOrNil (e : GoInterface) : IProp GF := iprop(⌜e = interface.nil⌝ ∨ connErrOk e)

instance connErrOrNil_persistent (e : GoInterface) : Persistent (connErrOrNil (GF := GF) e) := by
  unfold connErrOrNil; infer_instance

/-- `e` is the value of `io.EOF`. -/
def connEOF (e : GoInterface) : IProp GF := iprop(globalAddr io.EOF ↦□ e ∗ netErrOk e)

instance connEOF_persistent (e : GoInterface) : Persistent (connEOF (GF := GF) e) := by
  unfold connEOF; infer_instance

/-- **`x` is an address** (a `net.Addr`, not `nil`): `String()` and `Network()` return, needing nothing, and `fmt`
formats it by its `String()` (it is no `error`, `Formatter`, and so on). -/
def netAddrOk (x : GoInterface) : IProp GF :=
  iprop(∃ ii : GoInterfaceOk, ⌜x = GoInterface.ok ii ∧ methodSet ii.ty !! go!"Format" = none ∧
      methodSet ii.ty !! go!"Error" = none ∧ methodSet ii.ty !! go!"String" = some noArgStringSig⌝ ∗
    fmt.stringMethodSpec (GF := GF) ii go!"String" ∗ fmt.stringMethodSpec (GF := GF) ii go!"Network")

instance netAddrOk_persistent (x : GoInterface) : Persistent (netAddrOk (GF := GF) x) := by
  unfold netAddrOk; infer_instance

/-! ### Connections -/

/-- **The state of a connection's reader**: it may return bytes (`live`); its last `Read` failed, when `SetReadDeadline` and
`SetDeadline` had been called `k` times (`failed k`); it ended, `Read` returned `io.EOF` (`ended`). -/
inductive RdSt where
  | live
  | failed (k : Nat)
  | ended
deriving DecidableEq, Inhabited

/-- What `Read` returns (`connReadOk`), into the buffer `p` that held `xs`, from the reader's state `Rd st R`, called when the read
deadline had been set at least `k` times; `S j`: it has been set at least `j` times. -/
def connReadPost (S : Nat → IProp GF) (Rd : RdSt → List w8 → IProp GF) (k : Nat) (st : RdSt) (R : List w8) (p : GoSlice)
    (xs : List w8) (n : w64) (err : GoInterface) : IProp GF :=
  iprop(∃ (ys : List w8) (st' : RdSt), ⌜sint.Z n = ys.length ∧ ys.length ≤ xs.length⌝ ∗
    p ↦* (ys ++ xs.drop ys.length) ∗ Rd st' (R ++ ys) ∗
    (⌜err = interface.nil ∧ ys ≠ [] ∧ st ≠ .ended ∧ st' = .live⌝ ∗ (∀ j, ⌜st = .failed j⌝ → S (j + 1)) ∨
      ⌜ys = [] ∧ (st = .ended → st' = .ended) ∧ (st ≠ .ended → ∃ j, k ≤ j ∧ st' = .failed j)⌝ ∗ connErrOk err ∨
      ⌜ys = [] ∧ st' = .ended⌝ ∗ connEOF err))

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

instance connReadOk_persistent (ii : GoInterfaceOk) (S : Nat → IProp GF) (Rd : RdSt → List w8 → IProp GF) :
    Persistent (connReadOk ii S Rd) := by
  unfold connReadOk; infer_instance

/-- **The count of a connection's calls of `SetReadDeadline` and `SetDeadline`**: `D k`, exclusive, the right to call them, called `k`
times; `S k`, persistent, called at least `k` times. So who holds `D` and has not called them since a `Read` failed knows that
no `Read` returns a byte. -/
def rdlLaws (D S : Nat → IProp GF) : IProp GF :=
  iprop(□ (∀ k, D k -∗ D k ∗ S k) ∗ □ (∀ k j, D k -∗ S j -∗ ⌜j ≤ k⌝) ∗ □ (∀ k, S k -∗ □ S k) ∗ □ S 0)

instance rdlLaws_persistent (D S : Nat → IProp GF) : Persistent (rdlLaws D S) := by
  unfold rdlLaws; infer_instance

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

instance connWriteOk_persistent (ii : GoInterfaceOk) (cn : Nat) (Q : Proto GF) :
    Persistent (connWriteOk ii cn Q) := by
  unfold connWriteOk; infer_instance

/-- The method `m() error` of `ii` returns `nil` or an error, needing nothing; `R` holds then. -/
def errMethodOk (ii : GoInterfaceOk) (m : GoString) (R : IProp GF) : IProp GF :=
  iprop(□ {{ (True : IProp GF) }} (App (Val #(methods ii.ty m ii.v)) (Val #()))
    {{ (err : GoInterface), RET #err; netErrOrNil err ∗ □ R }})

instance errMethodOk_persistent (ii : GoInterfaceOk) (m : GoString) (R : IProp GF) :
    Persistent (errMethodOk ii m R) := by
  unfold errMethodOk; infer_instance

/-- The method `m(t time.Time) error` of `ii` (`SetWriteDeadline`) returns `nil` or an error, needing nothing. -/
def deadlineMethodOk (ii : GoInterfaceOk) (m : GoString) : IProp GF :=
  iprop(□ ∀ tm : time.Time, {{ (True : IProp GF) }} (App (Val #(methods ii.ty m ii.v)) (Val #tm))
    {{ (err : GoInterface), RET #err; connErrOrNil err }})

instance deadlineMethodOk_persistent (ii : GoInterfaceOk) (m : GoString) :
    Persistent (deadlineMethodOk (GF := GF) ii m) := by
  unfold deadlineMethodOk; infer_instance

/-- The method `m(t time.Time) error` of `ii` that sets the read deadline (`SetReadDeadline`, `SetDeadline`) returns `nil` or an
error; it needs the right to call it (`rdlLaws`). -/
def rdlMethodOk (ii : GoInterfaceOk) (D : Nat → IProp GF) (m : GoString) : IProp GF :=
  iprop(□ ∀ (k : Nat) (tm : time.Time), {{ D k }} (App (Val #(methods ii.ty m ii.v)) (Val #tm))
    {{ (err : GoInterface), RET #err; D (k + 1) ∗ connErrOrNil err }})

instance rdlMethodOk_persistent (ii : GoInterfaceOk) (D : Nat → IProp GF) (m : GoString) :
    Persistent (rdlMethodOk (GF := GF) ii D m) := by
  unfold rdlMethodOk; infer_instance

/-- The method `m() net.Addr` of `ii` returns an address, the same at every call. -/
def addrMethodOk (ii : GoInterfaceOk) (m : GoString) : IProp GF :=
  iprop(∃ x : GoInterface, netAddrOk x ∗
    □ {{ (True : IProp GF) }} (App (Val #(methods ii.ty m ii.v)) (Val #())) {{ RET #x; True }})

instance addrMethodOk_persistent (ii : GoInterfaceOk) (m : GoString) :
    Persistent (addrMethodOk (GF := GF) ii m) := by
  unfold addrMethodOk; infer_instance

/-- The optional methods of a connection that have no model here: `ii`'s type has no method `m`, or `ii`'s is the one of
the `*net.TCPConn` that is `cn`'s acceptor's end, promoted. -/
def connPromoted (ii : GoInterfaceOk) (cn : Nat) (m : GoString) : IProp GF :=
  iprop(⌜methodSet ii.ty !! m = none⌝ ∨
    ∃ (t : Loc) (a : GoString) (la ra : GoInterface), net.connAt (GF := GF) t cn true a la ra ∗
      □ ∀ (v : val) (Φ : val → IProp GF), ⌜v.isPanic = false⌝ -∗
        WP (App (Val #(methods (go.GoType.PointerType net.TCPConn.ty) m #t)) (Val v)) {{ Φ }} -∗
        WP (App (Val #(methods ii.ty m ii.v)) (Val v)) {{ Φ }})

instance connPromoted_persistent (ii : GoInterfaceOk) (cn : Nat) (m : GoString) :
    Persistent (connPromoted (GF := GF) ii cn m) := by
  unfold connPromoted; infer_instance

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

instance connOptOk_persistent (ii : GoInterfaceOk) (cn : Nat) : Persistent (connOptOk (GF := GF) ii cn) := by
  unfold connOptOk; infer_instance

/-- **`LocalAddr()` and `RemoteAddr()` of the connection `cn`**: the network connection's own addresses (each a
`*net.TCPAddr`), the same at every call. Both servers hand them on: http gives a handler `RemoteAddr().String()`, which its
boundary says is ASCII, and grpc puts both in the handler's `peer.Peer`, which its boundary says are `*net.TCPAddr`s. -/
def connAddrsOk (ii : GoInterfaceOk) (cn : Nat) : IProp GF :=
  iprop(∃ (t : Loc) (a : GoString) (la ra : GoInterface), net.connAt (GF := GF) t cn true a la ra ∗
    netAddrOk la ∗ netAddrOk ra ∗
    □ {{ (True : IProp GF) }} (App (Val #(methods ii.ty go!"LocalAddr" ii.v)) (Val #())) {{ RET #la; True }} ∗
    □ {{ (True : IProp GF) }} (App (Val #(methods ii.ty go!"RemoteAddr" ii.v)) (Val #())) {{ RET #ra; True }})

instance connAddrsOk_persistent (ii : GoInterfaceOk) (cn : Nat) : Persistent (connAddrsOk (GF := GF) ii cn) := by
  unfold connAddrsOk; infer_instance

/-- What was read of the direction towards the acceptor was sent, by the protocol `P` (up to extension, a step later); the
same once it ended. -/
def connReadLaw (cn : Nat) (P : Proto GF) (Rd : RdSt → List w8 → IProp GF) : IProp GF :=
  iprop(□ ∀ e R, Rd e R -∗ Rd e R ∗ ▷ protoPrefix P cn R ∗ sentLb (Gg := hG.goose_globalGS) cn false R)

instance connReadLaw_persistent (cn : Nat) (P : Proto GF) (Rd : RdSt → List w8 → IProp GF) :
    Persistent (connReadLaw cn P Rd) := by
  unfold connReadLaw; infer_instance

/-- **The methods of `ii`, the acceptor's end of the connection `cn`** (persistent; the file header), its reader's state
`Rd` and its read deadline's count `D`, `S`. The dialer sends by `P`, the acceptor by `Q`. -/
def connMethodsOk (ii : GoInterfaceOk) (cn : Nat) (P Q : Proto GF) (D S : Nat → IProp GF) (Rd : RdSt → List w8 → IProp GF) :
    IProp GF :=
  iprop(rdlLaws D S ∗ connReadOk ii S Rd ∗ connReadLaw cn P Rd ∗ connWriteOk ii cn Q ∗
    errMethodOk ii go!"Close" (endClosedLb (Gg := hG.goose_globalGS) cn true) ∗
    rdlMethodOk ii D go!"SetDeadline" ∗ rdlMethodOk ii D go!"SetReadDeadline" ∗
    deadlineMethodOk ii go!"SetWriteDeadline" ∗
    connAddrsOk ii cn ∗ connOptOk ii cn)

instance connMethodsOk_persistent (ii : GoInterfaceOk) (cn : Nat) (P Q : Proto GF) (D S : Nat → IProp GF)
    (Rd : RdSt → List w8 → IProp GF) : Persistent (connMethodsOk ii cn P Q D S Rd) := by
  unfold connMethodsOk; infer_instance

/-- **`c` is the acceptor's end of the connection `cn`, new**: nothing read, not ended (`Rd .live []`; a wrapper may have read ahead, its
buffer is then in `Rd`), nothing written, its fresh token, and the right to set its read deadline. -/
def netConnOk (c : GoInterface) (cn : Nat) (P Q : Proto GF) : IProp GF :=
  iprop(∃ (ii : GoInterfaceOk) (D S : Nat → IProp GF) (Rd : RdSt → List w8 → IProp GF), ⌜c = GoInterface.ok ii⌝ ∗
    connMethodsOk ii cn P Q D S Rd ∗ D 0 ∗ Rd .live [] ∗ sendTok (Gg := hG.goose_globalGS) cn true Q [] ∗
    connFresh (Gg := hG.goose_globalGS) cn true)

/-- **What a listener at `la` accepts** (`la` an address or a wildcard): a connection dialed to an address `a` that `la`
takes, by `a`'s protocols: the dialer's `P a`, the acceptor's `Q a`. -/
def netAccepted (la : GoString) (P Q : GoString → Proto GF) (c : GoInterface) : IProp GF :=
  iprop(∃ (a : GoString) (cn : Nat), ⌜addrOk a = true ∧ lisAccepts la a⌝ ∗
    netConnAt (extGlobalGS netExt (G := hG.goose_globalGS)) cn a ∗ netConnOk c cn (P a) (Q a))

/-- `netAccepted`, of a listener whose connections are `*net.TCPConn`s (the `*net.TCPListener`): what etcd's
`keepaliveListener` needs of the listener it wraps, whose `Accept` asserts the type. -/
def tcpAccepted (la : GoString) (P Q : GoString → Proto GF) (c : GoInterface) : IProp GF :=
  iprop(∃ (a : GoString) (cn : Nat) (t : Loc) (x y : GoInterface), ⌜addrOk a = true ∧ lisAccepts la a⌝ ∗
    ⌜c = interface.mkOk (go.GoType.PointerType net.TCPConn.ty) #t⌝ ∗ net.connAt (GF := GF) t cn true a x y ∗
    netConnOk c cn (P a) (Q a))

/-! ### Listeners -/

/-- The methods of the listener `ii` that any thread may call at any time, and what a server asks of its type (the file
header). -/
def lisSharedOk (ii : GoInterfaceOk) : IProp GF :=
  iprop(errMethodOk ii go!"Close" iprop(True) ∗ addrMethodOk ii go!"Addr" ∗
    (□ ∀ Φ : val → IProp GF, Φ #true -∗
      WP (App (Val (GoInstruction (GoOp GoEquals net.Listener.ty)))
        (Val (PairV #(GoInterface.ok ii) #(GoInterface.ok ii)))) {{ Φ }}) ∗
    ⌜methodSet ii.ty !! go!"ServeConnFunc" = none ∧
      (methodSet ii.ty !! go!"SyscallConn" = none ∨ ii.ty = go.GoType.PointerType net.TCPListener.ty)⌝)

instance lisSharedOk_persistent (ii : GoInterfaceOk) : Persistent (lisSharedOk (GF := GF) ii) := by
  unfold lisSharedOk; infer_instance

/-- **`l` is a listener any thread may close**, at any time, any number of times (persistent). -/
def lisClosable (l : GoInterface) : IProp GF :=
  iprop(∃ ii : GoInterfaceOk, ⌜l = GoInterface.ok ii⌝ ∗ lisSharedOk ii)

instance lisClosable_persistent (l : GoInterface) : Persistent (lisClosable (GF := GF) l) := by
  unfold lisClosable; infer_instance

/-- `Accept` of the listener `ii`, one call at a time (`A`): a connection `c` with `C c`, or an error. -/
def lisAcceptOk (ii : GoInterfaceOk) (A : IProp GF) (C : GoInterface → IProp GF) : IProp GF :=
  iprop(□ {{ A }} (App (Val #(methods ii.ty go!"Accept" ii.v)) (Val #()))
    {{ (c : GoInterface) (err : GoInterface), RET (PairV #c #err);
        A ∗ ((⌜err = interface.nil⌝ ∗ C c) ∨ netErrOk err) }})

instance lisAcceptOk_persistent (ii : GoInterfaceOk) (A : IProp GF) (C : GoInterface → IProp GF) :
    Persistent (lisAcceptOk ii A C) := by
  unfold lisAcceptOk; infer_instance

/-- **The right to serve the listener `l`, once** (exclusive), whoever else may close it: what it accepts meets `C`
(`netAccepted la P Q` for a listener of the network).

Sealed, as `netListenerServe` is (`Proof/net/ListenerServe.lean` says why): a server's spec is claimed of a listener no
other thread accepts from, and whoever sees this body can build it with `A` the trivial `True`, keep the persistent
`lisAcceptOk` and accept beside the server. With the seal it comes only from an open TCP listener, whose exclusive state
is consumed (`netListenerOpenOn_lisServe`; its `A` is an exclusive token), and from the wrappers' constructors, which
consume the wrapped listener's. The files that may see the body: `etc/import-all.txt`. -/
@[no_expose] def lisServe (l : GoInterface) (C : GoInterface → IProp GF) : IProp GF :=
  iprop(∃ (ii : GoInterfaceOk) (A : IProp GF), ⌜l = GoInterface.ok ii⌝ ∗ lisSharedOk ii ∗ lisAcceptOk ii A C ∗ A)

/-- **The protocols of the listening address `la`** (persistent; a valid address or a wildcard): what `net.Listen` and the
contract of its listener take. The dialers of an address `a` that `la` takes send by `P a`, the acceptors by `Q a`; the
right to listen is kept where a step can take it. -/
def lisAddrProto (la : GoString) (P Q : GoString → Proto GF) : IProp GF :=
  iprop(⌜listenOk la = true⌝ ∗
    □ (|={⊤,∅}=> lisToks (extGlobalGS netExt (G := hG.goose_globalGS)) la ∗
        (lisToks (extGlobalGS netExt (G := hG.goose_globalGS)) la ={∅,⊤}=∗ True)) ∗
    □ (∀ a, ⌜addrOk a = true ∧ lisAccepts la a⌝ → addrProto (Gg := hG.goose_globalGS) a (P a) (Q a)))

instance lisAddrProto_persistent (la : GoString) (P Q : GoString → Proto GF) : Persistent (lisAddrProto la P Q) := by
  unfold lisAddrProto; infer_instance

/-! ### Laws -/

theorem lisAddrProto_of_lisProtoD (la : GoString) (P Q : GoString → Proto GF) :
    lisProtoD (Gg := hG.goose_globalGS) la P Q ⊢ lisAddrProto la P Q := by
  iintro #H
  ihave #H2 := H
  iunfold lisProtoD at H2
  icases H2 with ⟨#HP, -, %hla⟩
  unfold lisAddrProto
  iframe HP
  isplitr
  · ipureintro; exact hla
  iintro !>
  iapply listen_lisD_au la P Q $$ H

/-- At a valid address. -/
theorem lisAddrProto_of_addrProto (a : GoString) (P Q : Proto GF) :
    addrProto (Gg := hG.goose_globalGS) a P Q ⊢ lisAddrProto a (fun _ => P) (fun _ => Q) := by
  iintro #H
  ihave %hok := addrTok_ok (GF := GF) a $$ [H]
  · iapply addrProto_tok $$ H
  unfold lisAddrProto
  isplitr
  · ipureintro; simp [listenOk, hok]
  isplitr
  · iintro !>
    imod listen_au a P Q $$ H with ⟨Ht, Hcl⟩
    imodintro
    ihave Ht := (lisToks_addrOk _ hok).2 $$ Ht
    iframe Ht
    iintro Ht
    ihave Ht := (lisToks_addrOk _ hok).1 $$ Ht
    iapply Hcl $$ Ht
  iintro !> %a' %ha'
  have e : a = a' := (lisAccepts_addrOk hok).mp ha'.2
  subst e
  iexact H

theorem netErrOk_ne_nil (e : GoInterface) : netErrOk (GF := GF) e ⊢ ⌜e ≠ interface.nil⌝ := by
  unfold netErrOk
  iintro ⟨%ii, %h, -⟩
  ipureintro
  rw [h.1]; intro h'; cases h'

theorem netErrOk_ptrTyped (e : GoInterface) : netErrOk (GF := GF) e ⊢ ⌜io.ptrTyped e⌝ := by
  unfold netErrOk
  iintro ⟨%ii, %h, -⟩
  ipureintro; exact h.2

theorem lisServe_closable (l : GoInterface) (C : GoInterface → IProp GF) :
    lisServe l C ⊢ lisServe l C ∗ lisClosable l := by
  unfold lisServe lisClosable
  iintro ⟨%ii, %A, %h, #Hs, #Ha, HA⟩
  isplitl
  · iexists ii, A
    iframe Hs Ha HA
    ipureintro; exact h
  · iexists ii
    iframe Hs
    ipureintro; exact h

/-- **`Accept`, by who has the right to serve the listener**, which it keeps. -/
theorem lisServe_accept (l : GoInterface) (C : GoInterface → IProp GF) :
    lisServe l C ⊢ ∃ ii : GoInterfaceOk, ⌜l = GoInterface.ok ii⌝ ∗ ∀ Φ : val → IProp GF,
      ▷ (∀ (c : GoInterface) (err : GoInterface),
          lisServe l C ∗ ((⌜err = interface.nil⌝ ∗ C c) ∨ netErrOk err) -∗ Φ (PairV #c #err)) -∗
      WP (App (Val #(methods ii.ty go!"Accept" ii.v)) (Val #())) {{ Φ }} := by
  unfold lisServe
  iintro ⟨%ii, %A, %h, #Hs, #Ha, HA⟩
  iexists ii
  isplitr
  · ipureintro; exact h
  iintro %Φ HΦ
  ihave #Ha' := Ha
  iunfold lisAcceptOk at Ha'
  iapply Ha' $$ HA
  iintro !> %c %err ⟨HA, H⟩
  iapply HΦ
  isplitl [HA]
  · iexists ii, A
    iframe Hs Ha HA
    ipureintro; exact h
  · iexact H

theorem tcpAccepted_netAccepted [net.Assumptions] (la : GoString) (P Q : GoString → Proto GF) (c : GoInterface) :
    tcpAccepted la P Q c ⊢ netAccepted la P Q c := by
  unfold tcpAccepted netAccepted
  iintro ⟨%a, %cn, %t, %x, %y, %ha, -, #Hat, Hc⟩
  iexists a, cn
  iframe Hc
  isplitr
  · ipureintro; exact ha
  iapply net.connAt_conn $$ Hat

/-- What a listener accepts may be weakened. -/
theorem lisServe_mono (l : GoInterface) (C C' : GoInterface → IProp GF) :
    □ (∀ c, C c ={⊤}=∗ C' c) ∗ lisServe l C ⊢ lisServe l C' := by
  unfold lisServe
  iintro ⟨#HC, ⟨%ii, %A, %h, #Hs, #Ha, HA⟩⟩
  iexists ii, A
  iframe Hs HA
  isplitr
  · ipureintro; exact h
  unfold lisAcceptOk
  iintro !> !> %Φ HA HΦ
  iapply wp_fupd
  iapply Ha $$ HA
  iintro !> %c %err ⟨HA, H⟩
  icases H with (⟨%he, Hc⟩ | #He)
  · imod HC $$ Hc with Hc
    imodintro
    iapply HΦ
    iframe HA
    ileft
    iframe Hc
    ipureintro; exact he
  · imodintro
    iapply HΦ
    iframe HA
    iright; iexact He

theorem connErrOk_netErrOk (e : GoInterface) : connErrOk (GF := GF) e ⊢ netErrOk e := by
  unfold connErrOk
  iintro ⟨#H, -⟩
  iexact H

theorem connEOF_netErrOk (e : GoInterface) : connEOF (GF := GF) e ⊢ netErrOk e := by
  unfold connEOF
  iintro ⟨-, #H⟩
  iexact H

/-- `Read` by the generic contract of an `io.Reader` (`bufio.NewReader`, `io.LimitedReader`), which does not say that it
ended. -/
theorem connReadOk_readerOk (ii : GoInterfaceOk) (S : Nat → IProp GF) (Rd : RdSt → List w8 → IProp GF) :
    connReadOk ii S Rd ∗ □ S 0 ⊢ io.readerOk ii (fun _ m => 0 < m) (fun R => iprop(∃ e, Rd e R)) (fun _ e => netErrOk e) := by
  unfold connReadOk io.readerOk
  iintro ⟨#H, #H0⟩ !> %R %p %xs !> %Φ ⟨%hx, ⟨%e, HR⟩, Hp⟩ HΦ
  iapply H $$ %0 %e %R %p %xs [HR Hp]
  · iframe HR Hp H0
    ipureintro; exact hx
  iintro !> %n %err HQ
  iunfold connReadPost at HQ
  icases HQ with ⟨%ys, %e', %hn, Hp, HR, HE⟩
  iapply HΦ
  iexists ys
  iframe Hp
  isplitr
  · ipureintro; exact hn
  isplitl [HR]
  · iexists e'; iexact HR
  unfold io.errAt
  ihave #HE' : (⌜err = interface.nil⌝ ∨ netErrOk err : IProp GF) $$ [HE]
  · icases HE with (⟨%he, -⟩ | ⟨-, #He⟩ | ⟨-, #He⟩)
    · ileft; ipureintro; exact he.1
    · iright; iapply connErrOk_netErrOk $$ He
    · iright; iapply connEOF_netErrOk $$ He
  icases HE' with (%he | #He)
  · isplit
    · ileft; ipureintro; exact he
    · ipureintro; rw [he]; exact io.ptrTyped_nil
  · isplit
    · iright; imodintro; iexact He
    · iapply netErrOk_ptrTyped $$ He

end defs

end EtcdGrove
end Perennial
