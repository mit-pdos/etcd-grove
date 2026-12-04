/-
**Draft net/http boundary text for the peer lease handler** (#85, 2026-12-04; R4 of the #85 plan,
issuecomment-7397436128). Statements only (`…_spec : Prop`), in `Proof/net/http/Boundary.lean`'s
namespace and vocabulary, so that they move there unchanged once the R4 bundle is reviewed and
approved; until then the lease handler's proof takes them as hypotheses and nothing assumes them.
Lean-first.

What the handler (`leasehttp.leaseHandler.ServeHTTP`, `server/lease/leasehttp/http.go:58`) needs that
the boundary does not say:

* **`bodyReaderIo_spec`**: Go's server request-body reader keeps Perennial's reader contract
  (`io.readerOk`, what Perennial's proved `io.ReadAll.spec` takes), and every error it returns has a
  tree that `errors.AsType[*http.MaxBytesError]` can walk (`mbErrTree`). New over `bodyRead_spec`:
  the errors' typing (`io.ptrTyped`, Go's) and their trees: the errors Go's body reader returns are
  `io.EOF`, `io.ErrUnexpectedEOF`, `http.ErrBodyReadAfterClose`, other `*errors.errorString`s and
  `badStringError`s (leaves), the connection's read errors (`*net.OpError` over an `*os.SyscallError`
  over a `syscall.Errno`, or `os.ErrDeadlineExceeded`), TLS's (`tls.RecordHeaderError`,
  `*tls.alert`...), `textproto.ProtocolError`, `*fmt.wrapError`, and HTTP/2's (`StreamError`, whose
  `As` method returns `false` without writing on a `**MaxBytesError` target,
  `internal/http2/errors.go:95`): each a tree `mbErrTree` admits (the axiom review,
  `notes/axiom-review/http-maxbytes.md`).
* **`MaxBytesReader_spec`**: `http.MaxBytesReader(w, rd, n)` (go1.27.3 `net/http/request.go:1209`)
  of a reader keeping Go's contract (`io.readerOkOut io.scratchOut`: the bytes of `p` past `n` are
  arbitrary, `io/io.go:59`; a reader keeping `io.readerOk` keeps it, `io.readerOkOut_of_readerOk`,
  `io.readerOkOut_mono`): a reader keeping it too (**not** `io.readerOk`: past its limit `Read` passes
  `p[:n+1]` to the wrapped reader and returns `n`, `p[n]` holding the extra byte,
  `examples/axiomcx/maxbytes`), which delivers at most `max n 0` bytes,
  a prefix of what the wrapped reader delivered, and whose errors are the wrapped reader's or a fresh
  `*MaxBytesError` (a leaf). **Its reads may write the response's header map**: past the limit,
  `Read` calls the server writer's `requestTooLarge()` (`request.go:1269`, `server.go:566`), which
  sets `Connection: close` if nothing was written yet (`examples/premisefix/httpconnclose`,
  `notes/axiom-review/http-connclose.md`). So the limited reader's state owns the writer's
  `respHdrs` while it reads, and gives back `hs` or `hdrSet hs "Connection" "close"`.
  `requestTooLarge` also sets the writer's `closeAfterReply` and `requestBodyLimitHit`: the
  connection closes after the response, which `respWriter`'s status and bytes do not track.
* **`ReqBodyClose_spec`**: the handler's `defer r.Body.Close()`, which no handler proved so far
  does: the server's request body's `Close()` (`net/http/transfer.go`'s `(*body).Close`, HTTP/2's
  `(*requestBody).Close`) from the reader's state, at any point of the body: returns an error whose
  `Error()` returns (`errStrOk`). HTTP/1's may read and discard up to 256 KiB of the rest of the
  body, or mark the connection to close after the response; neither changes the response, which
  `respWriter` tracks (reviewed, `notes/axiom-review/http-maxbytes.md`, "Revision 3").
-/
module

public import Proof.net.http.Boundary
public import Perennial.Spec.io.ReadAll

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace http

open Iris Iris.BI

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **An error `AsType[*http.MaxBytesError]` can walk** (persistent): a tree of errors containing it,
each with its typing and its `Unwrap`/`As` methods' specs for that target (`errors.isErrorTree`). -/
def mbErrTree (err : GoInterface) : IProp GF :=
  iprop(∃ S : GoError → Prop, ⌜S err⌝ ∗
    errors.isErrorTree S Loc (go.GoType.PointerType _root_.Perennial.net.http.MaxBytesError.ty))

instance mbErrTree_persistent (err : GoInterface) : Persistent (mbErrTree (GF := GF) err) := by
  unfold mbErrTree; infer_instance

/-- A request body's reader keeps Perennial's reader contract (`io.readerOk`, any call, the state
`bodyReader rd R`), its errors with `*MaxBytesError` trees. -/
def bodyReaderIo_spec : Prop :=
  ∀ (rd : GoInterface) (ri : GoInterfaceOk) (R : HReq),
    rd = GoInterface.ok ri →
    ⊢ io.readerOk (GF := GF) ri (fun _ _ => True) (bodyReader rd R) (fun _ e => mbErrTree e)

/-- `http.MaxBytesReader(w, rd, n)` (see the file header): of a reader `ri` keeping Go's reader
contract (`io.readerOkOut io.scratchOut`) from the state `S []`, with the response's header map `hs`,
a reader keeping it from its own state `S' []`, delivering at most `sint.nat n` bytes, errors the
wrapped reader's or a leaf `*MaxBytesError`; its state gives back the wrapped reader's (at some point
past what it delivered) and the header map, unchanged or with `Connection: close` set. -/
def MaxBytesReader_spec : Prop :=
  ∀ (wr : GoInterface) (ri : GoInterfaceOk) (S : List w8 → IProp GF)
    (E : List w8 → GoInterface → IProp GF) (n : w64) (hs : List (GoString × GoString)),
    ⊢ {{ io.readerOkOut (GF := GF) io.scratchOut ri S E ∗ □ (∀ r e, E r e -∗ mbErrTree e) ∗ S [] ∗
          respHdrs wr hs }}
        (App (App (App (Val (@! _root_.Perennial.net.http.MaxBytesReader)) (Val #wr))
          (Val #(GoInterface.ok ri))) (Val #n))
      {{ (lr : GoInterfaceOk), RET #(GoInterface.ok lr);
          ∃ S' : List w8 → IProp GF,
            ⌜∀ r, S' r ⊢ ⌜r.length ≤ sint.nat n⌝⌝ ∗
            io.readerOkOut io.scratchOut lr S' (fun _ e => mbErrTree e) ∗ S' [] ∗
            □ (∀ r, S' r -∗ ∃ (r' : List w8) (hs' : List (GoString × GoString)),
              ⌜r <+: r'⌝ ∗ S r' ∗ respHdrs wr hs' ∗
              ⌜hs' = hs ∨ hs' = hdrSet hs go!"Connection" go!"close"⌝) }}

/-- A server request body's `Close()` from its reader's state (see the file header): an error whose
`Error()` returns. -/
def ReqBodyClose_spec : Prop :=
  ∀ (rd : GoInterface) (ri : GoInterfaceOk) (R : HReq) (r : List w8),
    rd = GoInterface.ok ri →
    ⊢ {{ bodyReader (GF := GF) rd R r }}
        (App (Val #(methods ri.ty go!"Close" ri.v)) (Val #()))
      {{ (err : GoInterface), RET #err; errStrOk err }}

end defs

end http
end EtcdGrove
end Perennial
