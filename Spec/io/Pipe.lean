/-
`io.Pipe()` (names only in Perennial; D22 S-h, 2026-10-20): a synchronous in-memory pipe, its
reader end and its writer end. The trust boundary (an axiom in `Proof/io/Pipe.lean`), stated over
the pipe's writer predicate (`io.pipeW`, `Proof/io/Defs.lean`) and the backend's stream predicates
(`io.writerOkErr`, `backend.readerStreams`: `Proof/go_etcd_io/etcd/server/v3/storage/backend/
InvSnapshot.lean`), the only use the verified code makes of a pipe (`newSnapshotReaderCloser`'s,
streaming a database snapshot to the transport).
-/
module

public import Proof.io.Defs
public import Proof.errors.ErrStr
public import Perennial.Code.io

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `io.Pipe()`, for any promise `Φ` on the reader's complete streams, any hand-over `T` and any
errors `R` the reader end may be closed with: the reader `pr` (as an `io.ReadCloser`, read by one
reader whose complete streams satisfy `Φ`: `readerStreams`, closed by anyone holding its close
contract `rcCloseOk` (`Close`) or `rcCloseWithErrOk` (`CloseWithError(e)` for `R e`): all given for
`T`; sweep repairs 1, S1, 2026-11-08) and the writer `pw`, with the writer's contract (`writerOkErr`
over `pipeW pw Φ T`) at no bytes written and no `Write` returned. (#94 pinP, coordinator-E
7760013850; until then the error predicate was `errStrOk`, F2b-2 (c), with the reader end closed only
by `Close`, `notes/axiom-review/pipe-write-errstr.md`) A `Write`'s non-nil error is `pipeWriteErr R`:
`io.ErrClosedPipe`'s value, or an error `e ≠ nil` the reader end was closed with (`R e`). Go
(`io/pipe.go`, go1.26.11 = go1.27.3): every error path of `pipe.write` (`:76-96`) returns
`p.writeCloseError()` (`:79`, `:92`), which returns the reader's close error `rerr` when the writer
has not closed and `rerr ≠ nil` (`:117-120`), else `ErrClosedPipe` (`:122`); `rerr` is what the
reader's first `CloseWithError(err)` (`:148-150`) stored (`closeRead`, `:67-74`), a nil `err` (so
`Close`, `:139-141`) stored as `ErrClosedPipe` (`:68-70`). `notes/axiom-review/pinP-iow.md`. -/
abbrev io.Pipe.spec : Prop :=
  ∀ (Φ : List w8 → Prop) (T : IProp GF) (R : GoInterface → Prop),
  {{ (True : IProp GF) }}
    (App (Val (@! _root_.Perennial.io.Pipe)) (Val #()))
  {{ (pr pw : Loc), RET (PairV #pr #pw);
      io.writerOkErr ⟨go.GoType.PointerType _root_.Perennial.io.PipeWriter.ty, #pw⟩
        (io.pipeW pw Φ T) (io.pipeWriteErr R) ∗
      io.pipeW pw Φ T false [] ∗
      (T -∗ backend.readerStreams
          (interface.mkOk (go.GoType.PointerType _root_.Perennial.io.PipeReader.ty) #pr) Φ ∗
        io.rcCloseOk
          (interface.mkOk (go.GoType.PointerType _root_.Perennial.io.PipeReader.ty) #pr) ∗
        io.rcCloseWithErrOk
          (interface.mkOk (go.GoType.PointerType _root_.Perennial.io.PipeReader.ty) #pr) R) }}

end spec

end EtcdGrove
end Perennial
