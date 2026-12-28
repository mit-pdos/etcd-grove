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

/-- `io.Pipe()`, for any promise `Φ` on the reader's complete streams, any hand-over `T`, any
errors `R` the reader end may be closed with and any predicate `E` of the reader's errors: the reader `pr` (as an `io.ReadCloser`, read by one
reader whose complete streams satisfy `Φ`: `readerStreams`, closed by anyone holding its close
contract `rcCloseOk` (`Close`) or `rcCloseWithErrOk` (`CloseWithError(e)` for `R e`): all given for
`T`; sweep repairs 1, S1, 2026-11-08) and the writer `pw`, with the writer's contract (`writerOkErr`
over `pipeW pw Φ E T`) at no bytes written and no `Write` returned. (#94 pinP, coordinator-E
7760013850; until then the error predicate was `errStrOk`, F2b-2 (c), with the reader end closed only
by `Close`, `notes/axiom-review/pipe-write-errstr.md`) A `Write`'s non-nil error is `pipeWriteErr R`:
`io.ErrClosedPipe`'s value, or an error `e ≠ nil` the reader end was closed with (`R e`). Go
(`io/pipe.go`, go1.26.11 = go1.27.3): every error path of `pipe.write` (`:76-96`) returns
`p.writeCloseError()` (`:79`, `:92`), which returns the reader's close error `rerr` when the writer
has not closed and `rerr ≠ nil` (`:117-120`), else `ErrClosedPipe` (`:122`); `rerr` is what the
reader's first `CloseWithError(err)` (`:148-150`) stored (`closeRead`, `:67-74`), a nil `err` (so
`Close`, `:139-141`) stored as `ErrClosedPipe` (`:68-70`). `notes/axiom-review/pinP-iow.md`.

(#94 pinE, 2026-12-16, `notes/axiom-review/pinE-pipe.md`) The reader's errors are the caller's `E`:
the axiom claims nothing of an error's methods (until then `readerStreams … Φ`, i.e. `http.errStrOk`
of every error the reader returns). Every return of `(*PipeReader).Read` (`:133-135`, `pipe.read`,
`:50-65`) is `nil` (`:61`) or `p.readCloseError()` (`:53`, `:63`), which is the writer's close error
`werr` when the reader end has not closed (`:110-111`), else `ErrClosedPipe` (`:113`); `werr` is
what the writer's first `CloseWithError(err)` (`:176-178`) stored (`closeWrite`, `:98-105`), a nil
`err` (so `Close`, `:166-168`) stored as `EOF` (`:99-101`). So the caller gives `E` of the values of
the variables `io.EOF` and `io.ErrClosedPipe` (which Go never writes after their initializers), and
`CloseWithError` takes `E` of any other error it closes with (`io.pipeW` carries `E`).

(2026-12-23, #91) `io` is initialized: the ends' methods load `io.EOF` and `io.ErrClosedPipe`, which its initializer sets. -/
abbrev io.Pipe.spec : Prop :=
  ∀ (Φ : List w8 → Prop) (T : IProp GF) (R : GoInterface → Prop) (E : GoInterface → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.io ∗
      □ (∀ e, globalAddr _root_.Perennial.io.EOF ↦□ e -∗ E e) ∗
      □ (∀ e, globalAddr _root_.Perennial.io.ErrClosedPipe ↦□ e -∗ E e) }}
    (App (Val (@! _root_.Perennial.io.Pipe)) (Val #()))
  {{ (pr pw : Loc), RET (PairV #pr #pw);
      io.writerOkErr ⟨go.GoType.PointerType _root_.Perennial.io.PipeWriter.ty, #pw⟩
        (io.pipeW pw Φ E T) (io.pipeWriteErr R) ∗
      io.pipeW pw Φ E T false [] ∗
      (T -∗ backend.readerStreams
          (interface.mkOk (go.GoType.PointerType _root_.Perennial.io.PipeReader.ty) #pr) Φ E ∗
        io.rcCloseOk
          (interface.mkOk (go.GoType.PointerType _root_.Perennial.io.PipeReader.ty) #pr) ∗
        io.rcCloseWithErrOk
          (interface.mkOk (go.GoType.PointerType _root_.Perennial.io.PipeReader.ty) #pr) R) }}

end spec

end EtcdGrove
end Perennial
