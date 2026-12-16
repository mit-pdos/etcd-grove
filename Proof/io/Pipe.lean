/-
Trust boundary: `io.Pipe` (an axiom; see `Spec/io/Pipe.lean`). D22 S-h, 2026-10-20;
`notes/decisions.md`, "D22 S-h carried out". (etcd-grove#94 pinP, 2026-12-16) Perennial now translates
`io/pipe.go` (go1.26.11) with its bodies; the axiom takes `io.Assumptions`, which pin `Pipe` and the
`*PipeWriter`/`*PipeReader` methods to them, so it is a claim about the real code
(`notes/axiom-review/pinP-e2.md`).
-/
module

public import Spec.io.Pipe

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **Trust boundary** (D22 S-h): Go's `io.Pipe` (`io/pipe.go`) returns the two ends of one
`pipe`, whose `Write` blocks until readers have consumed all of its bytes (or an end is closed:
then it returns how many were consumed and a non-nil error), so the bytes a reader gets are the
written bytes in order, and whose reader returns `io.EOF` only once the writer is closed with a nil
error (`CloseWithError(nil)`, as `Close`), any earlier error being returned instead: a complete
stream (every byte until `io.EOF`, no other error before) is all the bytes written before a nil
close, of which the closer promised `Φ` (`CloseWithError`'s spec). One reader holds
`readerStreams`, one writer `pipeW` (both exclusive), so the writes are serialized and nothing is
written after the close. The hand-over `T`: the reader's `readerStreams` exists only once `T` is
given up (the wand), and the reader end is read only by the holder of `readerStreams` and closed
only through `rcCloseOk`, both given only for `T` (sweep repairs 1, S1: `(*PipeReader).Close` is
`closeRead`, which records the error once, closes `done` under a `sync.Once` and returns nil, from any
goroutine, any number of times; and, #94 pinP, `rcCloseWithErrOk`: its `CloseWithError(e)`, for
the errors `R` the pipe's creator chose, which a `Write` then returns, `pipeWriteErr`), and no other
spec gives a contract for it, while a `Write` returns only after a read of its bytes or a close of the reader
end (`pipe.write` sends on the unbuffered `wrCh`, or sees `done` or the reader's close): so a
writer whose `Write` has returned can take `T` (`CloseWithError`'s spec), which was given up
before. What would discharge it: a model of `io/pipe.go` (its mutex, its two
unbuffered channels and its `onceError`s) and a proof of `Write`, `Read` and `CloseWithError` over
it, with `readerStreams` and `pipeW` the halves of the stream's ghost state and `T` kept in it
from the reader's first operation to the writer's. (#94 pinE, 2026-12-16) The reader's errors satisfy
the caller's `E` (`readerStreams pr Φ E`): its own (`io.EOF`'s and `io.ErrClosedPipe`'s values, the
premises) or a non-nil error the writer closed with (`CloseWithError` takes `E` of it): every return of
`(*PipeReader).Read` (go1.27.3 `io/pipe.go:50-65, 98-114`; `notes/axiom-review/pinE-pipe.md`). -/
axiom io.Pipe.wp_proof [_root_.Perennial.io.Assumptions] : io.Pipe.spec (GF := GF) (hG := hG)

end proof

end EtcdGrove
end Perennial
