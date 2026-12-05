# F2b-2 step (c): the pipe writer's `Write` error is `errStrOk` (`io.Pipe.spec`)

Short review (2026-12-05, branch `f2b/2026-12-05`; coordinator-E #89 7440891435, which asked for this review with a custom-`Is` check, and whether the fact belongs on a `CloseWithError` premise instead). The text reviewed: `io.Pipe.wp_proof`'s post gives the writer's contract at the error predicate `http.errStrOk`, `io.writerOk pw (io.pipeW pw Φ T) http.errStrOk`, in place of `backend.writerOk` (that is, `E := True`). So a `Write` returns `nil`, or an error whose `Error()` returns and whose tree is well formed.

**Go (go1.27.3, `io/pipe.go`):**
- `(*pipe).write` returns `p.writeCloseError()` when the pipe is done. That is the writer's own `CloseWithError`, in which case `Write` returns `ErrClosedPipe`, or the reader's close error `rerr`.
- `rerr` is what the reader's `CloseWithError(err)` stored, with `nil` stored as `ErrClosedPipe`.
- The reader's `Close` is `CloseWithError(nil)`.
- So a `Write` fails with `ErrClosedPipe` (`errors.New`, an `*errors.errorString`), unless the reader end was closed with `CloseWithError(e)`, `e ≠ nil`. Then it fails with `e` itself, whatever `e` is.

**Why the axiom can claim it, and no `CloseWithError` premise is needed:**
- The model gives the reader end only through `backend.readerStreams` (its `Read`) and `io.rcCloseOk` (its `Close`, `⌜err = nil⌝`).
- No spec gives a client the reader's `CloseWithError`: the reader's fields are unexported, and `*PipeReader`'s method set is reached only through those two contracts.
- So every close of the reader the model admits stores `ErrClosedPipe`.
- The writer's own `CloseWithError(e)` (`PipeWriter__CloseWithError.spec`) goes to the reader's `Read`, not to the writer's `Write`.
- If a later spec exposed the reader's `CloseWithError`, its premise would have to carry `errStrOk` of its argument; the case below shows why.

**Check:** `examples/axiomcx/pipewriteerr` (5 tests, PASS ×3, also with `-race`).
- `Write` returns `io.ErrClosedPipe` (an `*errors.errorString`, `errors.Is` returns, a leaf):
  - after the reader's `Close`, three times;
  - after the writer's own `Close`/`CloseWithError(e)`, for `e` nil, a sentinel, a custom error whose `Is` returns true for every target, and one whose `Is` panics;
  - while blocked, when the reader closes from another goroutine;
  - after a partial read, with the bytes read returned.
- **The excluded case:** after the reader's `CloseWithError(isAll{})`, `Write` returns `isAll{}` itself, and `errors.Is(err, foreign sentinel)` is true. After `CloseWithError(isPanic{})`, `errors.Is` on `Write`'s error panics. Neither is reachable in the model.

**Verdict:** true of Go for every use the model admits.
