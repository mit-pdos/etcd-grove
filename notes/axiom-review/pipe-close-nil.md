# F2b-1: the snapshot body's `Close` errors (`io.Pipe.spec`, `snap.NewMessage.spec`)

Short review (2026-12-05, branch `f2b/2026-12-05`; coordinator-E #89 7440670805). The texts reviewed:
- `io.rcCloseOk`'s post `⌜err = nil⌝`, in `io.Pipe.wp_proof`'s post (the pipe's reader end);
- `snap.closeErr`, in `snap.NewMessage.wp_proof`'s post through `msgRO`'s `Close` triple (the exact-size reader `NewMessage` wraps around `rc`).

**Go (go1.27.3, etcd's pinned `pkg/ioutil`):**
- `(*PipeReader).Close` is `CloseWithError(nil)`, which returns `nil` (`io/pipe.go`).
- `exactReadCloser.Close` returns `rc.Close()`'s error if non-nil, then `ErrShortRead` if `br < totalBytes`, else `nil`.
- `ErrShortRead = fmt.Errorf("ioutil: short read")` has no verb, so it is an `*errors.errorString` (the model's `fmt.Errorf` without verbs is `errors.New`).

**Check:** `examples/axiomcx/pipeclose` (5 runs, all PASS).
- The pipe reader's `Close` is `nil`, three times, before any `Write` and after the writer's `CloseWithError(err)`.
- The body's `Close` (`ReaderAndCloser` over the exact reader over the pipe) is `nil` or `ErrShortRead` (`*errors.errorString`):
  - twice, concurrently, while a `Read` is blocked; that `Read` then returns no `io.EOF`;
  - after an exact stream (`nil`), a long one (`nil`), a short one (`ErrShortRead`) and a writer error (`ErrShortRead`).

**Finding (fixed before commit):** the first text claimed `nil` of the body's `Close` too (`msgRO`, `rdCloseOk`), which would have made `snap.NewMessage.wp_proof` false. The check's short-read case refuted it. Now `snap.closeErr`.

**Verdict:** the texts as committed are true of Go.
