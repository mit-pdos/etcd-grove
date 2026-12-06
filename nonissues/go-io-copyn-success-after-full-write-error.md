---
upstream: none
checked: 2026-12-06
links: []
blocks-proof: no
---

# Go io: `CopyN` reports success when the writer's last `Write` returns a full count with an error

`io.CopyN(dst, src, n)` (Go 1.27.3, `io/io.go`) is `Copy(dst, LimitReader(src, n))` followed by
`if written == n { return n, nil }`. `copyBuffer` adds a `Write`'s count before checking its error, so a
writer whose last `Write` returns `(len(p), err)` makes `CopyN` return `(n, nil)`: the error is dropped. bbolt's
`Tx.WriteTo` copies its data pages with `io.CopyN` (`tx.go`) and so returns `nil` too.

**Why not an issue:** documented `io.Writer` latitude (its contract requires an error only when `n < len(p)`, and
says nothing against an error with a full count); `CopyN` documents only `written == n if and only if err == nil`.
etcd's writers never do it: `*os.File.Write` returns an error with a short count (Go's `poll.FD.Write` loop), and the
backend snapshot's `io.PipeWriter` returns `(n, err)` with `n` the bytes its reader took. Found by code reading
(helper H42, #88 W3e); no test.

## Proof

no: the writer contract `io.writerOkLe` (`Proof/io/SectionReader.lean`) splits a failed `Write`'s state on its count
(ledger 2026-12-06, "the W/B writer contract's error arm does not bound the count"), so `CopyN`'s and `Tx.WriteTo`'s
success posts hold for any writer meeting it.
