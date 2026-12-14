# Review: `(*os.File).Write`'s error arm keeps the count and the offset past it (2026-12-04)

By a reviewer subagent, with the `axiom` skill, on branch `os-write-error/2026-12-04` at `563ae7380c`
(the change: `c29d1b3d4a`, `6ed91646ed`, `563ae7380c`). Go go1.27.3 (`etc/goose.py`'s pin,
`.lake/goose/goroot-go1.27.3/src`); measured on the stock-ext4 configuration (Linux 7.0.0-38-generic, ext4 with its
defaults, `notes/axiom-review/fs-config/`). Notes and a Go measurement only; no Lean file changed,
nothing built in Lean.

**Verdict: survives.** Every behaviour of real `(*File).Write` on a regular file of the stock-ext4 configuration is one of the
model's (`models/os/model.go`'s `(*File).Write`, translated to `Code/os.lean`'s `File.Write.impl`), and
the specs' new error arms (`os.File.Write.wp_spec`, `Proof/os/Off.lean`; `os.File.Write.wp_long`,
`Proof/os/OffLong.lean`), proved from the model, say nothing Go does not do. No counterexample.
Two stale docstrings (D1, D2 below), neither making a statement false.

## The target

The trusted part is the model (the specs are theorems over it). On a non-empty `b`, at an open fd
and a known offset `off` (`0 ≤ off`, `off + len(b) < 2^62`, else `gomodel.Stuck()`), it runs Go's
loop itself: `fsPWrite(fd, off+nn, b[nn:max])` with `max - nn ≤ modelMaxRW = 1 GiB`, `EINTR` (4)
retried, an errno `e ≠ 0` ending it with `inner.off = off + nn` and `(nn, modelWrapErrno("write",
inner, e))`, errno 0 adding the count `w` to `nn` and returning `(len(b), nil)` at `nn = len(b)`.
`fsPWrite` is the extension's `PWriteStart`/`PWriteFinish` (`GooseLang/Ext/Fs/Impl.lean`): with errno 0
it lands all of the data or a non-empty page-cut prefix and returns its length; with a nonzero errno,
any page-cut prefix, the count ignored by the model. Before `c29d1b3d4a`: `WriteAt`, then on an error
any count and `inner.off = -1` (a later Seek or non-empty Write stuck).

The specs' error arms: `err ≠ nil`, `n.toNat ≤ j`, `n.toNat < len(b)`, the file as a write of `b`'s
first `j` bytes (`PwOut`/`PwOutA`) left it, and `os.ownOff f (o + n)`.

## Go and Linux, read at the pin

- `os/file.go:211-230` `(*File).Write`: `checkValid`, `n, e := f.write(b)` (`file_posix.go:46`:
  `f.pfd.Write(b)`), `n < 0 → 0`, `n ≠ len(b) → io.ErrShortWrite`, `epipecheck` (only for
  `stdoutOrErr`), `e ≠ nil → f.wrapErr("write", e)`. So `n` is poll's count; an `e` overrides
  `ErrShortWrite`.
- `internal/poll/fd_unix.go:365-405` `(*FD).Write`: `writeLock`, `prepareWrite` (nothing for a
  non-pollable regular file), then the loop: `max = len(p)`, cut to `nn + maxRW` (`maxRW = 1 << 30`,
  `:138`) when `IsStream` (a regular file is); `n, err := ignoringEINTRIO(syscall.Write, …,
  p[nn:max])` (`:741-748`: retried while `EINTR`); `n > 0 → nn += n` (a count above the request
  panics: Linux never returns one); `nn == len(p) → return nn, err`; `EAGAIN` waits only when
  pollable; `err ≠ nil → return nn, err`; `n == 0 → return nn, io.ErrUnexpectedEOF`.
- Linux `ksys_write`: the file position is stored only when `vfs_write` returns `≥ 0`; a call that
  returns `-1` moves nothing, whatever it put in the page cache (e.g. an `O_SYNC` write whose sync
  failed after the copy). Measured below rather than relied on.

## Attacks

| # | attack | outcome |
|---|---|---|
| a | **The offset after an error is not `off + nn`** (the failing `write(2)` moves `f_pos`, or a successful one moves it by other than its count). | Fails. Measured on the stock-ext4 configuration (`os-write-error/run2-c.out`, under `strace`): `ENOSPC` — `write(1048676) = 523588`, `write(525088) = -1 ENOSPC`; Go `(523588, ENOSPC)`, `Seek(0, cur) = off + 523588`; the next `Write(10)` landed exactly there (bytes `"hZZZZZZZZZZ"` from `off + n - 1`: no gap, no overlap). `EFBIG` across `s_maxbytes` (`run1-c.out`, `TestWriteErrorOffset`, three offsets; and `run2-c.out`'s multi-chunk case) — offset `= maxBytes = off + n` every time, the next `Write` `(0, EFBIG)`, offset unchanged. |
| b | **The count is not `nn`** (Go returns 0, or the failing call's partial count, or `-1`). | Fails. Poll returns its accumulated `nn` with the error; `(*File).Write` clamps only a negative `n`. Measured: `n = 523588` (ENOSPC), `4196`/`8192`/`1` (EFBIG), `1073746020` (multi-chunk). |
| c | **A short count with no error** (which the model, returning only `(len(b), nil)` or an error, lacks). | Fails. `FD.Write` returns without an error only at `nn = len(p)`; its other exits carry `err` or `io.ErrUnexpectedEOF`, and `(*File).Write` then returns an error (`ErrShortWrite` overridden by the errno, or the wrapped `ErrUnexpectedEOF`). |
| c′ | **A `write(2)` of 0 bytes with no error** (Go: `(nn, io.ErrUnexpectedEOF)`, offset `off + nn`; the model has no such outcome). | Not reachable on the stock-ext4 configuration: a non-empty `write(2)` of a regular ext4 file returns a positive count or `-1` (the extension's `PWriteFinish` with errno 0 lands `0 < k`, an existing extension claim, F6). Assumed from the kernel source and the extension's earlier reviews; no measurement can force it. Were it reachable, the model would be missing an error outcome (unsound); it is the extension's claim, unchanged by this change. |
| d | **Multi-chunk writes over `maxRW`**, the error in a later chunk. | Fails. Measured: `Write(1 GiB + 8192)` at `maxBytes - 1 GiB - 4196`: `write(1073741824) = 1073741824`, `write(8192) = 4196`, `write(3996) = -1 EFBIG`; Go `(1073746020, EFBIG)`, offset `maxBytes`. The model's chunking (`l - nn > modelMaxRW → max = nn + modelMaxRW`) is poll's, and gives the same three calls. |
| e | **`EINTR`**: Go retries with the same slice at the unmoved position; the model retries `fsPWrite` at `off + nn`. | Fails (same call). A regular-file `write(2)` returns `EINTR` only with nothing counted (a partial copy returns its count). The extension letting an `EINTR` land a prefix only rewrites the same bytes at the same offset on the retry: more model outcomes, none fewer. Not inducible on the stock-ext4 configuration (fatal signals only), not measured. |
| f | **Seek / Write / Read after the error.** Before the change they were stuck (`-1`). | Fails. The offset is `off + n` in both; measured `Read(16)` there `= (0, EOF)` (nothing past the landed prefix: page-aligned cut, the size `off + n`), `Write` lands there. A `Read` that sees bytes the failing call landed past `off + n` is an extension outcome (`PwOutA`'s `j ≥ n`), as Linux's `O_SYNC` case. |
| g | **The specs say more than Go** (`n ≤ j`, `n < len`, `ownOff f (o + n)`). | Fails. `n < len(b)`: `FD.Write` returns an error only with `nn < len(p)` (`nn = len(p)` returns first). `n ≤ j`: the successful calls' bytes landed (`j` counts them plus the failing call's prefix). `o + n`: attacks a, f. `wp_long`'s `¬ FsNoErrIno ∨ maxBytes < o + len` is the extension's no-error claim (a write ending at `maxBytes` exactly succeeds: `generic_write_check_limits` cuts only `pos + count > s_maxbytes`), not new. The specs are proved from the model, so they are no stronger than it. |
| h | **Concurrency**: a `Seek` or second `Write` during the loop (Go: serialized by `fdMutex` and `f_pos_lock`). | Not a gap: the model reads `inner.off` at the start and stores it at the end without a lock, so it has lost-update outcomes Go has not, and a racing access is a proof obligation (the model's comment says so). Unchanged by this change (before: `WriteAt` then the store). |
| i | **Misuse**: a closed fd, a read-only fd (Go `EBADF`), `O_APPEND` (Go: `write(2)` at the end). | Stuck in the model (`fd < 0`; `PWriteStart` needs `d.writable`; the extension's `Open` refuses `O_APPEND`): a proof must exclude them, so no unsound triple. |
| j | **The empty `b`** (a zero-byte `write(2)`: `(0, nil)` or `(0, err)`, nothing moved). | Unchanged by this change (`TestEmptyWrite`). |

Not tried: a media error (`EIO` from a failed writeback, outside the stock-ext4 configuration's device), `RLIMIT_FSIZE` (the stock-ext4 configuration has it
unlimited; outside the stock-ext4 configuration, `SIGXFSZ` and a mid-page cut), `EFAULT` (no unreadable source on the stock-ext4 configuration's
assumption list).

## Evidence

- `notes/axiom-review/os-write-error/run1-c.out`: the change's own run (`TestMaxBytes`,
  `TestWriteErrorOffset`, `examples/osfs/semantics/run-models-on-stock-ext4.sh`).
- `notes/axiom-review/os-write-error/run2-c.out`: this review's run of `meas/` (`meas/run.sh`: fresh stock-ext4
  filesystems from `fs-config/mkfs-mount.sh`, checked by `check.sh`; the program under `strace -e
  write,pwrite64`): the `ENOSPC` case (a 1 GiB image filled to 8 MiB free by `fallocate`, `1 MiB +
  100` writes until one fails) and the multi-chunk `EFBIG` case (a 3 GiB image). Both `OK`.
- Observed in passing: after the `ENOSPC`, a 10-byte `Write` at `off + n` succeeded (ext4's free-space
  accounting; the cause was not investigated). The model allows it (any errno or success on each call
  without `FsNoErrIno`).

## Docstrings

- **D1** `Proof/os/WriterStream.lean`: the header (line 18) and `os.fileB`'s docstring (line 171)
  still say the offset after a failed `Write` is unknown. `fileB` quantifies the offset (`∃ o'`), a
  weakening of what `wp_long` now gives (`o + n`), so it is true; the words describe the old model.
- **D2** `Proof/io/WriterStream.lean` (lines 13-20): "`os.File`'s trusted model does not keep [the
  count]" (citing `LinuxFs/TrustedCode/os.lean`, gone since 2026-11-15) and "a file whose offset a
  failed `Write` loses (the model's `-1`)": stale since `c29d1b3d4a`. Again a weaker stream contract,
  true.
- The model's comment, `model_os_write_error.go`'s and the specs' docstrings are accurate (the cited
  lines `fd_unix.go:391-404`, `file.go:219-221`, `:225-227` are the right ones at go1.27.3).
