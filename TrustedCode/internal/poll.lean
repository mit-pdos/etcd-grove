/-
Trusted code of `internal/poll` (namespace of the generated package; project bboltfs of `etc/goose.py`,
`Code/internal/poll.toml`): the `opaque` bodies of `CopyFileRange`, `Splice` and `newPoolPipe` (etcd-grove#94).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace internal.poll
section code

/-- `CopyFileRange(dst, src *FD, remain int64) (written int64, handled bool, err error)` (go1.27.3 `internal/poll/copy_file_range_unix.go`): the `copy_file_range` loop. `os`'s initializer only stores it as `pollCopyFileRange`. **An `opaque` body, not a model**: nothing here says what it does. It is an uninterpreted constant of the language, the same in every `go.Semantics` instance (it takes only `[GooseExts] [GoGlobalContext]`), to which the generated `Assumptions` pin the function table (its `_unfold` field), so that no instance can bind the function to another body (pin gate, etcd-grove#94). Nothing is claimed about it: no initializer runs it (see the goose configuration's comment), and a client that calls it would state what it relies on as its own trust-boundary assumption. Until 2026-12-16 names-only (the entry free). -/
opaque CopyFileRange.impl [GooseExts] [GoGlobalContext] : val

/-- `Splice(dst, src *FD, remain int64) (written int64, handled bool, err error)` (`internal/poll/splice_linux.go`): `splice` through a pooled pipe. `os`'s initializer only stores it as `pollSplice`. **An `opaque` body, not a model**: nothing here says what it does. It is an uninterpreted constant of the language, the same in every `go.Semantics` instance (it takes only `[GooseExts] [GoGlobalContext]`), to which the generated `Assumptions` pin the function table (its `_unfold` field), so that no instance can bind the function to another body (pin gate, etcd-grove#94). Nothing is claimed about it: no initializer runs it (see the goose configuration's comment), and a client that calls it would state what it relies on as its own trust-boundary assumption. Until 2026-12-16 names-only (the entry free). -/
opaque Splice.impl [GooseExts] [GoGlobalContext] : val

/-- `newPoolPipe() any` (`internal/poll/splice_linux.go`): a pipe from `pipe2`, with a cleanup. `splicePipePool`'s literal only stores it as its `New`. **An `opaque` body, not a model**: nothing here says what it does. It is an uninterpreted constant of the language, the same in every `go.Semantics` instance (it takes only `[GooseExts] [GoGlobalContext]`), to which the generated `Assumptions` pin the function table (its `_unfold` field), so that no instance can bind the function to another body (pin gate, etcd-grove#94). Nothing is claimed about it: no initializer runs it (see the goose configuration's comment), and a client that calls it would state what it relies on as its own trust-boundary assumption. Until 2026-12-16 names-only (the entry free). -/
opaque newPoolPipe.impl [GooseExts] [GoGlobalContext] : val

/-- `(*FD).SetBlocking() error` (go1.27.3 `internal/poll/fd_unix.go:121`): `fd.incref()`, an atomic store of `1` to `fd.isBlocking`, then `syscall.SetNonblock(fd.Sysfd, false)` (the `fcntl` system call), and `fd.decref()`. `os`'s translated `File.fd` calls it when the file is non-blocking (`os/file_unix.go:81`). **An `opaque` body, not a model**: nothing here says what it does. It is an uninterpreted constant of the language, the same in every `go.Semantics` instance (it takes only `[GooseExts] [GoGlobalContext]`), to which the generated `Assumptions` pin the method table (its `_unfold` field), so that no instance can bind the method to another body (pin gate, etcd-grove#94 pinC boot). Nothing is claimed about it. Until 2026-12-16 names-only (the entry free). -/
opaque FD.SetBlocking.impl [GooseExts] [GoGlobalContext] : val

end code
end internal.poll

end Perennial
