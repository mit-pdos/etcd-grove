/-
Trusted code of `internal/syscall/unix` (namespace of the generated package; project bboltfs of `etc/goose.py`,
`Code/internal/syscall/unix.toml`): the `opaque` body of `KernelVersionGE` (etcd-grove#94).
-/
module

public import Perennial.Golang.Defn

@[expose] public section

set_option linter.iris.style.nameCheck false

namespace Perennial

namespace internal.syscall.unix
section code

/-- `KernelVersionGE(x, y int) bool` (go1.27.3 `internal/syscall/unix/kernel_version_ge.go`): compares the running kernel's version, read with `uname`. Called only inside the closure internal/poll's `supportCopyFileRange = sync.OnceValue(...)` stores, never at init. **An `opaque` body, not a model**: nothing here says what it does. It is an uninterpreted constant of the language, the same in every `go.Semantics` instance (it takes only `[GooseExts] [GoGlobalContext]`), to which the generated `Assumptions` pin the function table (its `_unfold` field), so that no instance can bind the function to another body (pin gate, etcd-grove#94). Nothing is claimed about it: no initializer runs it (see the goose configuration's comment), and a client that calls it would state what it relies on as its own trust-boundary assumption. Until 2026-12-16 names-only (the entry free). -/
opaque KernelVersionGE.impl [GooseExts] [GoGlobalContext] : val

end code
end internal.syscall.unix

end Perennial
