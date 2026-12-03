/-
`os.Getpagesize()` (names-only in our `os`, `Code/os.toml`): the system's memory page size,
`syscall.Getpagesize()`, which has no Go body (go1.27 `syscall/syscall.go`: "provided by the runtime",
`runtime.syscall_Getpagesize`, `physPageSize`, the kernel's `AT_PAGESZ`): 4096 on linux/amd64, the
platform this repository's models assume. bbolt's `internal/common` initializes `DefaultPageSize`
with it (`page.go`). The trust boundary: an axiom, `Proof/os/Getpagesize.lean`.
-/
module

public import Code.os
public import Perennial.Proof.ProofPrelude
public import Perennial.Golang.Theory

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev os.Getpagesize.spec : Prop :=
  {{ (True : IProp GF) }}
    (App (Val (@! os.Getpagesize)) (Val #()))
  {{ RET #(W64 4096); True }}

end spec

end EtcdGrove
end Perennial
