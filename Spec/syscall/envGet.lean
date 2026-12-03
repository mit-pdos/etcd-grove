/-
`syscall.envGet(key)` (this repository's `syscall`, project `bboltfs`; env80, 2026-12-02, as Perennial's
`Spec/syscall/envGet.lean`): the primitive stub of `Getenv`'s Go model (`models/syscall/stubs.go`), whose
trusted model is the GooseLang step `GetEnv` (`TrustedCode/syscall.lean`): the value of `key` in the
environment the process was launched with (`goEnv key`, the machine's `state.env key`). Proved in
`Proof/syscall/envGet.lean`. Lean-first.
-/
module

public import Code.syscall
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
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev syscall.envGet.spec : Prop :=
  ∀ (key : GoString),
  {{ (True : IProp GF) }}
    (App (Val (@! syscall.envGet)) (Val #key))
  {{ RET #(goEnv (GF := GF) key); True }}

end spec

end EtcdGrove
end Perennial
