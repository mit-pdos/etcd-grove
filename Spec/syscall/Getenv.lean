/-
`syscall.Getenv(key)` (this repository's `syscall`, project `bboltfs`; env80, 2026-12-02, as Perennial's
`Spec/syscall/Getenv.lean`): its Go model (`models/syscall/model.go`, over the primitive `envGet`) returns
the value of `key` in the environment the process was launched with (`goEnv key`), and `found`, true when
the value is non-empty. Proved in `Proof/syscall/Getenv.lean`. Lean-first.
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
abbrev syscall.Getenv.spec : Prop :=
  ∀ (key : GoString),
  {{ (True : IProp GF) }}
    (App (Val (@! syscall.Getenv)) (Val #key))
  {{ (found : Bool), RET (PairV #(goEnv (GF := GF) key) #found);
      ⌜goEnv (GF := GF) key ≠ go!"" → found = true⌝ }}

end spec

end EtcdGrove
end Perennial
