/-
`syscall.envGet(key)` (this repository's `syscall`, project `bboltfs`; env80, 2026-12-02, as Perennial's
`Spec/syscall/envGet.lean`): the primitive stub of `Getenv`'s Go model (`models/syscall/stubs.go`), whose
trusted model is the Linux extension's `Getenv` (`TrustedCode/syscall.lean`, #80): the value of `key` in the
environment the process was launched with (`Fs.fsEnv key`, the machine's `OsState.env key`). Proved in
`Proof/syscall/envGet.lean`. Lean-first.
-/
module

public import GooseLang.Ext.Fs.World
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

/-- See the file header. For every registration of the Linux extension (`Getenv` is its operation): binder-free, so that a
spec that only passes this one on need not fix the extension. -/
abbrev syscall.envGet.spec : Prop :=
  ∀ [_S : ExtSemantics Fs.fsExt] [_ok : Fs.FsSemOk] [_hX : HasExt Fs.fsExt] (key : GoString),
  {{ (True : IProp GF) }}
    (App (Val (@! syscall.envGet)) (Val #key))
  {{ RET #(Fs.fsEnv (L := hG.goose_localGS) key); True }}

end spec

end EtcdGrove
end Perennial
