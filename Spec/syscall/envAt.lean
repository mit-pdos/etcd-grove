/-
`syscall.envAt(i)` (this repository's `syscall`, project `bboltfs`): the primitive stub of `Environ`'s Go
model (`models/syscall/stubs.go`), whose trusted model is the Linux extension's `EnvAt`
(`TrustedCode/syscall.lean`): the `i`th entry of the environment the process was launched with
(`Fs.fsEnviron`, the machine's `OsState.environ`) and whether it has one. Proved in
`Proof/syscall/envAt.lean`. Lean-first.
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

/-- See the file header. For every registration of the Linux extension (`EnvAt` is its operation), as
`syscall.envGet.spec`. -/
abbrev syscall.envAt.spec : Prop :=
  ∀ [_S : ExtSemantics Fs.fsExt] [_ok : Fs.FsSemOk] [_hX : HasExt Fs.fsExt] (i : w64),
  {{ (True : IProp GF) }}
    (App (Val (@! syscall.envAt)) (Val #i))
  {{ RET (PairV #((Fs.fsEnviron (L := hG.goose_localGS)).getD i.toNat [])
        #(decide (i.toNat < (Fs.fsEnviron (L := hG.goose_localGS)).length))); True }}

end spec

end EtcdGrove
end Perennial
