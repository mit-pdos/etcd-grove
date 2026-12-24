/-
`syscall.Environ()` (this repository's `syscall`, project `bboltfs`): its Go model (`models/syscall/model.go`,
Go's body over a copy of the environment read through the primitive `envAt`) returns a fresh slice of the
entries of the environment the process was launched with (`envList` of `Fs.fsEnviron`: in order, without
the empty ones and those whose key an earlier entry has). `envOf_mem_envList` and `eq_of_mem_envList` relate
them to `syscall.Getenv`'s values. Every entry is no longer than the address space (`copyenv` takes the
`len` of each: `wp_string_len_maxAddr`). Proved in `Proof/syscall/Environ.lean`. Lean-first.
-/
module

public import GooseLang.Ext.Fs.World
public import Code.syscall
public import Proof.syscall.EnvList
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
`syscall.Getenv.spec`. -/
abbrev syscall.Environ.spec : Prop :=
  ∀ [_S : ExtSemantics Fs.fsExt] [_ok : Fs.FsSemOk] [_hX : HasExt Fs.fsExt],
  {{ (True : IProp GF) }}
    (App (Val (@! syscall.Environ)) (Val #()))
  {{ (sl : GoSlice), RET #sl;
      sl ↦* envList (Fs.fsEnviron (L := hG.goose_localGS)) ∗ ownSliceCap GoString sl (DFrac.own 1) ∗
      ⌜∀ e ∈ envList (Fs.fsEnviron (L := hG.goose_localGS)), (e.length : Int) ≤ maxAddr⌝ }}

end spec

end EtcdGrove
end Perennial
