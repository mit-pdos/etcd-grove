/-
`os.Environ()` (this repository's `os`, project `bboltfs`): translated with its body
(`return syscall.Environ()`), it returns a fresh slice of the entries of the environment the process was
launched with (`envList` of `Fs.fsEnviron`, the machine's `OsState.environ`), the one `os.Getenv` reads
(`Spec/os/Getenv.lean`; `envOf_mem_envList`, `eq_of_mem_envList`). Every entry is a string in memory,
so no longer than the address space. Proved in `Proof/os/Environ.lean`, over `syscall.Environ`'s. Lean-first.
-/
module

public import GooseLang.Ext.Fs.World
public import Code.os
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
`os.Getenv.spec`. -/
abbrev os.Environ.spec : Prop :=
  ∀ [_S : ExtSemantics Fs.fsExt] [_ok : Fs.FsSemOk] [_hX : HasExt Fs.fsExt],
  {{ (True : IProp GF) }}
    (App (Val (@! os.Environ)) (Val #()))
  {{ (sl : GoSlice), RET #sl;
      sl ↦* envList (Fs.fsEnviron (L := hG.goose_localGS)) ∗ ownSliceCap GoString sl (DFrac.own 1) ∗
      ⌜∀ e ∈ envList (Fs.fsEnviron (L := hG.goose_localGS)), (e.length : Int) ≤ maxAddr⌝ }}

end spec

end EtcdGrove
end Perennial
