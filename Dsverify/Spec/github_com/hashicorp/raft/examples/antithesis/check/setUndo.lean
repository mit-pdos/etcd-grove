/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): `[a EXCEPT ![k] = v]`: `setUndo` (a new slice; `a` itself for `k < 0`).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.SpecVocab

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.check.Assumptions]

/-- `[a EXCEPT ![k] = v]`: `setUndo` (a new slice; `a` itself for `k < 0`). -/
abbrev setUndo.spec : Prop :=
  ∀ (a : GoSlice) (xs : List (Option Undo)) (k : w64) (vp : Loc) (v : Option Undo),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      undosRO a xs ∗
      undoRO vp v ∗
      ⌜sint.Z k < xs.length⌝ }}
    (App (App (App (Val (@! github_com.hashicorp.raft.examples.antithesis.check.setUndo)) (Val #a)) (Val #k)) (Val #vp))
  {{ (out : GoSlice), RET #out; undosRO out (setUndo xs (sint.Z k) v) }}

end spec

end HraftCheck
end EtcdGrove
end Perennial
