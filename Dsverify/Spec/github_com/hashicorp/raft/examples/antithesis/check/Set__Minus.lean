/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): `s \ t`: `SSet.minus`.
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

/-- `s \ t`: `SSet.minus`. -/
abbrev Set.Minus.spec : Prop :=
  ∀ (sl : GoSlice) (xs : SSet) (tl : GoSlice) (ys : SSet),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      strsRO sl xs ∗
      strsRO tl ys }}
    (App (Val (sl @!! github_com.hashicorp.raft.examples.antithesis.check.Set'.ty @!! go!"Minus")) (Val #tl))
  {{ (u : GoSlice), RET #u; strsRO u (xs.minus ys) }}

end spec

end HraftCheck
end EtcdGrove
end Perennial
