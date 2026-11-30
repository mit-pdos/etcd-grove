/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): `s \ t`: `factsMinus`.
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

/-- `s \ t`: `factsMinus`. -/
abbrev factsMinus.spec : Prop :=
  ∀ (sl : GoSlice) (fs : List Fact) (tl : GoSlice) (ts : List Fact),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      factsRO sl fs ∗
      factsRO tl ts }}
    (App (App (Val (@! github_com.hashicorp.raft.examples.antithesis.check.factsMinus)) (Val #sl)) (Val #tl))
  {{ (u : GoSlice), RET #u; factsRO u (factsMinus fs ts) }}

end spec

end HraftCheck
end EtcdGrove
end Perennial
