/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): B 60-62 `SnapFacts(n, src, q)`: `State.snapFacts`, where defined.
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

/-- B 60-62 `SnapFacts(n, src, q)`: `State.snapFacts`, where defined. -/
abbrev State.SnapFacts.spec : Prop :=
  ∀ (p : Loc) (s : State) (n src : Str) (qp : Loc) (q : Req) (fs : List Fact),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      stateRO p s ∗
      reqPtrRO qp q ∗
      ⌜s.snapFacts n src q = .ok fs⌝ }}
    (App (App (App (Val (p @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.State.ty @!! go!"SnapFacts")) (Val #n)) (Val #src)) (Val #qp))
  {{ (u : GoSlice), RET #u; factsRO u fs }}

end spec

end HraftCheck
end EtcdGrove
end Perennial
