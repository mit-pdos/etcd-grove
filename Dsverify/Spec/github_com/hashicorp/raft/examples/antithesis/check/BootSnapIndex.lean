/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): B 84 `BootSnapIndex(ev)`: `bootSnapIndex`, where defined.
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

/-- B 84 `BootSnapIndex(ev)`: `bootSnapIndex`, where defined. -/
abbrev BootSnapIndex.spec : Prop :=
  ∀ (e : Loc) (ev : Event) (x : Int),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      eventRO e ev ∗
      ⌜bootSnapIndex ev = .ok x⌝ }}
    (App (Val (@! github_com.hashicorp.raft.examples.antithesis.check.BootSnapIndex)) (Val #e))
  {{ (w : w64), RET #w; ⌜sint.Z w = x⌝ }}

end spec

end HraftCheck
end EtcdGrove
end Perennial
