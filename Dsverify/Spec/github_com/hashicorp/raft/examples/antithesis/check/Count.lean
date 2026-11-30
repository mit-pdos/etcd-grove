/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): B 577 `Count(f, m)`: `count`.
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

/-- B 577 `Count(f, m)`: `count`. -/
abbrev Count.spec : Prop :=
  ∀ (sl : GoSlice) (ds : List DoneItem) (g : G.Fact) (m : Fact),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      doneItemsRO sl ds ∗
      factRO g m }}
    (App (App (Val (@! github_com.hashicorp.raft.examples.antithesis.check.Count)) (Val #sl)) (Val #g))
  {{ (w : w64), RET #w; ⌜sint.Z w = count ds m⌝ }}

end spec

end HraftCheck
end EtcdGrove
end Perennial
