/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): M 73 `TermAt(l, k)`: `termAt`.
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

/-- M 73 `TermAt(l, k)`: `termAt`. -/
abbrev TermAt.spec : Prop :=
  ∀ (sl : GoSlice) (l : List Entry) (k : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      logRO sl l }}
    (App (App (Val (@! github_com.hashicorp.raft.examples.antithesis.check.TermAt)) (Val #sl)) (Val #k))
  {{ (w : w64), RET #w; ⌜sint.Z w = termAt l (sint.Z k)⌝ }}

end spec

end HraftCheck
end EtcdGrove
end Perennial
