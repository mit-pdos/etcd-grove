/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): `Min(a, b)`: `imin`.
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

/-- `Min(a, b)`: `imin`. -/
abbrev Min.spec : Prop :=
  ∀ (a b : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check }}
    (App (App (Val (@! github_com.hashicorp.raft.examples.antithesis.check.Min)) (Val #a)) (Val #b))
  {{ (w : w64), RET #w; ⌜sint.Z w = imin (sint.Z a) (sint.Z b)⌝ }}

end spec

end HraftCheck
end EtcdGrove
end Perennial
