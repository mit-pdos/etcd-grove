/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): `Max(a, b)`: `imax`.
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

/-- `Max(a, b)`: `imax`. -/
abbrev Max.spec : Prop :=
  ∀ (a b : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check }}
    (App (App (Val (@! github_com.hashicorp.raft.examples.antithesis.check.Max)) (Val #a)) (Val #b))
  {{ (w : w64), RET #w; ⌜sint.Z w = imax (sint.Z a) (sint.Z b)⌝ }}

end spec

end HraftCheck
end EtcdGrove
end Perennial
