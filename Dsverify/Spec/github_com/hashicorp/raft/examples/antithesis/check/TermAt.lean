/-
Lean-first (no Rocq counterpart). #68 H1 (2026-11-29): `TermAt(l, k)` (M 73): `termAt`.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Rep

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

/-- `TermAt(l, k)` (M 73): `termAt l k`. -/
abbrev TermAt.spec : Prop :=
  ∀ (sl : GoSlice) (l : List Entry) (k : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗ logRO sl l }}
    (App (App (Val (@! github_com.hashicorp.raft.examples.antithesis.check.TermAt)) (Val #sl)) (Val #k))
  {{ (r : w64), RET #r; ⌜sint.Z r = termAt l (sint.Z k)⌝ }}

end spec

end HraftCheck
end EtcdGrove
end Perennial
