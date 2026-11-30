/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): `[x \in DOMAIN f \cup {t} |-> ...]`: `TermFn.with`.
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

/-- `[x \in DOMAIN f \cup {t} |-> ...]`: `TermFn.with`. -/
abbrev TermInts.With.spec : Prop :=
  ∀ (sl : GoSlice) (f : TermFn (Int)) (t : w64) (v : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      termIntsRO sl f ∗
      ⌜(f.length : Int) + 1 < 2 ^ 63⌝ }}
    (App (App (Val (sl @!! github_com.hashicorp.raft.examples.antithesis.check.TermInts.ty @!! go!"With")) (Val #t)) (Val #v))
  {{ (u : GoSlice), RET #u; termIntsRO u (f.with (sint.Z t) (sint.Z v)) }}

end spec

end HraftCheck
end EtcdGrove
end Perennial
