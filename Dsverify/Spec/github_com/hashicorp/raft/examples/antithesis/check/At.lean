/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): `l[k]`: `atE l k`, where defined (elsewhere: an `EvalError`).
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

/-- `l[k]`: `atE l k`, where defined (elsewhere: an `EvalError`). -/
abbrev At.spec : Prop :=
  ∀ (sl : GoSlice) (l : List Entry) (k : w64) (x : Entry),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      logRO sl l ∗
      ⌜atE l (sint.Z k) = .ok x⌝ }}
    (App (App (Val (@! github_com.hashicorp.raft.examples.antithesis.check.At)) (Val #sl)) (Val #k))
  {{ (g : G.Entry), RET #g; ⌜entryRel g x⌝ }}

end spec

end HraftCheck
end EtcdGrove
end Perennial
