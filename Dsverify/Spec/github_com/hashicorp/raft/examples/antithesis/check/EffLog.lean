/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): B 90 `EffLog(l, sn, b)`: `effLog`.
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

/-- B 90 `EffLog(l, sn, b)`: `effLog`. -/
abbrev EffLog.spec : Prop :=
  ∀ (ll : GoSlice) (l : List Entry) (snl : GoSlice) (sn : List Entry) (b : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      logRO ll l ∗
      logRO snl sn }}
    (App (App (App (Val (@! github_com.hashicorp.raft.examples.antithesis.check.EffLog)) (Val #ll)) (Val #snl)) (Val #b))
  {{ (u : GoSlice), RET #u; logRO u (effLog l sn (sint.Z b)) }}

end spec

end HraftCheck
end EtcdGrove
end Perennial
