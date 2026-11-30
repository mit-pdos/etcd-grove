/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): B 101-107, `Recovered`'s LET: `State.recoveredTail`, where defined.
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

/-- B 101-107, `Recovered`'s LET: `State.recoveredTail`, where defined. -/
abbrev State.recoveredTail.spec : Prop :=
  ∀ (p : Loc) (s : State) (k : w64) (e : Loc) (ev : Event) (ll : GoSlice) (l : List Entry) (snl : GoSlice) (sn : List Entry) (b : w64) (r : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      stateRO p s ∗
      eventRO e ev ∗
      logRO ll l ∗
      logRO snl sn ∗
      ⌜0 ≤ sint.Z k ∧ sint.Z k < s.cfg.server.length ∧ s.Bounded ∧ bigOk (sint.Z b) ∧ s.recoveredTail (sint.nat k) ev l sn (sint.Z b) = .ok r⌝ }}
    (App (App (App (App (App (Val (p @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.State.ty @!! go!"recoveredTail")) (Val #k)) (Val #e)) (Val #ll)) (Val #snl)) (Val #b))
  {{ RET #r; True }}

end spec

end HraftCheck
end EtcdGrove
end Perennial
