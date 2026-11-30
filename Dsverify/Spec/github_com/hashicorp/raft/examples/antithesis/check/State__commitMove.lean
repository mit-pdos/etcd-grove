/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): B 353 `IF moved THEN LateCommit(n, ev.commit) ELSE UNCHANGED commitIndex`: `State.commitMove`'s successor (`ns` itself, or a copy), owned, where defined.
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

/-- B 353 `IF moved THEN LateCommit(n, ev.commit) ELSE UNCHANGED commitIndex`: `State.commitMove`'s successor (`ns` itself, or a copy), owned, where defined. -/
abbrev State.commitMove.spec : Prop :=
  ∀ (p : Loc) (s : State) (np : Loc) (ns : State) (k : w64) (e : Loc) (ev : Event) (o : Option State),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      stateRO p s ∗
      stateOwn np ns ∗
      eventRO e ev ∗
      ⌜0 ≤ sint.Z k ∧ sint.Z k < s.cfg.server.length ∧ ns.cfg = s.cfg ∧ Config.Bounded s.cfg ∧ s.commitMove ns (sint.nat k) ev = .ok o⌝ }}
    (App (App (App (Val (p @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.State.ty @!! go!"commitMove")) (Val #np)) (Val #k)) (Val #e))
  {{ (q : Loc) (ok : Bool), RET (PairV #q #ok); succOwn q ok o }}

end spec

end HraftCheck
end EtcdGrove
end Perennial
