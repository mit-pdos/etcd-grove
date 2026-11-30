/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): B 670-712 `chain'`, `termLen'`, `srvLen'`, `viol'`: `State.track`'s successor (from `ns`, consumed), owned, where defined.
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

/-- B 670-712 `chain'`, `termLen'`, `srvLen'`, `viol'`: `State.track`'s successor (from `ns`, consumed), owned, where defined. -/
abbrev State.Track.spec : Prop :=
  ∀ (p : Loc) (s : State) (np : Loc) (ns : State) (n : Str) (e : Loc) (ev : Event) (s' : State),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      stateRO p s ∗
      stateOwn np ns ∗
      eventRO e ev ∗
      ⌜s.BoundedFor ev ∧ ns.cfg = s.cfg ∧ s.track ns n ev = .ok s'⌝ }}
    (App (App (App (Val (p @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.State.ty @!! go!"Track")) (Val #np)) (Val #n)) (Val #e))
  {{ (q : Loc), RET #q; stateOwn q s' }}

end spec

end HraftCheck
end EtcdGrove
end Perennial
