/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): B 265-280 `FromLed(n, ev, r)`: `State.fromLed`, where defined.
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

/-- B 265-280 `FromLed(n, ev, r)`: `State.fromLed`, where defined. -/
abbrev State.FromLed.spec : Prop :=
  ∀ (p : Loc) (s : State) (n : Str) (e : Loc) (ev : Event) (rp : Loc) (r : Req) (b : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      stateRO p s ∗
      eventRO e ev ∗
      reqPtrRO rp r ∗
      ⌜s.Bounded ∧ numOk r.prevLogIndex ∧ (r.entries.length : Int) < numBound ∧ s.fromLed n ev r = .ok b⌝ }}
    (App (App (App (Val (p @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.State.ty @!! go!"FromLed")) (Val #n)) (Val #e)) (Val #rp))
  {{ RET #b; True }}

end spec

end HraftCheck
end EtcdGrove
end Perennial
