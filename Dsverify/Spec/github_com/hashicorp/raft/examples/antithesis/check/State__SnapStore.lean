/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): B 517-552 `SnapStore(n, ev)`: `State.snapStore`'s successor, owned, or `ok = false` where it is `none`, where defined, within budget.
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

/-- B 517-552 `SnapStore(n, ev)`: `State.snapStore`'s successor, owned, or `ok = false` where it is `none`, where defined, within budget. -/
abbrev State.SnapStore.spec : Prop :=
  ∀ (p : Loc) (s : State) (n : Str) (e : Loc) (ev : Event) (o : Option State),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      stateRO p s ∗
      eventRO e ev ∗
      ⌜s.BoundedFor ev ∧ s.snapStore n ev = .ok o⌝ }}
    (App (App (Val (p @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.State.ty @!! go!"SnapStore")) (Val #n)) (Val #e))
  {{ (q : Loc) (ok : Bool), RET (PairV #q #ok); succOwn q ok o }}

end spec

end HraftCheck
end EtcdGrove
end Perennial
