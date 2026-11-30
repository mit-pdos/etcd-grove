/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): B 765-790 `Step` (without its guard): `State.step`'s successor, owned, and the step's notes, or `ok = false` where it is `none`, where defined, within budget.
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

/-- B 765-790 `Step` (without its guard): `State.step`'s successor, owned, and the step's notes, or `ok = false` where it is `none`, where defined, within budget. -/
abbrev State.Step.spec : Prop :=
  ∀ (p : Loc) (s : State) (e : Loc) (ev : Event) (o : Option (State × SSet)),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      stateRO p s ∗
      eventRO e ev ∗
      ⌜s.BoundedFor ev ∧ s.step ev = .ok o⌝ }}
    (App (Val (p @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.State.ty @!! go!"Step")) (Val #e))
  {{ (q : Loc) (nl : GoSlice) (ok : Bool), RET (PairV (PairV #q #nl) #ok); (match o with | none => ⌜ok = false⌝ | some (s', xs) => ⌜ok = true⌝ ∗ stateOwn q s' ∗ strsRO nl xs) }}

end spec

end HraftCheck
end EtcdGrove
end Perennial
