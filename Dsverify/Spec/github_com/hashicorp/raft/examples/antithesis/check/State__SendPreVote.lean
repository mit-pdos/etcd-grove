/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): M 124-128 `SendPreVote`: `State.sendPreVote`'s successor, owned, or `ok = false` where it is `none`.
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

/-- M 124-128 `SendPreVote`: `State.sendPreVote`'s successor, owned, or `ok = false` where it is `none`. -/
abbrev State.SendPreVote.spec : Prop :=
  ∀ (p : Loc) (s : State) (k : w64) (o : Option State),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      stateRO p s ∗
      ⌜0 ≤ sint.Z k ∧ sint.Z k < s.cfg.server.length ∧ s.Bounded ∧ s.sendPreVote (sint.nat k) = o⌝ }}
    (App (Val (p @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.State.ty @!! go!"SendPreVote")) (Val #k))
  {{ (q : Loc) (ok : Bool), RET (PairV #q #ok); succOwn q ok o }}

end spec

end HraftCheck
end EtcdGrove
end Perennial
