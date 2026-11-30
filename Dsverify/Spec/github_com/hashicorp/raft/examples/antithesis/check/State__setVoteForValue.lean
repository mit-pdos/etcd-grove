/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): M 197-201 `SetVoteFor(i, c)` for the reported value: `State.setVoteForValue`'s successor, owned, where defined.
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

/-- M 197-201 `SetVoteFor(i, c)` for the reported value: `State.setVoteForValue`'s successor, owned, where defined. -/
abbrev State.setVoteForValue.spec : Prop :=
  ∀ (p : Loc) (s : State) (k : w64) (g : G.Scalar) (v : Scalar) (o : Option State),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      stateRO p s ∗
      ⌜0 ≤ sint.Z k ∧ sint.Z k < s.cfg.server.length ∧ scalarRel g v ∧ s.setVoteForValue (sint.nat k) v = .ok o⌝ }}
    (App (App (Val (p @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.State.ty @!! go!"setVoteForValue")) (Val #k)) (Val #g))
  {{ (q : Loc) (ok : Bool), RET (PairV #q #ok); succOwn q ok o }}

end spec

end HraftCheck
end EtcdGrove
end Perennial
