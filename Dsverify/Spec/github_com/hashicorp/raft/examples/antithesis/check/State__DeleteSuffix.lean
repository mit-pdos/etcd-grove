/-
Lean-first (no Rocq counterpart). #68 H1 W0 (2026-11-29): M 313-325 `DeleteSuffix`: `State.deleteSuffix`'s successor, owned, or `ok = false` where it is `none` (where defined).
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

/-- M 313-325 `DeleteSuffix`: `State.deleteSuffix`'s successor, owned, or `ok = false` where it is `none` (where defined). -/
abbrev State.DeleteSuffix.spec : Prop :=
  ∀ (p : Loc) (s : State) (k : w64) (g : G.Fact) (m : Fact) (q : w64) (o : Option State),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.check ∗
      stateRO p s ∗
      factRO g m ∗
      ⌜0 ≤ sint.Z k ∧ sint.Z k < s.cfg.server.length ∧ s.Bounded ∧ bigOk m.prevLogIndex ∧ (m.entries.length : Int) < numBound ∧ bigOk (sint.Z q) ∧ s.deleteSuffix (sint.nat k) m (sint.Z q) = .ok o⌝ }}
    (App (App (App (Val (p @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.check.State.ty @!! go!"DeleteSuffix")) (Val #k)) (Val #g)) (Val #q))
  {{ (q : Loc) (ok : Bool), RET (PairV #q #ok); succOwn q ok o }}

end spec

end HraftCheck
end EtcdGrove
end Perennial
