/-
Lean-first (no Rocq counterpart). #68 H1 (2026-11-29): `s.BecomeFollower(k)` (M 104-107): `State.becomeFollower`.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.Rep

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

/-- `s.BecomeFollower(k)` (M 104-107): the successor `State.becomeFollower s k`, owned. -/
abbrev State.BecomeFollower.spec : Prop := NodeStepSpec (GF := GF) go!"BecomeFollower" State.becomeFollower

end spec

end HraftCheck
end EtcdGrove
end Perennial
