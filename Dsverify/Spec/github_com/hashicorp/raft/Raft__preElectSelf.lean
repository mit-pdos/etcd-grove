/-
Ported from dsverify-lab examples/hraft/proof/HrVerify/Spec/github_com/hashicorp/raft/Raft__preElectSelf.lean (241f27e).
-/
/-
`raft.(*Raft).preElectSelf`'s spec (main goroutine; internal to MAIN-C). Asks every other voter
for a pre-vote of term `s.term + 1` (no protocol effect) and returns the pre-vote channel.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.main.MainCLemmas
public import Dsverify.Proof.github_com.hashicorp.raft.iface.Net

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std
open github_com.hashicorp.raft github_com.hashicorp.raft.gprot github_com.hashicorp.raft.proto

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.Assumptions]

/-- `(*Raft).preElectSelf()`: asks each voter of its latest configuration (`cfgOfC γ.cv s.log`) for its
pre-vote; the answers come on the returned channel (`pvP`), (#68 H2 R3) each with its voter's token of
this pre-election (`γp`), which `runCandidate` counts (`pvTally`). (#68 H2b, helper la) Called only with pre-vote
enabled (`rc.pvd = false`, `runCandidate`'s check), which the transport's `RequestPreVote` takes (`pvOwn`). -/
abbrev github_com.hashicorp.raft.Raft.preElectSelf.spec : Prop :=
  ∀ (r : Loc) (γ : GNames) (rc : RCtx GF) (i : SID) (s : SState) (tid : Nat) (b : Bool) (o : Option (Nat × Nat × Nat × Nat)),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft ∗ isRaft r γ rc i ∗
      mainOwnAtV r γ rc i s stCandidate b o ∗ ⌜rc.pvd = false⌝ ∗ rtok tid }}
    (App (Val (r @!! go.GoType.PointerType Raft.ty @!! go!"preElectSelf")) (Val #()))
  {{ (ch : Loc), RET #ch; ∃ (γp : GName) (γc : ChanNames) (e : Nat),
      mainOwnAtV r γ rc i s stCandidate b (some (e, s.term + 1, s.log.length, lastTerm s.log)) ∗
      isChanBag (V := Loc) γc ch (pvP γ rc.hk i (s.term + 1) (cfgOfC γ.cv s.log) γp e) ∗ rtok tid }}

end spec

end Perennial
