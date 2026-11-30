/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper tx): `tracer.tracedFSM.Apply`'s spec.
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.tracer.TxDefs

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable [rsem : github_com.hashicorp.raft.Assumptions]

open EtcdGrove.HraftCheck EtcdGrove.HraftTrace EtcdGrove.HraftCollect github_com.hashicorp.raft.examples.antithesis.tracer
open github_com.hashicorp.raft (isFSM)

/-- `f.Apply(l)`: raft's `Apply` of the committed command `e` at `k` (`isFSM`'s premises): once
`Attach` has run, the role reported (the caller's `syncLaw`), then `fsm.apply` with the commit index raft
returns (the caller's `applyLaw`; #68 H2b, helper ci: at least `k`, raft's lower bound `cidxLb`), then the store's `Apply`.
(Helper fa) The traced FSM's state is the store's `fsmOwn` and the caller's FSM position `appH`, which the report
moves to `k`. -/
abbrev github_com.hashicorp.raft.examples.antithesis.tracer.tracedFSM.Apply.spec : Prop :=
  ∀ (f t : Loc) (tc : TracerCtx GF) (γa : ChanNames) (s : Loc) (fsmOwn appH : Nat → IProp GF)
    (respP : Nat → GoInterface → IProp GF) (snapP : Nat → List w8 → IProp GF)
    (l : Loc) (k0 k : Nat) (e : github_com.hashicorp.raft.proto.Entry),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer ∗ isTFSM f t tc γa s ∗ isFSM (interface.mk (go.GoType.PointerType github_com.hashicorp.raft.examples.hraftnet.service.Store.ty) #s) tc.γ tc.rc.hk tc.i fsmOwn respP snapP (github_com.hashicorp.raft.cidxLb tc.rc) ∗ syncLaw tc ∗ applyLaw tc appH ∗
      fsmOwn k0 ∗ appH k0 ∗ github_com.hashicorp.raft.logPtr l k e ∗ ⌜k0 < k ∧ e.kind = github_com.hashicorp.raft.proto.kCommand⌝ ∗
      github_com.hashicorp.raft.gprot.CIdx tc.γ k e ∗ github_com.hashicorp.raft.gprot.durLb tc.γ tc.i k ∗
      github_com.hashicorp.raft.cidxLb tc.rc k ∗ github_com.hashicorp.raft.noCmdBetween tc.γ k0 k }}
    (App (Val (f @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.tracer.tracedFSM.ty @!! go!"Apply")) (Val #l))
  {{ (r : GoInterface), RET #r; fsmOwn k ∗ appH k ∗ respP k r }}

end spec

end Perennial
