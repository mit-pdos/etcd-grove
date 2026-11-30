/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper tx): `tracer.tracedFSM.Restore`'s spec.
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

/-- `f.Restore(rd)`: the store's (`isFSM`'s `Restore`; not reported). -/
abbrev github_com.hashicorp.raft.examples.antithesis.tracer.tracedFSM.Restore.spec : Prop :=
  ∀ (f t : Loc) (tc : TracerCtx GF) (γa : ChanNames) (s : Loc) (fsmOwn : Nat → IProp GF)
    (respP : Nat → GoInterface → IProp GF) (snapP : Nat → List w8 → IProp GF) (k0 x : Nat)
    (rd : GoInterfaceOk) (R : List w8 → IProp GF) (b : List w8) (eof : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer ∗ isTFSM f t tc γa s ∗ isFSM (interface.mk (go.GoType.PointerType github_com.hashicorp.raft.examples.hraftnet.service.Store.ty) #s) tc.γ tc.rc.hk tc.i fsmOwn respP snapP (github_com.hashicorp.raft.cidxLb tc.rc) ∗ fsmOwn k0 ∗ ⌜k0 ≤ x⌝ ∗ ⌜tc.rc.hk.noSnap = false⌝ ∗ globalAddr io.EOF ↦□ eof ∗
      github_com.hashicorp.raft.readCloserOk rd R eof ∗ R b ∗ snapP x b }}
    (App (Val (f @!! go.GoType.PointerType github_com.hashicorp.raft.examples.antithesis.tracer.tracedFSM.ty @!! go!"Restore")) (Val #(GoInterface.ok rd)))
  {{ RET #interface.nil; ∃ (k0' : Nat) (r : GoInterface), fsmOwn k0' ∗ ⌜k0' ≤ x⌝ ∗
      github_com.hashicorp.raft.noCmdBetween tc.γ k0' (x + 1) ∗ (⌜k0' = 0⌝ ∨ respP k0' r) }}

end spec

end Perennial
