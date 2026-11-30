/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30, helper tx).

**The traced FSM meets raft's FSM contract** (`iface/FSM.lean`) over the store it wraps: `tfsm_isFSM`, from
the specs of its methods (hypotheses, which the linking module passes), with the caller's steps
(`syncLaw`, `applyLaw`). It is no `BatchingFSM` and no `ConfigurationStore` (`tfsm_types`), so its
`StoreConfiguration` row is vacuous. It meets `NewRaft`'s `fsmNotBatching` (`tfsm_fsmNotBatching`: raft's
`runFSM` skips configuration entries for an FSM that is no `ConfigurationStore`, helper rx 2026-11-30).
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.tracedFSM__Apply
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.tracedFSM__Snapshot
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.tracedFSM__Restore

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.hashicorp.raft.examples.antithesis.tracer

open EtcdGrove.HraftCheck EtcdGrove.HraftTrace EtcdGrove.HraftCollect
open github_com.hashicorp.raft (isFSM)

section fsm
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable [rsem : github_com.hashicorp.raft.Assumptions]

/-- `*tracedFSM` implements neither `BatchingFSM` nor `ConfigurationStore`. -/
theorem tfsm_types (f : Loc) :
    go.typeSetContains (interface.mk (go.GoType.PointerType tracedFSM.ty) #f).ty
        github_com.hashicorp.raft.BatchingFSM.ty = false ∧
      go.typeSetContains (interface.mk (go.GoType.PointerType tracedFSM.ty) #f).ty
        github_com.hashicorp.raft.ConfigurationStore.ty = false := by
  constructor <;> go_type_set

/-- The traced FSM meets `NewRaft`'s premise on the FSM's type. -/
theorem tfsm_fsmNotBatching (f : Loc) :
    github_com.hashicorp.raft.fsmNotBatching (interface.mk (go.GoType.PointerType tracedFSM.ty) #f) :=
  (tfsm_types f).1

/-- **The traced FSM `f` is server `i`'s FSM**, with the wrapped store's state, responses and snapshots. -/
theorem tfsm_isFSM (wp_Apply : tracedFSM.Apply.spec (GF := GF))
    (wp_Snapshot : tracedFSM.Snapshot.spec (GF := GF)) (wp_Restore : tracedFSM.Restore.spec (GF := GF))
    (f t : Loc) (tc : TracerCtx GF) (γa : ChanNames) (s : Loc) (fsmOwn : Nat → IProp GF)
    (respP : Nat → GoInterface → IProp GF) (snapP : Nat → List w8 → IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft.examples.antithesis.tracer ∗
      isTFSM f t tc γa s ∗
      isFSM (interface.mk (go.GoType.PointerType github_com.hashicorp.raft.examples.hraftnet.service.Store.ty) #s)
        tc.γ tc.rc.hk tc.i fsmOwn respP snapP (github_com.hashicorp.raft.cidxLb tc.rc) ∗ syncLaw tc ∗
        applyLaw tc fsmOwn ⊢
      isFSM (interface.mk (go.GoType.PointerType tracedFSM.ty) #f) tc.γ tc.rc.hk tc.i fsmOwn respP snapP
        (github_com.hashicorp.raft.cidxLb tc.rc) := by
  iintro ⟨#Hinit, #Hf, #Hin, #Hsync, #Happ⟩
  ihave #Hin' := Hin
  iunfold isFSM at Hin'
  icases Hin' with ⟨#Hrp, #Hsp, -, -, -, -⟩
  iunfold isFSM
  isplitr
  · iexact Hrp
  isplitr
  · iexact Hsp
  isplitr
  · imodintro
    iintro %l %k0 %k %e %Φ Hown #Hl %Hk #Hc #Hdur #HcL #Hnc HΦ
    iapply (wp_Apply f t tc γa s fsmOwn respP snapP l k0 k e) $$ [Hown]
    · iframe; iframe #; ipureintro; exact Hk
    inext
    iintro %r ⟨Hown, Hr⟩
    iapply HΦ $$ Hown Hr
  isplitr
  · imodintro
    iintro %k0 %x %r %Φ Hown %Hk0 #Hnc Hr HΦ
    iapply (wp_Snapshot f t tc γa s fsmOwn respP snapP k0 x r) $$ [Hown Hr]
    · iframe; iframe #; ipureintro; exact Hk0
    inext
    iintro %sn ⟨Hown, #Hsv⟩
    iapply HΦ $$ Hown Hsv
  isplitr
  · imodintro
    iintro %k0 %x %rd %R %b %eof %Φ Hown %Hk0 %Hns #Heof #Hrd HR Hsp' HΦ
    iapply (wp_Restore f t tc γa s fsmOwn respP snapP k0 x rd R b eof) $$ [Hown HR Hsp']
    · iframe; iframe #; ipureintro; exact ⟨Hk0, Hns⟩
    inext
    iintro ⟨%k0', %r, Hown, %Hk0', #Hnc, Hr⟩
    iapply HΦ $$ %k0' %r Hown %Hk0' Hnc Hr
  · imodintro
    iintro %hcs
    exfalso
    rw [(tfsm_types f).2] at hcs
    exact absurd hcs (by decide)

end fsm

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial
