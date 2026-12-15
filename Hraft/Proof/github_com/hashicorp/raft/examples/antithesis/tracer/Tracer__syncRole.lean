/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30): `tracer.Tracer.syncRole`'s proof.
-/
module

public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__syncRole
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__raftOrNil
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.roleName
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.evRole
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Sink__Emit
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__flushReply
public import Hraft.Spec.github_com.hashicorp.raft.Raft__State
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.hashicorp.raft.examples.antithesis.tracer

open EtcdGrove.HraftCheck EtcdGrove.HraftTrace EtcdGrove.HraftCollect
open github_com.hashicorp.raft.examples.antithesis (ReportV encReport reportOwn)

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]
variable [rsem : github_com.hashicorp.raft.Assumptions] [hRB : ReceiptBoundLe GF (2 ^ 62)]
variable [π : Net.NetProtoGS] [net.rpc.Assumptions] [net.Assumptions]

set_option goose.wp.extras true

theorem Tracer.syncRole.wp_proof (wp_raftOrNil : Tracer.raftOrNil.spec (GF := GF))
    (wp_State : github_com.hashicorp.raft.Raft.State.spec (GF := GF) (hG := hG))
    (wp_roleName : roleName.spec (GF := GF)) (wp_evRole : evRole.spec (GF := GF))
    (wp_Emit : Sink.Emit.spec (GF := GF)) (wp_flushReply : Tracer.flushReply.spec (GF := GF))
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG)) :
    Tracer.syncRole.spec (GF := GF) := by
  intro t tc γa dn Q
  wp_start as ⟨#Ht, Hdn, HQs⟩
  ihave #Ht' := Ht
  iunfold isTracer at Ht'
  icases Ht' with ⟨%s, %ch, %rm, %fm, #Hs, #Hsink, -, -, #Hrm, #Hrl, -, -⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hpr : isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_raftOrNil t tc γa dn $$ [$Ht $Hdn] as %r Hr
  (try wp_auto)
  icases Hr with (⟨%hn, %hdn⟩ | ⟨%Hrnn, %nm, #Hraft, #Hreg⟩)
  · subst hn hdn
    (try wp_auto)
    unfold syncArg
    icases HQs with ⟨HQ, -⟩
    iapply HΦ
    iframe
  ihave Hstep : syncStep tc Q $$ [HQs]
  · cases dn
    · unfold syncArg; icases HQs with ⟨-, H⟩; iexact H
    · unfold syncArg; iexact HQs
  wp_if_destruct
  · exfalso
    first | exact Hrnn Hif | exact Hif Hrnn | exact Hrnn (of_decide_eq_true Hif) | exact Hrnn (by simpa using Hif)
  (try wp_auto)
  icases Hrl with ⟨%γHrl, #Hrl⟩
  wp_apply wp_Lock _ rm (roleInv t tc) as ⟨Hown, Hinv⟩
  · iexact Hrl
  (try wp_auto)
  iunfold roleInv at Hinv
  icases Hinv with ⟨%old, Hlr, HR⟩
  iunfold syncStep at Hstep
  ihave #Hex : (∃ (r' : Loc) (nm' : github_com.hashicorp.raft.RNames),
      github_com.hashicorp.raft.isRaft r' tc.γ { tc.rc with names := nm' } tc.i) $$ []
  · iexists r, nm; iexact Hraft
  ihave Hpk := Hstep $$ %old HR Hex Hreg
  wp_apply wp_State.2.2 r tc.γ { tc.rc with names := nm } tc.i
    (fun st => iprop(∃ P' : IProp GF, flushArg tc P' ∗ (P' -∗ roleStep1 tc old (roleNameV (uint.nat st)) Q)))
    $$ [$Hraft Hpk] as %st Hst
  · iexact Hpk
  wp_apply wp_roleName st
  (try wp_auto)
  icases Hst with ⟨%P', Hf, Hst⟩
  wp_apply wp_flushReply t tc γa false P' $$ [Hf] as %b ⟨-, HP⟩
  · iframe Ht Hf
    ileft; ipureintro; rfl
  ihave Hst := Hst $$ HP
  iunfold roleStep1 at Hst
  (try wp_auto)
  wp_if_destruct
  · icases Hst with ⟨Hst, -⟩
    imod Hst $$ [] with ⟨HR, HQ⟩
    · ipureintro; trivial
    (try wp_auto)
    wp_apply wp_Unlock _ rm (roleInv t tc) $$ [Hown Hlr HR]
    · iframe Hrl Hown
      inext
      iunfold roleInv
      iexists (roleNameV (uint.nat st))
      iframe
    (try wp_auto)
    iapply HΦ
    iframe
  · icases Hst with ⟨-, Hst⟩
    ihave Hst := Hst $$ %(fun h => Hif h.symm)
    (try wp_auto)
    wp_apply wp_evRole as %p Hp
    wp_apply wp_Emit s tc.sc p (evRoleV (roleNameV (uint.nat st))) iprop(tc.roleR (roleNameV (uint.nat st)) ∗ Q) $$ [Hp Hst] as ⟨-, HR, HQ⟩
    · iframe Hsink Hp
      iexact Hst
    (try wp_auto)
    wp_apply wp_Unlock _ rm (roleInv t tc) $$ [Hown Hlr HR]
    · iframe Hrl Hown
      inext
      iunfold roleInv
      iexists (roleNameV (uint.nat st))
      iframe
    (try wp_auto)
    iapply HΦ
    iframe

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial
