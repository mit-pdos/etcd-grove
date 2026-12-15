/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30): `tracer.Tracer.reportRole`'s proof.
-/
module

public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__reportRole
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.evRole
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Sink__Emit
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
variable [rsem : github_com.hashicorp.raft.Assumptions]

set_option goose.wp.extras true

theorem Tracer.reportRole.wp_proof (wp_evRole : evRole.spec (GF := GF))
    (wp_Emit : Sink.Emit.spec (GF := GF))
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG)) :
    Tracer.reportRole.spec (GF := GF) := by
  intro t tc γa role Q
  wp_start as ⟨#Ht, Hstep⟩
  iunfold isTracer at Ht
  icases Ht with ⟨%s, %ch, %rm, %fm, #Hs, #Hsink, -, -, #Hrm, #Hrl, -, -⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  wp_auto
  icases Hrl with ⟨%γHrl, #Hrl⟩
  wp_apply wp_Lock _ rm (roleInv t tc) as ⟨Hown, Hinv⟩
  · iexact Hrl
  iunfold roleInv at Hinv
  icases Hinv with ⟨%old, Hlr, HR⟩
  iunfold roleStep at Hstep
  ihave Hst := Hstep $$ %old HR
  (try wp_auto)
  wp_if_destruct
  · icases Hst with ⟨Hst, -⟩
    imod Hst $$ %Hif.symm with ⟨HR, HQ⟩
    (try wp_auto)
    wp_apply wp_Unlock _ rm (roleInv t tc) $$ [Hown Hlr HR]
    · iframe Hrl Hown
      inext
      iunfold roleInv
      iexists old
      iframe
    (try wp_auto)
    iapply HΦ
    iframe
  · icases Hst with ⟨-, Hst⟩
    ihave Hst := Hst $$ %(fun h => Hif h.symm)
    (try wp_auto)
    wp_apply wp_evRole as %p Hp
    wp_apply wp_Emit s tc.sc p (evRoleV role) iprop(tc.roleR role ∗ Q) $$ [Hp Hst] as ⟨-, HR, HQ⟩
    · iframe Hsink Hp
      iexact Hst
    (try wp_auto)
    wp_apply wp_Unlock _ rm (roleInv t tc) $$ [Hown Hlr HR]
    · iframe Hrl Hown
      inext
      iunfold roleInv
      iexists role
      iframe
    (try wp_auto)
    iapply HΦ
    iframe

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial
