/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30): `tracer.Tracer.commitIndex`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__commitIndex
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__raftOrNil
public import Dsverify.Spec.github_com.hashicorp.raft.Raft__CommitIndex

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

set_option goose.wp.extras true

theorem Tracer.commitIndex.wp_proof (wp_raftOrNil : Tracer.raftOrNil.spec (GF := GF))
    (wp_CommitIndex : github_com.hashicorp.raft.Raft.CommitIndex.spec (GF := GF) (hG := hG)) :
    Tracer.commitIndex.spec (GF := GF) := by
  intro t tc γa
  wp_start as #Ht
  ihave #Hpr : isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft $$ []
  · iPkgInit
  wp_auto
  ihave #Hdf : (⌜false = true⌝ -∗ attDone t tc γa) $$ []
  · iapply attDone_false
  wp_apply wp_raftOrNil t tc γa false $$ [$Ht $Hdf] as %r Hr
  (try wp_auto)
  icases Hr with (%hn | ⟨%hrn, %nm, #Hraft, -⟩)
  · subst hn
    (try wp_auto)
    iapply HΦ
    unfold github_com.hashicorp.raft.cidxProv
    ileft
    ipureintro; rfl
  · wp_if_destruct
    · (try wp_auto)
      iapply HΦ
      unfold github_com.hashicorp.raft.cidxProv
      ileft
      ipureintro; rfl
    · imod (monoNatLbOwn_0 (GF := GF) tc.rc.dur.ci) with #H0
      wp_apply wp_CommitIndex r tc.γ { tc.rc with names := nm } tc.i 0 $$ [$Hraft $H0] as %c ⟨#Hc, -⟩
      (try wp_auto)
      iapply HΦ
      iapply cidxProv_names $$ Hc

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial
