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
  intro t tc γa k
  wp_start as ⟨#Ht, Hk⟩
  ihave #Hpr : isPkgInit (PROP := IProp GF) pkg_id.github_com.hashicorp.raft $$ []
  · iPkgInit
  wp_auto
  -- (#68 H2b, helper hc: FC2) `k = 0`, or attached with raft's lower bound
  icases Hk with (%hk0 | ⟨#Hatt, #Hlb⟩)
  · subst hk0
    ihave #Hdf : (⌜false = true⌝ -∗ attDone t tc γa) $$ []
    · iapply attDone_false
    wp_apply wp_raftOrNil t tc γa false $$ [$Ht $Hdf] as %r Hr
    (try wp_auto)
    icases Hr with (%hn | ⟨%hrn, %nm, #Hraft, -⟩)
    · subst hn
      (try wp_auto)
      iapply HΦ
      unfold github_com.hashicorp.raft.cidxProv
      isplitl; · ileft; ipureintro; rfl
      ipureintro; omega
    · wp_if_destruct
      · (try wp_auto)
        iapply HΦ
        unfold github_com.hashicorp.raft.cidxProv
        isplitl; · ileft; ipureintro; rfl
        ipureintro; omega
      · imod (monoNatLbOwn_0 (GF := GF) tc.rc.dur.ci) with #H0
        wp_apply wp_CommitIndex r tc.γ { tc.rc with names := nm } tc.i 0 $$ [$Hraft $H0] as %c ⟨#Hc, -⟩
        (try wp_auto)
        iapply HΦ
        isplitl; · iapply cidxProv_names $$ Hc
        ipureintro; omega
  · ihave #Hdt : (⌜true = true⌝ -∗ attDone t tc γa) $$ []
    · iintro -; iexact Hatt
    wp_apply wp_raftOrNil t tc γa true $$ [$Ht $Hdt] as %r Hr
    (try wp_auto)
    icases Hr with (Hf | ⟨%hrn, %nm, #Hraft, -⟩)
    · iexfalso; iexact Hf
    · wp_if_destruct
      · exfalso; apply hrn; simp_all
      · wp_apply wp_CommitIndex r tc.γ { tc.rc with names := nm } tc.i k $$ [$Hraft $Hlb] as %c ⟨#Hc, %hkc⟩
        (try wp_auto)
        iapply HΦ
        isplitl; · iapply cidxProv_names $$ Hc
        ipureintro; exact hkc

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial
