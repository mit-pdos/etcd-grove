/-
Lean-first (no Rocq counterpart). #68 H2b (2026-11-30): `tracer.Tracer.raftOrNil`'s proof.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.tracer.Tracer__raftOrNil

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

theorem Tracer.raftOrNil.wp_proof : Tracer.raftOrNil.spec (GF := GF) := by
  intro t tc γa dn
  wp_start as ⟨#Ht, Hdn⟩
  iunfold isTracer at Ht
  icases Ht with ⟨%s, %ch, %rm, %fm, -, -, #Hch, #Hb, -, -, -, -⟩
  ihave #His := ownBroadcastChan_is_chan _ _ _ _ $$ Hb
  cases dn
  · -- (the caller does not know whether `Attach` has run)
    wp_auto_lc 1
    wp_apply_core (chan.wp_select_nonblocking_alt [iprop(True)]
      iprop((∀ r, ⌜r = null ∧ false = false⌝ ∨ ⌜r ≠ null⌝ ∗ (∃ nm : github_com.hashicorp.raft.RNames,
          github_com.hashicorp.raft.isRaft r tc.γ { tc.rc with names := nm } tc.i ∗ github_com.hashicorp.raft.obsRegW tc.rc) -∗ Φ #r) ∗
        «$res0_ptr» ↦ (Perennial.zero_val Loc) ∗ t_ptr ↦ t ∗ £ 1)) $$ [] [HΦ «$res0» t Hlc1]
    · isplitl
      · iintro ⟨HΦ, Hres, Ht, Hlc1⟩
        simp only [chan.nonblockingAltClausePre]
        iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, ch, γa
        isplitr
        · ipureintro; rfl
        isplitr
        · iexact His
        iapply ownBroadcastChan_nonblocking_receive (cl := .Unknown) _ _ _ _ _ $$ Hb
        isplit
        · iintro Hd
          imod broadcast_chan_done _ _ _ $$ Hlc1 Hd with #HQ
          iunfold attP at HQ
          icases HQ with ⟨%r, %nm, #Hr, %Hrnn, #Hraft, #Hreg⟩
          wp_auto
          iapply HΦ
          iright
          isplitr
          · ipureintro; exact Hrnn
          iexists nm
          iframe Hraft Hreg
        · iintro -
          iframe HΦ Hres Ht Hlc1
      · iapply BigSepL2.bigSepL2_nil.2
        iempintro
    · iframe HΦ «$res0» t Hlc1
    iintro ⟨HΦ, Hres, Ht, -⟩ -
    wp_auto
    iapply HΦ
    ileft
    ipureintro; exact ⟨rfl, rfl⟩
  · -- (helper rp) `Attach` has run: the channel is closed, the receive succeeds
    ihave #Hd := Hdn $$ %rfl
    iunfold attDone at Hd
    icases Hd with ⟨%ch', #Hch', #Hd⟩
    icombine Hch Hch' gives %he
    subst he
    wp_auto_lc 1
    wp_apply_core (chan.wp_select_nonblocking_alt [iprop(False)]
      iprop((∀ r, ⌜r = null ∧ true = false⌝ ∨ ⌜r ≠ null⌝ ∗ (∃ nm : github_com.hashicorp.raft.RNames,
          github_com.hashicorp.raft.isRaft r tc.γ { tc.rc with names := nm } tc.i ∗ github_com.hashicorp.raft.obsRegW tc.rc) -∗ Φ #r) ∗
        «$res0_ptr» ↦ (Perennial.zero_val Loc) ∗ t_ptr ↦ t ∗ £ 1)) $$ [] [HΦ «$res0» t Hlc1]
    · isplitl
      · iintro ⟨HΦ, Hres, Ht, Hlc1⟩
        simp only [chan.nonblockingAltClausePre]
        iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, ch, γa
        isplitr
        · ipureintro; rfl
        isplitr
        · iexact His
        iapply ownBroadcastChan_nonblocking_receive (cl := .Done) _ _ _ _ _ $$ Hd
        isplit
        · iintro Hd2
          imod broadcast_chan_done _ _ _ $$ Hlc1 Hd2 with #HQ
          iunfold attP at HQ
          icases HQ with ⟨%r, %nm, #Hr, %Hrnn, #Hraft, #Hreg⟩
          wp_auto
          iapply HΦ
          iright
          isplitr
          · ipureintro; exact Hrnn
          iexists nm
          iframe Hraft Hreg
        · itrivial
      · iapply BigSepL2.bigSepL2_nil.2
        iempintro
    · iframe HΦ «$res0» t Hlc1
    iintro - Hnr
    icases Hnr with ⟨Hf, -⟩
    iexfalso
    iexact Hf

end proof

end github_com.hashicorp.raft.examples.antithesis.tracer

end Perennial
