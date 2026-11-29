/-
Lean-first (no Rocq counterpart). #33 parity B1, driver group E: the proof of
`Spec/github_com/mit_pdos/etcd_grove/examples/raft/antithesis/node__drain.lean`: B1's mask is
synchronous (`DrainB1`: no `drainAsync`); a loop whose invariant is the loop head (`nodeOwn …
(.loop net₀ xnet₀ r₁ xs₁)`, the `by` kept); `HasReady` false ends it (`drain_exit`, `QuietIn.noReady`);
otherwise a `Ready` (S4's `Cluster.drain` over the parity vocabulary).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.HarnessRun
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.DrainB1Phases
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.DrainB1Report
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.DrainB1Bounds
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.DrainB1Store
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.DrainB1ReadNums
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.RangeRo
public import Proof.ReceiptTactics
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.roleOf
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.withByRole
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node__storeSave
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node__sent
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node__drain
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node__parallel
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node__drainAsync
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.DrainB2Enter
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.DrainB2Exit
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.DrainB2ParReqWp

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace AntHarness

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [AntStor GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Assumptions]
variable [check_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.check.Assumptions]

/-- A `Ready`'s soft state: `nil` with none, or its `RaftState` field read-only. -/
theorem softStateIs_cases (p : Loc) (ss : Option (w64 × StateType)) :
    softStateIs (GF := GF) p ss ⊢
      ⌜ss = none ∧ p = null⌝ ∨
        ∃ (ld : w64) (st : StateType), ⌜ss = some (ld, st) ∧ p ≠ null⌝ ∗
          structFieldRef SoftState go!"RaftState" p ↦□ st := by
  cases ss with
  | none =>
    iintro H; iunfold softStateIs at H; ileft; icases H with %H; ipureintro; exact ⟨rfl, H⟩
  | some x =>
    obtain ⟨ld, st⟩ := x
    iintro H; iunfold softStateIs at H; iright
    icases H with ⟨%Hn, -, #Hst⟩
    iexists ld, st; iframe Hst; ipureintro; exact ⟨rfl, Hn⟩

theorem entails_of_eq {P Q : IProp GF} (h : P = Q) : P ⊢ Q := h ▸ .rfl

instance hsNew_dec (h : HardStateM) : Decidable (HsNew h) := by unfold HsNew; infer_instance

attribute [-instance] pure_wp_slice_for_range in

/-- `roleStr` names the leader only for `StateLeader`. -/
theorem roleStr_eq_leader_iff (s : w64) : roleStr s = go!"leader" ↔ s = StateLeader := by
  unfold roleStr
  by_cases h1 : s = StateLeader
  · simp [h1]
  rw [if_neg h1]
  by_cases h2 : s = StateCandidate
  · rw [if_pos h2]; simp only [h1, iff_false]; decide
  rw [if_neg h2]
  split <;> simp only [h1, iff_false] <;> decide

/-- `drainMidB2`'s kill flag: alive. -/
theorem drainMidB2_dead (γ : AntNamesB2) (j : Fin γ.R.N) (n : Loc) (I : DrainIterB1)
    (vv : AntSim.NodeView) (net : List Msg) (xnet : List XMsg) :
    drainMidB2 (GF := GF) γ j n I vv net xnet ⊢
      n.[H.node, go!"dead"] ↦ false ∗
        (n.[H.node, go!"dead"] ↦ false -∗ drainMidB2 γ j n I vv net xnet) := by
  unfold drainMidB2
  iintro ⟨%x, %g, %hsl, Hrn, Hraw, Hrest, Hgv, Hdur, Hfree, Hdf, Hce, Hrs, Hrso, %Hp⟩
  icases loopRestB2_dead γ j n vv net xnet I.rs₂ x g I.rs₂.dur hsl $$ Hrest with ⟨Hdead, Hrest⟩
  iframe Hdead
  iintro Hdead
  ihave Hrest := Hrest $$ Hdead
  iexists x, g, hsl
  iframe Hrn Hraw Hrest Hgv Hdur Hfree Hdf Hce Hrs Hrso
  ipureintro; exact Hp

attribute [-instance] pure_wp_slice_for_range in
theorem node.drain.wp_proofB2
    (wp_HasReady : RawNode.HasReady.apiSpec (GF := GF) (hG := hG))
    (h_vu : view_update.law (GF := GF) (hG := hG))
    (h_nr : antSim_noReadyD_in.law)
    (wp_drainAsync : node.drainAsync.spec (GF := GF) (hG := hG))
    (wp_Ready : RawNode.Ready.apiSpec (GF := GF) (hG := hG))
    (h_wf : rawNode_wf.law (GF := GF) (hG := hG))
    (h_ns : rawNode_noSnap.law (GF := GF) (hG := hG))
    (h_ttc : rawNode_term_tc.law (GF := GF) (hG := hG))
    (h_bp : rnBudget_persistent.law (GF := GF) (hG := hG))
    (h_tlp : rnTermLB_persistent.law (GF := GF) (hG := hG))
    (h_recs : rawNode_logRecs.law (GF := GF) (hG := hG))
    (h_lt : rawNode_logTerms.law (GF := GF) (hG := hG))
    (h_rb : rnTermLB_rb.law (GF := GF) (hG := hG))
    (wp_roleOf : roleOf.spec (GF := GF) (hG := hG))
    (wp_IsEmptyHardState : IsEmptyHardState.spec (GF := GF) (hG := hG))
    (wp_IsEmptySnap : IsEmptySnap.spec (GF := GF) (hG := hG))
    (wp_parallel : node.parallel.spec (GF := GF) (hG := hG))
    (h_sync : drainSyncB2.stmt (GF := GF) (hG := hG))
    (h_send : drainSendB2.stmt (GF := GF) (hG := hG))
    (h_adv : drainAdvanceB2.stmt (GF := GF) (hG := hG)) :
    node.drain.specB2 (GF := GF) (hG := hG) := by
  intro _ c γ n j v net₀ xnet₀ r₁ xs₁ q
  by_cases hbat : γ.mode.Async' = false ∧ γ.mode.Batch' = true
  · exact node.drain.batchB2 c γ n j v net₀ xnet₀ r₁ xs₁ q hbat.1 hbat.2
  wp_start as ⟨#Hc, #Hn, Hown, Hexit, Htok, %Hb2⟩
  iapply wp_fupd
  ihave #Hrpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3 $$ []
  · iPkgInit
  ihave #Hc' := Hc
  iunfold antClusterB2 at Hc'
  icases Hc' with ⟨%cfg, %r, %ns, %stop, -, -, %Hmode, -, -, #Hro, -, -, -, -, -, -, %Hfits, -, -, -,
    %Hγ, -⟩
  iunfold clusterRO at Hro
  icases Hro with ⟨%nsl, %ivl, #Hns, #Hnsl, %HN, #Hmd, #Hiv, #Hivs⟩
  ihave Hmd' := Hmd
  iStructNamed Hmd'
  ihave #Hn' := Hn
  iunfold nodeROB2 at Hn'
  icases Hn' with ⟨%ch, %d, #Hnc, #Hid, #Hname, #Hin, #Hbag, #Hd, #Hlog⟩
  obtain ⟨hs, hcc, hfw⟩ := rMd_flags_b2 Hmode.2 Hb2
  wp_auto
  cases has : γ.mode.Async'
  rotate_left
  · -- async storage: `drainAsync`
    wp_auto
    wp_apply wp_drainAsync c γ n j v net₀ xnet₀ r₁ xs₁ q $$ [$Hpkg $Hc $Hn $Hown $Hexit $Htok]
      as %v' ⟨Hown, Hexit, Htok, %Hby⟩
    · ipureintro; exact ⟨Hb2, has⟩
    imodintro
    iapply HΦ
    iframe Hown Hexit Htok
    ipureintro; exact Hby
  have hbt : γ.mode.Batch' = false := by
    cases h : γ.mode.Batch'
    · rfl
    · exact absurd ⟨has, h⟩ hbat
  obtain ⟨hasR, hbtR⟩ := rMd_sync_b2 Hmode.2 has hbt
  wp_auto
  irename «by» => Hbp
  irename n => Hnp
  iunfold nodeOwnB2 at Hown
  iunfold nodeOwnB2H at Hown
  icases Hown with ⟨%dead, Hown⟩
  ihave IH : iprop(∃ v₀ : AntSim.NodeView, ⌜v₀.byE = v.byE⌝ ∗
      ((∃ (n₀ : List Msg) (x₀ : List XMsg) (r : RState) (xs : List XMsg),
          nodeOwnB2HD c γ j n v₀ (.loop n₀ x₀ r xs) none false) ∨
        nodeOwnB2HD c γ j n v₀ .drained none true) ∗ nodeExitB2 c γ q ∗ threadTok) $$ [Hown Hexit Htok]
  · iexists v
    iframe Hexit Htok
    isplitr
    · ipureintro; rfl
    cases dead
    · ileft; iexists net₀, xnet₀, r₁, xs₁; iexact Hown
    · iright; iapply nodeOwnB2HD_dead_drained; iexact Hown
  wp_for_core
  icases IH with ⟨%v₀, %Hby, Hown, Hexit, Htok⟩
  icases Hown with (⟨%n₀, %x₀, %r, %xs, Hown⟩ | Hown)
  rotate_left
  · -- dead: `!n.dead` ends the loop
    icases nodeOwnB2HD_dead_read c γ j n v₀ .drained none true $$ Hown with ⟨Hdead, Hown⟩
    wp_auto
    ihave Hown := Hown $$ Hdead
    rw [if_neg (by rw [decide_eq_true_iff]; exact false_neq_true), if_pos (by simp)]
    wp_auto
    iapply HΦ
    iframe Hexit Htok
    isplitl
    · iunfold nodeOwnB2; iunfold nodeOwnB2H; iexists true; iexact Hown
    ipureintro; exact Hby
  icases nodeOwnB2HD_loop_open c γ j n v₀ n₀ x₀ r xs $$ Hown with ⟨%rn, %rs, %qs, %ip, %x, %g, %D,
    %hsl, Hrn, Hraw, Hgv, Hdur, Hslot, %Hst, Hrest⟩
  obtain ⟨hrv, hR, hsync, hbyok, hN, hk⟩ := Hst
  rw [has] at hR
  simp only [Bool.false_eq_true, ↓reduceIte] at hR
  obtain ⟨hqs, hip⟩ := hsync has
  subst hqs
  icases loopRestB2_dead γ j n v₀ n₀ x₀ rs x g D hsl $$ Hrest with ⟨Hdead, Hrest⟩
  wp_auto
  ihave Hrest := Hrest $$ Hdead
  wp_apply wp_HasReady γ.R.md hs hcc hfw hasR γ.raft.raftNames rn (AntSim.nodeId j) rs r [] ip
    $$ [$Hrpkg $Hraw] as %b ⟨Hraw, %Hb⟩
  cases b with
  | false =>
    obtain ⟨hP, hip', hrd⟩ := Hb rfl
    wp_if_destruct
    · exact absurd Hif false_neq_true
    iunfold nodeExitB2 at Hexit
    icases Hexit with ⟨Hl, Hadd⟩
    imod drain_exitB2 h_vu h_nr c γ j n q v₀ n₀ x₀ r rn rs [] ip x g D hsl Hmode.2 Hb2 has hbt hrv hR rfl
      hk hP hip' hrd $$ [$Hc $Hl $Hrn $Hraw $Hgv $Hdur $Hslot $Hrest] with ⟨Hl, Hown⟩
    iapply HΦ
    iframe Htok
    isplitl [Hown]
    · iunfold nodeOwnB2; iunfold nodeOwnB2H; iexists false; iexact Hown
    isplitl
    · iunfold nodeExitB2; iframe Hl Hadd
    ipureintro; exact Hby
  | true =>
    wp_if_destruct
    rotate_left
    · exact absurd rfl Hif
    icases Hslot with (%Hasy | Hfree)
    · exact absurd (Hasy.symm.trans has) (by decide)
    iunfold loopRestB2 at Hrest
    icases Hrest with ⟨%d₁, %ms, %cl, %csl, %role, %applied, %fuse, %dk, %si, %hn, #Hd0, Hms, Hrole, Hhs,
      Hcause, Happl, Hconf, Hkill, Hv, Hdisk, %Hvn, Hstor, %Hsto, Htlb, Hbud, %Hhold, Hmem, #Hhsro,
      %Hpv, Hcs, Hrq, %Hc0, #Hlb, #Hxlb, Hco⟩
    icases nodeMemB2_D γ j n v₀ x g rs.phs rs.dur D has $$ Hmem with ⟨%HDd, Hmem⟩
    subst HDd
    icases nodeMemB2_mems_nil γ j n v₀ x g rs.phs rs.dur rs.dur has hbt $$ Hmem with ⟨%Hmn, Hmem⟩
    obtain ⟨hphs, hdents, hunp, hdterm⟩ := hrv.2.2.2.2 has
    obtain ⟨hhn, hdkv, hparts⟩ := Hpv.2.2.2.2 has
    icases h_wf γ.R.md hs hcc hfw hasR _ _ _ _ _ _ _ $$ Hraw with ⟨%Hwf, Hraw⟩
    icases h_ns γ.R.md hs hcc hfw hasR _ _ _ _ _ _ _ $$ Hraw with ⟨%Hns, Hraw⟩
    icases h_recs γ.R.md hs hcc hfw hasR _ _ _ _ _ _ _ $$ Hraw with ⟨#Hrrec, Hraw⟩
    imod rawNode_stateNums_b1 h_wf h_ns h_recs h_lt h_ttc h_rb h_bp h_tlp γ.R.md hs hcc hfw hasR γ.raft rn
      (AntSim.nodeId j) rs r [] ip (by rw [Hγ.2.2.2.1]; exact bootLog_length_le _) Hfits
      $$ Hbud Htlb Hraw with ⟨%Hsn, Hbud, Htlb, Hraw⟩
    iunfold nodeExitB2 at Hexit
    icases Hexit with ⟨Hl, Hadd⟩
    have hinm := inMask_b2_run (dec := γ.dec) Hmode.2 Hb2 has Hb2.2.2.2.2.1
    imod drain_peekSimB2 h_vu AntSim.mskB2 c γ j q v₀ n₀ x₀ hinm $$ [$Hc $Hlb $Hxlb $Hv $Hl]
      with ⟨%Hpk, #Hvrec, %Hvidx, Hv, Hl⟩
    ihave %Hag := recs_pair γ.raft.raftNames v₀.r.full r.p.log $$ [Hvrec Hrrec]
    · iframe Hvrec Hrrec; ipureintro; exact logIdx_of_wf Hwf.1
    wp_apply wp_Ready γ.R.md hs hcc hfw hasR γ.raft.raftNames rn (AntSim.nodeId j) x rs r [] ip 1 g
      hrv.2.1 hunp Hγ.2.2.2.2.2.1 $$ [$Hrpkg $Hraw $Hgv $Hfree]
      as %rd %ce %es %rms %sts %h %steps %L %ss %W %r' %qs' %ip' Hpost
    icases Hpost with ⟨Hraw, Hlive, Henter, #Hlead, #HearlyX, #Hsnapto, #Hsrcs, #Hss, #Hce, #Hcommitted,
      #Hents, Hmsgs, Hmsgs_cap, Hmsgs_own, Hmsgs_cred, %Hmsgs_term, Hsnapz, %Hpsn, #Hrs, #Hrs_ok,
      #Hhard, #Hhsw, Happ, #Hfrz, #Hdk, %Hout⟩
    obtain ⟨hr', hqs', hro, hfirst, hip', hhne, habs, hxok, htr, hxz, hpk, hsts⟩ := Hout γ.R.md rfl
    have hL : L = none := hro.2.2.2.2.2.2.2.2
    subst hL
    subst hr'
    -- the role (`rd.SoftState`, else `n.role`)
    have hrole0 : role = roleStr rs.role := by rw [Hpv.2.1, hrv.2.2.2.1]
    wp_bind (If _ _ _)
    iapply (wp_wand (Φ := fun w => iprop(⌜w = executeVal⌝ ∗
        role_ptr ↦ roleStr (roleAfter rs.role ss) ∗ rd_ptr ↦ rd))) $$ [role rd]
    · icases softStateIs_cases _ _ $$ Hss with (%Hsn0 | ⟨%ld, %st, %Hsn1, #Hst⟩)
      · rw [Hsn0.2]
        wp_auto
        rw [Hsn0.1, hrole0]
        iframe
        ipureintro; rfl
      · have hnn : decide (rd.SoftState' = null) = false := decide_eq_false Hsn1.2
        rw [hnn]
        wp_auto
        wp_apply wp_roleOf st $$ [$Hpkg]
        rw [Hsn1.1]
        iframe
        ipureintro; rfl
    iintro %w ⟨%Hw, role, rd⟩
    subst Hw
    wp_auto
    -- the hard state (`rd.HardState` unless empty, else `n.hs`)
    wp_bind (If _ _ _)
    iapply (wp_wand (Φ := fun w => iprop(⌜w = executeVal⌝ ∗
        hs_ptr ↦ (if (h.Term' = W64 0 ∧ h.Vote' = W64 0 ∧ h.Commit' = W64 0) then hsl else rd.HardState') ∗ rd_ptr ↦ rd))) $$ [hs rd]
    · ihave #Hhard' := Hhard
      iunfold hsOptC at Hhard'
      icases Hhard' with (%Hh0 | #Hhro)
      · rw [Hh0.1]
        ihave #Hho : hsOpt (GF := GF) null h $$ []
        · iunfold hsOpt; ileft; ipureintro; exact ⟨rfl, Hh0.2⟩
        wp_apply wp_IsEmptyHardState null h $$ [$Hrpkg $Hho]
        have hn : (h.Term' = W64 0 ∧ h.Vote' = W64 0 ∧ h.Commit' = W64 0) := by rw [Hh0.2]; simp
        rw [if_pos hn]
        have hd : decide (h.Term' = W64 0 ∧ h.Vote' = W64 0 ∧ h.Commit' = W64 0) = true := by
          rw [Hh0.2]; simp
        rw [hd]
        try wp_auto
        iframe
        ipureintro; rfl
      · ihave #Hho := hsOptC_hsOpt _ _ $$ Hhard
        wp_apply wp_IsEmptyHardState rd.HardState' h $$ [$Hrpkg $Hho]
        by_cases hn : HsNew h
        · rw [if_neg hn]
          have hd : decide (h.Term' = W64 0 ∧ h.Vote' = W64 0 ∧ h.Commit' = W64 0) = false :=
            decide_eq_false hn
          rw [hd]
          try wp_auto
          iframe
          ipureintro; rfl
        · rw [if_pos (Classical.not_not.mp hn)]
          have hd : decide (h.Term' = W64 0 ∧ h.Vote' = W64 0 ∧ h.Commit' = W64 0) = true :=
            decide_eq_true (Classical.not_not.mp hn)
          rw [hd]
          try wp_auto
          iframe
          ipureintro; rfl
    iintro %w ⟨%Hw, hs, rd⟩
    subst Hw
    -- `write`: the hard state taken is not `n.hs` (a new one is not the disk's), or entries
    ihave #Hents' := entsROz_entsRO _ _ _ $$ Hents
    ihave %Heslen := entsPts_len _ _ _ $$ Hents'
    ihave %Hhsne : ⌜¬ (h.Term' = W64 0 ∧ h.Vote' = W64 0 ∧ h.Commit' = W64 0) → rd.HardState' ≠ hsl⌝ $$ []
    · iintro %hE %Heq
      ihave #Hhard' := Hhard
      iunfold hsOptC at Hhard'
      icases Hhard' with (%Hh0 | #Hhro)
      · exfalso; apply hE; rw [Hh0.2]; simp
      · ihave #Hhr : hsRO (GF := GF) hsl h $$ []
        · rw [← Heq]; iapply hsROC_hsRO _ _ $$ Hhro
        ihave %Hag2 := hsRO_agree hsl hn h $$ [$Hhsro $Hhr]
        exfalso
        apply hhne hE
        rw [hphs, ← hhn, Hag2]
    -- `write := hs != n.hs || len(rd.Entries) > 0`
    wp_pures
    wp_bind (If _ _ _)
    iapply (wp_wand (Φ := fun w => iprop(⌜w = #(decide (HsNew h ∨ es ≠ []))⌝ ∗
        hs_ptr ↦ (if (h.Term' = W64 0 ∧ h.Vote' = W64 0 ∧ h.Commit' = W64 0) then hsl else rd.HardState') ∗
        rd_ptr ↦ rd ∗ n_ptr ↦ n ∗
        n.[github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node, go!"hs"] ↦ hsl))) $$ [hs rd Hnp Hhs]
    · have hl : es ≠ [] ↔ 0 < es.length := by cases es <;> simp
      have h0 : sint.Z (W64 0) = 0 := by word
      have h2 : sint.nat rd.Entries'.len = (sint.Z rd.Entries'.len).toNat := rfl
      by_cases hE : (h.Term' = W64 0 ∧ h.Vote' = W64 0 ∧ h.Commit' = W64 0)
      · rw [if_pos hE]
        wp_auto
        iframe
        ipureintro
        have hn : ¬ HsNew h := fun hn => hn hE
        have : (0 < sint.Z rd.Entries'.len) ↔ (HsNew h ∨ es ≠ []) := by
          rw [hl]; constructor
          · intro hh; right; omega
          · rintro (hh | hh)
            · exact absurd hh hn
            · omega
        rw [h0]
        simp only [this]
      · rw [if_neg hE]
        have hne := Hhsne hE
        wp_auto
        have hd : decide (rd.HardState' = hsl) = false := decide_eq_false hne
        rw [hd]
        wp_auto
        iframe
        ipureintro
        have hn : HsNew h := hE
        simp [hn]
    iintro %w ⟨%Hw, hs, rd, Hnp, Hhs⟩
    subst Hw
    wp_auto
    -- `early := n.c.mode.Parallel && role == "leader"`
    wp_bind (If _ _ _)
    iapply (wp_wand (Φ := fun w => iprop(⌜w = #(γ.mode.Parallel' &&
        decide (roleAfter rs.role ss = StateLeader))⌝ ∗ role_ptr ↦ roleStr (roleAfter rs.role ss)))) $$ [role]
    · cases hpar : γ.mode.Parallel'
      · wp_auto
        iframe
        ipureintro; rfl
      · wp_auto
        iframe
        ipureintro
        simp only [Bool.true_and, roleStr_eq_leader_iff]
    iintro %w ⟨%Hw, role⟩
    subst Hw
    wp_auto
    -- no snapshot
    iunfold rdSnapOut at Hsnapz
    icases Hsnapz with %Hsnull
    rw [Hsnull]
    ihave Hso : snapOpt (GF := GF) null DFrac.discard none $$ []
    · simp only [snapOpt]; ipureintro; trivial
    wp_apply wp_IsEmptySnap null DFrac.discard none $$ [$Hrpkg $Hso] as %bs ⟨%Hbs, -⟩
    simp only [Option.elim] at Hbs
    subst Hbs
    wp_auto
    -- the iteration's facts (`drainPreB2`'s)
    obtain ⟨S, V, net, xnet, hpre, hxpre, hin, hA, hVj⟩ := Hpk
    have hok : AntSim.NodeOkD γ.R γ.dec S net j v₀ := hVj ▸ hA.2.2.2.2 j
    have hnet := hA.2.2.1
    have hri := hR.mono hpre hxpre
    have hfp := AntSim.reach_fpD mskB2_le_self hin hbtR hok hri
    obtain ⟨hsn0, -, -⟩ := AntSim.InMask.b2 mskB2_le_self hin
    have hfp0 := ((nodeOkD_facts hok).2.1 hsn0).2.1
    have hfull : r.full = r.p.log := by simp [RState.full, hfp, hfp0]
    have hdl : v₀.dur.log = v₀.r.full := by rw [nodeOkD_dur hok Hmn hparts]; rfl
    have hb := drain_boundsB2 (rd := readyDOf r (roleAfter rs.role ss) es ce rms qs' sts) (n := j)
      mskB2_le_self hin hA hasR hbtR (by rw [hVj]; exact Hmn) (by rw [hVj]; exact hparts)
      (by rw [hVj]; exact hri) (by rw [hVj]; exact hN) Hsn.1
    rw [hVj] at hb
    have hOk : DrainIterB1.OkB2 γ.toAntNames j
        ⟨rn, rs, v₀, r, rd, ce, es, rms, sts, h, steps, ss, W, qs', ip'⟩ :=
      ⟨rsView_of_b2 hrv has, hk, hbyok, hqs', hro, hip', habs,
        fun q hq x hx => ⟨hxok q hq x hx, hxz q hq x hx⟩, htr, hsts, Hsn.2, Hsn.1,
        by show ∀ st ∈ sts, _; rw [hsts]; exact hb.2, drainBy_of_reachIn hR⟩
    have hPure : AntSim.ReachIn (if γ.mode.Async' then AntSim.mskB25 else AntSim.mskB2) γ.R γ.dec
          (AdmFold γ.dec γ.R.c0) n₀ x₀ j v₀ r ∧
        ((∀ x ∈ rms.filterMap (fun q => xmsgOf q.st), AntSim.XPendOk γ.R.N (AntSim.nodeId j) r.p x) →
          AntSim.ReadyOutP γ.R j v₀ r (readyDOf r (roleAfter rs.role ss) es ce rms qs' sts) ∧
          ∀ q ∈ rms, DrainMsgOkB1 γ.R rs.tc q) ∧
        r.full = r.p.log := by
      refine ⟨by simp only [has, Bool.false_eq_true, ↓reduceIte]; exact hR, fun hx => ?_, hfull⟩
      have hRO := (readyOutP_d mskB2_le_self hin hbtR hasR hnet hok hri hdl (rsView_of_b2 hrv has) hip
        hro hfirst hqs' (fun h' => hk ▸ hpk h') hx hsts ⟨Hns.1, Hns.2.2⟩ Hwf.1 Hvidx Hag.1).1
      refine ⟨hRO, fun q hq => ⟨Hmsgs_term q hq, fun m hm => ?_, fun x hx ht => ?_⟩⟩
      · exact hb.1 hRO m (List.mem_append_left _ (by
          simp only [readyDOf]; exact List.mem_filterMap.2 ⟨q, hq, hm⟩))
      · obtain ⟨-, -, -, -, hsrc⟩ := hxok q hq x hx
        rcases hsrc ht with h' | h'
        · exact ⟨j, h'⟩
        · exact Hγ.1 _ h'
    have hmd : γ.raft.raftNames.maxData.isSome = false := by rw [Hγ.2.2.2.2.2.2]; rfl
    ihave Hmsgs_own := entails_of_eq (Q := iprop([∗list] q ∈ rms, msgOwnZ (GF := GF) false q.loc
      (readyDq q.st) q.st)) (by rw [hmd]) $$ Hmsgs_own
    ihave #Hents0 := entails_of_eq (Q := iprop(entsROz (GF := GF) false rd.Entries' es)) (by rw [hmd]) $$ Hents
    ihave Hmk : (n.[H.node, go!"role"] ↦ role -∗ n.[H.node, go!"hs"] ↦ hsl -∗
        drainPreB2 (GF := GF) γ j n ⟨rn, rs, v₀, r, rd, ce, es, rms, sts, h, steps, ss, W, qs', ip'⟩ x g
          n₀ x₀ hsl) $$ [Hrn Hraw Hms Hcause Happl Hconf Hkill Hv Hdisk Hstor Htlb Hbud Hmem Hcs Hrq Hco
          Hlive Hdur Henter Happ Hmsgs Hmsgs_cap Hmsgs_own]
    · iintro Hrole Hhs
      iunfold drainPreB2
      iframe Hrn Hlive Hdur Hhard Hents0 Happ Hce Hrs Hrs_ok Hmsgs Hmsgs_cap Hmsgs_own Hlead HearlyX
      isplitl [Hraw]
      · unfold DrainIterB1.rs₁ DrainIterB1.rs₂
        try simp only
        iexact Hraw
      isplitl [Hms Hrole Hhs Hcause Happl Hconf Hkill Hv Hdisk Hstor Htlb Hbud Hmem Hcs Hrq Hco]
      · iunfold loopRestB2
        iexists d₁, ms, cl, csl, role, applied, fuse, dk, si, hn
        iframe Hd0 Hms Hrole Hhs Hcause Happl Hconf Hkill Hv Hdisk Hstor Htlb Hbud Hmem Hhsro Hcs Hrq Hlb
          Hxlb Hco
        ipureintro
        exact ⟨Hvn, Hsto, Hhold, Hpv, Hc0⟩
      isplitl [Henter]
      · iunfold readyEnterB2
        unfold DrainIterB1.rs₂
        try simp only
        iexact Henter
      ipureintro
      exact ⟨hPure.1, hPure.2.1, hPure.2.2, hOk⟩
    ihave Hexit : nodeExitB2 (GF := GF) c γ q $$ [Hl Hadd]
    · iunfold nodeExitB2; iframe Hl Hadd
    have hhp1 : HsNew h → (if (h.Term' = W64 0 ∧ h.Vote' = W64 0 ∧ h.Commit' = W64 0) then hsl
        else rd.HardState') = rd.HardState' := fun hn => if_neg hn
    have hhp2 : ¬ HsNew h → (if (h.Term' = W64 0 ∧ h.Vote' = W64 0 ∧ h.Commit' = W64 0) then hsl
        else rd.HardState') = hsl := fun hn => if_pos (Classical.not_not.mp hn)
    rw [← Hby]
    let I : DrainIterB1 := ⟨rn, rs, v₀, r, rd, ce, es, rms, sts, h, steps, ss, W, qs', ip'⟩
    obtain ⟨E, hEd⟩ : ∃ e : Bool, e = (γ.mode.Parallel' && decide (roleAfter rs.role ss = StateLeader)) :=
      ⟨_, rfl⟩
    rw [← hEd]
    let hp : Loc := if (h.Term' = W64 0 ∧ h.Vote' = W64 0 ∧ h.Commit' = W64 0) then hsl else rd.HardState'
    wp_bind (If _ _ _)
    iapply (wp_wand (Φ := fun w => iprop(⌜w = executeVal⌝ ∗ n_ptr ↦ n ∗ by_ptr ↦ v₀.byE ∗ rd_ptr ↦ rd ∗
        hs_ptr ↦ hp ∗ write_ptr ↦ decide (HsNew h ∨ ¬es = []) ∗ role_ptr ↦ roleStr (roleAfter rs.role ss) ∗
        nodeExitB2 c γ q ∗ threadTok ∗
        ∃ (v₁ : AntSim.NodeView) (net₁ : List Msg) (xnet₁ : List XMsg),
          ((drainMidB2 γ j n I v₁ net₁ xnet₁ ∗
              (if E then drainMsgsParB2 γ j I else drainMsgsB1 γ.toAntNames j I) ∗
              ⌜v₁.pend = (I.ms.filter (fun m => !(E && isRequestTy m.st.msg.Type'))).filterMap
                  (fun m => absMsgOf m.st) ∧
                v₁.xpend = I.ms.filterMap (fun m => xmsgOf m.st)⌝) ∨
            (nodeOwnB2HD c γ j n v₁ .drained none true ∗ ⌜v₁.byE = v₀.byE⌝)))))
      $$ [Hnp Hbp rd hs write role Hexit Htok Hmk Hrole Hhs]
    · by_cases hE : γ.mode.Parallel' = true ∧ roleAfter rs.role ss = StateLeader
      · -- a `-parallel` leader's `Ready`: `parallel`
        have hEt : E = true := by simp [hEd, hE.1, hE.2]
        rw [hEt]
        wp_auto
        ihave Hpre := Hmk $$ Hrole Hhs
        wp_apply wp_parallel c γ n j I x g n₀ x₀ hsl _ q has hbt hE.1 Hb2.2.2.2.2.1 hE.2 hhp1 hhp2 hhne
          $$ [$Hpkg $Hc $Hn $Hpre $Hexit $Htok] as %v₁ %net₁ %xnet₁ ⟨Hres, Hexit, Htok⟩
        · ipureintro; exact Hb2
        iframe Hnp Hbp rd hs write role Hexit Htok
        isplitr
        · ipureintro; rfl
        iexists v₁, net₁, xnet₁
        simp only [ite_true, Bool.true_and]
        iexact Hres
      · have hEf : E = false := by
          rw [hEd]
          by_cases h1 : γ.mode.Parallel' = true
          · simp only [h1, Bool.true_and, decide_eq_false_iff_not]; exact fun h2 => hE ⟨h1, h2⟩
          · simp only [Bool.not_eq_true] at h1; simp only [h1, Bool.false_and]
        rw [hEf]
        wp_auto
        -- `write || role != n.role`
        wp_bind (If (Val _) _ _)
        iapply (wp_wand (Φ := fun w => iprop(⌜w = #(decide (HsNew h ∨ ¬ es = [] ∨
            roleStr (roleAfter rs.role ss) ≠ role))⌝ ∗
            role_ptr ↦ roleStr (roleAfter rs.role ss) ∗ n_ptr ↦ n ∗
            n.[github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node, go!"role"] ↦ role))) $$ [role Hnp Hrole]
        · by_cases hw : HsNew h ∨ ¬ es = []
          · rw [decide_eq_true hw]
            wp_auto
            iframe
            ipureintro
            have : HsNew h ∨ ¬ es = [] ∨ roleStr (roleAfter rs.role ss) ≠ role := by
              rcases hw with hw | hw
              · exact Or.inl hw
              · exact Or.inr (Or.inl hw)
            rw [decide_eq_true this]
          · rw [decide_eq_false hw]
            wp_auto
            iframe
            ipureintro
            simp only [not_or, Classical.not_not] at hw
            by_cases hc : roleStr (roleAfter rs.role ss) = role
            · simp [hc, hw]
            · simp [hc, hw]
        iintro %w ⟨%Hw, role, Hnp, Hrole⟩
        subst Hw
        ihave Hpre := Hmk $$ Hrole Hhs
        have hsy := fun Φ' => h_sync n_ptr by_ptr rd_ptr hs_ptr write_ptr role_ptr c n γ j I x g n₀ x₀ hsl hp
          (decide (HsNew h ∨ ¬ es = []))
          (decide (HsNew h ∨ ¬ es = [] ∨ roleStr (roleAfter rs.role ss) ≠ role)) q Φ'
          has hbt Hb2.2.2.2.2.1 hE hhp1 hhp2 hhne (by simp only [decide_eq_true_eq]; exact Iff.rfl)
          (by rw [Hpv.2.1]; simp only [decide_eq_true_eq, _root_.or_assoc]; exact Iff.rfl)
        unfold github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node.drain.syncBodyE at hsy
        iapply hsy
        clear hsy
        iframe Hpkg Hc Hn Hnp Hbp rd hs write role Hpre Hexit Htok
        isplitr
        · ipureintro; exact Hb2
        iintro %v₁ %net₁ %xnet₁ ⟨Hnp, Hbp, rd, hs, write, role, Hexit, Htok, Hres⟩
        iframe Hnp Hbp rd hs write role Hexit Htok
        isplitr
        · ipureintro; rfl
        iexists v₁, net₁, xnet₁
        have hf : I.ms.filter (fun m => !(false && isRequestTy m.st.msg.Type')) = I.ms :=
          List.filter_eq_self.2 (fun _ _ => rfl)
        rw [hf]
        simp only [Bool.false_eq_true, ↓reduceIte]
        iexact Hres
    iintro %w ⟨%Hw, Hnp, Hbp, rd, hs, write, role, Hexit, Htok, %v₁, %net₁, %xnet₁, Hres⟩
    subst Hw
    icases Hres with (⟨Hmid, Hmsgs, %Hpx⟩ | ⟨Hown, %Hby1⟩)
    · -- alive after the write: `n.dead` false, the sends, the iteration's end
      icases drainMidB2_dead γ j n I v₁ net₁ xnet₁ $$ Hmid with ⟨Hdead, Hmid⟩
      wp_pure
      wp_pure
      wp_pure
      wp_bind (If _ _ _)
      iapply (wp_wand (Φ := fun w => iprop(⌜w = executeVal⌝ ∗ n_ptr ↦ n ∗
          n.[github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node, go!"dead"] ↦ false))) $$ [Hnp Hdead]
      · wp_auto
        iframe
        ipureintro; rfl
      iintro %w ⟨%Hw, Hnp, Hdead⟩
      subst Hw
      ihave Hmid := Hmid $$ Hdead
      wp_pure
      wp_pure
      wp_pure
      have hsd := h_send n_ptr by_ptr rd_ptr early_ptr c n γ j I E v₁ net₁ xnet₁ q
      unfold github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node.drain.sendE at hsd
      iapply hsd _ _ has hbt Hb2.2.2.2.2.1 Hpx.1 Hpx.2
      clear hsd
      iframe Hpkg Hc Hn Hnp Hbp rd early Hmid Hmsgs Hexit Htok
      isplitr
      · ipureintro; exact Hb2
      iintro %v₂ %net₂ %xnet₂ ⟨Hnp, Hbp, rd, early, Hsent, Hexit, Htok, Hres2⟩
      have ha := fun Φ' => h_adv n_ptr by_ptr rd_ptr c n γ j I v₂ net₂ xnet₂ q Φ' has hbt Hb2.2.2.2.2.1
      unfold github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node.drain.tailE at ha
      iapply ha
      clear ha
      iframe Hpkg Hc Hn Hnp Hbp rd Hsent Hexit Hres2
      isplitr
      · ipureintro; exact Hb2
      iintro %v' %net' %xnet' %r'' ⟨Hnp, Hbp, Hexit, Hown⟩
      iapply wp_for_post_do
      wp_auto
      iframe HΦ Hnp Hbp
      icases Hown with (⟨Hown, %Hby'⟩ | ⟨Hown, %Hby'⟩)
      · iunfold nodeOwnB2 at Hown
        iunfold nodeOwnB2H at Hown
        icases Hown with ⟨%dead', Hown⟩
        iexists v'
        iframe Hexit Htok
        isplitr
        · ipureintro; exact Hby'
        cases dead'
        · ileft; iexists net', xnet', r'', []; iexact Hown
        · iright; iapply nodeOwnB2HD_dead_drained; iexact Hown
      · iexists v'
        iframe Hexit Htok
        isplitr
        · ipureintro; exact Hby'
        iright; iexact Hown
    · -- dead: `if n.dead { return }`
      icases nodeOwnB2HD_dead_read c γ j n v₁ .drained none true $$ Hown with ⟨Hdead, Hown⟩
      try wp_auto
      ihave Hown := Hown $$ Hdead
      iapply wp_for_post_return
      wp_auto
      iapply HΦ
      iframe Hexit Htok
      isplitl
      · iunfold nodeOwnB2; iunfold nodeOwnB2H; iexists true; iexact Hown
      ipureintro; exact Hby1

end proof

end AntHarness
end EtcdGrove
end Perennial
