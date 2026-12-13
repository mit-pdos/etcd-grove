-- The copy for the part `RaftNoAx/` of `Proof/go_etcd_io/raft/v3/RawNode__ApplyConfChange.lean` (etc/copy-part.py; rerun it, do not edit).
/- Lean-first (no Rocq counterpart), 2026-10-13: reconfiguration stage D.

raft v3.7 (2026-10-16, stage R5): the conf change is a pointer (`ownConfChangeI`): a `*ConfChange`'s
`AsV2` returns a fresh `*ConfChangeV2` (`ownConfChangeV2 v 1 m.asV2`, whose transition and changes are
`ccV2Of (.v1 m)` by definition), a `*ConfChangeV2`'s is itself; `applyConfChange` returns a fresh
`*pb.ConfState` (`csPts cs 1 … true`), handed to the caller. -/
module

public import RaftNoAx.Proof.go_etcd_io.raft.v3.ApplyConfChangeUntraced
public import RaftNoAx.Spec.go_etcd_io.raft.v3.RawNode__ApplyConfChange
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raft__applyConfChange
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftpb.ConfChange__AsV2
public import RaftNoAx.Spec.go_etcd_io.raft.v3.raftpb.ConfChangeV2__AsV2
-- `rawNode_applyCC_reseal`
public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvNodeRun
public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvRawnodeC

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3
open RawNodeOwnAccess

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

theorem RawNode.ApplyConfChange.wp_proof
    (wp_ConfChange_AsV2 : raftpb.ConfChange.AsV2.spec (GF := GF) (hG := hG))
    (wp_ConfChangeV2_AsV2 : raftpb.ConfChangeV2.AsV2.spec (GF := GF) (hG := hG))
    (wp_raft_applyConfChange : raft.applyConfChange.spec (GF := GF) (hG := hG)) :
    RawNode.ApplyConfChange.spec (GF := GF) (hG := hG) := by
  intro γ rn id rs c o dq k0 e0 cs0 Hap0 Hdyn HtrG
  wp_start as H
  iNamed H
  icases ownRawNode_mode γ rn id rs $$ Hrn with ⟨%Hmd, Hrn⟩
  have Hmode : (∃ dec c0 h0 h1, rs.mode = .dyn dec c0 h0 h1) ∨ rs.mode = .static := by
    cases hmd : rs.mode with
    | static => exact .inr rfl
    | dyn dec c0 h0 h1 => exact .inl ⟨dec, c0, h0, h1, rfl⟩
  rcases Hmode with ⟨dec, c0, h0, h1, hm⟩ | hm
  · have Hpre := Hdyn dec c0 h0 h1 hm
    -- (2026-12-13, W02 `hBF` stage 3) a dynamic node records the new configuration's ids when it
    -- changes: the old and the new configurations are committed and distinct (`peerEvidence`)
    ihave Hrn : ownRawNodeWith (fun s => cs0.cfg ≠ rs.cfg.cfg →
        ∀ j, j ∈ cs0.cfg.ids → (s.gh.pe !! j).isSome = true) γ rn id rs $$ [Hrn]
    · by_cases hne : cs0.cfg = rs.cfg.cfg
      · ihave Hrn := ownRawNode_with_true γ rn id rs $$ Hrn
        iapply ownRawNodeWith_mono _ _ (fun _ _ h => absurd hne h) $$ Hrn
      · ihave #HM0 := decLb_empty (GF := GF) γ
        icases ownRawNode_applyConf_cfgs γ rn id rs dec c0 h0 h1 hm k0 e0 cs0 _ ∅ Hpre.1 rs.delivered
            (.inr rfl) (Hpre.2.mono_dec (effDec_base dec ∅)) $$ HM0 Hrn with ⟨⟨#Hc1, #Hc2⟩, Hrn⟩
        ihave Hrn := ownRawNode_peRecSet γ rn id rs (fun _ => cs0.cfg.ids) (fun _ _ => rfl) $$ [] Hrn
        · imodintro
          iintro %j -
          iunfold peerEvidence
          iright
          iexists rs.cfg.cfg, cs0.cfg
          iframe Hc1 Hc2
          ipureintro; exact fun h => hne h.symm
        iapply ownRawNodeWith_mono _ _ (fun _ h _ => h) $$ Hrn
    iunfold ownRawNodeWith at Hrn
    iNamed Hrn
    have hdy0 : rs.mode.isDyn = true := by rw [hm]; rfl
    have Hpe : ApplyCCPe cf cs0 id s := fun hl _ hne v hv _ =>
      Hφ (by rw [Hcftie.cfg hdy0]; exact hne) v hv
    icases ownRaftPhysC_logwf cf rnv.raft' id s $$ Hphys with ⟨%Hlw, Hphys⟩
    have HDc : (rs.delivered.length : Int) ≤ uint.Z s.logst.committed := by
      rw [Hdlen]; have := uint_Z_nonneg s.logst.applying; omega
    rcases o with m | m
    · simp only [ownConfChangeI]
      icases Hc with ⟨%p, %Hcv, Hc1⟩
      subst Hcv
      wp_auto_lc 1
      wp_apply wp_ConfChange_AsV2 p dq m $$ [$Hc1] as %v2 ⟨Hc1, Hch⟩
      wp_apply wp_applyConf_dyn (raft.applyConfChange.untraced wp_raft_applyConfChange) γ rn id rs dec c0 h0 h1 hm k0 false e0
          cs0 v2 m.asV2 (DFrac.own 1) rs.delivered ds (.inl ⟨Hpre.1, Hpre.2.mono_dec (effDec_base dec ds)⟩) s cf fp rnv sv hprev steps Hwf Hin
          Hasync Hdlen Hunp Hsnap Hstok Htrm Hstor Hpvoff Hrs_out Hrs_unst Hrs_clb Hrnfl Hloan Hsdt Hrole Hphs HDc
          (fun l hl => (Hloan.2.2.1 l hl).2.2.2.2.2.2.1.length_le) (fun _ => Nat.le_refl _)
          Hgtr HtrG (Hcftie := Hcftie) (Hpe := Hpe)
        $$ [$Hrn $Hphys $Hghost $Hsdrf $Hsoft $Hhard $Hsteps $Hsteps_cap $Hpend $Hdeliv $Hstrecs
          $Hloanc $Hsloc $Hhist $Hledger $Hch $Hlc1 $Hdur $Hdd] as %cs %xs %os %ls %lns ⟨Hrn, -, Hcs, %Hcs0⟩
      try wp_auto
      iapply HΦ $$ %cs %(ConfStateM.mk xs ls os lns cs0.cfg.autoLeave)
      simp only [named]
      iframe Hcs
      isplitl [Hc1]
      · try simp only [ownConfChangeI]
        iexists p
        iframe Hc1
        ipureintro; rfl
      iright
      isplitr
      · ipureintro; rw [hm]; rfl
      rw [← RNState.with_bpend_false rs Hpre.1 (c := cs0) (k := k0 + 1)
        (b := false)]
      iframe Hrn
      ipureintro; exact ⟨Hcs0.1, Hcs0.2.1, Hcs0.2.2.1, Hcs0.2.2.2, trivial⟩
    · simp only [ownConfChangeI]
      icases Hc with ⟨%p, %Hcv, Hch⟩
      subst Hcv
      wp_auto_lc 1
      wp_apply wp_ConfChangeV2_AsV2
      wp_apply wp_applyConf_dyn (raft.applyConfChange.untraced wp_raft_applyConfChange) γ rn id rs dec c0 h0 h1 hm k0 false e0
          cs0 p m dq rs.delivered ds (.inl ⟨Hpre.1, Hpre.2.mono_dec (effDec_base dec ds)⟩) s cf fp rnv sv hprev steps Hwf Hin
          Hasync Hdlen Hunp Hsnap Hstok Htrm Hstor Hpvoff Hrs_out Hrs_unst Hrs_clb Hrnfl Hloan Hsdt Hrole Hphs HDc
          (fun l hl => (Hloan.2.2.1 l hl).2.2.2.2.2.2.1.length_le) (fun _ => Nat.le_refl _)
          Hgtr HtrG (Hcftie := Hcftie) (Hpe := Hpe)
        $$ [$Hrn $Hphys $Hghost $Hsdrf $Hsoft $Hhard $Hsteps $Hsteps_cap $Hpend $Hdeliv $Hstrecs
          $Hloanc $Hsloc $Hhist $Hledger $Hch $Hlc1 $Hdur $Hdd] as %cs %xs %os %ls %lns ⟨Hrn, Hch, Hcs, %Hcs0⟩
      try wp_auto
      iapply HΦ $$ %cs %(ConfStateM.mk xs ls os lns cs0.cfg.autoLeave)
      simp only [named]
      iframe Hcs
      isplitl [Hch]
      · try simp only [ownConfChangeI]
        iexists p
        iframe Hch
        ipureintro; rfl
      iright
      isplitr
      · ipureintro; rw [hm]; rfl
      rw [← RNState.with_bpend_false rs Hpre.1 (c := cs0) (k := k0 + 1)
        (b := false)]
      iframe Hrn
      ipureintro; exact ⟨Hcs0.1, Hcs0.2.1, Hcs0.2.2.1, Hcs0.2.2.2, trivial⟩
  -- (2026-12-13, W02 `hBF` stage 3) a static node records the new configuration's ids (`ApplyCCPe`)
  ihave Hrn := ownRawNode_peRecStatic γ rn id rs
    (fun s => ccNewIds (ccV2Of o).1 (ccV2Of o).2 γ.reCfg (domSet s.progress)) (fun _ _ => rfl) $$ Hrn
  iunfold ownRawNodeWith at Hrn
  iNamed Hrn
  have Hm := hm
  have Hap0 := Hap0 hm
  icases ownRawNode_static_open γ rs Hm fp ds cf rnv.raft' id s $$ Hphys Hghost with
    ⟨Hphys, Hghost, %Htrk, %Hnl, #Hcl, #Hlw, #Hxw⟩
  have Hrel : NStateRel s (toPState s) := ⟨rfl, Hwf⟩
  have Hin := Hin Hm
  rcases o with m | m
  · -- a `ConfChange`: `AsV2` makes the one change, a fresh `*ConfChangeV2`
    simp only [ownConfChangeI]
    icases Hc with ⟨%p, %Hcv, Hc1⟩
    subst Hcv
    wp_auto_lc 1
    wp_apply wp_ConfChange_AsV2 p dq m $$ [$Hc1] as %v2 ⟨Hc1, Hch⟩
    have Hap : CCApplies γ.reCfg id m.asV2.transition m.asV2.changes := Hap0
    by_cases Hsh : CCShrink γ.reCfg (ccV2Of (.v1 m)).1 (ccV2Of (.v1 m)).2
    · -- a shrinking change: as in stage L
      have Hn0 : CCShrink γ.reCfg m.asV2.transition m.asV2.changes := Hsh
      icases ownRaftPhys_progress_dom γ.reCfg rnv.raft' id s $$ Hphys with ⟨%Hsub, Hphys⟩
      icases ownRaftPhys_progress_size γ.reCfg rnv.raft' id s $$ Hphys with ⟨%Hsz, Hphys⟩
      obtain ⟨lrn', Hd', Hsz', Hn, Hlp⟩ := applyCC_of_shrink γ.reCfg s.progress _ _ Hn0 Hsub Hsz
      icases ownRaftGhost_ns_last γ id s Hnl $$ Hghost with ⟨%Hli2, Hghost⟩
      icases ownRaftGhost_lastTermN γ id s $$ Hghost with ⟨%Hlt0, Hghost⟩
      icases ownRaftPhys_lastTerm γ.reCfg rnv.raft' id s Hlt0 $$ Hphys with ⟨%Hlt, Hphys⟩
      ihave %Hltz := ownRaftGhost_leader_tnz γ id s $$ Hghost
      wp_apply +noauto (raft.applyConfChange.spec_simple (raft.applyConfChange.untraced wp_raft_applyConfChange)) γ.reCfg rnv.raft'
          id s v2 m.asV2 (DFrac.own 1) lrn' Hd' Hsz' Hn Hltz (fun hl => by rw [Hwf.1, hl]) Hli2 Hlt
          (applyCCPe_of_rec fun k hk => Hφ (Hmd.1 hm) k (by
            rw [ccNewIds_of (t := (ccV2Of (.v1 m)).1) (ccs := (ccV2Of (.v1 m)).2) Hn]; exact hk))
          Hin (by tr_none)
        $$ [$Hphys $Hch] as %cs %xs %ls %s' ⟨Hphys, -, Hcs, %Hcs0, %Hok, %Hdom'⟩
      iapply (wp_ncfupd _ _ (by rfl))
      unfold ncfupd
      iintro Hnc
      imod rawNode_applyCC_reseal γ rn id rs s s' _ rnv sv hprev steps Hm Hrel Hin Hasync Hdlen Hunp
        Hsnap Hstok Htrm Hstor Hpvoff Hrs_out Hrs_unst Hrs_clb Hrnfl Hloan Hsdt Hrole Hphs (Hdom' ▸ Hok)
        (trackedOk_shrink Htrk Hlp Hdom') Hnl Hgtr HtrG
        $$ Hrn Hphys Hghost Hsdrf Hsoft Hhard Hsteps Hsteps_cap Hpend Hdeliv Hstrecs Hloanc Hcl Hsloc Hhist Hledger Hlw Hxw Hdur Hdd Hnc Hlc1 with ⟨Hnc, Hrn⟩
      imodintro
      iframe Hnc
      try wp_auto
      iapply HΦ $$ %cs %(ConfStateM.mk xs ls [] [] false)
      simp only [named]
      iframe Hcs
      isplitl [Hc1]
      · try simp only [ownConfChangeI]
        iexists p
        iframe Hc1
        ipureintro; rfl
      ileft
      isplitr
      · ipureintro; exact Hm
      ileft
      iframe Hrn
      ipureintro
      exact ⟨Hsh, Hcs0.1, fun k hk => Hd' k ((GMap.elem_of_elements _ _).1 (Hcs0.2.mem_iff.1 hk)),
        trivial, trivial, trivial⟩
    · -- any other change: detached, at the new configuration
      icases ownRaftPhys_progress_dom γ.reCfg rnv.raft' id s $$ Hphys with ⟨%Hsub, Hphys⟩
      icases ownRaftPhys_progress_size γ.reCfg rnv.raft' id s $$ Hphys with ⟨%Hsz, Hphys⟩
      have HdL : ∀ k, k ∈ domSet s.progress \ γ.reCfg → k ∉ γ.reCfg :=
        fun k hk => ((GMap.elem_of_difference _ _ _).1 hk).2
      have HU : γ.reCfg ∪ (domSet s.progress \ γ.reCfg) = domSet s.progress := by
        apply GMap.set_eq; intro k
        rw [GMap.elem_of_union, GMap.elem_of_difference]
        constructor
        · rintro (h | ⟨h, -⟩)
          · exact (GMap.elem_of_subseteq _ _).1 Hsub k h
          · exact h
        · intro h
          by_cases hk : k ∈ γ.reCfg
          · exact .inl hk
          · exact .inr ⟨h, hk⟩
      have HszL : (GMap.size (γ.reCfg ∪ (domSet s.progress \ γ.reCfg)) : Int) ≤ 2 ^ 62 := by
        rw [HU, GMap.size_dom]; exact Hsz
      obtain ⟨c', Happ, Hsz', Hin'⟩ := Hap _ HdL HszL
      have Happ' : ccApplyM (ccV2Of (.v1 m)).1 (ccV2Of (.v1 m)).2 (cfgState γ.reCfg (domSet s.progress \ γ.reCfg)) = some c' := Happ
      ihave Hphys := ownRaftPhys_toC' $$ Hphys
      icases ownRaftGhost_ns_last γ id s Hnl $$ Hghost with ⟨%Hli2, Hghost⟩
      icases ownRaftGhost_lastTermN γ id s $$ Hghost with ⟨%Hlt0, Hghost⟩
      icases ownRaftPhysC_lastTerm _ rnv.raft' id s Hlt0 $$ Hphys with ⟨%Hlt, Hphys⟩
      ihave %Hltz := ownRaftGhost_leader_tnz γ id s $$ Hghost
      wp_apply +noauto (raft.applyConfChange.untraced wp_raft_applyConfChange) (CfgM.simple γ.reCfg (domSet s.progress \ γ.reCfg))
          rnv.raft' id s v2 m.asV2 (DFrac.own 1) c' (by rw [cfgStateC_simple]; exact Happ) Hsz' Hltz (fun hl => by rw [Hwf.1, hl])
          (fun _ => Hin') Hli2 Hlt
          (applyCCPe_of_rec fun k hk => Hφ (Hmd.1 hm) k (by rw [ccNewIds_of Happ']; exact hk))
        (by tr_none) $$ [$Hphys $Hch] as %cs %xs %os %ls %lns %s' ⟨Hphys, -, Hcs, %Hcs0, %Hok⟩
      try wp_auto
      iapply HΦ $$ %cs %(ConfStateM.mk xs ls os lns c'.cfg.autoLeave)
      simp only [named]
      iframe Hcs
      isplitl [Hc1]
      · try simp only [ownConfChangeI]
        iexists p
        iframe Hc1
        ipureintro; rfl
      ileft
      isplitr
      · ipureintro; exact Hm
      iright
      isplitr
      · ipureintro; exact Hsh
      iexists (domSet s.progress \ γ.reCfg), c', s, s'
      ihave Hpown := lentPend_forget γ id rs.bw rs.slent steps rs.steps $$ Hpend
      isplitl [Hrn Hphys Hsteps Hsteps_cap Hpown]
      · iapply ownRawNodeC_intro c'.cfg rn id s' rnv sv hprev steps rs.steps rs.slent Hasync
          $$ Hrn Hphys Hsoft [Hhard] Hsteps Hsteps_cap Hpown
        · iapply prevHS_hsRO $$ Hhard
      ipureintro
      exact ⟨HdL, Happ', Hcs0.1, Hcs0.2.1, Hcs0.2.2.1, Hcs0.2.2.2, rfl, Hok⟩
  · -- a `ConfChangeV2`: `AsV2` is itself
    simp only [ownConfChangeI]
    icases Hc with ⟨%p, %Hcv, Hch⟩
    subst Hcv
    wp_auto_lc 1
    wp_apply wp_ConfChangeV2_AsV2
    have Hap : CCApplies γ.reCfg id m.transition m.changes := Hap0
    by_cases Hsh : CCShrink γ.reCfg (ccV2Of (.v2 m)).1 (ccV2Of (.v2 m)).2
    · -- a shrinking change: as in stage L
      have Hn0 : CCShrink γ.reCfg m.transition m.changes := Hsh
      icases ownRaftPhys_progress_dom γ.reCfg rnv.raft' id s $$ Hphys with ⟨%Hsub, Hphys⟩
      icases ownRaftPhys_progress_size γ.reCfg rnv.raft' id s $$ Hphys with ⟨%Hsz, Hphys⟩
      obtain ⟨lrn', Hd', Hsz', Hn, Hlp⟩ := applyCC_of_shrink γ.reCfg s.progress _ _ Hn0 Hsub Hsz
      icases ownRaftGhost_ns_last γ id s Hnl $$ Hghost with ⟨%Hli2, Hghost⟩
      icases ownRaftGhost_lastTermN γ id s $$ Hghost with ⟨%Hlt0, Hghost⟩
      icases ownRaftPhys_lastTerm γ.reCfg rnv.raft' id s Hlt0 $$ Hphys with ⟨%Hlt, Hphys⟩
      ihave %Hltz := ownRaftGhost_leader_tnz γ id s $$ Hghost
      wp_apply +noauto (raft.applyConfChange.spec_simple (raft.applyConfChange.untraced wp_raft_applyConfChange)) γ.reCfg rnv.raft'
          id s p m dq lrn' Hd' Hsz' Hn Hltz (fun hl => by rw [Hwf.1, hl]) Hli2 Hlt
          (applyCCPe_of_rec fun k hk => Hφ (Hmd.1 hm) k (by
            rw [ccNewIds_of (t := (ccV2Of (.v2 m)).1) (ccs := (ccV2Of (.v2 m)).2) Hn]; exact hk))
          Hin (by tr_none)
        $$ [$Hphys $Hch] as %cs %xs %ls %s' ⟨Hphys, Hch, Hcs, %Hcs0, %Hok, %Hdom'⟩
      iapply (wp_ncfupd _ _ (by rfl))
      unfold ncfupd
      iintro Hnc
      imod rawNode_applyCC_reseal γ rn id rs s s' _ rnv sv hprev steps Hm Hrel Hin Hasync Hdlen Hunp
        Hsnap Hstok Htrm Hstor Hpvoff Hrs_out Hrs_unst Hrs_clb Hrnfl Hloan Hsdt Hrole Hphs (Hdom' ▸ Hok)
        (trackedOk_shrink Htrk Hlp Hdom') Hnl Hgtr HtrG
        $$ Hrn Hphys Hghost Hsdrf Hsoft Hhard Hsteps Hsteps_cap Hpend Hdeliv Hstrecs Hloanc Hcl Hsloc Hhist Hledger Hlw Hxw Hdur Hdd Hnc Hlc1 with ⟨Hnc, Hrn⟩
      imodintro
      iframe Hnc
      try wp_auto
      iapply HΦ $$ %cs %(ConfStateM.mk xs ls [] [] false)
      simp only [named]
      iframe Hcs
      isplitl [Hch]
      · try simp only [ownConfChangeI]
        iexists p
        iframe Hch
        ipureintro; rfl
      ileft
      isplitr
      · ipureintro; exact Hm
      ileft
      iframe Hrn
      ipureintro
      exact ⟨Hsh, Hcs0.1, fun k hk => Hd' k ((GMap.elem_of_elements _ _).1 (Hcs0.2.mem_iff.1 hk)),
        trivial, trivial, trivial⟩
    · -- any other change: detached, at the new configuration
      icases ownRaftPhys_progress_dom γ.reCfg rnv.raft' id s $$ Hphys with ⟨%Hsub, Hphys⟩
      icases ownRaftPhys_progress_size γ.reCfg rnv.raft' id s $$ Hphys with ⟨%Hsz, Hphys⟩
      have HdL : ∀ k, k ∈ domSet s.progress \ γ.reCfg → k ∉ γ.reCfg :=
        fun k hk => ((GMap.elem_of_difference _ _ _).1 hk).2
      have HU : γ.reCfg ∪ (domSet s.progress \ γ.reCfg) = domSet s.progress := by
        apply GMap.set_eq; intro k
        rw [GMap.elem_of_union, GMap.elem_of_difference]
        constructor
        · rintro (h | ⟨h, -⟩)
          · exact (GMap.elem_of_subseteq _ _).1 Hsub k h
          · exact h
        · intro h
          by_cases hk : k ∈ γ.reCfg
          · exact .inl hk
          · exact .inr ⟨h, hk⟩
      have HszL : (GMap.size (γ.reCfg ∪ (domSet s.progress \ γ.reCfg)) : Int) ≤ 2 ^ 62 := by
        rw [HU, GMap.size_dom]; exact Hsz
      obtain ⟨c', Happ, Hsz', Hin'⟩ := Hap _ HdL HszL
      have Happ' : ccApplyM (ccV2Of (.v2 m)).1 (ccV2Of (.v2 m)).2 (cfgState γ.reCfg (domSet s.progress \ γ.reCfg)) = some c' := Happ
      ihave Hphys := ownRaftPhys_toC' $$ Hphys
      icases ownRaftGhost_ns_last γ id s Hnl $$ Hghost with ⟨%Hli2, Hghost⟩
      icases ownRaftGhost_lastTermN γ id s $$ Hghost with ⟨%Hlt0, Hghost⟩
      icases ownRaftPhysC_lastTerm _ rnv.raft' id s Hlt0 $$ Hphys with ⟨%Hlt, Hphys⟩
      ihave %Hltz := ownRaftGhost_leader_tnz γ id s $$ Hghost
      wp_apply +noauto (raft.applyConfChange.untraced wp_raft_applyConfChange) (CfgM.simple γ.reCfg (domSet s.progress \ γ.reCfg))
          rnv.raft' id s p m dq c' (by rw [cfgStateC_simple]; exact Happ) Hsz' Hltz (fun hl => by rw [Hwf.1, hl])
          (fun _ => Hin') Hli2 Hlt
          (applyCCPe_of_rec fun k hk => Hφ (Hmd.1 hm) k (by rw [ccNewIds_of Happ']; exact hk))
        (by tr_none) $$ [$Hphys $Hch] as %cs %xs %os %ls %lns %s' ⟨Hphys, Hch, Hcs, %Hcs0, %Hok⟩
      try wp_auto
      iapply HΦ $$ %cs %(ConfStateM.mk xs ls os lns c'.cfg.autoLeave)
      simp only [named]
      iframe Hcs
      isplitl [Hch]
      · try simp only [ownConfChangeI]
        iexists p
        iframe Hch
        ipureintro; rfl
      ileft
      isplitr
      · ipureintro; exact Hm
      iright
      isplitr
      · ipureintro; exact Hsh
      iexists (domSet s.progress \ γ.reCfg), c', s, s'
      ihave Hpown := lentPend_forget γ id rs.bw rs.slent steps rs.steps $$ Hpend
      isplitl [Hrn Hphys Hsteps Hsteps_cap Hpown]
      · iapply ownRawNodeC_intro c'.cfg rn id s' rnv sv hprev steps rs.steps rs.slent Hasync
          $$ Hrn Hphys Hsoft [Hhard] Hsteps Hsteps_cap Hpown
        · iapply prevHS_hsRO $$ Hhard
      ipureintro
      exact ⟨HdL, Happ', Hcs0.1, Hcs0.2.1, Hcs0.2.2.1, Hcs0.2.2.2, rfl, Hok⟩

end proof

end EtcdGrove
end Perennial
