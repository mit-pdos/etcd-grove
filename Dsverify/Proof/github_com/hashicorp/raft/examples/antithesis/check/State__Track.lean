/-
Lean-first (no Rocq counterpart). #68 H1 P4 (2026-11-29): the proof of `State.Track` (B 670-712):
the successor's `chain'`, `termLen'`, `srvLen'` (`trackOut`) set on a copy of `ns`, then `viol'`
(`trackViol`): each of the Go's eleven property checks joined (`wp_join`) at `v` holding
`violAdd s.viol` of the checks so far.
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Track
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__CommitRecOf
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__idx
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__clone
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.SubSeq
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__e
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__index
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__entry
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.TermInts__Has
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.TermInts__Get
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.TermInts__With
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Max
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.setInt
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Comparable
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.At
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.IsPrefix
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.EntriesEqual
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.Matching
public import Dsverify.Spec.github_com.hashicorp.raft.examples.antithesis.check.SetAdd
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.StepLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.TrackLaws
public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.check.RaftOpLaws

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace HraftCheck

open Iris Iris.BI Iris.ProofMode

set_option hygiene false in
/-- A `Track` check that does not hold: `v` unchanged (`u` holding it). -/
macro "vskip " u:term:max : tactic => `(tactic| (
  wpx
  simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  isplitr
  · ipureintro; first | rfl | trivial
  iexists $u
  iframe
  try iassumption))

set_option hygiene false in
/-- A `Track` check that holds: `v = SetAdd(v, x)` (`u` holding `V`). -/
macro "vadd " u:term:max V:term:max : tactic => `(tactic| (
  wpx
  wp_apply wp_setAdd $u $V _ as %u' #Hu'
  · iframe
    isplitl
    · iassumption
    ipureintro; omega
  wpx
  simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  isplitr
  · ipureintro; first | rfl | trivial
  iexists u'
  iframe
  try iassumption))

section proof
set_option linter.unusedSimpArgs false
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.examples.antithesis.check.Assumptions]

/-- `Track`'s `v` after one more check: `x` added where the check holds. -/
def vstep (V : SSet) (b : Bool) (x : Str) : SSet := if b then setAdd V x else V

theorem vstep_len {V : SSet} {i : Nat} (h : V.length ≤ i) (b : Bool) (x : Str) : (vstep V b x).length ≤ i + 1 := by
  unfold vstep; split
  · exact Nat.le_trans (WOps.setAdd_length V x) (by omega)
  · omega

theorem stp_setInt_len (xs : List Int) (k v : Int) : (setInt xs k v).length = xs.length :=
  WOps.setAt_length xs k v

set_option maxHeartbeats 3200000 in
set_option goose.wp.extras false in
theorem State.Track.wp_proof
    (wp_cro : State.CommitRecOf.spec (GF := GF) (hG := hG))
    (wp_idx : State.idx.spec (GF := GF) (hG := hG))
    (wp_subSeq : SubSeq.spec (GF := GF) (hG := hG))
    (wp_e : Event.e.spec (GF := GF) (hG := hG))
    (wp_clone : State.clone.spec (GF := GF) (hG := hG))
    (wp_tHas : TermInts.Has.spec (GF := GF) (hG := hG))
    (wp_tGet : TermInts.Get.spec (GF := GF) (hG := hG))
    (wp_tWith : TermInts.With.spec (GF := GF) (hG := hG))
    (wp_max : Max.spec (GF := GF) (hG := hG))
    (wp_setInt : setInt.spec (GF := GF) (hG := hG))
    (wp_comparable : Comparable.spec (GF := GF) (hG := hG))
    (wp_index : Event.index.spec (GF := GF) (hG := hG))
    (wp_at : At.spec (GF := GF) (hG := hG))
    (wp_entry : Event.entry.spec (GF := GF) (hG := hG))
    (wp_isPrefix : IsPrefix.spec (GF := GF) (hG := hG))
    (wp_ee : EntriesEqual.spec (GF := GF) (hG := hG))
    (wp_matching : Matching.spec (GF := GF) (hG := hG))
    (wp_setAdd : SetAdd.spec (GF := GF) (hG := hG)) :
    State.Track.spec (GF := GF) (hG := hG) := by
  intro p s np ns n e ev s'
  wp_start as ⟨#Hs, Hns, #He, %Hpre⟩
  obtain ⟨Hbf, Hcfg, Ho⟩ := Hpre
  obtain ⟨bb, hW, hnums, hroom⟩ := id Hbf
  have hbb : (bb : Int) < numBound := by have := hroom; omega
  have hN := numBound_eq
  imod stateOwn_persist np ns $$ Hns with #Hns
  ihave #Hs0 := Hs
  iunfold stateRO at Hs0
  iNamed Hs0
  iNamed Hf
  iStructNamed Hp
  ihave #Hn0 := Hns
  iunfold stateRO at Hn0
  icases Hn0 with ⟨%gn, #Hpn, #Hfn⟩
  iNamedSuffix Hfn "n"
  iNamedSuffix Hfn "n"
  iStructNamedSuffix Hpn "n"
  unfold State.track at Ho
  obtain ⟨rc, hrc, Ho⟩ := bind_ok Ho
  obtain ⟨k, hk, Ho⟩ := bind_ok Ho
  obtain ⟨newC, hnewC, Ho⟩ := bind_ok Ho
  obtain ⟨ee, hee, Ho⟩ := bind_ok Ho
  obtain ⟨o, hout, Ho⟩ := bind_ok Ho
  obtain ⟨v, hv, Ho⟩ := bind_ok Ho
  have hs' := WOps.pure_ok_eq Ho
  subst hs'
  wpx
  wp_apply wp_cro p s n e ev rc $$ [Hs He] as %grc %Hgrc
  · iframe Hs He; ipureintro; exact ⟨Hbf, hrc⟩
  wpx
  wp_apply wp_idx p s n k $$ [Hs] as %w ⟨%Hw, %Hwk⟩
  · iframe Hs; ipureintro; exact hk
  have Hk0 : 0 ≤ sint.Z w := by omega
  have hkn : sint.nat w = k := by have := sint_nat_cast Hk0; omega
  have Hk1 : sint.Z w < s.cfg.server.length := by rw [Hw]; exact_mod_cast Hwk
  have hkw : ((k : Nat) : Int) = sint.Z w := by omega
  subst hkn
  wpx
  ipersist «rec»
  iStructNamedPrefix «rec» "R"
  ipersist k
  ipersist adv
  ipersist s
  ipersist ev
  ipersist ns
  have hadv : decide (sint.Z (W64 0) < sint.Z grc.C') = decide (rc.c > 0) := by
    rw [show sint.Z (W64 0) = 0 from rfl, Hgrc.1]
  rw [hadv]
  have hnl : s.log.length = s.cfg.server.length := HWf.len_log
  wp_join iprop(∃ sl, newC_ptr ↦ sl ∗ logRO sl newC) at next with [newC] as ⟨%nsl, newC, #HnewC⟩
  · wp_if_destruct
    · simp only [decide_eq_true Hif, ite_true] at hnewC
      icases logsRO_at gn.Log' ns.log w ⟨Hk0, by rw [HWfn.len_log, Hcfg]; exact Hk1⟩ $$ HLogn with ⟨%lv, #Hlv, #Hll⟩
      wp_apply wp_load_at gn.Log' w lv Hk0 $$ [Hlv]
      · iexact Hlv
      wpx
      wp_apply wp_subSeq lv (ns.log[sint.nat w]!) (W64 1) grc.C' newC $$ [Hll] as %u #Hu
      · iframe Hll; ipureintro; rw [show sint.Z (W64 1) = 1 from rfl, Hgrc.1]; exact hnewC
      wpx
      isplitr
      · ipureintro; first | rfl | trivial
      iexists u
      iframe newC Hu
    · simp only [decide_eq_false Hif, Bool.false_eq_true, ite_false] at hnewC
      have hn' := WOps.pure_ok_eq hnewC
      subst hn'
      wpx
      isplitr
      · ipureintro; first | rfl | trivial
      iexists _
      iframe newC
      iapply logRO_nil
  ipersist newC
  ipersist ct
  wp_apply wp_e e ev ee $$ [He]
  · iframe He; ipureintro; exact hee
  wpx
  ipersist restarted
  wp_apply wp_clone np ns $$ [Hns] as %q Hq
  · iexact Hns
  wpx
  ipersist out
  ihave %Hncl := logRO_len _ _ $$ HnewC
  ihave %Hscl := logRO_len _ _ $$ HChain
  unfold State.trackOut at hout
  simp only at hout
  generalize hch : (if (decide (rc.c > 0) && decide (newC.length > s.chain.length)) = true then newC
    else s.chain) = chain at hout
  wp_join iprop(stateOwn q { ns with chain := chain }) at next with [Hq] as Hq
  · wp_if_destruct
    · have hpos := Hif
      wp_if_destruct
      · simp only [decide_eq_true hpos, decide_eq_true (show newC.length > s.chain.length by
          have := Hif; rw [Hncl, Hscl] at this; exact_mod_cast this), Bool.and_self, ite_true] at hch
        subst hch
        wpx
        wp_apply wp_set_chain q ns nsl newC $$ [Hq HnewC] as Hq
        · iframe Hq HnewC
        wp_join_done
      · simp only [decide_eq_true hpos, decide_eq_false (show ¬ newC.length > s.chain.length by
          have := Hif; rw [Hncl, Hscl] at this; exact_mod_cast this), Bool.and_false, Bool.false_eq_true,
          ite_false] at hch
        subst hch
        wpx
        wp_apply wp_set_chain q ns g.Chain' s.chain $$ [Hq HChain] as Hq
        · iframe Hq HChain
        wp_join_done
    · simp only [decide_eq_false Hif, Bool.false_and, Bool.false_eq_true, ite_false] at hch
      subst hch
      wpx
      wp_apply wp_set_chain q ns g.Chain' s.chain $$ [Hq HChain] as Hq
      · iframe Hq HChain
      wp_join_done
  wp_join iprop(stateOwn q o) at next with [Hq] as Hq
  · wp_if_destruct
    · simp only [decide_eq_true Hif, ite_true] at hout
      obtain ⟨old, hold, hout⟩ := bind_ok hout
      have ho' := WOps.pure_ok_eq hout
      subst ho'
      wpx
      rw [github_com.hashicorp.raft.examples.antithesis.check.TermInts.TypeAssumptions.ptr_Has_unfold.method_unfold]
      wpx
      wp_apply wp_tHas g.TermLen' s.termLen grc.T' $$ [HTermLen]
      · iexact HTermLen
      rw [Hgrc.2.1]
      cases hh : s.termLen.has rc.t
      · simp only [hh, Bool.false_eq_true, ite_false] at hold
        have hold' := WOps.pure_ok_eq hold
        subst hold'
        wpx
        wp_apply wp_max (W64 0) nsl.len as %wm %Hwm
        wpx
        rw [github_com.hashicorp.raft.examples.antithesis.check.TermInts.TypeAssumptions.ptr_With_unfold.method_unfold]
        wpx
        wp_apply wp_tWith g.TermLen' s.termLen grc.T' wm $$ [HTermLen] as %tu #Htu
        · iframe HTermLen; ipureintro; have := hW.termLen.1; omega
        wpx
        wp_apply wp_set_termLen q { ns with chain := chain } tu _ $$ [Hq Htu] as Hq
        · iframe Hq Htu
        wpx
        icases intsRO_at g.SrvLen' s.srvLen w ⟨Hk0, by rw [HWf.len_srvLen]; exact Hk1⟩ $$ HSrvLen with ⟨%wsv, #Hwsv, %Hwsvv⟩
        wp_apply wp_load_at g.SrvLen' w wsv Hk0 $$ [Hwsv]
        · iexact Hwsv
        wpx
        wp_apply wp_max wsv nsl.len as %wm2 %Hwm2
        wpx
        wp_apply wp_setInt g.SrvLen' s.srvLen w wm2 $$ [HSrvLen] as %su #Hsu
        · iframe HSrvLen; ipureintro; rw [HWf.len_srvLen]; exact Hk1
        wpx
        wp_apply wp_set_srvLen q { { ns with chain := chain } with termLen := s.termLen.with (sint.Z grc.T') (sint.Z wm) } su (setInt s.srvLen (sint.Z w) (sint.Z wm2))
          (by rw [stp_setInt_len, HWf.len_srvLen, ← Hcfg]) $$ [Hq Hsu] as Hq
        · iframe Hq Hsu
        wpx
        have e1 : s.termLen.with rc.t (imax 0 ↑newC.length) = s.termLen.with (sint.Z grc.T') (sint.Z wm) := by
          rw [Hwm, show sint.Z (W64 0) = 0 from rfl, Hncl, Hgrc.2.1]
        have e2 : setInt s.srvLen (↑(sint.nat w)) (imax s.srvLen[sint.nat w]! ↑newC.length) =
            setInt s.srvLen (sint.Z w) (sint.Z wm2) := by
          rw [Hwm2, Hwsvv, Hncl, hkw]
        rw [e1, e2]
        wp_join_done
      · simp only [hh, ite_true] at hold
        wpx
        rw [github_com.hashicorp.raft.examples.antithesis.check.TermInts.TypeAssumptions.ptr_Get_unfold.method_unfold]
        wpx
        wp_apply wp_tGet g.TermLen' s.termLen grc.T' old $$ [HTermLen] as %wo %Hwo
        · iframe HTermLen; ipureintro; rw [Hgrc.2.1]; exact hold
        wpx
        wp_apply wp_max wo nsl.len as %wm %Hwm
        wpx
        rw [github_com.hashicorp.raft.examples.antithesis.check.TermInts.TypeAssumptions.ptr_With_unfold.method_unfold]
        wpx
        wp_apply wp_tWith g.TermLen' s.termLen grc.T' wm $$ [HTermLen] as %tu #Htu
        · iframe HTermLen; ipureintro; have := hW.termLen.1; omega
        wpx
        wp_apply wp_set_termLen q { ns with chain := chain } tu _ $$ [Hq Htu] as Hq
        · iframe Hq Htu
        wpx
        icases intsRO_at g.SrvLen' s.srvLen w ⟨Hk0, by rw [HWf.len_srvLen]; exact Hk1⟩ $$ HSrvLen with ⟨%wsv, #Hwsv, %Hwsvv⟩
        wp_apply wp_load_at g.SrvLen' w wsv Hk0 $$ [Hwsv]
        · iexact Hwsv
        wpx
        wp_apply wp_max wsv nsl.len as %wm2 %Hwm2
        wpx
        wp_apply wp_setInt g.SrvLen' s.srvLen w wm2 $$ [HSrvLen] as %su #Hsu
        · iframe HSrvLen; ipureintro; rw [HWf.len_srvLen]; exact Hk1
        wpx
        wp_apply wp_set_srvLen q { { ns with chain := chain } with termLen := s.termLen.with (sint.Z grc.T') (sint.Z wm) } su (setInt s.srvLen (sint.Z w) (sint.Z wm2))
          (by rw [stp_setInt_len, HWf.len_srvLen, ← Hcfg]) $$ [Hq Hsu] as Hq
        · iframe Hq Hsu
        wpx
        have e1 : s.termLen.with rc.t (imax old ↑newC.length) = s.termLen.with (sint.Z grc.T') (sint.Z wm) := by
          rw [Hwm, Hwo, Hncl, Hgrc.2.1]
        have e2 : setInt s.srvLen (↑(sint.nat w)) (imax s.srvLen[sint.nat w]! ↑newC.length) =
            setInt s.srvLen (sint.Z w) (sint.Z wm2) := by
          rw [Hwm2, Hwsvv, Hncl, hkw]
        rw [e1, e2]
        wp_join_done
    · simp only [decide_eq_false Hif, Bool.false_eq_true, ite_false] at hout
      have ho' := WOps.pure_ok_eq hout
      subst ho'
      wpx
      wp_apply wp_set_termLen q { ns with chain := chain } g.TermLen' s.termLen $$ [Hq HTermLen] as Hq
      · iframe Hq HTermLen
      wpx
      wp_apply wp_set_srvLen q { { ns with chain := chain } with termLen := s.termLen } g.SrvLen' s.srvLen (by rw [HWf.len_srvLen, ← Hcfg]) $$ [Hq HSrvLen] as Hq
      · iframe Hq HSrvLen
      wpx
      wp_join_done
  unfold State.trackViol at hv
  obtain ⟨b1, hb1, hv⟩ := bind_ok hv
  obtain ⟨b2, hb2, hv⟩ := bind_ok hv
  obtain ⟨b3, hb3, hv⟩ := bind_ok hv
  obtain ⟨b5, hb5, hv⟩ := bind_ok hv
  obtain ⟨b8, hb8, hv⟩ := bind_ok hv
  obtain ⟨b9, hb9, hv⟩ := bind_ok hv
  have hv' := WOps.pure_ok_eq hv
  subst hv'
  unfold State.commitSafetyBad at hb1
  unfold State.stateMachineSafetyBad at hb2
  unfold State.committedEntriesPreservedBad at hb5
  iunfold stateOwn at Hq
  icases Hq with ⟨%go, Hgo, #Hqf⟩
  ihave #Hqf2 := Hqf
  iNamedSuffix Hqf2 "o"
  iNamedSuffix Hfo "o"
  have hvl0 : s.viol.length ≤ s.viol.length + 0 := Nat.le_refl _
  have hvb : (s.viol.length : Int) + 12 < 2 ^ 63 := by have := hW.viol; omega
  wpx
  simp only [violAdd, List.foldl]
  -- CommitSafety
  wp_join iprop(∃ u, v_ptr ↦ u ∗ strsRO u (if b1 = true then setAdd s.viol go!"CommitSafety" else s.viol) ∗
      q ↦ go) at next with [v Hgo] as ⟨%u1, v, #Hu1, Hgo⟩
  · wp_if_destruct
    · simp only [decide_eq_true Hif, pure_ok, andM_ok_true] at hb1
      obtain ⟨cp, hcp, hb1⟩ := trl_notM hb1
      subst hb1
      wpx
      wp_apply wp_comparable g.Chain' s.chain nsl newC cp $$ [HChain HnewC]
      · iframe HChain HnewC; ipureintro; exact hcp
      wpx
      cases cp
      · wpx
        wp_apply wp_setAdd g.Viol' s.viol go!"CommitSafety" $$ [HViol] as %u #Hu
        · iframe HViol; ipureintro; omega
        wpx
        simp only [Bool.not_false, ite_true]
        isplitr
        · ipureintro; first | rfl | trivial
        iexists u
        iframe v Hu Hgo
      · wpx
        simp only [Bool.not_true, Bool.false_eq_true, ite_false]
        isplitr
        · ipureintro; first | rfl | trivial
        iexists _
        iframe v HViol Hgo
    · simp only [decide_eq_false Hif, pure_ok, andM_ok_false, Except.ok.injEq] at hb1
      subst hb1
      wpx
      simp only [Bool.false_eq_true, ite_false]
      isplitr
      · ipureintro; first | rfl | trivial
      iexists _
      iframe v HViol Hgo
  have hV1 := vstep_len hvl0 b1 go!"CommitSafety"
  unfold vstep at hV1
  generalize (if b1 = true then setAdd s.viol go!"CommitSafety" else s.viol) = V1 at hV1 ⊢
  -- StateMachineSafety
  wp_join iprop(∃ u, v_ptr ↦ u ∗ strsRO u (if b2 = true then setAdd V1 go!"StateMachineSafety" else V1) ∗
      q ↦ go) at next with [v Hgo] as ⟨%u2, v, #Hu2, Hgo⟩
  · obtain ⟨xe, hxe, hb2⟩ := trl_andM hb2
    obtain ⟨e2, he2, hxe⟩ := bind_ok hxe
    rw [hee] at he2
    cases he2
    have hxe' := WOps.pure_ok_eq hxe
    subst hxe'
    wpx
    wp_apply wp_e e ev ee $$ [He]
    · iframe He; ipureintro; exact hee
    wpx
    wp_if_destruct
    · rcases hb2 with ⟨h, -⟩ | ⟨-, hb2⟩
      · simp at h
      obtain ⟨y, hy, hb2⟩ := trl_notM hb2
      subst hb2
      obtain ⟨y1, hy1, hy⟩ := trl_andM hy
      obtain ⟨ix, hix, hy1⟩ := bind_ok hy1
      have hy1' := WOps.pure_ok_eq hy1
      subst hy1'
      wpx
      wp_apply wp_index e ev ix $$ [He] as %wi %Hwi
      · iframe He; ipureintro; exact hix
      ihave %Hocl := logRO_len _ _ $$ HChaino
      wpx
      by_cases hle : ix ≤ (o.chain.length : Int)
      · rw [decide_eq_true (show sint.Z wi ≤ sint.Z go.Chain'.len by rw [Hwi, Hocl]; exact hle)]
        rcases hy with ⟨h, -⟩ | ⟨-, hy⟩
        · simp [hle] at h
        obtain ⟨ix2, hix2, hy⟩ := bind_ok hy
        rw [hix] at hix2
        cases hix2
        obtain ⟨a0, ha0, hy⟩ := bind_ok hy
        obtain ⟨en, hen, hy⟩ := bind_ok hy
        have hy' := WOps.pure_ok_eq hy
        subst hy'
        wpx
        wp_apply wp_index e ev ix $$ [He] as %wi2 %Hwi2
        · iframe He; ipureintro; exact hix
        wpx
        wp_apply wp_at go.Chain' o.chain wi2 a0 $$ [HChaino] as %ga %Hga
        · iframe HChaino; ipureintro; rw [Hwi2]; exact ha0
        wpx
        wp_apply wp_entry e ev en $$ [He] as %gen %Hgen
        · iframe He; ipureintro; exact hen
        wpx
        rw [entryRel_beq Hga Hgen]
        wp_if_destruct
        · have Ht1 := Hif
          wpx
          wp_if_destruct
          · have Ht2 := Hif
            wpx
            wp_if_destruct
            · simp only [Ht1, Ht2, Hif, decide_true, Bool.and_self, Bool.not_true]
              vskip u1
            · simp only [Ht1, Ht2, Hif, decide_true, decide_false, Bool.and_true, Bool.and_false, Bool.not_false]
              vadd u1 V1
          · simp only [Ht1, Hif, decide_true, decide_false, Bool.true_and, Bool.false_and, Bool.not_false]
            vadd u1 V1
        · simp only [Hif, decide_false, Bool.false_and, Bool.not_false]
          vadd u1 V1
      · rw [decide_eq_false (show ¬ sint.Z wi ≤ sint.Z go.Chain'.len by rw [Hwi, Hocl]; exact hle)]
        rcases hy with ⟨-, hy⟩ | ⟨h, -⟩
        · subst hy
          vadd u1 V1
        · simp [hle] at h
    · rcases hb2 with ⟨-, hb2⟩ | ⟨h, -⟩
      · subst hb2
        vskip u1
      · exact absurd (by simpa using h) Hif
  have hV2 := vstep_len hV1 b2 go!"StateMachineSafety"
  unfold vstep at hV2
  generalize (if b2 = true then setAdd V1 go!"StateMachineSafety" else V1) = V2 at hV2 ⊢
  sorry

end proof

end HraftCheck
end EtcdGrove
end Perennial
