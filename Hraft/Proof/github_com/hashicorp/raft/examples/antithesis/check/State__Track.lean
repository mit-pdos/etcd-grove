/-
Lean-first (no Rocq counterpart). #68 H1 P4 (2026-11-29): the proof of `State.Track` (B 670-712):
the successor's `chain'`, `termLen'`, `srvLen'` (`trackOut`) set on a copy of `ns`, then `viol'`
(`trackViol`): each of the Go's eleven property checks joined (`wp_join`) at `v` holding
`violAdd s.viol` of the checks so far.
-/
module

public import Proof.AbstractBullets
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__Track
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__CommitRecOf
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__idx
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.State__clone
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.SubSeq
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__e
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__index
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.Event__entry
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.TermInts__Has
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.TermInts__Get
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.TermInts__With
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.Max
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.setInt
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.Comparable
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.At
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.IsPrefix
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.EntriesEqual
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.Matching
public import Hraft.Spec.github_com.hashicorp.raft.examples.antithesis.check.SetAdd
public import Hraft.Proof.github_com.hashicorp.raft.examples.antithesis.check.StepLaws
public import Hraft.Proof.github_com.hashicorp.raft.examples.antithesis.check.TrackLaws
public import Hraft.Proof.github_com.hashicorp.raft.examples.antithesis.check.RaftOpLaws

@[expose] public section

-- Build speed: `·` blocks of 20 lines or more proved as auxiliary theorems (`Proof/AbstractBullets.lean`),
-- -11% of this module's CPU (2026-12-21; notes/STATUS.md, "Build performance (2026-12-21)").
set_option abstractBullets 20

-- Build speed: the unused-variables linter cost 2.2s of this module's CPU (2026-12-18; notes/STATUS.md,
-- "Build performance (2026-12-18)").
set_option linter.unusedVariables false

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

/-- `LeaderCompleteness`'s first loop's predicate (B 692-693). -/
def lcF1 (o : State) (ct : Int) (newC : List Entry) (j : Nat) : EvalM Bool :=
  andM (pure (o.role[j]! == leader && decide (ct < o.currentTerm[j]!))) (notM (isPrefix newC (o.log[j]!)))

/-- `LeaderCompleteness`'s second loop's predicate (B 694-696). -/
def lcF2 (s o : State) (k : Nat) (x : Int × Int) : EvalM Bool :=
  andM (pure (decide (x.1 < o.currentTerm[k]!)))
    (notM (do isPrefix (← subSeq s.chain 1 x.2) (o.log[k]!)))

theorem lcb_eq (s o : State) (k : Nat) (adv : Bool) (ct : Int) (newC : List Entry) :
    s.leaderCompletenessBad o k adv ct newC =
      (do
        let c1 ← (if adv then anyM (List.range s.cfg.server.length) (lcF1 o ct newC) else pure false :
          EvalM Bool)
        if (!c1 && s.role[k]! != leader && o.role[k]! == leader) = true then anyM s.termLen (lcF2 s o k)
        else pure c1) := by
  unfold State.leaderCompletenessBad lcF1 lcF2
  cases adv <;> simp only [Bool.false_eq_true, ↓reduceIte, bind_pure, pure_bind]

/-- `anyM` on a list's suffix: the next element evaluated, then the rest. -/
theorem anyM_drop_cons {α : Type} {l : List α} {f : α → EvalM Bool} {n : Nat} {x : α} {r : Bool}
    (h : anyM (l.drop n) f = .ok r) (hx : l[n]? = some x) :
    ∃ y, f x = .ok y ∧ (y = true → r = true) ∧ (y = false → anyM (l.drop (n + 1)) f = .ok r) := by
  rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.1 hx).1] at h
  rw [(List.getElem?_eq_some_iff.1 hx).2] at h
  unfold anyM at h
  obtain ⟨y, hy, h⟩ := bind_ok h
  refine ⟨y, hy, fun hy1 => ?_, fun hy0 => ?_⟩
  · subst hy1; simp at h; exact h
  · subst hy0; simpa using h

theorem anyM_drop_end {α : Type} {l : List α} {f : α → EvalM Bool} {r : Bool}
    (h : anyM (l.drop l.length) f = .ok r) : r = false := by
  rw [List.drop_length] at h; unfold anyM at h; simp at h; exact h

theorem trk_trackOut_cfg {s ns o : State} {rc : CommitRec} {k : Nat} {newC : List Entry}
    (h : s.trackOut ns rc k newC = .ok o) : o.cfg = ns.cfg := by
  unfold State.trackOut at h
  simp only at h
  split at h
  · obtain ⟨old, -, h⟩ := bind_ok h
    rw [WOps.pure_ok_eq h]
  · rw [WOps.pure_ok_eq h]

theorem any_drop_cons {α : Type} {l : List α} {f : α → Bool} {n : Nat} {x : α} (hx : l[n]? = some x) :
    (l.drop n).any f = (f x || (l.drop (n + 1)).any f) := by
  rw [List.drop_eq_getElem_cons (List.getElem?_eq_some_iff.1 hx).1, (List.getElem?_eq_some_iff.1 hx).2]
  simp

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
  have hocfg : o.cfg = s.cfg := (trk_trackOut_cfg hout).trans Hcfg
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
  rw [lcb_eq] at hb3
  obtain ⟨c1, hc1, hb3⟩ := bind_ok hb3
  iunfold configRO at HCfg
  icases HCfg with ⟨%gc, #Hgc, #Hsrv, %Hgcr⟩
  iStructNamedPrefix Hgc "C"
  ihave %Hsrvl := strsRO_len _ _ $$ Hsrv
  wpx
  -- LeaderCompleteness, its first loop
  wp_join iprop(lc_ptr ↦ c1 ∗ q ↦ go) at next with [lc Hgo] as ⟨lc, Hgo⟩
  · wp_if_destruct
    · simp only [decide_eq_true Hif, ite_true] at hc1
      wpx
      ihave IH : iprop(∃ (n : w64) (jv : w64), "i" ∷ i_ptr ↦ n ∗ "j" ∷ j_ptr ↦ jv ∗ "lc" ∷ lc_ptr ↦ false ∗
          "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ s.cfg.server.length ∧
            anyM ((List.range s.cfg.server.length).drop (sint.nat n)) (lcF1 o rc.t newC) = .ok c1⌝) $$ [i j lc]
      · iexists _, _
        iframe
        ipureintro
        refine ⟨by decide, by rw [show sint.Z (W64 0) = 0 from rfl]; omega, ?_⟩
        rw [show sint.nat (W64 0) = 0 from rfl, List.drop_zero]; exact hc1
      set_option goose.wp.extras true in wp_for IH
      obtain ⟨hn0, hn1, hany⟩ := Hn
      set_option goose.wp.extras true in wp_if_destruct
      · rw [Hsrvl] at Hif
        have hlt : sint.nat n < s.cfg.server.length := by word
        have hn1' : sint.nat (n + W64 1) = sint.nat n + 1 := by word
        have hp0 : 0 ≤ sint.Z (n + W64 1) := by word
        have hp1 : sint.Z (n + W64 1) ≤ s.cfg.server.length := by word
        obtain ⟨y, hy, hyt, hyf⟩ := anyM_drop_cons hany (List.getElem?_range hlt)
        obtain ⟨sv, hsv⟩ : ∃ x, s.cfg.server[sint.nat n]? = some x := ⟨_, List.getElem?_eq_getElem hlt⟩
        ihave #Hsrv' := Hsrv
        iunfold strsRO at Hsrv'
        wp_apply wp_load_index gc.Server' n s.cfg.server sv hn0 hsv $$ [Hsrv']
        · iexact Hsrv'
        wpx
        unfold lcF1 at hy
        have hro : 0 ≤ sint.Z n ∧ sint.Z n < o.role.length := ⟨hn0, by rw [HWfo.len_role, hocfg]; omega⟩
        wp_apply wp_load_at go.Role' n _ hn0 $$ [HRoleo]
        · iapply strsRO_at go.Role' o.role n hro; iexact HRoleo
        wpx
        by_cases hr : o.role[sint.nat n]! = leader
        · rw [show decide (o.role[sint.nat n]! = go!"leader") = true from decide_eq_true hr]
          wpx
          icases intsRO_at go.CurrentTerm' o.currentTerm n ⟨hn0, by rw [HWfo.len_currentTerm, hocfg]; omega⟩
            $$ HCurrentTermo with ⟨%wct, #Hwct, %Hwctv⟩
          wp_apply wp_load_at go.CurrentTerm' n wct hn0 $$ [Hwct]
          · iexact Hwct
          wpx
          by_cases hct : rc.t < o.currentTerm[sint.nat n]!
          · rw [decide_eq_true (show sint.Z grc.T' < sint.Z wct by rw [Hgrc.2.1, Hwctv]; exact hct)]
            simp only [hr, hct, beq_self_eq_true, decide_true, Bool.and_self, pure_ok, andM_ok_true] at hy
            obtain ⟨ip, hip, hy⟩ := trl_notM hy
            subst hy
            wpx
            icases logsRO_at go.Log' o.log n ⟨hn0, by rw [HWfo.len_log, hocfg]; omega⟩ $$ HLogo with ⟨%lj, #Hlj, #Hllj⟩
            wp_apply wp_load_at go.Log' n lj hn0 $$ [Hlj]
            · iexact Hlj
            wpx
            wp_apply wp_isPrefix nsl newC lj _ ip $$ [HnewC Hllj]
            · iframe HnewC Hllj; ipureintro; exact hip
            wpx
            cases ip
            · have hc1t := hyt rfl
              subst hc1t
              wpx
              wp_for_post
              isplitr
              · ipureintro; first | rfl | trivial
              iframe
            · wpx
              wp_for_post
              iframe
              iexists (n + W64 1), n
              iframe
              ipureintro
              refine ⟨hp0, hp1, ?_⟩
              rw [hn1']; exact hyf rfl
          · rw [decide_eq_false (show ¬ sint.Z grc.T' < sint.Z wct by rw [Hgrc.2.1, Hwctv]; exact hct)]
            simp only [hr, hct, beq_self_eq_true, decide_false, Bool.and_false, pure_ok, andM_ok_false,
              Except.ok.injEq] at hy
            subst hy
            wpx
            wp_for_post
            iframe
            iexists (n + W64 1), n
            iframe
            ipureintro
            refine ⟨hp0, hp1, ?_⟩
            rw [hn1']; exact hyf rfl
        · rw [show decide (o.role[sint.nat n]! = go!"leader") = false from decide_eq_false hr]
          have hr' : (o.role[sint.nat n]! == leader) = false := beq_eq_false_iff_ne.2 hr
          simp only [hr', Bool.false_and, pure_ok, andM_ok_false, Except.ok.injEq] at hy
          subst hy
          wpx
          wp_for_post
          iframe
          iexists (n + W64 1), n
          iframe
          ipureintro
          refine ⟨hp0, hp1, ?_⟩
          rw [hn1']; exact hyf rfl
      · have hnx : sint.nat n = s.cfg.server.length := by rw [Hsrvl] at Hif; word
        rw [hnx] at hany
        have hc1f : c1 = false := by
          rw [List.drop_eq_nil_of_le (by simp)] at hany; unfold anyM at hany; simp at hany
          first | exact hany | exact hany.symm
        subst hc1f
        wpx
        isplitr
        · ipureintro; first | rfl | trivial
        iframe
    · simp only [decide_eq_false Hif, Bool.false_eq_true, ite_false] at hc1
      have hc1' := WOps.pure_ok_eq hc1
      subst hc1'
      wpx
      isplitr
      · ipureintro; first | rfl | trivial
      iframe
  -- LeaderCompleteness, its second loop
  icases strsRO_at g.Role' s.role w ⟨Hk0, by rw [HWf.len_role]; exact Hk1⟩ $$ HRole with #Hsrk
  icases strsRO_at go.Role' o.role w ⟨Hk0, by rw [HWfo.len_role, hocfg]; exact Hk1⟩ $$ HRoleo with #Hork
  icases intsRO_at go.CurrentTerm' o.currentTerm w ⟨Hk0, by rw [HWfo.len_currentTerm, hocfg]; exact Hk1⟩
    $$ HCurrentTermo with ⟨%wctk, #Hwctk, %Hwctkv⟩
  icases logsRO_at go.Log' o.log w ⟨Hk0, by rw [HWfo.len_log, hocfg]; exact Hk1⟩ $$ HLogo with ⟨%lk, #Hlk, #Hllk⟩
  wp_join iprop(lc_ptr ↦ b3 ∗ q ↦ go) at next with [lc Hgo] as ⟨lc, Hgo⟩
  · wpx
    cases c1
    · simp only [Bool.not_false, Bool.true_and] at hb3
      wpx
      wp_apply wp_load_at g.Role' w _ Hk0 $$ [Hsrk]
      · iexact Hsrk
      wpx
      by_cases hsr : s.role[sint.nat w]! = leader
      · rw [show decide (s.role[sint.nat w]! = go!"leader") = true from decide_eq_true hsr]
        have hsr' : (s.role[sint.nat w]! != leader) = false := by rw [hsr]; rfl
        simp only [hsr', Bool.false_and, Bool.false_eq_true, ite_false] at hb3
        have hb3' := WOps.pure_ok_eq hb3
        subst hb3'
        wpx
        isplitr
        · ipureintro; first | rfl | trivial
        iframe
      · rw [show decide (s.role[sint.nat w]! = go!"leader") = false from decide_eq_false hsr]
        have hsr' : (s.role[sint.nat w]! != leader) = true := by
          rw [bne_iff_ne]; exact hsr
        simp only [hsr', Bool.true_and] at hb3
        wpx
        wp_apply wp_load_at go.Role' w _ Hk0 $$ [Hork]
        · iexact Hork
        wpx
        by_cases hor : o.role[sint.nat w]! = leader
        · rw [show decide (o.role[sint.nat w]! = go!"leader") = true from decide_eq_true hor]
          have hor' : (o.role[sint.nat w]! == leader) = true := by rw [hor]; rfl
          simp only [hor', ite_true] at hb3
          ihave #Htl := HTermLen
          iunfold termIntsRO at Htl
          icases Htl with ⟨%gts, #Hgts, %Hgtr⟩
          ihave %Hgtl := ownSlice_len $$ Hgts
          have Hgtrl := Hgtr.length_eq
          wpx
          ihave IH : iprop(∃ (n : w64) (xv : G.TermInt), "i" ∷ i_ptr ↦ n ∗ "x" ∷ x_ptr ↦ xv ∗ "lc" ∷ lc_ptr ↦ false ∗
              "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ s.termLen.length ∧
                anyM (s.termLen.drop (sint.nat n)) (lcF2 s o (sint.nat w)) = .ok b3⌝) $$ [i x lc]
          · iexists _, _
            iframe
            ipureintro
            refine ⟨by decide, by rw [show sint.Z (W64 0) = 0 from rfl]; omega, ?_⟩
            rw [show sint.nat (W64 0) = 0 from rfl, List.drop_zero]; exact hb3
          set_option goose.wp.extras true in wp_for IH
          obtain ⟨hn0, hn1, hany⟩ := Hn
          set_option goose.wp.extras true in wp_if_destruct
          · have hlt : sint.nat n < s.termLen.length := by rw [← Hgtrl]; have := Hgtl.1; word
            have hn1' : sint.nat (n + W64 1) = sint.nat n + 1 := by word
            have hp0 : 0 ≤ sint.Z (n + W64 1) := by word
            have hp1 : sint.Z (n + W64 1) ≤ s.termLen.length := by word
            obtain ⟨pr, hpr⟩ : ∃ x, s.termLen[sint.nat n]? = some x := ⟨_, List.getElem?_eq_getElem hlt⟩
            obtain ⟨gx, hgx⟩ : ∃ x, gts[sint.nat n]? = some x := ⟨_, List.getElem?_eq_getElem (by rw [Hgtrl]; exact hlt)⟩
            have hrel := forall₂_get? Hgtr hgx hpr
            obtain ⟨y, hy, hyt, hyf⟩ := anyM_drop_cons hany hpr
            wp_apply wp_load_index g.TermLen' n gts gx hn0 hgx $$ [Hgts]
            · iexact Hgts
            wpx
            unfold lcF2 at hy
            wp_apply wp_load_at go.CurrentTerm' w wctk Hk0 $$ [Hwctk]
            · iexact Hwctk
            wpx
            by_cases hct : pr.1 < o.currentTerm[sint.nat w]!
            · rw [decide_eq_true (show sint.Z gx.T' < sint.Z wctk by rw [hrel.1, Hwctkv]; exact hct)]
              simp only [hct, decide_true, pure_ok, andM_ok_true] at hy
              obtain ⟨ip, hip, hy⟩ := trl_notM hy
              subst hy
              obtain ⟨sub, hsub, hip⟩ := bind_ok hip
              wpx
              wp_apply wp_subSeq g.Chain' s.chain (W64 1) gx.V' sub $$ [HChain] as %su #Hsu
              · iframe HChain; ipureintro; rw [show sint.Z (W64 1) = 1 from rfl, hrel.2]; exact hsub
              wpx
              wp_apply wp_load_at go.Log' w lk Hk0 $$ [Hlk]
              · iexact Hlk
              wpx
              wp_apply wp_isPrefix su sub lk _ ip $$ [Hsu Hllk]
              · iframe Hsu Hllk; ipureintro; exact hip
              wpx
              cases ip
              · have hb3t := hyt rfl
                subst hb3t
                wpx
                wp_for_post
                isplitr
                · ipureintro; first | rfl | trivial
                iframe
              · wpx
                wp_for_post
                iframe
                iexists (n + W64 1), _
                iframe
                ipureintro
                refine ⟨hp0, hp1, ?_⟩
                rw [hn1']; exact hyf rfl
            · rw [decide_eq_false (show ¬ sint.Z gx.T' < sint.Z wctk by rw [hrel.1, Hwctkv]; exact hct)]
              simp only [hct, decide_false, pure_ok, andM_ok_false, Except.ok.injEq] at hy
              subst hy
              wpx
              wp_for_post
              iframe
              iexists (n + W64 1), _
              iframe
              ipureintro
              refine ⟨hp0, hp1, ?_⟩
              rw [hn1']; exact hyf rfl
          · have hnx : sint.nat n = s.termLen.length := by rw [← Hgtrl]; have := Hgtl.1; word
            rw [hnx] at hany
            have hb3f : b3 = false := by
              rw [List.drop_eq_nil_of_le (by simp)] at hany; unfold anyM at hany; simp at hany
              first | exact hany | exact hany.symm
            subst hb3f
            wpx
            isplitr
            · ipureintro; first | rfl | trivial
            iframe
        · rw [show decide (o.role[sint.nat w]! = go!"leader") = false from decide_eq_false hor]
          have hor' : (o.role[sint.nat w]! == leader) = false := beq_eq_false_iff_ne.2 hor
          simp only [hor', Bool.false_eq_true, ite_false] at hb3
          have hb3' := WOps.pure_ok_eq hb3
          subst hb3'
          wpx
          isplitr
          · ipureintro; first | rfl | trivial
          iframe
    · simp only [Bool.not_true, Bool.false_and, Bool.false_eq_true, ite_false] at hb3
      have hb3' := WOps.pure_ok_eq hb3
      subst hb3'
      wpx
      isplitr
      · ipureintro; first | rfl | trivial
      iframe
  -- LeaderCompleteness
  wp_join iprop(∃ u, v_ptr ↦ u ∗ strsRO u (if b3 = true then setAdd V2 go!"LeaderCompleteness" else V2) ∗
      q ↦ go) at next with [v Hgo] as ⟨%u3, v, #Hu3, Hgo⟩
  · wpx
    cases b3
    · vskip u2
    · vadd u2 V2
  have hV3 := vstep_len hV2 b3 go!"LeaderCompleteness"
  unfold vstep at hV3
  generalize (if b3 = true then setAdd V2 go!"LeaderCompleteness" else V2) = V3 at hV3 ⊢
  -- LogMatching
  icases logsRO_at g.Log' s.log w ⟨Hk0, by rw [HWf.len_log]; exact Hk1⟩ $$ HLog with ⟨%skv, #Hskv, #Hsk⟩
  wpx
  wp_apply wp_load_at go.Log' w lk Hk0 $$ [Hlk]
  · iexact Hlk
  wpx
  wp_apply wp_load_at g.Log' w skv Hk0 $$ [Hskv]
  · iexact Hskv
  wpx
  wp_apply wp_ee lk _ skv _ $$ [Hllk Hsk]
  · iframe Hllk Hsk
  wpx
  ipersist logChanged
  unfold State.logMatchingBad
  generalize hlch : (!entriesEqual o.log[sint.nat w]! s.log[sint.nat w]!) = lch
  wp_join iprop(∃ u, v_ptr ↦ u ∗ strsRO u (if (lch && (List.range s.cfg.server.length).any
      (fun b => b != sint.nat w && !matching o.log[sint.nat w]! s.log[b]!)) = true then
        setAdd V3 go!"LogMatching" else V3) ∗ q ↦ go) at next with [v Hgo] as ⟨%u4, v, #Hu4, Hgo⟩
  · wpx
    cases lch
    · simp only [Bool.false_and]
      vskip u3
    · simp only [Bool.true_and]
      wpx
      ihave IH : iprop(∃ (n : w64) (bv : w64), "i" ∷ i_ptr ↦ n ∗ "b" ∷ b_ptr ↦ bv ∗ "v" ∷ v_ptr ↦ u3 ∗
          "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ s.cfg.server.length ∧
            (List.range s.cfg.server.length).any
              (fun b => b != sint.nat w && !matching o.log[sint.nat w]! s.log[b]!) =
            ((List.range s.cfg.server.length).drop (sint.nat n)).any
              (fun b => b != sint.nat w && !matching o.log[sint.nat w]! s.log[b]!)⌝) $$ [i b v]
      · iexists _, _
        iframe
        ipureintro
        refine ⟨by decide, by rw [show sint.Z (W64 0) = 0 from rfl]; omega, ?_⟩
        rw [show sint.nat (W64 0) = 0 from rfl, List.drop_zero]
      set_option goose.wp.extras true in wp_for IH
      obtain ⟨hn0, hn1, hany⟩ := Hn
      set_option goose.wp.extras true in wp_if_destruct
      · rw [Hsrvl] at Hif
        have hlt : sint.nat n < s.cfg.server.length := by word
        have hn1' : sint.nat (n + W64 1) = sint.nat n + 1 := by word
        have hp0 : 0 ≤ sint.Z (n + W64 1) := by word
        have hp1 : sint.Z (n + W64 1) ≤ s.cfg.server.length := by word
        obtain ⟨sv, hsv⟩ : ∃ x, s.cfg.server[sint.nat n]? = some x := ⟨_, List.getElem?_eq_getElem hlt⟩
        ihave #Hsrv' := Hsrv
        iunfold strsRO at Hsrv'
        wp_apply wp_load_index gc.Server' n s.cfg.server sv hn0 hsv $$ [Hsrv']
        · iexact Hsrv'
        wpx
        by_cases hnw : n = w
        · subst hnw
          rw [decide_eq_true rfl]
          have hF : (sint.nat n != sint.nat n && !matching o.log[sint.nat n]! s.log[sint.nat n]!) = false := by simp
          wpx
          wp_for_post
          iframe
          iexists (n + W64 1), _
          iframe
          ipureintro
          refine ⟨hp0, hp1, ?_⟩
          rw [hany, any_drop_cons (List.getElem?_range hlt), hF, Bool.false_or, hn1']
        · rw [decide_eq_false hnw]
          have hnw' : sint.nat n ≠ sint.nat w := fun h => hnw (by
            apply (sint_eq_iff _ _).2
            have := sint_nat_cast hn0; have := sint_nat_cast Hk0; omega)
          icases logsRO_at g.Log' s.log n ⟨hn0, by rw [HWf.len_log]; omega⟩ $$ HLog with ⟨%sbv, #Hsbv, #Hsb⟩
          wpx
          wp_apply wp_load_at go.Log' w lk Hk0 $$ [Hlk]
          · iexact Hlk
          wpx
          wp_apply wp_load_at g.Log' n sbv hn0 $$ [Hsbv]
          · iexact Hsbv
          wpx
          wp_apply wp_matching lk _ sbv _ $$ [Hllk Hsb]
          · iframe Hllk Hsb; ipureintro
            have := (WOps.log_in hW (sint.nat n)).1
            have := Nat.min_le_right (o.log[sint.nat w]!).length (s.log[sint.nat n]!).length
            omega
          wpx
          cases hm : matching o.log[sint.nat w]! s.log[sint.nat n]!
          · have hF : (sint.nat n != sint.nat w && !matching o.log[sint.nat w]! s.log[sint.nat n]!) = true := by
              rw [hm, Bool.not_false, Bool.and_true]; exact bne_iff_ne.2 hnw'
            have hall : (List.range s.cfg.server.length).any
                (fun b => b != sint.nat w && !matching o.log[sint.nat w]! s.log[b]!) = true := by
              rw [hany, any_drop_cons (List.getElem?_range hlt), hF, Bool.true_or]
            rw [hall]
            wpx
            wp_apply wp_setAdd u3 V3 _ $$ [] as %u' #Hu'
            · iframe; isplitl
              · iassumption
              ipureintro; omega
            wpx
            wp_for_post
            simp only [↓reduceIte]
            isplitr
            · ipureintro; first | rfl | trivial
            iexists u'
            iframe
            iassumption
          · have hF : (sint.nat n != sint.nat w && !matching o.log[sint.nat w]! s.log[sint.nat n]!) = false := by
              rw [hm, Bool.not_true, Bool.and_false]
            wpx
            wp_for_post
            iframe
            iexists (n + W64 1), _
            iframe
            ipureintro
            refine ⟨hp0, hp1, ?_⟩
            rw [hany, any_drop_cons (List.getElem?_range hlt), hF, Bool.false_or, hn1']
      · have hnx : sint.nat n = s.cfg.server.length := by rw [Hsrvl] at Hif; word
        rw [hnx, List.drop_eq_nil_of_le (by simp)] at hany
        simp only [List.any_nil] at hany
        rw [hany]
        vskip u3
  have hV4 := vstep_len hV3 (lch && (List.range s.cfg.server.length).any
      (fun b => b != sint.nat w && !matching o.log[sint.nat w]! s.log[b]!)) go!"LogMatching"
  unfold vstep at hV4
  generalize (if (lch && (List.range s.cfg.server.length).any
      (fun b => b != sint.nat w && !matching o.log[sint.nat w]! s.log[b]!)) = true then
        setAdd V3 go!"LogMatching" else V3) = V4 at hV4 ⊢
  -- CommittedEntriesPreserved
  rw [hlch] at hb5
  icases intsRO_at go.SrvLen' o.srvLen w ⟨Hk0, by rw [HWfo.len_srvLen, hocfg]; exact Hk1⟩ $$ HSrvLeno
    with ⟨%wsk, #Hwsk, %Hwskv⟩
  wp_join iprop(∃ u, v_ptr ↦ u ∗ strsRO u (if b5 = true then setAdd V4 go!"CommittedEntriesPreserved" else V4) ∗
      q ↦ go) at next with [v Hgo] as ⟨%u5, v, #Hu5, Hgo⟩
  · wpx
    cases lch
    · simp only [Bool.false_or] at hb5
      wpx
      wp_if_destruct
      · simp only [decide_eq_true Hif, pure_ok, andM_ok_true] at hb5
        obtain ⟨ip, hip, hb5⟩ := trl_notM hb5
        subst hb5
        obtain ⟨sub, hsub, hip⟩ := bind_ok hip
        wpx
        wp_apply wp_load_at go.SrvLen' w wsk Hk0 $$ [Hwsk]
        · iexact Hwsk
        wpx
        wp_apply wp_subSeq go.Chain' o.chain (W64 1) wsk sub $$ [HChaino] as %su #Hsu
        · iframe HChaino; ipureintro; rw [show sint.Z (W64 1) = 1 from rfl, Hwskv]; exact hsub
        wpx
        wp_apply wp_load_at go.Log' w lk Hk0 $$ [Hlk]
        · iexact Hlk
        wpx
        wp_apply wp_isPrefix su sub lk _ ip $$ [Hsu Hllk]
        · iframe Hsu Hllk; ipureintro; exact hip
        wpx
        cases ip
        · vadd u4 V4
        · vskip u4
      · simp only [decide_eq_false Hif, pure_ok, andM_ok_false, Except.ok.injEq] at hb5
        subst hb5
        vskip u4
    · simp only [Bool.true_or, pure_ok, andM_ok_true] at hb5
      obtain ⟨ip, hip, hb5⟩ := trl_notM hb5
      subst hb5
      obtain ⟨sub, hsub, hip⟩ := bind_ok hip
      wpx
      wp_apply wp_load_at go.SrvLen' w wsk Hk0 $$ [Hwsk]
      · iexact Hwsk
      wpx
      wp_apply wp_subSeq go.Chain' o.chain (W64 1) wsk sub $$ [HChaino] as %su #Hsu
      · iframe HChaino; ipureintro; rw [show sint.Z (W64 1) = 1 from rfl, Hwskv]; exact hsub
      wpx
      wp_apply wp_load_at go.Log' w lk Hk0 $$ [Hlk]
      · iexact Hlk
      wpx
      wp_apply wp_isPrefix su sub lk _ ip $$ [Hsu Hllk]
      · iframe Hsu Hllk; ipureintro; exact hip
      wpx
      cases ip
      · vadd u4 V4
      · vskip u4
  have hV5 := vstep_len hV4 b5 go!"CommittedEntriesPreserved"
  unfold vstep at hV5
  generalize (if b5 = true then setAdd V4 go!"CommittedEntriesPreserved" else V4) = V5 at hV5 ⊢
  icases intsRO_at g.CurrentTerm' s.currentTerm w ⟨Hk0, by rw [HWf.len_currentTerm]; exact Hk1⟩ $$ HCurrentTerm
    with ⟨%wcts, #Hwcts, %Hwctsv⟩
  icases intsRO_at go.LastApplied' o.lastApplied w ⟨Hk0, by rw [HWfo.len_lastApplied, hocfg]; exact Hk1⟩
    $$ HLastAppliedo with ⟨%wlao, #Hwlao, %Hwlaov⟩
  icases intsRO_at g.LastApplied' s.lastApplied w ⟨Hk0, by rw [HWf.len_lastApplied]; exact Hk1⟩ $$ HLastApplied
    with ⟨%wlas, #Hwlas, %Hwlasv⟩
  icases intsRO_at go.Base' o.base w ⟨Hk0, by rw [HWfo.len_base, hocfg]; exact Hk1⟩ $$ HBaseo
    with ⟨%wbs, #Hwbs, %Hwbsv⟩
  icases logsRO_at go.Snap' o.snap w ⟨Hk0, by rw [HWfo.len_snap, hocfg]; exact Hk1⟩ $$ HSnapo with ⟨%snv, #Hsnv, #Hsnl⟩
  ihave %Hsnll := logRO_len _ _ $$ Hsnl
  icases logsRO_at g.Snap' s.snap w ⟨Hk0, by rw [HWf.len_snap]; exact Hk1⟩ $$ HSnap with ⟨%ssv, #Hssv, #Hssl⟩
  -- TermMonotonic
  wp_join iprop(∃ u, v_ptr ↦ u ∗ strsRO u (if (!(ee == go!"boot") && decide (o.currentTerm[sint.nat w]! < s.currentTerm[sint.nat w]!)) = true then setAdd V5 go!"TermMonotonic" else V5) ∗
      q ↦ go) at next with [v Hgo] as ⟨%u6, v, #Hu6, Hgo⟩
  · wpx
    by_cases hrb : ee = go!"boot"
    · rw [decide_eq_true hrb]
      have hrb' : (ee == go!"boot") = true := by rw [hrb]; rfl
      simp only [hrb', Bool.not_true, Bool.false_and]
      vskip u5
    · rw [decide_eq_false hrb]
      have hrb' : (ee == go!"boot") = false := beq_eq_false_iff_ne.2 hrb
      simp only [hrb', Bool.not_false, Bool.true_and]
      wpx
      wp_apply wp_load_at go.CurrentTerm' w wctk Hk0 $$ [Hwctk]
      · iexact Hwctk
      wpx
      wp_apply wp_load_at g.CurrentTerm' w wcts Hk0 $$ [Hwcts]
      · iexact Hwcts
      wpx
      by_cases hlt : o.currentTerm[sint.nat w]! < s.currentTerm[sint.nat w]!
      · rw [decide_eq_true (show sint.Z wctk < sint.Z wcts by rw [Hwctkv, Hwctsv]; exact hlt), decide_eq_true hlt]
        vadd u5 V5
      · rw [decide_eq_false (show ¬ sint.Z wctk < sint.Z wcts by rw [Hwctkv, Hwctsv]; exact hlt), decide_eq_false hlt]
        vskip u5
  have hV6 := vstep_len hV5 (!(ee == go!"boot") && decide (o.currentTerm[sint.nat w]! < s.currentTerm[sint.nat w]!)) go!"TermMonotonic"
  unfold vstep at hV6
  generalize (if (!(ee == go!"boot") && decide (o.currentTerm[sint.nat w]! < s.currentTerm[sint.nat w]!)) = true then setAdd V5 go!"TermMonotonic" else V5) = V6 at hV6 ⊢
  -- CommitBeyondConfirmed
  wp_join iprop(∃ u, v_ptr ↦ u ∗ strsRO u (if (decide (rc.c > 0) && rc.follower && decide (rc.c > o.confirmed[sint.nat w]!.index)) = true then setAdd V6 go!"CommitBeyondConfirmed" else V6) ∗
      q ↦ go) at next with [v Hgo] as ⟨%u7, v, #Hu7, Hgo⟩
  · wpx
    wp_if_destruct
    · (try simp only [decide_eq_true Hif, Bool.true_and])
      wpx
      rw [Hgrc.2.2]
      cases hfo : rc.follower
      · simp only [Bool.false_and]
        vskip u6
      · simp only [Bool.true_and]
        wpx
        icases confirmedsRO_at _ _ w ⟨Hk0, by rw [HWfo.len_confirmed, hocfg]; exact Hk1⟩ $$ HConfirmedo with ⟨%cv, #Hcv, %Hcr⟩
        icases sliceAt_elem _ w cv Hk0 $$ Hcv with ⟨%Hlt, #Hel⟩
        rw [ite_eq_left_of_eq_true _ _ (eq_true (show 0 ≤ sint.Z w ∧ sint.Z w < sint.Z go.Confirmed'.len from ⟨Hk0, Hlt⟩))]
        icases typedPointsto_split _ _ _ $$ Hel with Hef
        simp only [TypedPointsto.typedPointstoDef]
        iNamed Hef
        wpx
        by_cases hgt : rc.c > o.confirmed[sint.nat w]!.index
        · rw [decide_eq_true (show sint.Z cv.Index' < sint.Z grc.C' by rw [Hcr.2, Hgrc.1]; exact hgt), decide_eq_true hgt]
          vadd u6 V6
        · rw [decide_eq_false (show ¬ sint.Z cv.Index' < sint.Z grc.C' by rw [Hcr.2, Hgrc.1]; exact hgt), decide_eq_false hgt]
          vskip u6
    · (try simp only [decide_eq_false Hif, Bool.false_and])
      vskip u6
  have hV7 := vstep_len hV6 (decide (rc.c > 0) && rc.follower && decide (rc.c > o.confirmed[sint.nat w]!.index)) go!"CommitBeyondConfirmed"
  unfold vstep at hV7
  generalize (if (decide (rc.c > 0) && rc.follower && decide (rc.c > o.confirmed[sint.nat w]!.index)) = true then setAdd V6 go!"CommitBeyondConfirmed" else V6) = V7 at hV7 ⊢
  -- SnapshotWithinLog
  wp_join iprop(∃ u, v_ptr ↦ u ∗ strsRO u (if (!b8) = true then setAdd V7 go!"SnapshotWithinLog" else V7) ∗
      q ↦ go) at next with [v Hgo] as ⟨%u8, v, #Hu8, Hgo⟩
  · wpx
    wp_apply wp_load_at go.Snap' w snv Hk0 $$ [Hsnv]
    · iexact Hsnv
    wpx
    wp_apply wp_load_at go.Log' w lk Hk0 $$ [Hlk]
    · iexact Hlk
    wpx
    wp_apply wp_isPrefix snv _ lk _ b8 $$ [Hsnl Hllk]
    · iframe Hsnl Hllk; ipureintro; exact hb8
    wpx
    cases b8
    · vadd u7 V7
    · vskip u7
  have hV8 := vstep_len hV7 (!b8) go!"SnapshotWithinLog"
  unfold vstep at hV8
  generalize (if (!b8) = true then setAdd V7 go!"SnapshotWithinLog" else V7) = V8 at hV8 ⊢
  -- SnapshotCommitted
  wp_join iprop(∃ u, v_ptr ↦ u ∗ strsRO u (if (b9) = true then setAdd V8 go!"SnapshotCommitted" else V8) ∗
      q ↦ go) at next with [v Hgo] as ⟨%u9, v, #Hu9, Hgo⟩
  · wpx
    obtain ⟨x9, hx9, hb9⟩ := trl_andM hb9
    have hx9' := WOps.pure_ok_eq hx9
    subst hx9'
    wp_apply wp_load_at go.Snap' w snv Hk0 $$ [Hsnv]
    · iexact Hsnv
    wpx
    wp_apply wp_load_at g.Snap' w ssv Hk0 $$ [Hssv]
    · iexact Hssv
    wpx
    wp_apply wp_ee snv _ ssv _ $$ [Hsnl Hssl]
    · iframe Hsnl Hssl
    wpx
    cases hee2 : entriesEqual o.snap[sint.nat w]! s.snap[sint.nat w]!
    · rcases hb9 with ⟨h, -⟩ | ⟨-, hb9⟩
      · rw [hee2] at h; cases h
      obtain ⟨ip, hip, hb9⟩ := trl_notM hb9
      subst hb9
      wpx
      wp_apply wp_load_at go.Snap' w snv Hk0 $$ [Hsnv]
      · iexact Hsnv
      wpx
      wp_apply wp_isPrefix snv _ go.Chain' o.chain ip $$ [Hsnl HChaino]
      · iframe Hsnl HChaino; ipureintro; exact hip
      wpx
      cases ip
      · vadd u8 V8
      · vskip u8
    · rcases hb9 with ⟨-, hb9⟩ | ⟨h, -⟩
      · subst hb9
        vskip u8
      · rw [hee2] at h; cases h
  have hV9 := vstep_len hV8 (b9) go!"SnapshotCommitted"
  unfold vstep at hV9
  generalize (if (b9) = true then setAdd V8 go!"SnapshotCommitted" else V8) = V9 at hV9 ⊢
  -- BaseWithinSnapshot
  wp_join iprop(∃ u, v_ptr ↦ u ∗ strsRO u (if (decide (o.base[sint.nat w]! > ↑o.snap[sint.nat w]!.length)) = true then setAdd V9 go!"BaseWithinSnapshot" else V9) ∗
      q ↦ go) at next with [v Hgo] as ⟨%u10, v, #Hu10, Hgo⟩
  · wpx
    wp_apply wp_load_at go.Base' w wbs Hk0 $$ [Hwbs]
    · iexact Hwbs
    wpx
    wp_apply wp_load_at go.Snap' w snv Hk0 $$ [Hsnv]
    · iexact Hsnv
    wpx
    by_cases hgt : o.base[sint.nat w]! > (o.snap[sint.nat w]!.length : Int)
    · rw [decide_eq_true (show sint.Z snv.len < sint.Z wbs by rw [Hsnll, Hwbsv]; exact hgt), decide_eq_true hgt]
      vadd u9 V9
    · rw [decide_eq_false (show ¬ sint.Z snv.len < sint.Z wbs by rw [Hsnll, Hwbsv]; exact hgt), decide_eq_false hgt]
      vskip u9
  have hV10 := vstep_len hV9 (decide (o.base[sint.nat w]! > ↑o.snap[sint.nat w]!.length)) go!"BaseWithinSnapshot"
  unfold vstep at hV10
  generalize (if (decide (o.base[sint.nat w]! > ↑o.snap[sint.nat w]!.length)) = true then setAdd V9 go!"BaseWithinSnapshot" else V9) = V10 at hV10 ⊢
  -- AppliedMonotonic
  wp_join iprop(∃ u, v_ptr ↦ u ∗ strsRO u (if (!(ee == go!"boot") && decide (o.lastApplied[sint.nat w]! < s.lastApplied[sint.nat w]!)) = true then setAdd V10 go!"AppliedMonotonic" else V10) ∗
      q ↦ go) at next with [v Hgo] as ⟨%u11, v, #Hu11, Hgo⟩
  · wpx
    by_cases hrb : ee = go!"boot"
    · rw [decide_eq_true hrb]
      have hrb' : (ee == go!"boot") = true := by rw [hrb]; rfl
      simp only [hrb', Bool.not_true, Bool.false_and]
      vskip u10
    · rw [decide_eq_false hrb]
      have hrb' : (ee == go!"boot") = false := beq_eq_false_iff_ne.2 hrb
      simp only [hrb', Bool.not_false, Bool.true_and]
      wpx
      wp_apply wp_load_at go.LastApplied' w wlao Hk0 $$ [Hwlao]
      · iexact Hwlao
      wpx
      wp_apply wp_load_at g.LastApplied' w wlas Hk0 $$ [Hwlas]
      · iexact Hwlas
      wpx
      by_cases hlt : o.lastApplied[sint.nat w]! < s.lastApplied[sint.nat w]!
      · rw [decide_eq_true (show sint.Z wlao < sint.Z wlas by rw [Hwlaov, Hwlasv]; exact hlt), decide_eq_true hlt]
        vadd u10 V10
      · rw [decide_eq_false (show ¬ sint.Z wlao < sint.Z wlas by rw [Hwlaov, Hwlasv]; exact hlt), decide_eq_false hlt]
        vskip u10
  have hV11 := vstep_len hV10 (!(ee == go!"boot") && decide (o.lastApplied[sint.nat w]! < s.lastApplied[sint.nat w]!)) go!"AppliedMonotonic"
  unfold vstep at hV11
  generalize (if (!(ee == go!"boot") && decide (o.lastApplied[sint.nat w]! < s.lastApplied[sint.nat w]!)) = true then setAdd V10 go!"AppliedMonotonic" else V10) = V11 at hV11 ⊢
  -- out.Viol = v; return out
  wpx
  iapply HΦ
  iunfold stateOwn
  iexists { go with Viol' := u11 }
  iframe Hgo
  iapply stateFields_with_viol go o u11 V11
  iframe Hqf Hu11

end proof

end HraftCheck
end EtcdGrove
end Perennial
