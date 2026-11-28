/-
Lean-first (no Rocq counterpart). #33 parity B1: the proof of
`Spec/github_com/mit_pdos/etcd_grove/examples/raft/antithesis/node__applyCommitted.lean`: committed
entries are reported (`apply`) after the pending cause (`reportCause`), each switches the
configuration (a normal entry: nothing), and the applied index is the last one's.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.RangeRo
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.HarnessPersist
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node__applyCommitted
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node__reportCause
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node__emit
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node__entries
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.node__switchConf
public import Spec.go_etcd_io.raft.v3.raftpb.Entry__GetIndex
public import Proof.ReceiptTactics
public import Spec.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.SpecsB2
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.KillSteps
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.HarnessReportB2

@[expose] public section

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

variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

attribute [-instance] pure_wp_slice_for_range

theorem last_idx (len : w64) (k : Nat) (h1 : k + 1 = sint.nat len) (h2 : 0 ≤ sint.Z len) :
    (sint.Z (len - W64 1)).toNat = k ∧ sint.Z (len - W64 1) < sint.Z len ∧ 0 ≤ sint.Z (len - W64 1) := by
  word

theorem node.applyCommitted.wp_proof (wp_reportCause : node.reportCause.spec (GF := GF) (hG := hG))
    (wp_emit : node.emit.spec (GF := GF) (hG := hG)) (wp_entries : node.entries.spec (GF := GF) (hG := hG))
    (wp_switchConf : node.switchConf.spec (GF := GF) (hG := hG))
    (wp_GetIndex : raftpb.Entry.GetIndex.spec (GF := GF) (hG := hG)) :
    node.applyCommitted.spec (GF := GF) (hG := hG) := by
  intro c γ n j by_ sl dq els es a cl o Q hn
  wp_start as ⟨#Hc, #Hn, Hok, Hsl, #Hents, Ha, Hcl, Hpc, Hrep⟩
  ihave #Hpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  ihave %Hl := BigSepL2.bigSepL2_length $$ Hents
  ihave %Hsll := ownSlice_len $$ Hsl
  wp_auto
  cases es with
  | nil =>
    have H0 : sl.len = W64 0 := by
      have h1 := Hsll.1; simp only [List.length_nil] at Hl; rw [Hl] at h1; word
    rw [decide_eq_true H0]
    wp_auto
    iapply HΦ
    repeat rw [if_pos rfl]
    iframe
    iframe Hents
    iapply (show reports (GF := GF) γ.strm (List.map (atNode (AntSim.nameOf (AntSim.nodeId j))) []) Q ⊢ Q
      from .rfl)
    iexact Hrep
  | cons e r =>
    obtain ⟨l, ls, rfl⟩ : ∃ l ls, els = l :: ls := by
      cases els with
      | nil => simp at Hl
      | cons l ls => exact ⟨l, ls, rfl⟩
    have H0 : sl.len ≠ W64 0 := by
      have h1 : sint.nat sl.len ≠ 0 := by rw [← Hsll.1]; simp
      intro h; apply h1; rw [h]; rfl
    rw [decide_eq_false H0]
    simp only [List.cons_ne_nil, ↓reduceIte]
    wp_auto
    wp_apply wp_reportCause c γ n j cl o _ $$ [$Hpkg $Hc $Hn $Hok $Hcl $Hpc $Hrep] as ⟨Hok, Hcl, Hrep⟩
    try wp_auto
    ihave ⟨#He, #Hr⟩ := BigSepL2.bigSepL2_cons $$ Hents
    have Hb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sl.len := by
      have h1 := Hsll.1; simp only [List.length_cons] at h1; constructor <;> word
    simp only [Hb, _root_.and_self, ↓reduceIte]
    wp_apply +noauto wp_load_slice_index sl (sint.Z (W64 0)) (l :: ls) dq l (by decide) $$ [Hsl] as Hsl
    · iframe Hsl; ipureintro; rfl
    wp_take_receipt as Hr1
    wp_apply +noauto wp_GetIndex.1 l DFrac.discard e $$ [$Hpb $He] as -
    wp_take_receipt as Hr2
    ihave #Hc' := Hc
    iunfold antCluster at Hc'
    icases Hc' with ⟨%cfg, %rr, %ns, %stop, -, -, -, -, -, #Hro, -⟩
    iunfold clusterRO at Hro
    icases Hro with ⟨%nsl, %ivl, -, -, -, #Hmd, -⟩
    ihave #Hn' := Hn
    iunfold nodeRO at Hn'
    icases Hn' with ⟨%ch, %d, #Hnc, -⟩
    wp_apply +noauto wp_entries c n γ.mode sl dq (l :: ls) (e :: r) hn $$ [$Hpkg $Hnc $Hmd $Hsl $Hents]
      as %out ⟨Hsl, -, #Hlog, Hr3⟩
    ihave Hrep := Hrep $$ [Hr1 Hr2 Hr3]
    · iapply (receipt_add (GF := GF) ((e :: r).length + 1) 1).2
      iframe Hr2
      iapply (receipt_add (GF := GF) (e :: r).length 1).2
      iframe Hr3 Hr1
    try wp_auto
    wp_apply wp_emit c γ n j _ (applyEvM by_ (e :: r)) _ $$ [$Hpkg $Hc $Hn $Hok Hrep «$a0»] as ⟨Hok, Hrep⟩
    · iframe Hrep
      iunfold eventOwn
      iexists _
      iframe
      simp only [applyEvM, firstIdx, List.head?_cons, Option.map_some, Option.getD_some, AntCheck.fieldRO,
        AntCheck.fieldIs, AntCheck.fieldZ, AntCheck.fieldRel]
      isplitr
      · ipureintro
        refine ⟨trivial, trivial, trivial, ?_⟩
        simp only [AntCheck.hasBit, AntCheck.fB, AntCheck.fA, AntCheck.fBy, AntCheck.fRole, AntCheck.fTerm,
          AntCheck.fVote, AntCheck.fCommit, AntCheck.fFirst, AntCheck.fLastIndex, AntCheck.fLastTerm,
          AntCheck.fApplied, AntCheck.fSnap, AntCheck.fW, AntCheck.fMore, AntCheck.fIndex, AntCheck.fCtx]
        decide
      simp only [AntCheck.hasBit, AntCheck.fEntries, AntCheck.fVoters, AntCheck.fOutgoing, AntCheck.fMsg,
        AntCheck.fCause]
      iframe Hlog
      ipureintro; decide
    try wp_auto
    wp_apply (wp_slice_range_ro (V := Loc) _ sl (l :: ls) dq _
      (fun _ => iprop(n_ptr ↦ n ∗ ∃ v : Loc, e_ptr ↦ v))) $$ Hsl [n e]
    · iframe
    · imodintro
      iintro %i %x %hx ⟨n, %v, e⟩ Hsl
      have hi : i < (e :: r).length := by
        have := (List.getElem?_eq_some_iff.1 hx).1; simp only [List.length_cons] at this Hl ⊢; omega
      obtain ⟨ei, hei⟩ : ∃ ei, (e :: r)[i]? = some ei := ⟨_, List.getElem?_eq_getElem hi⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ p e => entRO (GF := GF) p e) hx hei $$ Hents
      try wp_auto
      wp_apply wp_switchConf n x DFrac.discard ei (hn ei (List.mem_of_getElem? hei)) $$ [$Hpkg $Hx] as -
      try wp_auto
      isplitr
      · ipureintro; rfl
      iframe
    iintro ⟨n, %v, e⟩ Hsl
    try wp_auto
    obtain ⟨Hz1, Hz2, Hz3⟩ := last_idx sl.len ls.length (by simpa using Hsll.1) Hsll.2
    have Hb' : 0 ≤ sint.Z (sl.len - W64 1) ∧ sint.Z (sl.len - W64 1) < sint.Z sl.len := ⟨Hz3, Hz2⟩
    simp only [Hb', _root_.and_self, ↓reduceIte]
    have hrl : r.length = ls.length := by simpa using Hl.symm
    obtain ⟨lx, hlx⟩ : ∃ lx, (l :: ls)[ls.length]? = some lx :=
      ⟨_, List.getElem?_eq_getElem (by simp)⟩
    obtain ⟨ex, hex⟩ : ∃ ex, (e :: r)[ls.length]? = some ex :=
      ⟨_, List.getElem?_eq_getElem (by simp [hrl])⟩
    ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ p e => entRO (GF := GF) p e) hlx hex $$ Hents
    wp_apply wp_load_slice_index sl (sint.Z (sl.len - W64 1)) (l :: ls) dq lx Hz3 $$ [Hsl] as Hsl
    · iframe Hsl; ipureintro; rw [Hz1]; simpa using hlx
    wp_apply wp_GetIndex.1 lx DFrac.discard ex $$ [$Hpb $Hx] as -
    try wp_auto
    iapply HΦ
    have hlast : (e :: r).getLast? = some ex := by
      rw [List.getLast?_eq_getElem?]; simpa [hrl] using hex
    rw [hlast]
    iframe
    iexact Hents

/-- **`node.applyCommitted.specB2`**: B1's proof, each report recorded only where its step records. -/
theorem node.applyCommitted.wp_proofB2 (wp_reportCause : node.reportCause.specB2 (GF := GF) (hG := hG))
    (wp_emit : node.emit.specB2 (GF := GF) (hG := hG)) (wp_entries : node.entries.spec (GF := GF) (hG := hG))
    (wp_switchConf : node.switchConf.spec (GF := GF) (hG := hG))
    (wp_GetIndex : raftpb.Entry.GetIndex.spec (GF := GF) (hG := hG)) :
    node.applyCommitted.specB2 (GF := GF) (hG := hG) := by
  intro c γ n j by_ sl dq els es a cl o Q₀ Q₁ Q₂ dead fuse hn
  wp_start as ⟨#Hc, #Hn, Hk, Hsl, #Hents, Ha, Hcl, Hpc, Hrep⟩
  ihave #Hpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  ihave %Hl := BigSepL2.bigSepL2_length $$ Hents
  ihave %Hsll := ownSlice_len $$ Hsl
  wp_auto
  cases es with
  | nil =>
    have H0 : sl.len = W64 0 := by
      have h1 := Hsll.1; simp only [List.length_nil] at Hl; rw [Hl] at h1; word
    rw [decide_eq_true H0]
    wp_auto
    iapply HΦ
    repeat rw [if_pos rfl]
    iframe
    iframe Hents
  | cons e r =>
    obtain ⟨l, ls, rfl⟩ : ∃ l ls, els = l :: ls := by
      cases els with
      | nil => simp at Hl
      | cons l ls => exact ⟨l, ls, rfl⟩
    have H0 : sl.len ≠ W64 0 := by
      have h1 : sint.nat sl.len ≠ 0 := by rw [← Hsll.1]; simp
      intro h; apply h1; rw [h]; rfl
    rw [decide_eq_false H0]
    simp only [List.cons_ne_nil, ↓reduceIte]
    wp_auto
    -- the cause: recorded (its continuation `X`) or not (`Q₀`, dead)
    ihave ⟨Hpre, Hres⟩ : (if (causeStep o dead fuse).1 then
        reports γ.strm (o.toList.map (atNode (AntSim.nameOf (AntSim.nodeId j))))
          (if (emitStep (causeStep o dead fuse).2.1 (causeStep o dead fuse).2.2).1 then
            iprop(⧗ ((e :: r).length + 2) -∗ reports γ.strm [atNode (AntSim.nameOf (AntSim.nodeId j)) (applyEvM by_ (e :: r))] Q₂)
          else Q₁) else emp) ∗
        (if (causeStep o dead fuse).1 then emp else Q₀) $$ [Hrep]
    · by_cases h1 : (causeStep o dead fuse).1 = true
      · ihave Hrep := ite_true_entR h1 $$ Hrep
        rw [if_pos h1, if_pos h1]
        iframe Hrep
      · ihave Hrep := ite_false_entR (by simpa using h1) $$ Hrep
        rw [if_neg h1, if_neg h1]
        iframe Hrep
    wp_apply wp_reportCause c γ n j cl o _ dead fuse $$ [$Hpkg $Hc $Hn $Hk $Hcl $Hpc $Hpre] as ⟨Hk, Hcl, Hrep⟩
    try wp_auto
    ihave ⟨#He, #Hr⟩ := BigSepL2.bigSepL2_cons $$ Hents
    have Hb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sl.len := by
      have h1 := Hsll.1; simp only [List.length_cons] at h1; constructor <;> word
    simp only [Hb, _root_.and_self, ↓reduceIte]
    wp_apply +noauto wp_load_slice_index sl (sint.Z (W64 0)) (l :: ls) dq l (by decide) $$ [Hsl] as Hsl
    · iframe Hsl; ipureintro; rfl
    wp_take_receipt as Hr1
    wp_apply +noauto wp_GetIndex.1 l DFrac.discard e $$ [$Hpb $He] as -
    wp_take_receipt as Hr2
    ihave #Hc' := Hc
    iunfold antClusterB2 at Hc'
    icases Hc' with ⟨%cfg, %rr, %ns, %stop, -, -, -, -, -, #Hro, -⟩
    iunfold clusterRO at Hro
    icases Hro with ⟨%nsl, %ivl, -, -, -, #Hmd, -⟩
    ihave #Hn' := Hn
    iunfold nodeROB2 at Hn'
    icases Hn' with ⟨%ch, %d, #Hnc, -⟩
    wp_apply +noauto wp_entries c n γ.mode sl dq (l :: ls) (e :: r) hn $$ [$Hpkg $Hnc $Hmd $Hsl $Hents]
      as %out ⟨Hsl, -, #Hlog, Hr3⟩
    try wp_auto
    -- the entries' report: recorded (`Q₂`) or not (`Q₁` after a recorded cause, `Q₀` otherwise)
    ihave ⟨Hpre2, Hres2⟩ : (if (emitStep (causeStep o dead fuse).2.1 (causeStep o dead fuse).2.2).1 then
        reports γ.strm [atNode (AntSim.nameOf (AntSim.nodeId j)) (applyEvM by_ (e :: r))] Q₂ else emp) ∗
        (if (emitStep (causeStep o dead fuse).2.1 (causeStep o dead fuse).2.2).1 then emp else
          (if (causeStep o dead fuse).1 then Q₁ else Q₀)) $$ [Hrep Hres Hr1 Hr2 Hr3]
    · by_cases h1 : (causeStep o dead fuse).1 = true
      · ihave Hrep := ite_true_entR h1 $$ Hrep
        rw [if_pos h1]
        by_cases h2 : (emitStep (causeStep o dead fuse).2.1 (causeStep o dead fuse).2.2).1 = true
        · ihave Hrep := ite_true_entR h2 $$ Hrep
          rw [if_pos h2, if_pos h2]
          isplitl [Hrep Hr1 Hr2 Hr3]
          · iapply Hrep
            iapply (receipt_add (GF := GF) ((e :: r).length + 1) 1).2
            iframe Hr2
            iapply (receipt_add (GF := GF) (e :: r).length 1).2
            iframe Hr3 Hr1
          · iempintro
        · ihave Hrep := ite_false_entR (by simpa using h2) $$ Hrep
          have h2' : (emitStep (causeStep o dead fuse).2.1 (causeStep o dead fuse).2.2).1 = false := by
            simpa using h2
          simp only [h1, h2', Bool.false_eq_true, ↓reduceIte]
          iframe Hrep
      · ihave Hres := ite_false_entR (by simpa using h1) $$ Hres
        have h2 : (emitStep (causeStep o dead fuse).2.1 (causeStep o dead fuse).2.2).1 = false := by
          rw [causeStepR_norec (by simpa using h1), emitStepR_dead]
        have h1' : (causeStep o dead fuse).1 = false := by simpa using h1
        simp only [h1', h2, Bool.false_eq_true, ↓reduceIte]
        iframe Hres
    wp_apply wp_emit c γ n j _ (applyEvM by_ (e :: r)) _ _ _ $$ [$Hpkg $Hc $Hn $Hk Hpre2 «$a0»]
      as %b ⟨Hk, %Hb, Hrep⟩
    · iframe Hpre2
      iunfold eventOwn
      iexists _
      iframe
      simp only [applyEvM, firstIdx, List.head?_cons, Option.map_some, Option.getD_some, AntCheck.fieldRO,
        AntCheck.fieldIs, AntCheck.fieldZ, AntCheck.fieldRel]
      isplitr
      · ipureintro
        refine ⟨trivial, trivial, trivial, ?_⟩
        simp only [AntCheck.hasBit, AntCheck.fB, AntCheck.fA, AntCheck.fBy, AntCheck.fRole, AntCheck.fTerm,
          AntCheck.fVote, AntCheck.fCommit, AntCheck.fFirst, AntCheck.fLastIndex, AntCheck.fLastTerm,
          AntCheck.fApplied, AntCheck.fSnap, AntCheck.fW, AntCheck.fMore, AntCheck.fIndex, AntCheck.fCtx]
        decide
      simp only [AntCheck.hasBit, AntCheck.fEntries, AntCheck.fVoters, AntCheck.fOutgoing, AntCheck.fMsg,
        AntCheck.fCause]
      iframe Hlog
      ipureintro; decide
    subst Hb
    ihave HQ : (if (causeStep o dead fuse).1 then
        (if (emitStep (causeStep o dead fuse).2.1 (causeStep o dead fuse).2.2).1 then Q₂ else Q₁) else Q₀)
        $$ [Hrep Hres2]
    · by_cases h2 : (emitStep (causeStep o dead fuse).2.1 (causeStep o dead fuse).2.2).1 = true
      · have h1 : (causeStep o dead fuse).1 = true := by
          cases h1 : (causeStep o dead fuse).1
          · rw [causeStepR_norec h1, emitStepR_dead] at h2; cases h2
          · rfl
        simp only [h1, h2, ↓reduceIte]
        iexact Hrep
      · have h2' : (emitStep (causeStep o dead fuse).2.1 (causeStep o dead fuse).2.2).1 = false := by
          simpa using h2
        cases h1 : (causeStep o dead fuse).1
        · simp only [h1, h2', Bool.false_eq_true, ↓reduceIte]
          iexact Hres2
        · simp only [h1, h2', Bool.false_eq_true, ↓reduceIte]
          iexact Hres2
    try wp_auto
    wp_apply (wp_slice_range_ro (V := Loc) _ sl (l :: ls) dq _
      (fun _ => iprop(n_ptr ↦ n ∗ ∃ v : Loc, e_ptr ↦ v))) $$ Hsl [n e]
    · iframe
    · imodintro
      iintro %i %x %hx ⟨n, %v, e⟩ Hsl
      have hi : i < (e :: r).length := by
        have := (List.getElem?_eq_some_iff.1 hx).1; simp only [List.length_cons] at this Hl ⊢; omega
      obtain ⟨ei, hei⟩ : ∃ ei, (e :: r)[i]? = some ei := ⟨_, List.getElem?_eq_getElem hi⟩
      ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ p e => entRO (GF := GF) p e) hx hei $$ Hents
      try wp_auto
      wp_apply wp_switchConf n x DFrac.discard ei (hn ei (List.mem_of_getElem? hei)) $$ [$Hpkg $Hx] as -
      try wp_auto
      isplitr
      · ipureintro; rfl
      iframe
    iintro ⟨n, %v, e⟩ Hsl
    try wp_auto
    obtain ⟨Hz1, Hz2, Hz3⟩ := last_idx sl.len ls.length (by simpa using Hsll.1) Hsll.2
    have Hb' : 0 ≤ sint.Z (sl.len - W64 1) ∧ sint.Z (sl.len - W64 1) < sint.Z sl.len := ⟨Hz3, Hz2⟩
    simp only [Hb', _root_.and_self, ↓reduceIte]
    have hrl : r.length = ls.length := by simpa using Hl.symm
    obtain ⟨lx, hlx⟩ : ∃ lx, (l :: ls)[ls.length]? = some lx :=
      ⟨_, List.getElem?_eq_getElem (by simp)⟩
    obtain ⟨ex, hex⟩ : ∃ ex, (e :: r)[ls.length]? = some ex :=
      ⟨_, List.getElem?_eq_getElem (by simp [hrl])⟩
    ihave #Hx := BigSepL2.bigSepL2_lookup (Φ := fun _ p e => entRO (GF := GF) p e) hlx hex $$ Hents
    wp_apply wp_load_slice_index sl (sint.Z (sl.len - W64 1)) (l :: ls) dq lx Hz3 $$ [Hsl] as Hsl
    · iframe Hsl; ipureintro; rw [Hz1]; simpa using hlx
    wp_apply wp_GetIndex.1 lx DFrac.discard ex $$ [$Hpb $Hx] as -
    try wp_auto
    iapply HΦ
    have hlast : (e :: r).getLast? = some ex := by
      rw [List.getLast?_eq_getElem?]; simpa [hrl] using hex
    rw [hlast]
    iframe
    iexact Hents
end proof

end AntHarness
end EtcdGrove
end Perennial
