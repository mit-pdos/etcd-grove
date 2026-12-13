/- I-R. G10 W73. First broadcast traversal and the guard for a stale zero reply. -/
module

public import Proof.go_etcd_io.raft.v3.Founder
public import Proof.go_etcd_io.raft.v3.LemmasStepLeader

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial.EtcdGrove.Founder

open go_etcd_io.raft.v3 Iris Iris.BI Iris.ProofMode
variable [GooseExts]

/-- I-R. The invariant indexed by ProgressTracker.Visit's actual visited set.
The reset position remains unchanged even after a successful first probe. -/
def firstVisit (id li : w64) (D : GSet w64) (pvs : GMap w64 Progress) : Prop :=
  ∀ v p, pvs !! v = some p → v ≠ id →
    ResetPr id li v p ∧ (v ∈ D → p.paused = true)

theorem firstVisit.start {id li : w64} {pvs : GMap w64 Progress}
    (h : ∀ v p, pvs !! v = some p → v ≠ id → ResetPr id li v p) :
    firstVisit id li ∅ pvs :=
  fun v p hp hn => ⟨h v p hp hn, fun hv => absurd hv (GMap.not_elem_of_empty _)⟩

theorem firstVisit.self {id li : w64} {D : GSet w64} {pvs : GMap w64 Progress}
    (h : firstVisit id li D pvs) : firstVisit id li ({[id]} ∪ D) pvs := by
  intro v p hp hn
  obtain ⟨hr, hd⟩ := h v p hp hn
  refine ⟨hr, fun hv => hd ?_⟩
  rw [GMap.elem_of_union, GMap.elem_of_singleton] at hv
  exact hv.resolve_left hn

/-- I-R. Both paths of the first send preserve the position. This also
handles revisiting an id, since visitClosureC does not promise a fresh id. -/
theorem firstVisit.peer {id li i : w64} {D : GSet w64} {pvs : GMap w64 Progress}
    (h : firstVisit id li D pvs) {p : Progress} (hp : pvs !! i = some p) (hne : i ≠ id)
    (n bytes commit : w64) (hn : 0 < sint.Z n) :
    let q := if progressIsPaused p then p else progressSentCommit (progressSentEntries p n bytes) commit
    firstVisit id li ({[i]} ∪ D) (<[i := q]> pvs) := by
  intro q v p' hv hvi
  by_cases he : v = i
  · subst v
    rw [GMap.lookup_insert_eq] at hv
    cases hv
    have hr := (h i p hp hne).1
    have hs := hr.2.2.2
    by_cases paused : p.paused = true
    · simpa only [q, progressIsPaused, hs, paused, ↓reduceIte] using
        (show ResetPr id li i p ∧ (i ∈ ({[i]} ∪ D : GSet w64) → p.paused = true)
          from ⟨hr, fun _ => paused⟩)
    · simp only [q, progressIsPaused, hs, ite_eq_right paused, progressSentCommit,
        progressSentEntries, ite_eq_left hn]
      exact ⟨⟨hr.1, hr.2.1, hr.2.2.1, rfl⟩, fun _ => trivial⟩
  · rw [GMap.lookup_insert_ne _ _ (Ne.symm he)] at hv
    obtain ⟨hr, hd⟩ := h v p' hv hvi
    refine ⟨hr, fun hx => hd ?_⟩
    rw [GMap.elem_of_union, GMap.elem_of_singleton] at hx
    exact hx.resolve_left he

/-- I-R. The same invariant also handles the direct skip when already paused. -/
theorem firstVisit.paused {id li i : w64} {D : GSet w64} {pvs : GMap w64 Progress}
    (h : firstVisit id li D pvs) {p : Progress} (hp : pvs !! i = some p)
    (hne : i ≠ id) (hpa : progressIsPaused p = true) :
    firstVisit id li ({[i]} ∪ D) pvs := by
  have ht := h.peer hp hne (W64 1) (W64 0) (W64 0) (by word)
  simpa only [ite_eq_left hpa, GMap.insert_id _ _ _ hp] using ht

/-- I-R. A founder that has not proved durability stays beyond the
zero-response shortcut in stepLeader. -/
def protectedProbe (p : Progress) : Prop :=
  p.state = .probe ∧ p.paused = true ∧ 1 < uint.Z p.next

theorem firstVisit.done {id : w64} {ls : LogState} {prs : GMap w64 Loc}
    {pvs : GMap w64 Progress}
    (h : firstVisit id (logLast ls) (domSet prs) pvs)
    (hdom : domSet pvs = domSet prs) (hw : LogNoWrap ls) (hboot : 0 < uint.Z (logLast ls))
    {v : w64} {p : Progress} (hv : pvs !! v = some p) (hne : v ≠ id) :
    protectedProbe p := by
  obtain ⟨hr, hd⟩ := h v p hv hne
  refine ⟨hr.2.2.2, hd ?_, ?_⟩
  · rw [← hdom]; exact (GMap.elem_of_dom _ _).2 ⟨p, hv⟩
  · have hn := hw.logLast
    rw [hr.1]; word

/-- I-R. A paused probe cannot take the Unreachable, SnapStatus or
sendAppend state-changing branches. The last guard applies to transfer too. -/
theorem protectedProbe.guards {p : Progress} (hp : protectedProbe p) :
    p.state ≠ .replicate ∧ p.state ≠ .snapshot ∧ progressIsPaused p = true := by
  simp [progressIsPaused, hp.1, hp.2.1]

/-- I-R. MaybeUpdate and the exact equal-Match shortcut both fail on a
successful zero reply, independently of the reply's term and generation. -/
theorem protectedProbe.zero {s : NState} {v : w64} {p : Progress}
    (hp : protectedProbe p) (hv : s.prvals !! v = some p) {i : w64} (hi : uint.Z i = 0) :
    progressMaybeUpdate p i = p ∧ ¬ AppRespRan s v i := by
  have hlt : ¬ uint.Z p.matched < uint.Z i := by word
  refine ⟨by unfold progressMaybeUpdate; rw [ite_eq_right hlt], ?_⟩
  rintro ⟨q,hq,ha⟩
  rw [hv] at hq
  cases hq
  obtain ⟨hm, -, hn⟩ := ha.resolve_left hlt
  have hb := hp.2.2
  rw [hn, hm] at hb
  word

/-- I-R and I-N. Every AppResp that can change this peer's progress has
an entered acknowledgement, including a rejection at index zero. -/
theorem protectedProbe.app {GF : BundledGFunctors} [AllG GF] [ReceiptGS GF] [InvGS GF]
    (γ : RaftNames) (s : NState) (m : Msg) (p : Progress) (hp : protectedProbe p)
    (hv : s.prvals !! m.src = some p) (ht : m.ty = .appResp)
    (hr : m.reject = true ∨ AppRespRan s m.src m.index) (hpos : 0 < uint.Z m.term)
    (q : Qp) (S : RaftState) (E : DurMaps) :
    ⊢ durShares (GF := GF) γ m.src q E -∗ durPers γ m.src S E -∗ recvMsg γ m -∗
      durShares γ m.src q E ∗ ⌜0 < uint.Z S.term⌝ := by
  apply recv_excludes_blank γ m q S E ht _ hpos
  exact hr.imp_right fun h hi => (hp.zero hv hi).2 h

section boot
variable [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- I-R. The full log starts with the bootstrap entries even in the
untraced deployment. Its length bounds the first Next after reset.
This does not need the traced-only lower bound on commit. -/
theorem boot_last (γ : RaftNames) (md : GMode) (c : CfgM) (id : w64) (s : NState)
    (hw : LogNoWrap s.logst) (hne : γ.reBoot ≠ []) :
    ownStepGhost (GF := GF) γ md c id s ⊢
      ⌜0 < uint.Z (logLast s.logst)⌝ ∗ ownStepGhost γ md c id s := by
  apply persistent_entails_right
  iintro H
  iunfold ownStepGhost at H
  icases H with ⟨Hg, -⟩
  iunfold ownRaftGhost at Hg
  icases Hg with ⟨%γv, %voted, %kl, H⟩
  iNamed H
  icases ownLogGhost_boot γ id (toPState s) kl $$ Hlg with ⟨-, %fp, %Hx, -⟩
  ipureintro
  have hp := Hx.2.length_le
  have hi : (fp.length : Int) = uint.Z s.logst.prev.index' := Hx.1.1
  change γ.reBoot.length ≤ (fp ++ (s.logst.sents ++ s.logst.uents)).length at hp
  rw [List.length_append, List.length_append] at hp
  have hb := List.length_pos_iff.mpr hne
  rw [hw.logLast_Z]; omega
end boot

end Perennial.EtcdGrove.Founder
