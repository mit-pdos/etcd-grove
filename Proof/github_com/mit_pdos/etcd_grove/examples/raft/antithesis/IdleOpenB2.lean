/-
Lean-first (no Rocq counterpart). #33 parity B2: **a live node between inputs, opened** (`HarnessInput.lean`'s
`nodeOwn_idle_open`, over `nodeOwnB2HD … .idle none false`), for the input calls' B2 proofs (`node.tick`,
`node.campaign`, ...): its `RawNode` at the view's state, nothing queued, the cause cell `nil`, the view
fragment; and what makes a drain's loop head of it after the input (`nodeOwnB2 … (.loop …)`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.InputB2
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.DrainB2Exit

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace AntHarness

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section pure
variable [GooseExts]

/-- The `RawNode`'s mode under B2's drain (`ModeRun`'s `scopeMd`, `DrainB2`'s bits, sync storage). -/
theorem rMd_flags_b2s {s : H.Scope} {m : H.Mode} {R : AntSim.RunCfg} (hmr : ModeRun s m R)
    (hb2 : DrainB2 s m) (has : m.Async' = false) :
    R.md.snapshots = false ∧ R.md.confChanges = false ∧ R.md.forwarding = false ∧ R.md.async = false := by
  rw [hmr.2.2.2.2.1]
  obtain ⟨-, h1, h2, h3, -⟩ := hb2
  exact ⟨h1, h2, h3, has⟩

/-- Sync storage under B2's drain (`InScope`: the mode's async within the scope's, off in `DrainB2`). -/
theorem async_off_b2 {s : H.Scope} {m : H.Mode} (hin : InScope s m) (hb2 : DrainB2 s m) :
    m.Async' = false := by
  cases h : m.Async'
  · rfl
  · have := hin.2.2.2.2.2.2.2.2.1 h; rw [hb2.2.2.2.2.2.1] at this; cases this

end pure

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [AntStor GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Assumptions]

/-- **A live node between inputs, opened** (sync storage, no batching): its `RawNode` field and the
`RawNode` at the view's state, nothing queued, the in-progress boundary at the log's end; the term
ceiling's bound, the budget (persistent, by its law); the cause cell `nil` and the view fragment; the
view's B1 record facts, no queued `mem`, no split part. The closer takes the `RawNode` after the input
(its durable state and storage kept, the ceiling not lowered, the record against the noted view, the
state reached from it) and the loop head's pieces, and gives `nodeOwnB2 … (.loop …)`. -/
theorem nodeOwnB2_idle_open (hbp : rnBudget_persistent.law (GF := GF)) (c : Loc) (γ : AntNamesB2)
    (j : Fin γ.R.N) (n : Loc) (v : AntSim.NodeView)
    (has : γ.mode.Async' = false) (hbt : γ.mode.Batch' = false) :
    nodeOwnB2HD (GF := GF) c γ j n v .idle none false ⊢
      ∃ (rn : Loc) (rs : RNState),
        n.[H.node, go!"rn"] ↦ rn ∗
        rawNode γ.raft.raftNames γ.R.md rn (AntSim.nodeId j) rs v.r [] v.r.p.log.length ∗
        rnTermLB γ.raft rs.tc ∗ □ rnBudget γ.raft ∗
        n.[H.node, go!"cause"] ↦ (null : Loc) ∗ viewFrag γ.toAntNames j v ∗
        ⌜RsView rs v ∧ v.Idle ∧ PIdle rs v.r.p ∧ ViewNormal v ∧ rs.k = γ.R.k j ∧ v.mems = [] ∧
          v.parts = []⌝ ∗
        (∀ (rs' : RNState) (r₁ : RState) (ip' : Nat) (inp : AntSim.Input) (net₀ : List Msg)
            (xnet₀ : List XMsg) (xs₁ : List XMsg) (cl : Loc),
          n.[H.node, go!"rn"] ↦ rn -∗
          rawNode γ.raft.raftNames γ.R.md rn (AntSim.nodeId j) rs' r₁ [] ip' -∗
          ⌜rs'.storage = rs.storage ∧ rs'.dur = rs.dur ∧ rs'.k = rs.k ∧ uint.Z rs.tc ≤ uint.Z rs'.tc ∧
            RsView rs' (v.noteInput inp) ∧
            AntSim.ReachIn AntSim.mskB2 γ.R γ.dec (AdmFold γ.dec γ.R.c0) net₀ xnet₀ j (v.noteInput inp) r₁ ∧
            ip' = lcpLen v.r.p.log r₁.p.log ∧ ByOkB2 inp.byE ∧ ViewNormal (v.noteInput inp)⌝ -∗
          rnTermLB γ.raft rs'.tc -∗
          n.[H.node, go!"cause"] ↦ cl -∗ viewFrag γ.toAntNames j (v.noteInput inp) -∗
          sentLb γ.toAntNames net₀ -∗ xsentLb γ.toAntNames xnet₀ -∗
          causeOwn γ.toAntNames j (v.noteInput inp) cl -∗
          nodeOwnB2 c γ j n (v.noteInput inp) (.loop net₀ xnet₀ r₁ xs₁)) := by
  haveI := hbp γ.raft
  unfold nodeOwnB2HD
  iintro ⟨%d, %rn, %ms, %hsl, %cl, %csl, %role, %applied, %fuse, %dk, #Hd, Hrn, Hms, Hrole, Hhs,
    Hcause, Happ, Hconf, Hk, Hv, Hdisk, %Hpure, %si, %rs, %qs, %ip, %r, %x, %g, %D, %hn, Hstor, %Hsto,
    Hraw, Hgv, Hdg, Htlb, #Hbud, %Hsh, Hmem, #Hhsro, Hrest⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  icases Hrest with ⟨Hslot, %Hrv, #Hcs, #Hrq, %Hc0, %Hph⟩
  obtain ⟨hI, rfl, rfl, hP, hqi, hdk⟩ := Hph
  obtain ⟨rfl, rfl⟩ := hqi ⟨hbt, has⟩
  obtain ⟨hhn, hdkv, hparts⟩ := hdk has
  icases nodeMemB2_mems_nil γ j n v x g rs.phs rs.dur D has hbt $$ Hmem with ⟨%Hmn, Hmem⟩
  icases nodeMemB2_D γ j n v x g rs.phs rs.dur D has $$ Hmem with ⟨%HDd, Hmem⟩
  iexists rn, rs
  iframe Hrn Hraw Htlb Hcause Hv
  isplitr
  · iexact Hbud
  isplitr
  · ipureintro
    exact ⟨rsView_of_b2 Hrv.1 has, hI, hP hbt, Hpure.1, Hrv.2.2.2.2, Hmn, hparts⟩
  iintro %rs' %r₁ %ip' %inp %net₀ %xnet₀ %xs₁ %cl' Hrn Hraw %Hf Htc Hcause Hv Hlb Hxlb Hco
  obtain ⟨hsto, hdur, hk, htc, hrv, hR, hip, hby, hN'⟩ := Hf
  ihave Hmem := nodeMemB2_view γ j n v (v.noteInput inp) x g rs.phs rs'.phs rs.dur D rs'.dur D
    false none has hbt (fun _ => ⟨Hmn, by rw [hdur]; exact HDd⟩) $$ Hmem
  unfold nodeOwnB2 nodeOwnB2H nodeOwnB2HD
  iexists false, d, rn, ms, hsl, cl', csl, role, applied, fuse, dk
  iframe Hd Hrn Hms Hrole Hhs Hcause Happ Hconf Hk Hv Hdisk
  isplitr
  · ipureintro; exact ⟨hN', Or.inr (Hpure.2.1.resolve_left (by simp)), Hpure.2.2⟩
  iexists si, rs', [], ip', r₁, x, g, D, hn
  rw [show readsOwn (GF := GF) γ.toAntNames (v.noteInput inp) = readsOwn γ.toAntNames v from rfl]
  iframe Hstor Hraw Hgv Hdg Htc Hbud Hmem Hhsro
  isplitr
  · ipureintro; rw [hsto]; exact Hsto
  isplitr
  · ipureintro; exact ⟨Hsh.1, Int.le_trans Hsh.2 htc⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  iframe Hslot Hcs Hrq Hlb Hxlb Hco
  ipureintro
  exact ⟨⟨rsViewB2_ofB1 hrv, Hrv.2.1, Hrv.2.2.1, Hrv.2.2.2.1, by rw [hk]; exact Hrv.2.2.2.2⟩,
    Hc0, trivial, by rw [has]; exact hR, fun _ => ⟨trivial, hip, hhn, hdkv, hparts⟩, hby⟩
where
  rsViewB2_ofB1 {md : H.Mode} {rs : RNState} {v : AntSim.NodeView} (h : RsView rs v) : RsViewB2 md rs v := by
    obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
    exact ⟨h3, h4, h6, h7, fun _ => ⟨h1, h2, h5, h8⟩⟩

end laws

end AntHarness
end EtcdGrove
end Perennial
