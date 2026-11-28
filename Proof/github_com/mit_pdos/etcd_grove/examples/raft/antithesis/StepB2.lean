/-
Lean-first (no Rocq counterpart). #33 parity B2: the node-state steps `node.step`'s B2 proof shares with
none of the other input calls (`HarnessStep.lean`'s `nodeOwn_acked`, `nodeOwn_drained_reset`, over
`nodeOwnB2`):
- `nodeOwnB2HD_acked`: an acknowledgement raft certified of node `j` is at most the view's disk's term
  (raft's durable ghost is at the disk, `StorageHolds`, and the disk the view's between inputs);
- `nodeOwnB2_drained_reset`: a drained node's cause cell taken out, and put back `nil`: between inputs.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.IdleOpenB2
public import Proof.github_com.mit_pdos.etcd_grove.examples.raft.antithesis.HarnessStep

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace AntHarness

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [AntStor GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.antithesis.Assumptions]

/-- **An acknowledgement of a live node between inputs** (`nodeOwn_acked`'s, sync storage): at most
the view's disk's term (`isAcked_term_le` at raft's durable ghost, which is at the disk, the view's). -/
theorem nodeOwnB2HD_acked (c : Loc) (γ : AntNamesB2) (j : Fin γ.R.N) (n : Loc) (v : AntSim.NodeView)
    (t i : w64) (has : γ.mode.Async' = false) :
    nodeOwnB2HD (GF := GF) c γ j n v .idle none false ∗ isAcked γ.raft.raftNames (AntSim.nodeId j) t i ⊢
      ⌜uint.Z i ≠ 0 → uint.Z t ≤ uint.Z v.dur.term⌝ ∗ nodeOwnB2HD c γ j n v .idle none false := by
  unfold nodeOwnB2HD
  iintro ⟨⟨%d, %rn, %ms, %hsl, %cl, %csl, %role, %applied, %fuse, %dk, #Hd, Hrn, Hms, Hrole, Hhs,
    Hcause, Happ, Hconf, Hk, Hv, Hdisk, %Hpure, %si, %rs, %qs, %ip, %r, %x, %g, %D, %hn, Hstor, %Hsto,
    Hraw, Hgv, Hdg, Htlb, Hbud, %Hsh, Hmem, #Hhsro, Hrest⟩, Ha⟩
  icases isAcked_term_le (GF := GF) γ.raft.raftNames (AntSim.nodeId j) t i D $$ Hdg Ha with ⟨%hle, Hdg⟩
  simp only [Bool.false_eq_true, ↓reduceIte]
  icases Hrest with ⟨Hslot, %Hrv, #Hcs, #Hrq, %Hc0, %Hph⟩
  have hdkv : dk = v.dur := (Hph.2.2.2.2.2 has).2.1
  have hT : D.term = dk.term := Hsh.1.2.2.2.1.symm
  isplitr
  · ipureintro; intro hi; rw [← hdkv, ← hT]; exact hle hi
  iexists d, rn, ms, hsl, cl, csl, role, applied, fuse, dk
  iframe Hd Hrn Hms Hrole Hhs Hcause Happ Hconf Hk Hv Hdisk
  isplitr
  · ipureintro; exact ⟨Hpure.1, Hpure.2.1, fun h => ⟨trivial, (Hpure.2.2 h).2⟩⟩
  iexists si, rs, qs, ip, r, x, g, D, hn
  iframe Hstor Hraw Hgv Hdg Htlb Hbud Hmem Hhsro
  isplitr
  · ipureintro; exact Hsto
  isplitr
  · ipureintro; exact Hsh
  iframe Hslot Hcs Hrq
  ipureintro; exact ⟨Hrv, Hc0, Hph⟩

/-- **A drained node's cause cell, reset** (`nodeOwn_drained_reset`'s, under B2): taken out, and put
back `nil`, the node between inputs (a dead node's arm holds nothing of it). -/
theorem nodeOwnB2_drained_reset (c : Loc) (γ : AntNamesB2) (j : Fin γ.R.N) (n : Loc) (v : AntSim.NodeView) :
    nodeOwnB2 (GF := GF) c γ j n v .drained ⊢
      ∃ cl : Loc, n.[H.node, go!"cause"] ↦ cl ∗
        (n.[H.node, go!"cause"] ↦ (null : Loc) -∗ nodeOwnB2 c γ j n v .idle) := by
  unfold nodeOwnB2 nodeOwnB2H nodeOwnB2HD
  iintro ⟨%dead, %d, %rn, %ms, %hsl, %cl, %csl, %role, %applied, %fuse, %dk, #Hd, Hrn, Hms, Hrole, Hhs,
    Hcause, Happ, Hconf, Hk, Hv, Hdisk, %Hpure, %si, %rs, %qs, %ip, %r, %x, %g, %D, %hn, Hstor, %Hsto,
    Hraw, Hgv, Hdg, Htlb, Hbud, %Hsh, Hmem, #Hhsro, Hrest⟩
  iexists cl
  iframe Hcause
  iintro Hcause
  iexists dead, d, rn, ms, hsl, null, csl, role, applied, fuse, dk
  iframe Hd Hrn Hms Hrole Hhs Hcause Happ Hconf Hk Hv Hdisk
  isplitr
  · ipureintro; exact ⟨Hpure.1, Or.inr (Hpure.2.1.resolve_left (by simp)), Hpure.2.2⟩
  iexists si, rs, qs, ip, r, x, g, D, hn
  iframe Hstor Hraw Hgv Hdg Htlb Hbud Hmem Hhsro
  isplitr
  · ipureintro; exact Hsto
  isplitr
  · ipureintro; exact Hsh
  cases dead
  · simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hrest with ⟨Hslot, %Hrv, #Hcs, #Hrq, %Hc0, %Hph, -⟩
    iframe Hslot Hcs Hrq
    ipureintro
    exact ⟨Hrv, Hc0, Hph.1, Hph.2.1, trivial, Hph.2.2.1, Hph.2.2.2.1, Hph.2.2.2.2⟩
  · simp only [↓reduceIte]
    iexact Hrest

end laws

end AntHarness
end EtcdGrove
end Perennial
