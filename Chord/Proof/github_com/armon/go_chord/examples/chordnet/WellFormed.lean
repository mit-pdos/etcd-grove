/- Lean-first (no Rocq counterpart).

The proof of `chordnet.WellFormed.spec`: craqnet's (the size checks, then the loop over `d.Nodes` with
the map `seen` of the addresses checked so far).
-/
module

public import Chord.Spec.github_com.armon.go_chord.examples.chordnet.WellFormed
public import Net.Spec.github_com.mit_pdos.etcd_grove.examples.lib.scw.AddrOk

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.armon.go_chord.examples.chordnet

open github_com.armon.go_chord

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.examples.chordnet.Assumptions]
variable [π : Net.NetProtoGS]

set_option goose.wp.extras true

/-- The map `seen` holds the addresses `ad` checked so far: valid and distinct. -/
private def seenOk (mp : GMap GoString Bool) (ad : List GoString) : Prop :=
  (∀ k, mp !! k = if k ∈ ad then some true else none) ∧ ad.Nodup ∧ ∀ a ∈ ad, Net.addrOk a = true

private theorem seenOk_nil : seenOk ∅ [] :=
  ⟨fun k => by simp, List.nodup_nil, fun a h => by simp at h⟩

private theorem seenOk_insert (mp : GMap GoString Bool) (ad : List GoString) (a : GoString)
    (h : seenOk mp ad) (hn : a ∉ ad) (ha : Net.addrOk a = true) :
    seenOk (<[a := true]> mp) (ad ++ [a]) := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun k => ?_, ?_, fun x hx => ?_⟩
  · by_cases hk : k = a
    · subst hk; simp
    · rw [lookup_insert_ne mp true (Ne.symm hk), h1 k]; simp [hk]
  · rw [List.nodup_append]
    refine ⟨h2, by simp, ?_⟩
    intro x hx y hy hxy
    simp only [List.mem_singleton] at hy
    subst hy; subst hxy; exact hn hx
  · rw [List.mem_append, List.mem_singleton] at hx
    rcases hx with hx | rfl
    · exact h3 x hx
    · exact ha

/-- An element of `l` at index `k` already among the first `k`: `l` has a duplicate. -/
private theorem not_nodup_of {l : List GoString} {k : Nat} {x : GoString} (hx : l[k]? = some x)
    (hin : x ∈ l.take k) : ¬ l.Nodup := by
  intro hn
  rw [← List.take_append_drop k l] at hn
  have hd : x ∈ l.drop k := by
    rw [List.mem_iff_getElem?]
    exact ⟨0, by rw [List.getElem?_drop]; simpa using hx⟩
  exact (List.nodup_append.mp hn).2.2 x hin x hd rfl

open Classical in
private theorem wf_false (Φ : val → IProp GF) (d : chord_dist.Deployment) (h : ¬ d.WF) :
    (True -∗ Φ #(decide d.WF)) ⊢ Φ #false := by
  rw [decide_eq_false h]
  iintro H
  iapply H
  itrivial

open Classical in
private theorem wf_true (Φ : val → IProp GF) (d : chord_dist.Deployment) (h : d.WF) :
    (True -∗ Φ #(decide d.WF)) ⊢ Φ #true := by
  rw [decide_eq_true h]
  iintro H
  iapply H
  itrivial

theorem WellFormed.wp_proof
    (wp_AddrOk : github_com.mit_pdos.etcd_grove.examples.lib.scw.AddrOk.spec (GF := GF) (hG := hG)) :
    WellFormed.spec (GF := GF) (hG := hG) := by
  intro v d
  wp_start as #Hd
  ihave #Hd' := Hd
  iunfold chord_dist.deployRepr at Hd'
  ihave %Hls := ownSlice_len _ _ _ $$ Hd'
  have h1 : uint.Z (W64 1) = 1 := rfl
  have hL : uint.Z v.Nodes'.len = d.nodes.length := by word
  wp_auto
  wp_if_destruct
  · iapply (wf_false Φ d (fun h => by
      have := h.1; omega)) $$ HΦ
  have hns1 := Hif
  wp_if_destruct
  · iapply (wf_false Φ d (fun h => by
      have := h.2.1; word)) $$ HΦ
  have hns2 := Hif
  have hns : 1 ≤ d.nodes.length ∧ d.nodes.length ≤ 1000 := by
    constructor <;> word
  wp_apply (wp_map_make1 (K := GoString) (V := Bool)) as %mp Hm
  try wp_auto
  ihave HI : (∃ (k : Nat) (av : GoString) (m : GMap GoString Bool),
      "i" ∷ i_ptr ↦ W64 k ∗ "a" ∷ a_ptr ↦ av ∗ "Hm" ∷ mp ↦$ m ∗
      "%Hk" ∷ ⌜k ≤ d.nodes.length ∧ seenOk m (d.nodes.take k)⌝ : IProp GF)
    $$ [i a Hm]
  · iexists 0, _, ∅
    iframe
    ipureintro
    exact ⟨by omega, by simpa using seenOk_nil⟩
  wp_for HI
  obtain ⟨Hk1, Hok⟩ := Hk
  wp_if_destruct
  · have hk : k < d.nodes.length := by word
    have hc : sint.Z (W64 (k : Int)) < sint.Z v.Nodes'.len := by word
    have h0 : 0 ≤ sint.Z (W64 (k : Int)) := by word
    simp only [h0, hc, _root_.and_self, ↓reduceIte]
    have hsk : (sint.Z (W64 (k : Int))).toNat = k := by word
    obtain ⟨x, hx⟩ : ∃ x, d.nodes[k]? = some x := ⟨_, List.getElem?_eq_getElem hk⟩
    wp_apply (wp_load_slice_index v.Nodes' (sint.Z (W64 (k : Int))) d.nodes DFrac.discard x h0) $$ [] as -
    · iframe #; ipureintro; rw [hsk]; exact hx
    wp_apply (wp_AddrOk x)
    cases hab : Net.addrOk x
    · simp only [Bool.not_false]
      wp_auto
      wp_for_post
      iapply (wf_false Φ d (fun h => by
        have := h.2.2.1 x (List.mem_of_getElem? hx); rw [hab] at this; exact Bool.false_ne_true this)) $$ HΦ
    simp only [Bool.not_true]
    wp_auto
    wp_apply (wp_map_lookup1 _ _ mp _ _) $$ [Hm] as Hm
    · iframe
    rw [Hok.1]
    split
    · simp only [Option.getD_some]
      wp_auto
      wp_for_post
      rename_i hin
      iapply (wf_false Φ d (fun h => not_nodup_of hx hin h.2.2.2)) $$ HΦ
    rename_i hin
    simp only [Option.getD_none]
    rw [show (zero_val Bool) = false from rfl]
    wp_auto
    wp_apply wp_mapInsert $$ [Hm] as Hm
    · iframe
    have Hok' := seenOk_insert _ _ _ Hok hin hab
    have hwk : W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) := by
      rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, W64, W64, W64, BitVec.ofInt_add]
    wp_for_post
    iframe
    iexists (k + 1), _, _
    rw [hwk]
    iframe
    ipureintro
    refine ⟨by omega, ?_⟩
    rw [List.take_add_one, hx, Option.toList_some]
    exact Hok'
  · have hkl : k = d.nodes.length := by word
    subst hkl
    rw [List.take_length] at Hok
    try wp_auto
    iapply (wf_true Φ d ⟨hns.1, hns.2, Hok.2.2, Hok.2.1⟩) $$ HΦ

end proof

end github_com.armon.go_chord.examples.chordnet

end Perennial
