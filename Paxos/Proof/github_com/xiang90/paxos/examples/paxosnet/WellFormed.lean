/- Lean-first (no Rocq counterpart).

`paxosnet.WellFormed`'s proof: hraftnet's (the size checks, then the loop over `d.Addrs()` with the
map `seen` of the addresses checked so far). A failing check returns `false` and `D` is not well
formed.
-/
module

public import Paxos.Spec.github_com.xiang90.paxos.examples.paxosnet.WellFormed
public import Paxos.Spec.github_com.xiang90.paxos.examples.paxosnet.Deployment__Addrs
public import Net.Spec.github_com.mit_pdos.etcd_grove.examples.lib.scw.AddrOk

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.xiang90.paxos.examples.paxosnet

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]

open paxos_dist

set_option goose.wp.extras true

private theorem wf_false (Φ : val → IProp GF) (D : paxos_dist.Deployment) (h : ¬ D.WF) :
    (True -∗ Φ #(decide D.WF)) ⊢ Φ #false := by
  rw [decide_eq_false h]
  iintro H
  iapply H
  itrivial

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

private theorem wf_true (Φ : val → IProp GF) (D : paxos_dist.Deployment) (h : D.WF) :
    (True -∗ Φ #(decide D.WF)) ⊢ Φ #true := by
  rw [decide_eq_true h]
  iintro H
  iapply H
  itrivial

private theorem uint_len (w : w64) (n : Nat) (h : n = sint.nat w) (h0 : 0 ≤ sint.Z w) :
    uint.Z w = n := by
  word

theorem WellFormed.wp_proof (wp_Addrs : Deployment.Addrs.spec (GF := GF) (hG := hG))
    (wp_AddrOk : github_com.mit_pdos.etcd_grove.examples.lib.scw.AddrOk.spec (GF := GF) (hG := hG)) :
    WellFormed.spec (GF := GF) (hG := hG) := by
  intro v D
  wp_start as #Hd
  ihave #Hd' := Hd
  iunfold deployRepr at Hd'
  icases Hd' with ⟨#Ha, #Hl, #Hc⟩
  ihave %Hla := ownSlice_len _ _ _ $$ Ha
  ihave %Hll := ownSlice_len _ _ _ $$ Hl
  ihave %Hlc := ownSlice_len _ _ _ $$ Hc
  rw [List.length_map] at Hlc
  have hA := uint_len _ _ Hla.1 Hla.2
  have hL := uint_len _ _ Hll.1 Hll.2
  have hC := uint_len _ _ Hlc.1 Hlc.2
  have h1 : uint.Z (W64 1) = 1 := rfl
  have h1000 : uint.Z (W64 1000) = 1000 := rfl
  wp_auto
  wp_if_destruct
  · iapply (wf_false Φ D (fun h => by
      have := h.na_pos; simp only [Deployment.na] at this; omega)) $$ HΦ
  have hna1 := Hif
  wp_if_destruct
  · iapply (wf_false Φ D (fun h => by
      have := h.na_le; simp only [Deployment.na, maxAcceptors] at this; omega)) $$ HΦ
  have hna2 := Hif
  wp_if_destruct
  · iapply (wf_false Φ D (fun h => by
      have := h.nl_le; simp only [Deployment.nl, maxLearners] at this; omega)) $$ HΦ
  have hnl2 := Hif
  wp_if_destruct
  · iapply (wf_false Φ D (fun h => by
      have := h.nc_pos; simp only [Deployment.nc] at this; omega)) $$ HΦ
  have hnc1 := Hif
  wp_if_destruct
  · iapply (wf_false Φ D (fun h => by
      have := h.nc_le; simp only [Deployment.nc, maxClients] at this; omega)) $$ HΦ
  have hnc2 := Hif
  have hns : 1 ≤ D.na ∧ D.na ≤ maxAcceptors ∧ D.nl ≤ maxLearners ∧ 1 ≤ D.nc ∧ D.nc ≤ maxClients := by
    simp only [Deployment.na, Deployment.nl, Deployment.nc, maxAcceptors, maxLearners, maxClients]
    omega
  wp_apply (wp_map_make1 (K := GoString) (V := Bool)) as %mp Hm
  wp_method_call
  wp_call
  wp_auto
  wp_apply (wp_Addrs v D) as %sl Hsl
  · iframe #
  imod ownSlice_persist _ _ _ $$ Hsl with #Hsl
  ihave %Hla := ownSlice_len _ _ _ $$ Hsl
  try wp_auto
  ihave HI : (∃ (k : Nat) (av : GoString) (m : GMap GoString Bool),
      "i" ∷ i_ptr ↦ W64 k ∗ "a" ∷ a_ptr ↦ av ∗ "Hm" ∷ mp ↦$ m ∗
      "%Hk" ∷ ⌜k ≤ D.addrs.length ∧ seenOk m (D.addrs.take k)⌝ : IProp GF)
    $$ [i a Hm]
  · iexists 0, _, ∅
    iframe
    ipureintro
    exact ⟨by omega, by simpa using seenOk_nil⟩
  wp_for HI
  obtain ⟨Hk1, Hok⟩ := Hk
  wp_if_destruct
  · have hk : k < D.addrs.length := by word
    have hc : sint.Z (W64 (k : Int)) < sint.Z sl.len := by word
    have h0 : 0 ≤ sint.Z (W64 (k : Int)) := by word
    simp only [h0, hc, and_self, ↓reduceIte]
    have hsk : (sint.Z (W64 (k : Int))).toNat = k := by word
    obtain ⟨x, hx⟩ : ∃ x, D.addrs[k]? = some x := ⟨_, List.getElem?_eq_getElem hk⟩
    wp_apply (wp_load_slice_index sl (sint.Z (W64 (k : Int))) D.addrs DFrac.discard x h0) $$ [] as -
    · iframe #; ipureintro; rw [hsk]; exact hx
    wp_apply (wp_AddrOk x)
    cases hab : Net.addrOk x
    · simp only [Bool.not_false]
      wp_auto
      wp_for_post
      iapply (wf_false Φ D (fun h => by
        have := h.ok x (List.mem_of_getElem? hx); rw [hab] at this; exact Bool.false_ne_true this)) $$ HΦ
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
      iapply (wf_false Φ D (fun h => not_nodup_of hx hin h.nodup)) $$ HΦ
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
  · have hkl : k = D.addrs.length := by word
    subst hkl
    rw [List.take_length] at Hok
    try wp_auto
    iapply (wf_true Φ D ⟨hns.1, hns.2.1, hns.2.2.1, hns.2.2.2.1, hns.2.2.2.2, Hok.2.1, Hok.2.2⟩) $$ HΦ

end proof

end github_com.xiang90.paxos.examples.paxosnet

end Perennial
