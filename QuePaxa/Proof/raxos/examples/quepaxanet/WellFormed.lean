/- Lean-first (no Rocq counterpart).

`quepaxanet.WellFormed`'s proof (adapted from swiftnet's): the size checks (the slot bound as Go
checks it, `m <= (MaxSlots-1)/(n*K)`); the loop over `d.Addrs()` with the map `seen` of the
addresses checked so far (each `AddrOk` and not seen before: vsrnet's and hraftnet's); then, per
server, its recorder on its proxy's host (`host`) and `portAlone` of its proxy and its recorder. A
failing check returns `false` and `D` is not well formed.
-/
module

public import QuePaxa.Spec.raxos.examples.quepaxanet.WellFormed
public import QuePaxa.Spec.raxos.examples.quepaxanet.Deployment__Addrs
public import Net.Spec.github_com.mit_pdos.etcd_grove.examples.lib.scw.AddrOk
public import QuePaxa.Spec.raxos.examples.quepaxanet.host
public import QuePaxa.Spec.raxos.examples.quepaxanet.portAlone

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace raxos.examples.quepaxanet

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]

open quepaxa_dist

set_option goose.wp.extras true

private theorem w64_succ (k : Nat) : W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) := by
  rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, W64, W64, W64, BitVec.ofInt_add]

private theorem wf_false (Φ : val → IProp GF) (D : quepaxa_dist.Deployment) (h : ¬ D.WF) :
    (True -∗ Φ #(decide D.WF)) ⊢ Φ #false := by
  rw [decide_eq_false h]
  iintro H
  iapply H
  itrivial

private theorem wf_true (Φ : val → IProp GF) (D : quepaxa_dist.Deployment) (h : D.WF) :
    (True -∗ Φ #(decide D.WF)) ⊢ Φ #true := by
  rw [decide_eq_true h]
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

private theorem uint_len (w : w64) (n : Nat) (h : n = sint.nat w) (h0 : 0 ≤ sint.Z w) :
    uint.Z w = n := by
  word

/-- The slot bound, as Go checks it (`m <= (MaxSlots-1)/(n*K)`, which cannot wrap). -/
private theorem slots_iff (n m : Nat) (hn : 1 ≤ n) :
    m ≤ 999999 / (n * 20) ↔ n * m * 20 < 1000000 := by
  rw [Nat.le_div_iff_mul_le (by omega)]
  have : m * (n * 20) = n * m * 20 := by rw [Nat.mul_comm m, Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm m]
  omega

private theorem uZ_div (a b : w64) : uint.Z (a / b) = uint.Z a / uint.Z b := by
  simp only [uint.Z, BitVec.toNat_udiv, Int.natCast_ediv]

theorem WellFormed.wp_proof (wp_Addrs : Deployment.Addrs.spec (GF := GF) (hG := hG))
    (wp_AddrOk : github_com.mit_pdos.etcd_grove.examples.lib.scw.AddrOk.spec (GF := GF) (hG := hG))
    (wp_host : host.spec (GF := GF) (hG := hG))
    (wp_portAlone : portAlone.spec (GF := GF) (hG := hG)) :
    WellFormed.spec (GF := GF) (hG := hG) := by
  intro v D
  wp_start as #Hd
  ihave #Hd' := Hd
  iunfold deployRepr at Hd'
  icases Hd' with ⟨#Hs, #Hc⟩
  ihave %Hls := ownSlice_len _ _ _ $$ Hs
  ihave %Hlc := ownSlice_len _ _ _ $$ Hc
  rw [List.length_map] at Hls Hlc
  have hS := uint_len _ _ Hls.1 Hls.2
  have hC := uint_len _ _ Hlc.1 Hlc.2
  wp_auto
  wp_if_destruct
  · iapply (wf_false Φ D (fun h => by
      have := h.ns_pos; simp only [Deployment.ns, minServers] at this; word)) $$ HΦ
  have hns1 := Hif
  wp_if_destruct
  · iapply (wf_false Φ D (fun h => by
      have := h.ns_le; simp only [Deployment.ns, maxServers] at this; word)) $$ HΦ
  have hns2 := Hif
  wp_if_destruct
  · iapply (wf_false Φ D (fun h => by
      have := h.nc_pos; simp only [Deployment.nc] at this; word)) $$ HΦ
  have hnc1 := Hif
  have hn1 : 1 ≤ D.ns := by simp only [Deployment.ns]; word
  have hn255 : D.ns ≤ 255 := by simp only [Deployment.ns]; word
  have hmul : uint.Z (v.Servers'.len * W64 20) ≠ 0 := by word
  have hdiv : uint.Z ((W64 1000000 - W64 1) / (v.Servers'.len * W64 20)) =
      ((999999 / (D.ns * 20) : Nat) : Int) := by
    have e1 : uint.Z ((W64 1000000 - W64 1) / (v.Servers'.len * W64 20)) =
        uint.Z (W64 1000000 - W64 1) / uint.Z (v.Servers'.len * W64 20) := uZ_div _ _
    have e2 : uint.Z (W64 1000000 - W64 1) = ((999999 : Nat) : Int) := by word
    have e3 : uint.Z (v.Servers'.len * W64 20) = ((D.ns * 20 : Nat) : Int) := by
      simp only [Deployment.ns]; word
    rw [e1, e2, e3]; norm_cast
  have hcz : uint.Z v.Clients'.len = (D.nc : Int) := by simp only [Deployment.nc]; word
  simp only [hmul, ↓reduceIte]
  wp_auto
  wp_if_destruct
  · iapply (wf_false Φ D (fun h => by
      have := h.slots; simp only [reqsPerClient, maxSlots] at this
      have h2 := (slots_iff D.ns D.nc hn1).2 this
      rw [hdiv, hcz] at Hif
      omega)) $$ HΦ
  have hslots : D.ns * D.nc * reqsPerClient < maxSlots := by
    rw [hdiv, hcz] at Hif
    have h2 : D.nc ≤ 999999 / (D.ns * 20) := by omega
    exact (slots_iff D.ns D.nc hn1).1 h2
  have hns : minServers ≤ D.ns ∧ D.ns ≤ maxServers ∧ 1 ≤ D.nc := by
    simp only [Deployment.ns, Deployment.nc, minServers, maxServers]; word
  wp_method_call
  wp_call
  wp_auto
  wp_apply (wp_Addrs v D) as %asl ⟨Has, Hcap⟩
  · iframe #
  imod ownSlice_persist _ _ _ $$ Has with #Hsl
  try wp_auto
  wp_apply (wp_map_make1 (K := GoString) (V := Bool)) as %mp Hm
  try wp_auto
  -- the addresses valid and distinct
  ihave HI : (∃ (k : Nat) (av : GoString) (m : GMap GoString Bool),
      "i" ∷ i_ptr ↦ W64 k ∗ "a" ∷ a_ptr ↦ av ∗ "Hm" ∷ mp ↦$ m ∗
      "%Hk" ∷ ⌜k ≤ D.addrs.length ∧ seenOk m (D.addrs.take k)⌝ : IProp GF)
    $$ [i a Hm]
  · iexists 0, _, ∅
    iframe
    ipureintro
    exact ⟨by omega, by simpa using seenOk_nil⟩
  ihave %Hla := ownSlice_len _ _ _ $$ Hsl
  wp_for HI
  obtain ⟨Hk1, Hok⟩ := Hk
  wp_if_destruct
  · have hk : k < D.addrs.length := by word
    have hc : sint.Z (W64 (k : Int)) < sint.Z asl.len := by word
    have h0 : 0 ≤ sint.Z (W64 (k : Int)) := by word
    simp only [h0, hc, _root_.and_self, ↓reduceIte]
    have hsk : (sint.Z (W64 (k : Int))).toNat = k := by word
    obtain ⟨x, hx⟩ : ∃ x, D.addrs[k]? = some x := ⟨_, List.getElem?_eq_getElem hk⟩
    wp_apply (wp_load_slice_index asl (sint.Z (W64 (k : Int))) D.addrs DFrac.discard x h0) $$ [] as -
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
    wp_for_post
    iframe
    iexists (k + 1), _, _
    rw [w64_succ]
    iframe
    ipureintro
    refine ⟨by omega, ?_⟩
    rw [List.take_add_one, hx, Option.toList_some]
    exact Hok'
  have hkl : k = D.addrs.length := by word
  subst hkl
  rw [List.take_length] at Hok
  have hallok := Hok.2.2
  try wp_auto
  -- each server's recorder on its proxy's host, and both ports alone
  ihave HI : (∃ (k : Nat) (sv : raxos.examples.quepaxanet.ServerAddrs),
      "i" ∷ i_ptr ↦ W64 k ∗ "s" ∷ s_ptr ↦ sv ∗
      "%Hk" ∷ ⌜k ≤ D.servers.length ∧ ∀ s ∈ D.servers.take k, hostOf s.recorder = hostOf s.proxy ∧
        (∀ a ∈ D.addrs, a ≠ s.proxy → portNat a ≠ portNat s.proxy) ∧
        (∀ a ∈ D.addrs, a ≠ s.recorder → portNat a ≠ portNat s.recorder)⌝ : IProp GF)
    $$ [i s]
  · iexists 0, _
    iframe
    ipureintro
    exact ⟨by omega, by simp⟩
  wp_for HI
  obtain ⟨Hk1, Hkal⟩ := Hk
  wp_if_destruct
  · have hk : k < D.servers.length := by word
    have hc : sint.Z (W64 (k : Int)) < sint.Z v.Servers'.len := by word
    have h0 : 0 ≤ sint.Z (W64 (k : Int)) := by word
    simp only [h0, hc, _root_.and_self, ↓reduceIte]
    have hsk : (sint.Z (W64 (k : Int))).toNat = k := by word
    obtain ⟨mm, hmm⟩ : ∃ mm, D.servers[k]? = some mm := ⟨_, List.getElem?_eq_getElem hk⟩
    have hmem := D.mem_addrs_server (List.mem_of_getElem? hmm)
    wp_apply (wp_load_slice_index v.Servers' (sint.Z (W64 (k : Int))) (D.servers.map ServerAddrs.val)
      DFrac.discard mm.val h0) $$ [] as -
    · iframe #; ipureintro; rw [hsk, List.getElem?_map, hmm]; rfl
    try wp_auto
    wp_apply (wp_host mm.recorder)
    wp_apply (wp_host mm.proxy)
    by_cases hH : hostOf mm.recorder = hostOf mm.proxy
    rotate_left
    · simp only [hH, decide_false, Bool.not_false]
      try wp_auto
      wp_for_post
      iapply (wf_false Φ D (fun h => hH (h.host mm (List.mem_of_getElem? hmm)))) $$ HΦ
    simp only [hH, decide_true, Bool.not_true]
    try wp_auto
    wp_apply (wp_portAlone asl D.addrs DFrac.discard mm.proxy hallok (hallok _ hmem.1)) $$ [$Hsl] as -
    have hwp : mm.proxy ∈ D.wildAddrs :=
      List.mem_append_left _ (List.mem_map_of_mem (List.mem_of_getElem? hmm))
    have hwr : mm.recorder ∈ D.wildAddrs :=
      List.mem_append_right _ (List.mem_map_of_mem (List.mem_of_getElem? hmm))
    by_cases hP : ∀ a ∈ D.addrs, a ≠ mm.proxy → portNat a ≠ portNat mm.proxy
    rotate_left
    · rw [decide_eq_false hP]
      simp only [Bool.not_false]
      try wp_auto
      wp_for_post
      iapply (wf_false Φ D (fun h => hP (h.alone _ hwp))) $$ HΦ
    rw [decide_eq_true hP]
    simp only [Bool.not_true]
    try wp_auto
    wp_apply (wp_portAlone asl D.addrs DFrac.discard mm.recorder hallok (hallok _ hmem.2.1)) $$ [$Hsl] as -
    by_cases hQ : ∀ a ∈ D.addrs, a ≠ mm.recorder → portNat a ≠ portNat mm.recorder
    rotate_left
    · rw [decide_eq_false hQ]
      simp only [Bool.not_false]
      try wp_auto
      wp_for_post
      iapply (wf_false Φ D (fun h => hQ (h.alone _ hwr))) $$ HΦ
    rw [decide_eq_true hQ]
    simp only [Bool.not_true]
    try wp_auto
    wp_for_post
    iframe
    iexists (k + 1), _
    rw [w64_succ]
    iframe
    ipureintro
    refine ⟨hk, fun s hs => ?_⟩
    rw [List.take_add_one, hmm, Option.toList_some, List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | rfl
    · exact Hkal s hs
    · exact ⟨hH, hP, hQ⟩
  have hkl : k = D.servers.length := by word
  subst hkl
  rw [List.take_length] at Hkal
  try wp_auto
  have hal : ∀ w ∈ D.wildAddrs, ∀ a ∈ D.addrs, a ≠ w → portNat a ≠ portNat w := by
    intro w hw
    rcases List.mem_append.1 hw with hw | hw
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hw
      exact (Hkal s hs).2.1
    · obtain ⟨s, hs, rfl⟩ := List.mem_map.1 hw
      exact (Hkal s hs).2.2
  iapply (wf_true Φ D ⟨hns.1, hns.2.1, hns.2.2, hslots, Hok.2.1, hallok,
    fun s hs => (Hkal s hs).1, hal⟩) $$ HΦ

end proof

end raxos.examples.quepaxanet

end Perennial
