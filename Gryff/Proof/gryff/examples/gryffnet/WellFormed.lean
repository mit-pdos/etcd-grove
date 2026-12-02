/- Lean-first (no Rocq counterpart).

`gryffnet.WellFormed`'s proof: the size checks; `d.Addrs()`, then the replicas' addresses checked
(`AddrOk`) and their net/rpc addresses appended (`RPCAddr`): `D.allAddrs`, and the wildcard addresses
`D.wildAddrs` (the master's, each replica's and its net/rpc address); the loop over `all` with the
map `seen` of the addresses checked so far (vsrnet's and hraftnet's); then `portAlone` of each
wildcard address. A failing check returns `false` and `D` is not well formed. (epaxos's proof, with
the wildcard list.)
-/
module

public import Gryff.Spec.gryff.examples.gryffnet.WellFormed
public import Gryff.Spec.gryff.examples.gryffnet.Deployment__Addrs
public import Net.Spec.github_com.mit_pdos.etcd_grove.examples.lib.scw.AddrOk
public import Gryff.Spec.gryff.examples.gryffnet.RPCAddr
public import Gryff.Spec.gryff.examples.gryffnet.portAlone
public import Gryff.Proof.gryff.examples.gryffnet.AddrFacts

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace gryff.examples.gryffnet

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]

open gryff_dist

set_option goose.wp.extras true

private theorem w64_succ (k : Nat) : W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) := by
  rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, W64, W64, W64, BitVec.ofInt_add]

private theorem wf_false (Φ : val → IProp GF) (D : gryff_dist.Deployment) (h : ¬ D.WF) :
    (True -∗ Φ #(decide D.WF)) ⊢ Φ #false := by
  rw [decide_eq_false h]
  iintro H
  iapply H
  itrivial

private theorem wf_true (Φ : val → IProp GF) (D : gryff_dist.Deployment) (h : D.WF) :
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

private theorem allAddrs_eq (D : gryff_dist.Deployment) :
    D.addrs ++ D.replicas.map rpcAddrOf = D.allAddrs := by
  simp [Deployment.allAddrs, Deployment.rpcAddrs]

theorem WellFormed.wp_proof (wp_Addrs : Deployment.Addrs.spec (GF := GF) (hG := hG))
    (wp_AddrOk : github_com.mit_pdos.etcd_grove.examples.lib.scw.AddrOk.spec (GF := GF) (hG := hG))
    (wp_RPCAddr : RPCAddr.spec (GF := GF) (hG := hG))
    (wp_portAlone : portAlone.spec (GF := GF) (hG := hG)) :
    WellFormed.spec (GF := GF) (hG := hG) := by
  intro v D
  wp_start as #Hd
  ihave #Hd' := Hd
  iunfold deployRepr at Hd'
  icases Hd' with ⟨%HmD, #Hs, #Hc⟩
  have hma : v.Master' = D.master := HmD
  ihave %Hls := ownSlice_len _ _ _ $$ Hs
  ihave %Hlc := ownSlice_len _ _ _ $$ Hc
  have hS := uint_len _ _ Hls.1 Hls.2
  have hC := uint_len _ _ Hlc.1 Hlc.2
  have h1 : uint.Z (W64 1) = 1 := rfl
  have h2 : uint.Z (W64 2) = 2 := rfl
  have h5 : uint.Z (W64 3) = 3 := rfl
  have hM : uint.Z (W64 262144) = 262144 := rfl
  wp_auto
  wp_if_destruct
  · iapply (wf_false Φ D (fun h => by
      have := h.nr_two; simp only [Deployment.nr] at this; word)) $$ HΦ
  have hns0 := Hif
  wp_if_destruct
  · iapply (wf_false Φ D (fun h => by
      have := h.nr_le; simp only [Deployment.nr, nReplicas] at this; word)) $$ HΦ
  have hns1 := Hif
  wp_if_destruct
  · iapply (wf_false Φ D (fun h => by
      have := h.nc_pos; simp only [Deployment.nc] at this; omega)) $$ HΦ
  have hnc1 := Hif
  wp_if_destruct
  · iapply (wf_false Φ D (fun h => by
      have := h.nc_le; simp only [Deployment.nc, maxClients] at this; omega)) $$ HΦ
  have hnc2 := Hif
  have hns : (2 ≤ D.nr ∧ D.nr ≤ nReplicas) ∧ 1 ≤ D.nc ∧ D.nc ≤ maxClients := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · simp only [Deployment.nr]
      word
    · simp only [Deployment.nr, nReplicas]
      word
    · simp only [Deployment.nc]; omega
    · simp only [Deployment.nc, maxClients]; omega
  wp_method_call
  wp_call
  wp_auto
  wp_apply (wp_Addrs v D) as %sl ⟨Hsl, Hcap⟩
  · iframe #
  try wp_auto
  wp_apply wp_slice_literal (V := GoString) [v.Master']
  isplitr
  · ipureintro; rfl
  iintro %wsl0 ⟨Hwsl0, Hwcap0⟩
  try wp_auto
  -- the replicas' addresses checked, their net/rpc addresses appended to `all`, and they and their
  -- net/rpc addresses to `wild`
  ihave HI : (∃ (k : Nat) (sv : GoString) (asl wsl : GoSlice),
      "i" ∷ i_ptr ↦ W64 k ∗ "a" ∷ a_ptr ↦ sv ∗ "Hall" ∷ all_ptr ↦ asl ∗
      "Has" ∷ asl ↦* D.addrs ++ (D.replicas.take k).map rpcAddrOf ∗
      "Hcap" ∷ ownSliceCap GoString asl (DFrac.own 1) ∗
      "Hwild" ∷ wild_ptr ↦ wsl ∗
      "Hws" ∷ wsl ↦* D.master :: (D.replicas.take k).flatMap (fun a => [a, rpcAddrOf a]) ∗
      "Hwcap" ∷ ownSliceCap GoString wsl (DFrac.own 1) ∗
      "%Hk" ∷ ⌜k ≤ D.replicas.length ∧ ∀ s ∈ D.replicas.take k, Net.addrOk s = true⌝ : IProp GF)
    $$ [i a «all» wild Hsl Hcap Hwsl0 Hwcap0]
  · iexists 0, _, sl, _
    simp only [List.take_zero, List.map_nil, List.append_nil, List.flatMap_nil]
    rw [hma]
    iframe
    ipureintro
    exact ⟨by omega, by simp⟩
  wp_for HI
  obtain ⟨Hk1, Hkok⟩ := Hk
  wp_if_destruct
  · have hk : k < D.replicas.length := by word
    have hc : sint.Z (W64 (k : Int)) < sint.Z v.Replicas'.len := by word
    have h0 : 0 ≤ sint.Z (W64 (k : Int)) := by word
    simp only [h0, hc, _root_.and_self, ↓reduceIte]
    have hsk : (sint.Z (W64 (k : Int))).toNat = k := by word
    obtain ⟨mm, hmm⟩ : ∃ mm, D.replicas[k]? = some mm := ⟨_, List.getElem?_eq_getElem hk⟩
    wp_apply (wp_load_slice_index v.Replicas' (sint.Z (W64 (k : Int))) D.replicas
      DFrac.discard mm h0) $$ [] as -
    · iframe #; ipureintro; rw [hsk, hmm]
    try wp_auto
    wp_apply (wp_AddrOk mm)
    cases hab : Net.addrOk mm
    · simp only [Bool.not_false]
      wp_auto
      wp_for_post
      iapply (wf_false Φ D (fun h => by
        have := h.ok mm (D.addrs_sub _ (D.mem_addrs_replica (List.mem_of_getElem? hmm)))
        rw [hab] at this; exact Bool.false_ne_true this)) $$ HΦ
    simp only [Bool.not_true]
    wp_auto
    wp_apply (wp_RPCAddr mm hab)
    wp_apply wp_slice_literal (V := GoString) [rpcAddrOf mm]
    isplitr
    · ipureintro; rfl
    iintro %csl ⟨Hcsl, -⟩
    wp_apply (wp_slice_append asl _ _ [rpcAddrOf mm] (DFrac.own 1)) $$ [Has Hcap Hcsl]
      as %asl2 ⟨Has, Hcap, -⟩
    · iframe
    try wp_auto
    wp_apply (wp_RPCAddr mm hab)
    wp_apply wp_slice_literal (V := GoString) [mm, rpcAddrOf mm]
    isplitr
    · ipureintro; rfl
    iintro %csl2 ⟨Hcsl2, -⟩
    wp_apply (wp_slice_append wsl _ _ [mm, rpcAddrOf mm] (DFrac.own 1)) $$ [Hws Hwcap Hcsl2]
      as %wsl2 ⟨Hws, Hwcap, -⟩
    · iframe
    try wp_auto
    wp_for_post
    iframe
    iexists (k + 1), _, asl2, wsl2
    rw [w64_succ, List.take_add_one, hmm, Option.toList_some, List.map_append, ← List.append_assoc,
      List.flatMap_append, List.flatMap_singleton, List.cons_append]
    iframe
    ipureintro
    refine ⟨hk, fun s hs => ?_⟩
    rw [List.mem_append, List.mem_singleton] at hs
    rcases hs with hs | rfl
    · exact Hkok s hs
    · exact hab
  have hkl : k = D.replicas.length := by word
  subst hkl
  rw [List.take_length, allAddrs_eq] at *
  rw [show D.master :: D.replicas.flatMap (fun a => [a, rpcAddrOf a]) = D.wildAddrs from rfl]
  imod ownSlice_persist _ _ _ $$ Has with #Hsl
  imod ownSlice_persist _ _ _ $$ Hws with #Hwsl
  ihave %Hla := ownSlice_len _ _ _ $$ Hsl
  try wp_auto
  wp_apply (wp_map_make1 (K := GoString) (V := Bool)) as %mp Hm
  try wp_auto
  -- the addresses valid and distinct
  ihave HI : (∃ (k : Nat) (av : GoString) (m : GMap GoString Bool),
      "i" ∷ i_ptr ↦ W64 k ∗ "a" ∷ a_ptr ↦ av ∗ "Hm" ∷ mp ↦$ m ∗
      "%Hk" ∷ ⌜k ≤ D.allAddrs.length ∧ seenOk m (D.allAddrs.take k)⌝ : IProp GF)
    $$ [i a Hm]
  · iexists 0, _, ∅
    iframe
    ipureintro
    exact ⟨by omega, by simpa using seenOk_nil⟩
  wp_for HI
  obtain ⟨Hk1, Hok⟩ := Hk
  wp_if_destruct
  · have hk : k < D.allAddrs.length := by word
    have hc : sint.Z (W64 (k : Int)) < sint.Z asl.len := by word
    have h0 : 0 ≤ sint.Z (W64 (k : Int)) := by word
    simp only [h0, hc, _root_.and_self, ↓reduceIte]
    have hsk : (sint.Z (W64 (k : Int))).toNat = k := by word
    obtain ⟨x, hx⟩ : ∃ x, D.allAddrs[k]? = some x := ⟨_, List.getElem?_eq_getElem hk⟩
    wp_apply (wp_load_slice_index asl (sint.Z (W64 (k : Int))) D.allAddrs DFrac.discard x h0) $$ [] as -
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
  have hkl : k = D.allAddrs.length := by word
  subst hkl
  rw [List.take_length] at Hok
  have hallok := Hok.2.2
  try wp_auto
  -- every wildcard address's port alone
  have hwok : ∀ w ∈ D.wildAddrs, Net.addrOk w = true := fun w hw => hallok w (D.wildAddrs_sub w hw)
  ihave HI : (∃ (k : Nat) (wv : GoString),
      "i" ∷ i_ptr ↦ W64 k ∗ "w" ∷ w_ptr ↦ wv ∗
      "%Hk" ∷ ⌜k ≤ D.wildAddrs.length ∧
        ∀ w ∈ D.wildAddrs.take k, ∀ a ∈ D.allAddrs, a ≠ w → portNat a ≠ portNat w⌝ : IProp GF)
    $$ [i w]
  · iexists 0, _
    iframe
    ipureintro
    exact ⟨by omega, by simp⟩
  ihave %Hlw := ownSlice_len _ _ _ $$ Hwsl
  wp_for HI
  obtain ⟨Hk1, Hal⟩ := Hk
  wp_if_destruct
  · have hk : k < D.wildAddrs.length := by word
    have h0 : 0 ≤ sint.Z (W64 (k : Int)) := by word
    have hc : sint.Z (W64 (k : Int)) < sint.Z wsl.len := by word
    simp only [h0, hc, _root_.and_self, ↓reduceIte]
    have hsk : (sint.Z (W64 (k : Int))).toNat = k := by word
    obtain ⟨x, hx⟩ : ∃ x, D.wildAddrs[k]? = some x := ⟨_, List.getElem?_eq_getElem hk⟩
    wp_apply (wp_load_slice_index wsl (sint.Z (W64 (k : Int))) D.wildAddrs DFrac.discard x h0) $$ [] as -
    · iframe #; ipureintro; rw [hsk]; exact hx
    try wp_auto
    wp_apply (wp_portAlone asl D.allAddrs DFrac.discard x hallok
      (hwok x (List.mem_of_getElem? hx))) $$ [$Hsl] as -
    by_cases hP : ∀ a ∈ D.allAddrs, a ≠ x → portNat a ≠ portNat x
    rotate_left
    · rw [decide_eq_false hP]
      try wp_auto
      wp_for_post
      iapply (wf_false Φ D (fun h => hP (h.alone x (List.mem_of_getElem? hx)))) $$ HΦ
    rw [decide_eq_true hP]
    try wp_auto
    wp_for_post
    iframe
    iexists (k + 1), _
    rw [w64_succ]
    iframe
    ipureintro
    refine ⟨by omega, ?_⟩
    rw [List.take_add_one, hx, Option.toList_some]
    intro w hw
    rw [List.mem_append, List.mem_singleton] at hw
    rcases hw with hw | rfl
    · exact Hal w hw
    · exact hP
  have hkl : k = D.wildAddrs.length := by word
  subst hkl
  rw [List.take_length] at Hal
  try wp_auto
  iapply (wf_true Φ D ⟨hns.1.1, hns.1.2, hns.2.1, hns.2.2, Hok.2.1, hallok, Hal⟩) $$ HΦ

end proof

end gryff.examples.gryffnet

end Perennial
