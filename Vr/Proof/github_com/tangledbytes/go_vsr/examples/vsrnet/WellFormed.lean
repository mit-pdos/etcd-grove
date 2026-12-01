/- Lean-first (no Rocq counterpart).

`vsrnet.WellFormed`'s proof: hraftnet's (the size checks, then the loop over `d.Addrs()` with the
map `seen` of the addresses checked so far), then `VsrOk`'s: every go-vsr address parses back
(`parsesBack`, `WF.back`), and the servers' parses are pairwise increasing in `Less` (`WF.order`).
A failing check returns `false` and `D` is not well formed.
-/
module

public import Vr.Spec.github_com.tangledbytes.go_vsr.examples.vsrnet.WellFormed
public import Vr.Spec.github_com.tangledbytes.go_vsr.examples.vsrnet.Deployment__Addrs
public import Vr.Spec.github_com.tangledbytes.go_vsr.examples.vsrnet.AddrOk
public import Vr.Proof.github_com.tangledbytes.go_vsr.Spec.ipv4port

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.tangledbytes.go_vsr.examples.vsrnet

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]

open vr_dist github_com.tangledbytes.go_vsr.pkg

set_option goose.wp.extras true

private theorem w64_succ (k : Nat) : W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) := by
  rw [show ((k + 1 : Nat) : Int) = (k : Int) + 1 by omega, W64, W64, W64, BitVec.ofInt_add]

private theorem set_fill {A : Type} (ls : List A) (n : Nat) (z x : A) (hk : ls.length < n) :
    (ls ++ List.replicate (n - ls.length) z).set ls.length x =
      (ls ++ [x]) ++ List.replicate (n - (ls.length + 1)) z := by
  obtain ⟨m, hm⟩ : ∃ m, n - ls.length = m + 1 := ⟨n - ls.length - 1, by omega⟩
  rw [hm, show n - (ls.length + 1) = m by omega, List.replicate_succ, List.set_append_right _ _
    (Nat.le_refl _), Nat.sub_self, List.set_cons_zero, List.append_assoc, List.singleton_append]

/-- `parsesBack(a)`: whether `a` parses back (`ipv4port.parsesBack`), and if so its parse. -/
abbrev parsesBack.spec : Prop :=
  ∀ (a : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.tangledbytes.go_vsr.examples.vsrnet }}
    (App (Val (@! github_com.tangledbytes.go_vsr.examples.vsrnet.parsesBack)) (Val #a))
  {{ (v : ipv4port.IPv4Port) (ok : Bool), RET (PairV #v #ok);
      ⌜ok = ipv4port.parsesBack a⌝ ∗ if ok then ipv4port.ipParsed v a else True }}

theorem parsesBack.wp_proof
    (wp_FromHostPort : ipv4port.IPv4Port.FromHostPort.spec_gen (GF := GF) (hG := hG))
    (wp_String : ipv4port.IPv4Port.String_ptr.spec (GF := GF) (hG := hG)) :
    parsesBack.spec (GF := GF) (hG := hG) := by
  intro a
  wp_start
  wp_auto
  wp_apply wp_FromHostPort $$ [$p] as %e ⟨%v, p, Hv⟩
  cases hf : ipv4port.fhp a with
  | none =>
    icases Hv with %he
    cases e with
    | nil => exact absurd rfl he
    | ok i => ?_
    wp_auto
    iapply HΦ
    isplitl []
    · ipureintro; simp [ipv4port.parsesBack, hf]
    · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
  | some op =>
    icases Hv with ⟨%he, #Hp⟩
    subst he
    wp_auto
    wp_apply wp_String $$ [$p] as p
    ihave #Hp' := Hp
    iunfold ipv4port.ipParsed at Hp'
    icases Hp' with ⟨%o, %pt, ⟨%hfo, %hs, -⟩, -⟩
    have hb : decide (v.str' = a) = ipv4port.parsesBack a := by
      simp [ipv4port.parsesBack, hfo, hs]
    iapply HΦ
    isplitl []
    · ipureintro; exact hb
    · rw [hb]
      cases ipv4port.parsesBack a
      · simp only [Bool.false_eq_true, ↓reduceIte]; itrivial
      · simp only [↓reduceIte]; iexact Hp

/-- What `VsrOk` checks of `D`: every go-vsr address parses back, the members increase in
`Less`. -/
def vsrOkP (D : vr_dist.Deployment) : Prop :=
  (∀ a ∈ D.vsrAddrs, ipv4port.parsesBack a = true) ∧
    D.members.Pairwise (fun a b => ipv4port.lessAddr a b = true)

/-- `VsrOk(d)`: whether `D`'s go-vsr addresses parse back and its members increase. -/
abbrev VsrOk.spec : Prop :=
  ∀ (v : github_com.tangledbytes.go_vsr.examples.vsrnet.Deployment) (D : vr_dist.Deployment),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.tangledbytes.go_vsr.examples.vsrnet ∗
      deployRepr v D }}
    (App (Val (@! github_com.tangledbytes.go_vsr.examples.vsrnet.VsrOk)) (Val #v))
  {{ (b : Bool), RET #b; ⌜b = true ↔ vsrOkP D⌝ }}

set_option maxRecDepth 20000 in
theorem VsrOk.wp_proof (wp_parsesBack : parsesBack.spec (GF := GF) (hG := hG))
    (wp_Less : ipv4port.IPv4Port.Less.spec (GF := GF) (hG := hG)) :
    VsrOk.spec (GF := GF) (hG := hG) := by
  intro v D
  wp_start as #Hd
  ihave #Hd' := Hd
  iunfold deployRepr at Hd'
  icases Hd' with ⟨#Hs, #Hc⟩
  ihave %Hls := ownSlice_len _ _ _ $$ Hs
  ihave %Hlc := ownSlice_len _ _ _ $$ Hc
  rw [List.length_map] at Hls Hlc
  wp_auto
  -- the clients' go-vsr addresses
  ihave HI : (∃ (k : Nat) (cv : github_com.tangledbytes.go_vsr.examples.vsrnet.ClientAddrs),
      "i" ∷ i_ptr ↦ W64 k ∗ "c" ∷ c_ptr ↦ cv ∗
      "%Hk" ∷ ⌜k ≤ D.clients.length ∧
        ∀ c ∈ D.clients.take k, ipv4port.parsesBack c.vsr = true⌝ : IProp GF)
    $$ [i c]
  · iexists 0, _
    iframe
    ipureintro
    exact ⟨by omega, by simp⟩
  wp_for HI
  obtain ⟨Hk1, Hok⟩ := Hk
  wp_if_destruct
  · have hk : k < D.clients.length := by word
    have hc : sint.Z (W64 (k : Int)) < sint.Z v.Clients'.len := by word
    have h0 : 0 ≤ sint.Z (W64 (k : Int)) := by word
    simp only [h0, hc, and_self, ↓reduceIte]
    have hsk : (sint.Z (W64 (k : Int))).toNat = k := by word
    obtain ⟨cc, hcc⟩ : ∃ cc, D.clients[k]? = some cc := ⟨_, List.getElem?_eq_getElem hk⟩
    wp_apply (wp_load_slice_index v.Clients' (sint.Z (W64 (k : Int))) (D.clients.map ClientAddrs.val)
      DFrac.discard cc.val h0) $$ [] as -
    · iframe #; ipureintro; rw [hsk, List.getElem?_map, hcc]; rfl
    wp_apply wp_parsesBack as %pv %ok ⟨%hok, -⟩
    cases ok
    · wp_auto
      wp_for_post
      ispecialize HΦ $$ %false
      iapply HΦ
      ipureintro
      refine ⟨fun h => (nomatch h), fun h => ?_⟩
      have := h.1 cc.vsr (List.mem_append_left _
        (List.mem_map_of_mem (List.mem_of_getElem? hcc)))
      rw [← hok] at this
      exact this
    · wp_auto
      wp_for_post
      iframe
      iexists (k + 1), _
      rw [w64_succ]
      iframe
      ipureintro
      refine ⟨hk, fun c hc => ?_⟩
      rw [List.take_add_one, hcc, Option.toList_some, List.mem_append, List.mem_singleton] at hc
      rcases hc with hc | rfl
      · exact Hok c hc
      · exact hok.symm
  have hkl : k = D.clients.length := by word
  subst hkl
  rw [List.take_length] at Hok
  wp_apply (wp_slice_make2 (V := ipv4port.IPv4Port) v.Servers'.len) as %psl ⟨Hps, -⟩
  · ipureintro; omega
  rw [← Hls.1]
  -- the servers' go-vsr addresses, parsed into `ps`
  ihave HI : (∃ (k : Nat) (ls : List ipv4port.IPv4Port),
      "i" ∷ i_ptr ↦ W64 k ∗
      "Hps" ∷ psl ↦* (ls ++ List.replicate (D.servers.length - k) (zero_val ipv4port.IPv4Port)) ∗
      "Hls" ∷ ([∗list] j ↦ w ∈ ls, ∃ a : GoString, ⌜D.members[j]? = some a⌝ ∗
        ipv4port.ipParsed w a) ∗
      "%Hk" ∷ ⌜k ≤ D.servers.length ∧ ls.length = k ∧
        ∀ a ∈ D.members.take k, ipv4port.parsesBack a = true⌝ : IProp GF)
    $$ [i Hps]
  · iexists 0, ([] : List ipv4port.IPv4Port)
    simp only [List.nil_append, Nat.sub_zero]
    iframe
    isplitl []
    · iapply (BigSepL.bigSepL_nil_intro (PROP := IProp GF) (P := iprop(True)))
      itrivial
    ipureintro
    exact ⟨by omega, rfl, by simp⟩
  wp_for HI
  obtain ⟨Hk1, Hk2, Hok2⟩ := Hk
  wp_if_destruct
  · have hk : k < D.servers.length := by word
    rw [if_pos ⟨by word, by word⟩]
    have hsk : (sint.Z (W64 (k : Int))).toNat = k := by word
    obtain ⟨sv, hsv⟩ : ∃ sv, D.servers[k]? = some sv := ⟨_, List.getElem?_eq_getElem hk⟩
    icases ownSlice_elem_acc (sint.Z (W64 (k : Int))) sv.val v.Servers' DFrac.discard
      (D.servers.map ServerAddrs.val) (by word) (by rw [hsk, List.getElem?_map, hsv]; rfl) $$ Hs
      with ⟨Hel, -⟩
    iStructNamed Hel
    wp_auto
    wp_apply wp_parsesBack as %pv %ok ⟨%hok, Hp⟩
    have hmem : sv.vsr ∈ D.members := List.mem_map_of_mem (List.mem_of_getElem? hsv)
    cases ok
    · wp_auto
      wp_for_post
      ispecialize HΦ $$ %false
      iapply HΦ
      ipureintro
      refine ⟨fun h => (nomatch h), fun h => ?_⟩
      have := h.1 sv.vsr (D.members_sub _ hmem)
      rw [← hok] at this
      exact this
    simp only [↓reduceIte]
    ihave %Hlps := ownSlice_len _ _ _ $$ Hps
    rw [List.length_append, List.length_replicate] at Hlps
    wp_auto
    rw [if_pos ⟨by word, by word⟩]
    wp_apply wp_store_slice_index $$ [$Hps] as Hps
    · ipureintro
      rw [List.length_append, List.length_replicate]
      constructor <;> word
    wp_for_post
    iframe
    iexists (k + 1), ls ++ [pv]
    rw [w64_succ, hsk, ← Hk2, set_fill _ _ _ _ (by omega)]
    iframe
    have hmk : D.members[ls.length]? = some sv.vsr := by
      rw [Hk2]; simp [Deployment.members, List.getElem?_map, hsv]
    isplitl []
    · isplitl []
      · ipureintro; rw [Nat.zero_add]; exact hmk
      · iapply (BigSepL.bigSepL_nil_intro (PROP := IProp GF) (P := iprop(True)))
        itrivial
    ipureintro
    refine ⟨by omega, by simp, fun a ha => ?_⟩
    rw [List.take_add_one, hmk, Option.toList_some, List.mem_append, List.mem_singleton, Hk2] at ha
    rcases ha with ha | rfl
    · exact Hok2 a ha
    · exact hok.symm
  have hkl : k = D.servers.length := by word
  subst hkl
  rw [Nat.sub_self, List.replicate_zero, List.append_nil]
  rw [List.take_of_length_le (by simp [Deployment.members])] at Hok2
  have hback : ∀ a ∈ D.vsrAddrs, ipv4port.parsesBack a = true := by
    intro a ha
    rcases List.mem_append.1 ha with ha | ha
    · obtain ⟨c, hc, rfl⟩ := List.mem_map.1 ha
      exact Hok c hc
    · exact Hok2 a ha
  have hlm : D.members.length = ls.length := by simp [Deployment.members, Hk2]
  ihave %Hlps := ownSlice_len _ _ _ $$ Hps
  ihave #Hls := Hls
  -- the pairs of servers
  ihave HI : (∃ (i : Nat), "i" ∷ i_ptr ↦ W64 i ∗
      "%Hi" ∷ ⌜i ≤ ls.length ∧ ∀ x y, x < i → x < y → y < ls.length →
        ipv4port.lessAddr (D.members.getD x []) (D.members.getD y []) = true⌝ : IProp GF)
    $$ [i]
  · iexists 0
    iframe
    ipureintro
    exact ⟨by omega, fun x y hx => absurd hx (by omega)⟩
  wp_for HI
  obtain ⟨Hi1, Hi2⟩ := Hi
  wp_if_destruct
  · have hi : i < ls.length := by word
    rw [w64_succ]
    ihave HJ : (∃ (j : Nat), "j" ∷ j_ptr ↦ W64 j ∗
        "%Hj" ∷ ⌜i + 1 ≤ j ∧ j ≤ ls.length ∧ ∀ y, i < y → y < j →
          ipv4port.lessAddr (D.members.getD i []) (D.members.getD y []) = true⌝ : IProp GF)
      $$ [j]
    · iexists (i + 1)
      iframe
      ipureintro
      exact ⟨Nat.le_refl _, hi, fun y h1 h2 => absurd h2 (by omega)⟩
    wp_for HJ
    obtain ⟨Hj1, Hj2, Hj3⟩ := Hj
    wp_if_destruct
    · have hj : j < ls.length := by word
      obtain ⟨wi, hwi⟩ : ∃ w, ls[i]? = some w := ⟨_, List.getElem?_eq_getElem hi⟩
      obtain ⟨wj, hwj⟩ : ∃ w, ls[j]? = some w := ⟨_, List.getElem?_eq_getElem hj⟩
      ihave Hwi := BigSepL.bigSepL_lookup hwi $$ Hls
      ihave Hwj := BigSepL.bigSepL_lookup hwj $$ Hls
      icases Hwi with ⟨%sa, %hsa, #Hwi⟩
      icases Hwj with ⟨%sb, %hsb, #Hwj⟩
      rw [if_pos ⟨by word, by word⟩]
      wp_apply (wp_load_slice_index _ _ _ _ wj (by word)) $$ [$Hps] as Hps
      · ipureintro; rw [show (sint.Z (W64 (j : Int))).toNat = j by word]; exact hwj
      rw [if_pos ⟨by word, by word⟩]
      wp_auto
      wp_method_call
      wp_call
      wp_apply (wp_load_slice_index _ _ _ _ wi (by word)) $$ [$Hps] as Hps
      · ipureintro; rw [show (sint.Z (W64 (i : Int))).toNat = i by word]; exact hwi
      wp_apply wp_Less wi wj sa sb $$ [$Hwi $Hwj]
      have hga : D.members.getD i [] = sa := by simp [List.getD_eq_getElem?_getD, hsa]
      have hgb : D.members.getD j [] = sb := by simp [List.getD_eq_getElem?_getD, hsb]
      cases hl : ipv4port.lessAddr sa sb
      · wp_auto
        wp_for_post
        wp_for_post
        ispecialize HΦ $$ %false
        iapply HΦ
        ipureintro
        refine ⟨fun h => (nomatch h), fun h => ?_⟩
        have := List.pairwise_iff_getElem.1 h.2 i j (by omega) (by omega) (by omega)
        rw [(List.getElem_eq_iff (by omega)).2 hsa, (List.getElem_eq_iff (by omega)).2 hsb, hl] at this
        exact this
      · wp_auto
        wp_for_post
        iframe
        iexists (j + 1)
        rw [w64_succ]
        iframe
        ipureintro
        refine ⟨by omega, by omega, fun y h1 h2 => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 h2 with h2 | rfl
        · exact Hj3 y h1 h2
        · rw [hga, hgb]; exact hl
    · have hjl : j = ls.length := by word
      subst hjl
      wp_for_post
      iframe
      iexists (i + 1)
      rw [w64_succ]
      iframe
      ipureintro
      refine ⟨by omega, fun x y hx hxy hy => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hx with hx | rfl
      · exact Hi2 x y hx hxy hy
      · exact Hj3 y hxy hy
  have hil : i = ls.length := by word
  subst hil
  iapply HΦ
  ipureintro
  refine ⟨fun _ => ⟨hback, ?_⟩, fun _ => rfl⟩
  refine List.pairwise_iff_getElem.2 (fun x y hx hy hxy => ?_)
  have := Hi2 x y (by omega) hxy (by omega)
  simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, List.getElem?_eq_getElem hy]
    using this

private theorem wf_false (Φ : val → IProp GF) (D : vr_dist.Deployment) (h : ¬ D.WF) :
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

private theorem wf_true (Φ : val → IProp GF) (D : vr_dist.Deployment) (h : D.WF) :
    (True -∗ Φ #(decide D.WF)) ⊢ Φ #true := by
  rw [decide_eq_true h]
  iintro H
  iapply H
  itrivial

private theorem uint_len (w : w64) (n : Nat) (h : n = sint.nat w) (h0 : 0 ≤ sint.Z w) :
    uint.Z w = n := by
  word

theorem WellFormed.wp_proof (wp_Addrs : Deployment.Addrs.spec (GF := GF) (hG := hG))
    (wp_AddrOk : AddrOk.spec (GF := GF) (hG := hG))
    (wp_FromHostPort : ipv4port.IPv4Port.FromHostPort.spec_gen (GF := GF) (hG := hG))
    (wp_Less : ipv4port.IPv4Port.Less.spec (GF := GF) (hG := hG))
    (wp_String : ipv4port.IPv4Port.String_ptr.spec (GF := GF) (hG := hG)) :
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
  have h1 : uint.Z (W64 1) = 1 := rfl
  have h8 : uint.Z (W64 8192) = 8192 := rfl
  have h255 : uint.Z (W64 255) = 255 := rfl
  wp_auto
  wp_if_destruct
  · iapply (wf_false Φ D (fun h => by
      have := h.ns_pos; simp only [Deployment.ns] at this; omega)) $$ HΦ
  have hns1 := Hif
  wp_if_destruct
  · iapply (wf_false Φ D (fun h => by
      have := h.ns_le; simp only [Deployment.ns, maxServers] at this; omega)) $$ HΦ
  have hns2 := Hif
  wp_if_destruct
  · iapply (wf_false Φ D (fun h => by
      have := h.nc_pos; simp only [Deployment.nc] at this; omega)) $$ HΦ
  have hnc1 := Hif
  wp_if_destruct
  · iapply (wf_false Φ D (fun h => by
      have := h.nc_le; simp only [Deployment.nc, maxClients] at this; omega)) $$ HΦ
  have hnc2 := Hif
  have hns : 1 ≤ D.ns ∧ D.ns ≤ maxServers ∧ 1 ≤ D.nc ∧ D.nc ≤ maxClients := by
    simp only [Deployment.ns, Deployment.nc, maxServers, maxClients]; omega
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
    wp_apply (VsrOk.wp_proof (parsesBack.wp_proof wp_FromHostPort wp_String) wp_Less v D) as %b %hb
    · iframe #
    cases b
    · iapply (wf_false Φ D (fun h => by
        have := hb.2 ⟨h.back, h.order⟩; exact Bool.false_ne_true this)) $$ HΦ
    · have hv := hb.1 rfl
      iapply (wf_true Φ D ⟨hns.1, hns.2.1, hns.2.2.1, hns.2.2.2, Hok.2.1, Hok.2.2, hv.1, hv.2⟩) $$ HΦ

end proof

end github_com.tangledbytes.go_vsr.examples.vsrnet

end Perennial
