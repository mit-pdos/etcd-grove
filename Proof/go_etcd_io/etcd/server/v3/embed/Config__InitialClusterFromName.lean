/-
Proof of `Spec/go_etcd_io/etcd/server/v3/embed/Config__InitialClusterFromName.lean`: `ret` is a comma before each entry so far; the first comma is cut at the end. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.embed.Config__InitialClusterFromName

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

-- The proof only reads the configuration, at any fraction: without the store instances the load ones are found.
attribute [-instance] go_etcd_io.etcd.server.v3.embed.Config.Config_access_store_AdvertisePeerUrls

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

/-- The text of the loop: a comma before each entry. -/
theorem embed.commaEntries (e : GoString × GoString) (es : List (GoString × GoString)) :
    (e :: es).flatMap (fun e => W8 44 :: types.entryStr e) = W8 44 :: types.clusterStr (e :: es) := by
  induction es generalizing e with
  | nil => simp [types.clusterStr_single]
  | cons f es ih => rw [List.flatMap_cons, ih f, types.clusterStr_cons]; rfl

theorem embed.Config.InitialClusterFromName.wp_proof
    (hURLString : http.URLStringAny_spec (GF := GF) (hG := hG)) :
    embed.Config.InitialClusterFromName.spec (GF := GF) (hG := hG) := by
  intro p dq dqu c us name Hplain
  wp_start as ⟨Hc, Hus⟩
  ihave %Hul := ownSlice_len _ _ _ $$ Hus
  wp_auto
  by_cases h0 : c.AdvertisePeerUrls'.len = W64 0
  · rw [decide_eq_true h0]
    wp_auto
    have hn : us = [] := List.eq_nil_of_length_eq_zero (by rw [Hul.1, h0]; rfl)
    subst hn
    rw [List.map_nil, types.clusterStr_nil]
    iapply HΦ
    iframe
  rw [decide_eq_false h0]
  wp_auto
  wp_join iprop("n" ∷ n_ptr ↦ (if name = go!"" then go!"default" else name)) with [n] as n
  · unfold go_etcd_io.etcd.server.v3.embed.DefaultName
    wp_auto
    wp_join_done
  · rw [if_neg Hif]; iframe
  generalize (if name = go!"" then go!"default" else name) = nm
  rename_i iu_ptr
  irename : (iu_ptr ↦ zero_val w64 : IProp GF) => Hiu
  ihave HF : (∃ (k iv : w64),
      "i" ∷ i_ptr ↦ k ∗ "Hiu" ∷ iu_ptr ↦ iv ∗ "Hus" ∷ c.AdvertisePeerUrls' ↦*{dqu} us ∗ "Hc" ∷ p ↦{dq} c ∗
      "ret" ∷ ret_ptr ↦ (((us.take (sint.nat k)).map fun u => (nm, embed.urlStr u)).flatMap
        fun e => W8 44 :: types.entryStr e) ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z c.AdvertisePeerUrls'.len⌝ : IProp GF)
    $$ [i Hiu Hus Hc ret]
  · iexists W64 0, _
    iframe
    ipureintro
    exact ⟨by decide, Hul.2⟩
  wp_for HF
  obtain ⟨Hk1, Hk2⟩ := Hk
  (try simp only [if_decide_bool_eq_true, if_decide_bool_eq_false])
  wp_if_destruct
  · have Hb : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z c.AdvertisePeerUrls'.len := ⟨Hk1, Hif⟩
    simp only [Hb, _root_.and_self, ↓reduceIte]
    list_elem us (sint.nat k) as u
    wp_apply (wp_load_slice_index c.AdvertisePeerUrls' (sint.Z k) us dqu u Hk1) $$ [Hus] as Hus
    · iframe; ipureintro; exact Hu_lookup
    (try wp_auto)
    (try simp only [Hb, _root_.and_self, ↓reduceIte])
    ihave ⟨Hu, Hus⟩ := (ownSlice_elem_acc (sint.Z k) u c.AdvertisePeerUrls' dqu us Hk1 Hu_lookup) $$ Hus
    wp_apply (hURLString _ dqu u) $$ [Hu] as %s ⟨Hu, %Hs⟩
    · iexact Hu
    ihave Hus := Hus $$ Hu
    rw [show us.set (sint.nat k) u = us from by
      obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.1 Hu_lookup
      rw [← he, List.set_getElem_self], Hs (Hplain u (List.mem_of_getElem? Hu_lookup))]
    (try wp_auto)
    wp_for_post
    iframe
    iexists k + W64 1, k
    iframe
    have hkn : sint.nat (k + W64 1) = sint.nat k + 1 := by unfold sint.nat; word
    rw [hkn, List.take_add_one, Hu_lookup]
    simp only [Option.toList_some, List.map_append, List.map_cons, List.map_nil, List.flatMap_append,
      List.flatMap_cons, List.flatMap_nil, List.append_nil, types.entryStr, embed.urlStr, List.append_assoc,
      List.cons_append, List.nil_append]
    iframe
    ipureintro
    constructor <;> word
  · obtain ⟨u, us', rfl⟩ : ∃ u us', us = u :: us' := by
      cases us with
      | nil => exact absurd (show c.AdvertisePeerUrls'.len = W64 0 by simp only [List.length_nil] at Hul; word) h0
      | cons u us' => exact ⟨_, _, rfl⟩
    rw [List.take_of_length_le (by rw [Hul.1]; unfold sint.nat; word), List.map_cons, embed.commaEntries]
    wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %hb
    generalize types.clusterStr ((nm, embed.urlStr u) :: us'.map fun u => (nm, embed.urlStr u)) = T at hb ⊢
    simp only [List.length_cons] at hb ⊢
    rw [ite_eq_left (by word)]
    have ht : ((W8 44 :: T).drop 1).take (sint.nat (W64 ((T.length + 1 : Nat) : Int)) - 1) = T := by
      rw [show sint.nat (W64 ((T.length + 1 : Nat) : Int)) = T.length + 1 by word]
      simp
    rw [ht]
    wp_auto
    iapply HΦ
    iframe

end proof

end EtcdGrove
end Perennial
