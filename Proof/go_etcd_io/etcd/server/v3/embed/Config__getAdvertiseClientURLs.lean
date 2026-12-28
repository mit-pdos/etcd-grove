/-
Proof of `Spec/go_etcd_io/etcd/server/v3/embed/Config__getAdvertiseClientURLs.lean`: the loop, as `types.URLs.StringSlice`'s. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.embed.Config__getAdvertiseClientURLs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

-- The proof only reads the configuration, at any fraction: without the store instances the load ones are found.
attribute [-instance] go_etcd_io.etcd.server.v3.embed.Config.Config_access_store_AdvertiseClientUrls

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

theorem embed.Config.getAdvertiseClientURLs.wp_proof
    (hURLString : http.URLStringPlain_spec (GF := GF) (hG := hG)) :
    embed.Config.getAdvertiseClientURLs.spec (GF := GF) (hG := hG) := by
  intro p dq dqu c us Hplain
  wp_start as ⟨Hc, Hus⟩
  ihave %Hul := ownSlice_len _ _ _ $$ Hus
  wp_auto
  wp_apply wp_slice_make2 (V := GoString) as %out ⟨Hout, -⟩
  · ipureintro; exact Hul.2
  rename_i iu_ptr
  irename : (iu_ptr ↦ zero_val w64 : IProp GF) => Hiu
  ihave HF : (∃ (k iv : w64) (xs : List GoString),
      "i" ∷ i_ptr ↦ k ∗ "Hiu" ∷ iu_ptr ↦ iv ∗ "Hout" ∷ out ↦* xs ∗ "Hus" ∷ c.AdvertiseClientUrls' ↦*{dqu} us ∗ "Hc" ∷ p ↦{dq} c ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z c.AdvertiseClientUrls'.len ∧ xs.length = us.length ∧
        ∀ (j : Nat) (u : _root_.Perennial.net.url.URL), j < sint.nat k → us[j]? = some u →
          xs[j]? = some (embed.urlStr u)⌝ : IProp GF)
    $$ [i Hiu Hout Hus Hc]
  · iexists W64 0, _, _
    iframe
    ipureintro
    refine ⟨by decide, Hul.2, by rw [List.length_replicate, Hul.1], fun j u hj _ => ?_⟩
    exact absurd hj (by simp)
  wp_for HF
  obtain ⟨Hk1, Hk2, Hk3, Hk4⟩ := Hk
  (try simp only [if_decide_bool_eq_true, if_decide_bool_eq_false])
  wp_if_destruct
  · have Hb : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z c.AdvertiseClientUrls'.len := ⟨Hk1, Hif⟩
    simp only [Hb, _root_.and_self, ↓reduceIte]
    list_elem us (sint.nat k) as u
    wp_apply (wp_load_slice_index c.AdvertiseClientUrls' (sint.Z k) us dqu u Hk1) $$ [Hus] as Hus
    · iframe; ipureintro; exact Hu_lookup
    (try wp_auto)
    (try simp only [Hb, _root_.and_self, ↓reduceIte])
    ihave ⟨Hu, Hus⟩ := (ownSlice_elem_acc (sint.Z k) u c.AdvertiseClientUrls' dqu us Hk1 Hu_lookup) $$ Hus
    wp_apply (hURLString _ dqu u (Hplain u (List.mem_of_getElem? Hu_lookup))) $$ [Hu] as Hu
    · iexact Hu
    ihave Hus := Hus $$ Hu
    rw [show us.set (sint.nat k) u = us from by
      obtain ⟨hl, he⟩ := List.getElem?_eq_some_iff.1 Hu_lookup
      rw [← he, List.set_getElem_self]]
    (try wp_auto)
    ihave %Houtl := ownSlice_len $$ Hout
    have Hb' : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z out.len := by
      constructor
      · exact Hk1
      · have : xs.length = us.length := Hk3
        word
    simp only [Hb', _root_.and_self, ↓reduceIte]
    wp_apply wp_store_slice_index $$ [Hout] as Hout
    · iframe; ipureintro; constructor <;> word
    wp_for_post
    iframe
    iexists k + W64 1, k, _
    iframe
    ipureintro
    refine ⟨by word, by word, by simp [Hk3], fun j v hj hv => ?_⟩
    have hkn : sint.nat (k + W64 1) = sint.nat k + 1 := by unfold sint.nat; word
    rw [hkn] at hj
    rw [List.getElem?_set]
    by_cases hjk : sint.nat k = j
    · subst hjk
      rw [ite_eq_left_of_eq_true _ _ (eq_true rfl),
        ite_eq_left_of_eq_true _ _ (eq_true (by rw [Hk3]; exact (List.getElem?_eq_some_iff.1 hv).1))]
      have : v = u := by rw [hv] at Hu_lookup; exact Option.some.inj Hu_lookup
      subst this
      rfl
    · rw [ite_eq_right_of_eq_false _ _ (eq_false hjk)]
      exact Hk4 j v (by omega) hv
  · (try wp_auto)
    have hx : xs = us.map embed.urlStr := by
      apply List.ext_getElem?
      intro j
      rw [List.getElem?_map]
      rcases hu : us[j]? with _ | u
      · exact List.getElem?_eq_none (by rw [Hk3]; exact List.getElem?_eq_none_iff.1 hu)
      refine Hk4 j u ?_ hu
      have hjl : j < us.length := (List.getElem?_eq_some_iff.1 hu).1
      have := Hul.1
      unfold sint.nat at *; word
    subst hx
    iapply HΦ
    iframe

end proof

end EtcdGrove
end Perennial
