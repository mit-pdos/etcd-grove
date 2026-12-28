/-
Proof of `Spec/go_etcd_io/etcd/server/v3/embed/Config__defaultClientHost.lean`: the length, then the first URL's string. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.embed.Config__defaultClientHost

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

theorem embed.Config.defaultClientHost.wp_proof
    (hURLString : http.URLStringAny_spec (GF := GF) (hG := hG)) :
    embed.Config.defaultClientHost.spec (GF := GF) (hG := hG) := by
  intro p dq dqu c us Hplain
  wp_start as ⟨#Hv, Hc, Hus⟩
  ihave %Hul := ownSlice_len _ _ _ $$ Hus
  unfold embed.varsInit
  icases Hv with ⟨#Hmp, #Hmr, #Hdp, #Hdc, -⟩
  wp_auto
  by_cases h1 : c.AdvertiseClientUrls'.len = W64 1
  · rw [decide_eq_true h1]
    wp_auto
    obtain ⟨u, rfl⟩ : ∃ u, us = [u] := List.length_eq_one_iff.1 (by rw [Hul.1, h1]; rfl)
    rw [if_pos (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z c.AdvertiseClientUrls'.len by rw [h1]; decide)]
    ihave ⟨Hu, Hus⟩ := (ownSlice_elem_acc (sint.Z (W64 0)) u c.AdvertiseClientUrls' dqu [u] (by decide) (by rfl)) $$ Hus
    wp_apply (hURLString _ dqu u) $$ [Hu] as %s ⟨Hu, %Hs⟩
    · iexact Hu
    ihave Hus := Hus $$ Hu
    rw [show [u].set (sint.nat (W64 0)) u = [u] from rfl, Hs (Hplain u (by simp))]
    have he : (List.map embed.urlStr [u] = [go!"http://localhost:2379"]) = (go!"http://" ++ u.Host' = go!"http://localhost:2379") := by
      simp [embed.urlStr]
    simp only [he]
    iapply HΦ
    iframe
  · rw [decide_eq_false h1]
    wp_auto
    rw [decide_eq_false (by
      intro h
      apply h1
      have := congrArg List.length h
      simp only [List.length_map, List.length_cons, List.length_nil] at this
      word)]
    iapply HΦ
    iframe

end proof

end EtcdGrove
end Perennial
