/-
Proof of `Spec/go_etcd_io/etcd/server/v3/embed/Config__Validate.lean`: the tests in order, over the callees' specs. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.embed.Config__Validate
public import Spec.go_etcd_io.etcd.server.v3.embed.checkBindURLs
public import Spec.go_etcd_io.etcd.server.v3.embed.checkHostURLs
public import Spec.go_uber_org.zap.Logger__Warn
public import Spec.go_uber_org.zap.String
@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

theorem embed.Config.Validate.wp_proof
    (P : go_etcd_io.etcd.server.v3.embed.Config → IProp GF)
    (hLogging : embed.Config.setupLogging.spec (GF := GF) (hG := hG) P)
    (hBind : embed.checkBindURLs.spec (GF := GF) (hG := hG))
    (hHost : embed.checkHostURLs.spec (GF := GF) (hG := hG))
    (hEnabled : featuregate.featureGate.Enabled.spec (GF := GF) (hG := hG))
    (hVersion : tlsutil.GetTLSVersion.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (hString : zap.String.spec (GF := GF) (hG := hG)) :
    embed.Config.Validate.spec (GF := GF) (hG := hG) P := by
  intro p g dqu c lp lc lh lm ap ac K E hc hbind hhost hg hK1 hK2 himp
  wp_start as ⟨#Hv, #Hg, HP, Hc, Hlp, Hlc, Hlh, Hlm, Hap, Hac⟩
  ihave ⟨#Hmp, #Hmr⟩ := embed.varsInit_modes $$ Hv
  wp_auto
  wp_apply hLogging $$ [HP Hc] as %c' ⟨%hs, Hc, #Hlg, Hmu, #Hlgd⟩
  · iframe #; iframe
  have hc' := embed.validCfg_same hs hc
  have elp : c'.ListenPeerUrls' = c.ListenPeerUrls' := congrArg (·.ListenPeerUrls') hs
  have elc : c'.ListenClientUrls' = c.ListenClientUrls' := congrArg (·.ListenClientUrls') hs
  have elh : c'.ListenClientHttpUrls' = c.ListenClientHttpUrls' := congrArg (·.ListenClientHttpUrls') hs
  have elm : c'.ListenMetricsUrls' = c.ListenMetricsUrls' := congrArg (·.ListenMetricsUrls') hs
  have eap : c'.AdvertisePeerUrls' = c.AdvertisePeerUrls' := congrArg (·.AdvertisePeerUrls') hs
  have eac : c'.AdvertiseClientUrls' = c.AdvertiseClientUrls' := congrArg (·.AdvertiseClientUrls') hs
  rw [← elp, ← elc, ← elh, ← elm, ← eap, ← eac]
  have hg' : c'.ServerFeatureGate' = c.ServerFeatureGate' := congrArg (·.ServerFeatureGate') hs
  rw [hg] at hg'
  clear hc hg
  obtain ⟨hst, hdns, heps, htok, htick, ⟨hel1, hel2⟩, hadv, hmode, htr, hch, ⟨v, w, hv, hw, hvw⟩, hci⟩ := hc'
  wp_apply hBind _ dqu lp (fun u hu => hbind u (by simp [hu])) $$ [Hlp] as Hlp
  · iframe #; iframe
  wp_apply hBind _ dqu lc (fun u hu => hbind u (by simp [hu])) $$ [Hlc] as Hlc
  · iframe #; iframe
  wp_apply hBind _ dqu lh (fun u hu => hbind u (by simp [hu])) $$ [Hlh] as Hlh
  · iframe #; iframe
  wp_join iprop("Hc" ∷ p ↦ c' ∗ "cfg" ∷ cfg_ptr ↦ p) with [Hc cfg] as ⟨Hc, cfg⟩
  · wp_apply hWarn $$ []
    · iframe #
    wp_join_done
  wp_apply hBind _ dqu lm (fun u hu => hbind u (by simp [hu])) $$ [Hlm] as Hlm
  · iframe #; iframe
  wp_apply hHost _ dqu ap (fun u hu => hhost u (by simp [hu])) $$ [Hap] as Hap
  · iframe #; iframe
  wp_apply hHost _ dqu ac (fun u hu => hhost u (by simp [hu])) $$ [Hac] as Hac
  · iframe #; iframe
  -- at most one bootstrap method
  rw [hdns, heps, decide_eq_true (rfl : (go!"" : GoString) = go!""), decide_eq_false (by decide : ¬ sint.Z (W64 0) < sint.Z (W64 0))]
  generalize decide (c'.InitialCluster' = go!"") = b
  wp_apply wp_slice_literal
  isplitr
  · ipureintro; rfl
  iintro %l ⟨Hsl, -⟩
  have l3 : ∀ x y z, go.arrayLiteralSize [.KeyedElement none x, .KeyedElement none y, .KeyedElement none z] = 3 :=
    fun _ _ _ => rfl
  simp only [l3, Bool.not_true]
  generalize hsl : slice.mk l (W64 3) (W64 3) = sl
  have hslen : sl.len = W64 3 := by rw [← hsl]
  wp_auto
  ihave HF : (∃ (k n : w64) (e : Bool), "i" ∷ i_ptr ↦ k ∗ "v" ∷ v_ptr ↦ e ∗ "Hsl" ∷ sl ↦* [!b, false, false] ∗
      "nSet" ∷ nSet_ptr ↦ n ∗ "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ 3⌝ ∗
      "%Hn" ∷ ⌜(k = W64 0 → n = W64 0) ∧ (n = W64 0 ∨ n = W64 1)⌝ : IProp GF)
    $$ [i v Hsl nSet]
  · iexists W64 0, _, _; iframe; ipureintro; decide
  wp_for HF
  by_cases hk3 : sint.Z k < sint.Z sl.len
  · rw [decide_eq_true hk3, if_pos rfl]
    have hb3 : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z sl.len := ⟨Hk.1, hk3⟩
    obtain ⟨x, hx⟩ : ∃ x, ([!b, false, false] : List Bool)[sint.nat k]? = some x :=
      ⟨_, List.getElem?_eq_getElem (by rw [hslen] at hk3; simp only [List.length_cons, List.length_nil]; word)⟩
    have hx0 : k ≠ W64 0 → x = false := by
      intro h0
      rw [hslen] at hk3
      rcases (by word : k = W64 1 ∨ k = W64 2) with rfl | rfl
      · exact (Option.some.inj hx).symm
      · exact (Option.some.inj hx).symm
    wp_auto
    rw [ite_eq_left hb3]
    wp_apply (wp_load_slice_index sl (sint.Z k) [!b, false, false] (DFrac.own 1) x Hk.1) $$ [Hsl] as Hsl
    · iframe; ipureintro; exact hx
    wp_join iprop(∃ n' : w64, "nSet" ∷ nSet_ptr ↦ n' ∗ "%Hn'" ∷ ⌜n' = W64 0 ∨ n' = W64 1⌝ ∗ "v" ∷ v_ptr ↦ x)
      with [nSet v] as ⟨%n', nSet, %Hn', v⟩
    · iexists _; iframe; ipureintro; exact Hn.2
    · iexists _; iframe; ipureintro
      by_cases h0 : k = W64 0
      · exact .inr (by rw [Hn.1 h0]; rfl)
      · exact absurd (hx0 h0) (by decide)
    wp_for_post
    iframe
    iexists k + W64 1, _, _
    iframe
    ipureintro
    rw [hslen] at hk3
    refine ⟨by constructor <;> word, fun h => absurd h (by word), Hn'⟩
  rw [decide_eq_false hk3, if_neg (by simp), if_neg (by simp)]
  have Hn := Hn.2
  wp_auto
  wp_join iprop("Hc" ∷ p ↦ c' ∗ "cfg" ∷ cfg_ptr ↦ p) with [Hc cfg] as ⟨Hc, cfg⟩
  · rw [decide_eq_true (hst.resolve_left (by assumption))]
    wp_auto
    wp_join_done
  rw [decide_eq_false (show ¬ sint.Z (W64 1) < sint.Z n by rcases Hn with rfl | rfl <;> decide)]
  wp_auto
  rw [htok, heps, decide_eq_true (rfl : (go!"" : GoString) = go!""), decide_eq_false (by decide : ¬ sint.Z (W64 0) < sint.Z (W64 0))]
  wp_auto
  ihave HI : ("i" ∷ i_ptr ↦ W64 0 : IProp GF) $$ [i]
  · iframe
  wp_for HI
  rw [heps, decide_eq_false (by decide : ¬ sint.Z (W64 0) < sint.Z (W64 0)), if_neg (by simp), if_neg (by simp)]
  wp_auto
  -- the ticks
  rw [decide_eq_false (show ¬ c'.TickMs' = W64 0 by intro h; rw [h] at htick; exact absurd htick (by decide))]
  wp_auto
  rw [decide_eq_false (show ¬ c'.ElectionMs' = W64 0 by
    intro h; rw [h] at hel1; have : uint.Z (W64 0) = 0 := rfl; omega)]
  wp_auto
  wp_if_destruct
  · exfalso; word
  wp_if_destruct
  · exfalso; word
  wp_join iprop("Hc" ∷ p ↦ c' ∗ "cfg" ∷ cfg_ptr ↦ p) with [Hc cfg] as ⟨Hc, cfg⟩
  · rw [decide_eq_false hadv]
    wp_auto
    wp_join_done
  wp_join iprop("Hc" ∷ p ↦ c' ∗ "cfg" ∷ cfg_ptr ↦ p) with [Hc cfg] as ⟨Hc, cfg⟩
  · rw [decide_eq_true (hmode.resolve_right (by assumption))]
    wp_auto
    wp_join_done
  rw [htr]
  wp_auto
  -- the lease checkpoints' features
  generalize hA : featuregate.gateValue K E go!"LeaseCheckpointPersist" = a at himp
  generalize hB : featuregate.gateValue K E go!"LeaseCheckpoint" = b' at himp
  rw [hg']
  wp_apply hEnabled g K E _ (.inr hK1) $$ []
  · iframe #
  rw [hA]
  generalize (!a) = na
  wp_join iprop("Hc" ∷ p ↦ c' ∗ "cfg" ∷ cfg_ptr ↦ p) with [Hc cfg] as ⟨Hc, cfg⟩
  · rw [hg']
    wp_apply hEnabled g K E _ (.inr hK2) $$ []
    · iframe #
    rw [hB]
    cases b'
    · wp_auto
      wp_join_done
    · wp_auto
      wp_apply hWarn $$ []
      · iframe #
      wp_join_done
  rw [hg']
  wp_apply hEnabled g K E _ (.inr hK1) $$ []
  · iframe #
  rw [hA]
  wp_join iprop("Hc" ∷ p ↦ c' ∗ "cfg" ∷ cfg_ptr ↦ p) with [Hc cfg] as ⟨Hc, cfg⟩
  · rw [hg']
    wp_apply hEnabled g K E _ (.inr hK2) $$ []
    · iframe #
    rw [hB, himp rfl]
    wp_auto
    wp_join_done
  rw [decide_eq_false (show ¬ sint.Z c'.CompactHashCheckTime' ≤ sint.Z (W64 0) by have : sint.Z (W64 0) = 0 := rfl; omega)]
  wp_auto
  wp_join iprop("Hc" ∷ p ↦ c' ∗ "cfg" ∷ cfg_ptr ↦ p) with [Hc cfg] as ⟨Hc, cfg⟩
  · wp_apply hString $$ [] as %f -
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %l2 ⟨-, -⟩
    wp_auto
    wp_apply hWarn $$ []
    · iframe #
    wp_join_done
  -- the TLS versions
  wp_apply hVersion _ $$ [] as %n1 %e1 %h1
  rw [hv] at h1
  obtain ⟨rfl, rfl⟩ := h1
  wp_auto
  wp_apply hVersion _ $$ [] as %n2 %e2 %h2
  rw [hw] at h2
  obtain ⟨rfl, rfl⟩ := h2
  wp_auto
  wp_join iprop("Hc" ∷ p ↦ c' ∗ "cfg" ∷ cfg_ptr ↦ p ∗ "minVersion" ∷ minVersion_ptr ↦ n1)
    with [Hc cfg minVersion maxVersion] as ⟨Hc, cfg, minVersion⟩
  · rw [decide_eq_false (show ¬ uint.Z n2 < uint.Z n1 by
      rcases hvw with h | h
      · exact absurd h (by assumption)
      · omega)]
    wp_auto
    wp_join_done
  wp_join iprop("Hc" ∷ p ↦ c' ∗ "cfg" ∷ cfg_ptr ↦ p) with [Hc cfg minVersion] as ⟨Hc, cfg⟩
  · rw [hci, decide_eq_false (by decide : ¬ sint.Z (W64 0) < sint.Z (W64 0))]
    wp_auto
    wp_join_done
  iapply HΦ
  iframe
  iframe #
  ipureintro
  exact hs

end proof

end EtcdGrove
end Perennial
