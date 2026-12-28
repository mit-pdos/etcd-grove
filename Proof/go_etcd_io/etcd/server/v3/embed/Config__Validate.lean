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

theorem embed.Config.Validate.wp_proofDisc
    (hTrim : _root_.Perennial.strings.TrimSpace.spec (GF := GF) (hG := hG))
    (P : go_etcd_io.etcd.server.v3.embed.Config → IProp GF)
    (hLogging : embed.Config.setupLogging.spec (GF := GF) (hG := hG) P)
    (hBind : embed.checkBindURLs.spec (GF := GF) (hG := hG))
    (hHost : embed.checkHostURLs.spec (GF := GF) (hG := hG))
    (hEnabled : featuregate.featureGate.Enabled.spec (GF := GF) (hG := hG))
    (hVersion : tlsutil.GetTLSVersion.spec (GF := GF) (hG := hG))
    (hWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (hString : zap.String.spec (GF := GF) (hG := hG)) :
    embed.Config.Validate.specDisc (GF := GF) (hG := hG) P := by
  intro p g dqu c lp lc lh lm ap ac K E eps hc hds hbind hhost hg hK1 hK2 himp
  wp_start as ⟨#Hv, #Hg, HP, Hc, Hlp, Hlc, Hlh, Hlm, Hap, Hac, Heps⟩
  ihave ⟨#Hmp, #Hmr⟩ := embed.varsInit_modes $$ Hv
  wp_auto
  wp_apply hLogging $$ [HP Hc] as %c' ⟨%hs, Hc, #Hlg, Hmu, #Hlgd⟩
  · iframe #; iframe
  have hc' : embed.validCfg (embed.withoutDiscovery c') := by
    have h := hs
    unfold embed.sameButLogging at h
    rw [h]
    exact { hc with }
  have edc : c'.DiscoveryCfg' = c.DiscoveryCfg' := congrArg (·.DiscoveryCfg') hs
  have hds' : embed.discoverySet c' eps := by
    have e1 : c'.InitialCluster' = c.InitialCluster' := congrArg (·.InitialCluster') hs
    unfold embed.discoverySet; rw [edc, e1]; exact hds
  have eea : embed.endpointsAt (GF := GF) c dqu eps = embed.endpointsAt c' dqu eps := by
    unfold embed.endpointsAt; rw [edc]
  rw [eea]
  ihave %hlen : ⌜sint.Z c'.DiscoveryCfg'.ConfigSpec'.Endpoints'.len = eps.length⌝ $$ [Heps]
  · unfold embed.endpointsAt
    cases eps with
    | nil => icases Heps with %h; ipureintro; rw [h]; rfl
    | cons e0 es => ihave %h := ownSlice_len _ _ _ $$ Heps; ipureintro; have := h.1; have := h.2; word
  have elp : c'.ListenPeerUrls' = c.ListenPeerUrls' := congrArg (·.ListenPeerUrls') hs
  have elc : c'.ListenClientUrls' = c.ListenClientUrls' := congrArg (·.ListenClientUrls') hs
  have elh : c'.ListenClientHttpUrls' = c.ListenClientHttpUrls' := congrArg (·.ListenClientHttpUrls') hs
  have elm : c'.ListenMetricsUrls' = c.ListenMetricsUrls' := congrArg (·.ListenMetricsUrls') hs
  have eap : c'.AdvertisePeerUrls' = c.AdvertisePeerUrls' := congrArg (·.AdvertisePeerUrls') hs
  have eac : c'.AdvertiseClientUrls' = c.AdvertiseClientUrls' := congrArg (·.AdvertiseClientUrls') hs
  rw [← elp, ← elc, ← elh, ← elm, ← eap, ← eac]
  have hg' : c'.ServerFeatureGate' = c.ServerFeatureGate' := congrArg (·.ServerFeatureGate') hs
  rw [hg] at hg'
  clear hc hg hds
  have hst : c'.ClusterState' = go!"new" ∨ c'.ClusterState' = go!"existing" := hc'.clusterState
  have hdns : c'.DNSCluster' = go!"" := hc'.noDNS
  have htick : 0 < uint.Z c'.TickMs' := hc'.tick
  have hel1 : 5 * uint.Z c'.TickMs' ≤ uint.Z c'.ElectionMs' := hc'.election.1
  have hel2 : uint.Z c'.ElectionMs' ≤ 50000 := hc'.election.2
  have hadv : c'.AdvertiseClientUrls' ≠ slice.nil := hc'.advertiseClient
  have hmode : c'.AutoCompactionMode' = go!"revision" ∨ c'.AutoCompactionMode' = go!"periodic" := hc'.compactionMode
  have htr : c'.EnableDistributedTracing' = false := hc'.noTracing
  have hch : 0 < sint.Z c'.CompactHashCheckTime' := hc'.compactHashCheck
  obtain ⟨v, w, hv, hw, hvw⟩ : ∃ v w, tlsutil.versionOf c'.TlsMinVersion' = some v ∧ tlsutil.versionOf c'.TlsMaxVersion' = some w ∧
      (w = W16 0 ∨ uint.Z v ≤ uint.Z w) := hc'.tlsVersions
  have hci : c'.CipherSuites'.len = W64 0 := hc'.noCiphers
  clear hc'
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
  rw [hdns, decide_eq_true (rfl : (go!"" : GoString) = go!"")]
  have hlen0 : sint.Z (W64 0) = 0 := rfl
  generalize hz : decide (sint.Z (W64 0) < sint.Z c'.DiscoveryCfg'.ConfigSpec'.Endpoints'.len) = z
  have hbz : (!decide (c'.InitialCluster' = go!"")) = true → z = false := by
    intro h
    rw [← hz]
    apply decide_eq_false
    rcases hds' with ⟨rfl, -⟩ | ⟨-, -, h2, -⟩
    · rw [hlen, hlen0]; simp
    · rw [h2] at h; exact absurd h (by decide)
  generalize decide (c'.InitialCluster' = go!"") = b at hbz ⊢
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
  ihave HF : (∃ (k n : w64) (e : Bool), "i" ∷ i_ptr ↦ k ∗ "v" ∷ v_ptr ↦ e ∗ "Hsl" ∷ sl ↦* [!b, false, z] ∗
      "nSet" ∷ nSet_ptr ↦ n ∗ "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ 3⌝ ∗
      "%Hn" ∷ ⌜(k = W64 0 → n = W64 0) ∧ (n = W64 0 ∨ n = W64 1 ∧ (sint.Z k < 3 → (!b) = true))⌝ : IProp GF)
    $$ [i v Hsl nSet]
  · iexists W64 0, _, _; iframe; ipureintro; exact ⟨by decide, fun _ => rfl, .inl rfl⟩
  wp_for HF
  by_cases hk3 : sint.Z k < sint.Z sl.len
  · rw [decide_eq_true hk3, if_pos rfl]
    have hb3 : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z sl.len := ⟨Hk.1, hk3⟩
    obtain ⟨x, hx⟩ : ∃ x, ([!b, false, z] : List Bool)[sint.nat k]? = some x :=
      ⟨_, List.getElem?_eq_getElem (by rw [hslen] at hk3; simp only [List.length_cons, List.length_nil]; word)⟩
    rw [hslen] at hk3
    -- the element is set only if no earlier one is
    have hx0 : x = true → n = W64 0 ∧ (sint.Z k < 2 → (!b) = true) := by
      intro h0
      subst h0
      rcases (by word : k = W64 0 ∨ k = W64 1 ∨ k = W64 2) with rfl | rfl | rfl
      · exact ⟨Hn.1 rfl, fun _ => Option.some.inj hx⟩
      · exact absurd (Option.some.inj hx) (by decide)
      · have hzt : z = true := Option.some.inj hx
        refine ⟨Hn.2.resolve_right fun h => ?_, fun h => absurd h (by decide)⟩
        have := hbz (h.2 (by decide))
        rw [hzt] at this; cases this
    rw [← hslen] at hk3
    wp_auto
    rw [ite_eq_left hb3]
    wp_apply (wp_load_slice_index sl (sint.Z k) [!b, false, z] (DFrac.own 1) x Hk.1) $$ [Hsl] as Hsl
    · iframe; ipureintro; exact hx
    wp_join iprop(∃ n' : w64, "nSet" ∷ nSet_ptr ↦ n' ∗ "%Hn'" ∷ ⌜n' = W64 0 ∨ n' = W64 1 ∧ (sint.Z k < 2 → (!b) = true)⌝ ∗ "v" ∷ v_ptr ↦ x)
      with [nSet v] as ⟨%n', nSet, %Hn', v⟩
    · iexists _; iframe; ipureintro
      exact Hn.2.imp_right fun h => ⟨h.1, fun h2 => h.2 (by omega)⟩
    · iexists _; iframe; ipureintro
      have h0 := hx0 (by first | rfl | assumption)
      exact .inr ⟨by rw [h0.1]; rfl, h0.2⟩
    wp_for_post
    iframe
    iexists k + W64 1, _, _
    iframe
    ipureintro
    rw [hslen] at hk3
    refine ⟨by constructor <;> word, fun h => absurd h (by word), Hn'.imp_right fun h => ⟨h.1, fun h2 => h.2 (by word)⟩⟩
  rw [decide_eq_false hk3, if_neg (by simp), if_neg (by simp)]
  have Hn : n = W64 0 ∨ n = W64 1 := Hn.2.imp_right (·.1)
  wp_auto
  wp_join iprop("Hc" ∷ p ↦ c' ∗ "cfg" ∷ cfg_ptr ↦ p) with [Hc cfg] as ⟨Hc, cfg⟩
  · rw [decide_eq_true (hst.resolve_left (by assumption))]
    wp_auto
    wp_join_done
  rw [decide_eq_false (show ¬ sint.Z (W64 1) < sint.Z n by rcases Hn with rfl | rfl <;> decide)]
  wp_auto
  have htz : decide (c'.DiscoveryCfg'.Token' = go!"") = !z := by
    rw [← hz]
    rcases hds' with ⟨rfl, h⟩ | ⟨h1, h2, -, -⟩
    · rw [h, decide_eq_false (show ¬ sint.Z (W64 0) < sint.Z c'.DiscoveryCfg'.ConfigSpec'.Endpoints'.len by rw [hlen, hlen0]; simp)]; rfl
    · rw [decide_eq_false h2, decide_eq_true (show sint.Z (W64 0) < sint.Z c'.DiscoveryCfg'.ConfigSpec'.Endpoints'.len by
        rw [hlen, hlen0]; have := List.length_pos_iff.2 h1; omega)]; rfl
  rw [htz, hz]
  rw [show (!decide ((! !z) = z)) = false by cases z <;> rfl]
  wp_auto
  have hblank : ∀ e ∈ eps, _root_.Perennial.strings.trimSpace e ≠ go!"" := by
    rcases hds' with ⟨rfl, -⟩ | ⟨-, -, -, h⟩
    · intro e he; cases he
    · exact h
  ihave HI : (∃ (k : w64) (e : GoString), "i" ∷ i_ptr ↦ k ∗ "ep" ∷ ep_ptr ↦ e ∗ "Heps" ∷ embed.endpointsAt c' dqu eps ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ eps.length⌝ : IProp GF) $$ [i ep Heps]
  · iexists W64 0, _; iframe; ipureintro; rw [hlen0]; omega
  wp_for HI
  by_cases hkl : sint.Z k < sint.Z c'.DiscoveryCfg'.ConfigSpec'.Endpoints'.len
  · rw [decide_eq_true hkl, if_pos rfl]
    have hkb : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z c'.DiscoveryCfg'.ConfigSpec'.Endpoints'.len := ⟨Hk.1, hkl⟩
    rw [hlen] at hkl
    have hkn : (sint.Z k).toNat < eps.length := by omega
    obtain ⟨x, hx⟩ : ∃ x, eps[(sint.Z k).toNat]? = some x := ⟨_, List.getElem?_eq_getElem hkn⟩
    have hxm : x ∈ eps := List.mem_of_getElem? hx
    ihave ⟨Hown, Hback⟩ : iprop(c'.DiscoveryCfg'.ConfigSpec'.Endpoints' ↦*{dqu} eps ∗
        (c'.DiscoveryCfg'.ConfigSpec'.Endpoints' ↦*{dqu} eps -∗ embed.endpointsAt c' dqu eps)) $$ [Heps]
    · unfold embed.endpointsAt
      cases eps with
      | nil => cases hxm
      | cons e0 es => iframe Heps; iintro H; iexact H
    wp_auto
    rw [ite_eq_left hkb]
    wp_apply (wp_load_slice_index _ (sint.Z k) eps dqu x Hk.1) $$ [Hown] as Hown
    · iframe; ipureintro; exact hx
    ihave Heps := Hback $$ Hown
    wp_apply hTrim x
    rw [decide_eq_false (hblank x hxm)]
    wp_auto
    wp_for_post
    iframe
    iexists k + W64 1, _
    iframe
    ipureintro
    have h2 : (eps.length : Int) < 2 ^ 63 := by rw [← hlen]; word
    constructor <;> word
  rw [decide_eq_false hkl, if_neg (by simp), if_neg (by simp)]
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

theorem embed.Config.Validate.wp_proof
    (hTrim : _root_.Perennial.strings.TrimSpace.spec (GF := GF) (hG := hG))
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
  iintro %Φ ⟨#H1, #H2, #H3, #H4, #H5, #Hv, #Hg, HP, Hc, Hlp, Hlc, Hlh, Hlm, Hap, Hac⟩ HΦ
  ihave #Hstr : isPkgInit (PROP := IProp GF) pkg_id.strings $$ []
  · iPkgInit
  iapply (embed.Config.Validate.wp_proofDisc hTrim P hLogging hBind hHost hEnabled hVersion hWarn hString
    p g dqu c lp lc lh lm ap ac K E [] hc.without (.inl ⟨rfl, hc.noDiscoveryToken⟩) hbind hhost hg hK1 hK2 himp)
    $$ [HP Hc Hlp Hlc Hlh Hlm Hap Hac]
  · iframe H1 Hstr H2 H3 H4 H5 Hv Hg HP Hc Hlp Hlc Hlh Hlm Hap Hac
    unfold embed.endpointsAt
    ipureintro; exact hc.noEndpoints
  inext
  iintro %c' ⟨%hs, Hc, Hlg, Hmu, Hl, Hlp, Hlc, Hlh, Hlm, Hap, Hac, -⟩
  iapply HΦ
  iframe Hc Hlg Hmu Hl Hlp Hlc Hlh Hlm Hap Hac
  ipureintro; exact hs

end proof

end EtcdGrove
end Perennial
