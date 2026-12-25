/-
Proof of `Spec/go_etcd_io/etcd/server/v3/embed/Config__setupLogging.lean` for a deployment's logging (`embed.defaultLogging`): the
one output `default`, the configuration built, its logger set by the builder made here, and the two TLS callbacks stored
(function literals, not called). `logger' = lg` is a `zapLoggerOk` logger. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.embed.Config__setupLogging
public import Spec.go_etcd_io.etcd.server.v3.embed.NewZapLoggerBuilder
public import Spec.go_etcd_io.etcd.client.pkg.v3.logutil.MergeOutputPaths
public import Spec.go_etcd_io.etcd.client.pkg.v3.logutil.ConvertToZapLevel
public import Spec.go_etcd_io.etcd.client.pkg.v3.logutil.ConvertToZapFormat
public import Spec.go_uber_org.zap.Config__Build
public import Proof.go_etcd_io.etcd.client.pkg.v3.logutil.Init
public import Perennial.Spec.sync.atomic.Int32__Store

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

theorem embed.Config.setupLogging.wp_proof (wp_Merge : logutil.MergeOutputPaths.spec (GF := GF) (hG := hG))
    (wp_Level : logutil.ConvertToZapLevel.spec (GF := GF) (hG := hG))
    (wp_Format : logutil.ConvertToZapFormat.spec (GF := GF) (hG := hG))
    (wp_Store : _root_.Perennial.sync.atomic.Int32.Store.spec (GF := GF) (hG := hG))
    (wp_Build : zap.Config.Build.spec (GF := GF) (hG := hG))
    (wp_Builder : embed.NewZapLoggerBuilder.spec (GF := GF) (hG := hG)) :
    embed.Config.setupLogging.spec (GF := GF) (hG := hG) embed.defaultLogging := by
  intro p c
  wp_start as ⟨HP, Hc⟩
  ihave #Hlu : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.logutil $$ []
  · iframe #
  iunfold embed.defaultLogging at HP
  icases HP with ⟨%hc, ⟨%dqo, Hout⟩, Hmu, Hbld⟩
  obtain ⟨h1, h2, h3, h4⟩ := hc
  iapply fupd_wp
  ihave Hmu : (|={⊤}=> embed.ownLoggerMu c.loggerMu') $$ [Hmu]
  · icases Hmu with (Hmu | Hmu)
    · iapply embed.ownLoggerMu_init $$ Hmu
    · imodintro; iexact Hmu
  imod Hmu with Hmu
  imodintro
  ihave #Hv := go_etcd_io.etcd.client.pkg.v3.logutil.logutilInit_of_isPkgInit $$ Hlu
  iunfold go_etcd_io.etcd.client.pkg.v3.logutil.logutilInit at Hv
  icases Hv with ⟨⟨%z0, #Hz0⟩, -⟩
  ihave %Hol := ownSlice_len _ _ _ $$ Hout
  have hol : c.LogOutputs'.len = W64 1 := by have := Hol.1; simp only [List.length_singleton] at this; word
  wp_auto
  rw [h1]
  wp_auto
  rw [hol]
  simp only [show decide (W64 1 = W64 0) = false from by decide]
  wp_auto
  rw [hol]
  simp only [show decide (sint.Z (W64 1) < sint.Z (W64 1)) = false from by decide]
  wp_auto
  rw [h4]
  wp_auto
  wp_apply wp_slice_make2 (V := GoString) as %o1 ⟨Ho1, Hcap1⟩
  · ipureintro; decide
  wp_apply wp_slice_make2 (V := GoString) as %o2 ⟨Ho2, Hcap2⟩
  · ipureintro; decide
  ihave IH : iprop(∃ (k : w64) (w : GoString) (op ep : GoSlice) (os : List GoString),
      "i" ∷ i_ptr ↦ k ∗ "v" ∷ v_ptr ↦ w ∗ "outputPaths" ∷ outputPaths_ptr ↦ op ∗ "errOutputPaths" ∷ errOutputPaths_ptr ↦ ep ∗
      "Ho1" ∷ op ↦* os ∗ "Hcap1" ∷ ownSliceCap GoString op (DFrac.own 1) ∗
      "Ho2" ∷ ep ↦* os ∗ "Hcap2" ∷ ownSliceCap GoString ep (DFrac.own 1) ∗
      "%Hk" ∷ ⌜k = W64 0 ∨ k = W64 1⌝) $$ [i v outputPaths errOutputPaths Ho1 Hcap1 Ho2 Hcap2]
  · iexists _, _, _, _, _
    iframe
    ipureintro; exact .inl rfl
  wp_for IH
  rw [hol]
  wp_if_destruct
  · have hk0 : k = W64 0 := by
      rcases Hk with rfl | rfl
      · rfl
      · exact absurd Hif (by decide)
    subst hk0
    simp only [hol, show (0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z (W64 1)) = True from by decide, ↓reduceIte]
    wp_apply (wp_load_slice_index c.LogOutputs' (sint.Z (W64 0)) [go!"default"] dqo go!"default" (by decide)) $$ [Hout] as Hout
    · iframe; ipureintro; rfl
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %l1 ⟨Hl1, -⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Ho1 $Hcap1 $Hl1] as %op' ⟨Ho1, Hcap1, -⟩
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %l2 ⟨Hl2, -⟩
    wp_auto
    wp_apply wp_slice_append $$ [$Ho2 $Hcap2 $Hl2] as %ep' ⟨Ho2, Hcap2, -⟩
    wp_for_post
    iframe
    iexists _, _, op', ep', _
    iframe
    ipureintro
    exact .inr (by decide)
  · wp_apply wp_Merge _ (DFrac.own 1) (DFrac.own 1) os os $$ [Ho1 Ho2] as %so %se %yo %ye -
    · iframe Ho1 Ho2
    rw [h2]
    wp_apply wp_Level go!"error" (W8 2) (by simp [logutil.levelNames])
    wp_apply (logutil_wp_NewAtomicLevelAt wp_Store (W8 2)) $$ [] as %al -
    rw [h3]
    wp_apply wp_Format as %enc %err Hf
    icases Hf with ⟨%henc, %herr⟩
    subst henc herr
    wp_auto
    icases embed.ownLoggerMu_guard $$ Hmu with ⟨Hmu, #Hg⟩
    imod ownSlice_persist _ _ _ $$ Hout with #Hout
    by_cases h5 : c.ZapLoggerBuilder' = func.nil
    · rw [h5]
      simp only [_root_.decide_true]
      wp_auto
      wp_apply wp_Build _ slice.nil as %lg #Hlg
      wp_apply wp_Builder lg as %b #Hb
      ihave #Hb' := Hb
      iunfold embed.setsLogger at Hb'
      wp_apply Hb' $$ [Hc] as Hc
      · iframe Hc
        iexact Hg
      iapply HΦ
      unfold embed.isLogged
      iframe Hc Hlg Hmu Hb Hout
      ipureintro
      exact ⟨rfl, h1, h2, h3, h4⟩
    · icases Hbld with (%h | ⟨%lg, #Hb, #Hlg⟩)
      · exact absurd h h5
      simp only [h5, _root_.decide_false]
      wp_auto
      ihave #Hb' := Hb
      iunfold embed.setsLogger at Hb'
      wp_apply Hb' $$ [Hc] as Hc
      · iframe Hc
        iexact Hg
      iapply HΦ
      unfold embed.isLogged
      iframe Hc Hlg Hmu Hb Hout
      ipureintro
      exact ⟨rfl, h1, h2, h3, h4⟩

end proof

end EtcdGrove
end Perennial
