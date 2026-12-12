/- Lean-first (no Rocq counterpart).

The proof of `decoder.getVnode.spec`, over its callees' specs.
-/
module

public import Chord.Spec.github_com.armon.go_chord.decoder__getVnode

public import Chord.Spec.github_com.armon.go_chord.decoder__getBool
public import Chord.Spec.github_com.armon.go_chord.decoder__getBytes
public import Chord.Spec.github_com.armon.go_chord.decoder__getString

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProofMode Net

namespace github_com.armon.go_chord

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : NetProtoGS]

theorem decoder.getVnode.wp_proof (wp_getBool : decoder.getBool.spec (GF := GF) (hG := hG))
    (wp_getBytes : decoder.getBytes.spec (GF := GF) (hG := hG))
    (wp_getString : decoder.getString.spec (GF := GF) (hG := hG)) :
    decoder.getVnode.spec (GF := GF) (hG := hG) := by
  intro d o rest ho
  wp_start as Hd
  cases o with
  | none =>
    rw [show encVnode none = u64Le (if false = true then W64 1 else W64 0) from rfl]
    wp_auto
    wp_apply wp_getBool d false rest $$ [Hd] as Hd
    · iframe Hd
    iapply HΦ
    iframe Hd
    iunfold vnodeIs; ipureintro; rfl
  | some v =>
    simp only [encVnode, lp, List.length_append, u64Le_length] at ho
    simp only [encVnode, List.append_assoc]
    rw [show u64Le (W64 1) = u64Le (if true = true then W64 1 else W64 0) from rfl]
    wp_auto
    wp_apply wp_getBool d true _ $$ [Hd] as Hd
    · iframe Hd
    wp_apply wp_getBytes d v.id _ (by omega) $$ [Hd] as %ids ⟨Hd, Hids⟩
    · iframe Hd
    wp_apply wp_getString d v.host rest (by omega) $$ [Hd] as Hd
    · iframe Hd
    ipersist Hids
    iunfold decAt at Hd
    icases Hd with ⟨%sl, Hb, #Hsl, Hok⟩
    iapply wp_fupd
    wp_auto
    ihave %Hnn := typedPointsto_not_null _ _ _ $$ [«$r0»]
    · iexact «$r0»
    ipersist «$r0»
    imodintro
    iapply HΦ
    isplitl [Hb Hok]
    · iunfold decAt; iexists sl; iframe Hb Hsl Hok
    iunfold vnodeIs
    iexists _
    iframe «$r0» Hids
    ipureintro; exact ⟨Hnn, rfl⟩


end proof

end github_com.armon.go_chord

end Perennial
