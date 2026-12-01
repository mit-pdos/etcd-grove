/- Lean-first (no Rocq counterpart).

`swiftnet.host`'s proof: `strings.Split(addr, ":")`, then its field 0 (the split has one at
least, `strings.split_ne_nil`).
-/
module

public import SwiftPaxos.Spec.github_com.imdea_software.swiftpaxos.examples.swiftnet.host

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.imdea_software.swiftpaxos.examples.swiftnet

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : Assumptions]

open swiftpaxos_dist

set_option goose.wp.extras true

theorem host.wp_proof : host.spec (GF := GF) (hG := hG) := by
  intro a
  wp_start
  wp_auto
  wp_apply strings.wp_Split a go!":" (by decide) as %sl ⟨Hsl, -⟩
  ihave %Hlen := ownSlice_len $$ Hsl
  obtain ⟨h, t, hs⟩ : ∃ h t, strings.split a go!":" = h :: t := by
    cases hc : strings.split a go!":" with
    | nil => exact absurd hc (strings.split_ne_nil _ _)
    | cons h t => exact ⟨h, t, rfl⟩
  rw [hs] at Hlen
  have hb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sl.len := by
    obtain ⟨h1, h2⟩ := Hlen
    simp only [List.length_cons] at h1
    constructor <;> word
  simp only [hb, and_self, ↓reduceIte]
  wp_apply wp_load_slice_index sl (sint.Z (W64 0)) (strings.split a go!":") _ h hb.1 $$ [Hsl] as Hsl
  · iframe Hsl
    ipureintro
    rw [hs]; rfl
  have hh : hostOf a = h := by unfold hostOf; rw [hs]; rfl
  rw [hh]
  iapply HΦ $$ %trivial

end proof

end github_com.imdea_software.swiftpaxos.examples.swiftnet

end Perennial
