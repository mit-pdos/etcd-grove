/- Lean-first (no Rocq counterpart).

`localVnode.genId`'s spec: the vnode's id becomes `chordId` of the ring's host name and `idx`
(SHA-1 of the host name and `idx` in big-endian), in a new slice.
-/
module

public import Chord.Proof.github_com.armon.go_chord.Api
public import Perennial.TrustedCode.crypto.fips140

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Net

namespace github_com.armon.go_chord

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : NetProtoGS]

local notation "pkg" => pkg_id.github_com.armon.go_chord

/-- See the file header. -/
abbrev localVnode.genId.spec : Prop :=
  ∀ (lv r cfg : Loc) (cv : github_com.armon.go_chord.Config) (idx : w16) (s0 : GoSlice),
  crypto.fips140.GodebugFips140Off → cfgOk cv →
  {{ isPkgInit (PROP := IProp GF) pkg ∗ lv.[localVnode, go!"ring"] ↦□ r ∗
      r.[Ring, go!"config"] ↦□ cfg ∗ cfg ↦□ cv ∗
      (lv.[localVnode, go!"Vnode"]).[Vnode, go!"Id"] ↦ s0 }}
    (App (Val (lv @!! go.GoType.PointerType github_com.armon.go_chord.localVnode.ty @!! go!"genId"))
      (Val #idx))
  {{ RET #(); ∃ s : GoSlice, (lv.[localVnode, go!"Vnode"]).[Vnode, go!"Id"] ↦ s ∗
      s ↦* chordId cv.Hostname' (uint.nat idx) }}

end spec

end github_com.armon.go_chord

end Perennial
