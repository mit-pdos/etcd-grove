/- Lean-first (no Rocq counterpart).

`localVnode.init`'s spec: from a zero vnode whose `ring` is `r` (the ring's shared part and
the TCP transport's dispatch part given), the `idx`th local vnode of `r` (its id `chordId` of the
host name and `idx`), registered in both transports, with the creator's half of its ghost flag,
unset.
-/
module

public import Chord.Proof.github_com.armon.go_chord.RingInitDefs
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
abbrev localVnode.init.spec : Prop :=
  ∀ (ok : VnodeV → Prop) (r lt t cfg : Loc) (cv : github_com.armon.go_chord.Config) (lv : Loc)
    (idx : w64),
  crypto.fips140.GodebugFips140Off → cfgOk cv → cv.hashBits' = W64 160 →
    ownVnodes ok cv.Hostname' → 0 ≤ sint.Z idx → sint.Z idx < 8 →
  {{ isPkgInit (PROP := IProp GF) pkg ∗ isRingSharedAt ok r lt t ∗ isTCPIn ok t ∗
      r.[Ring, go!"config"] ↦□ cfg ∗ cfg ↦□ cv ∗
      lv.[localVnode, go!"Vnode"] ↦ (_root_.Perennial.zero_val github_com.armon.go_chord.Vnode) ∗
      lv.[localVnode, go!"ring"] ↦ r ∗
      lv.[localVnode, go!"mu"] ↦ (_root_.Perennial.zero_val _root_.Perennial.sync.Mutex) ∗
      lv.[localVnode, go!"successors"] ↦ (_root_.Perennial.zero_val GoSlice) ∗
      lv.[localVnode, go!"finger"] ↦ (_root_.Perennial.zero_val GoSlice) ∗
      lv.[localVnode, go!"last_finger"] ↦ (_root_.Perennial.zero_val w64) ∗
      lv.[localVnode, go!"predecessor"] ↦ (_root_.Perennial.zero_val Loc) ∗
      lv.[localVnode, go!"stabilized"] ↦ (_root_.Perennial.zero_val _root_.Perennial.time.Time) ∗
      lv.[localVnode, go!"timer"] ↦ (_root_.Perennial.zero_val Loc) }}
    (App (Val (lv @!! go.GoType.PointerType github_com.armon.go_chord.localVnode.ty @!! go!"init"))
      (Val #idx))
  {{ RET #(); ∃ γ : GName, vnLocalG ok r lv γ ∗ dghostVar γ (DFrac.own (1 : Qp).half) false ∗
      vnIdAt lv (chordId cv.Hostname' (sint.nat idx)) }}

end spec

end github_com.armon.go_chord

end Perennial
