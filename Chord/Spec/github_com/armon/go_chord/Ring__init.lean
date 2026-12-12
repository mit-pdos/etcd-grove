/- Lean-first (no Rocq counterpart).

`Ring.init`'s spec: from the ring's zero value, a config of the default kind (`hashBits` set) and
the TCP transport, the ring's shared part (with its new `LocalTransport`), its `vnodes` (owned:
`init` sorts them after publishing them) and, per vnode, its own part with the creator's half of
its ghost flag, unset (and the vnodes' own parts again, without the flags); the config, read-only from then on.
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
abbrev Ring.init.spec : Prop :=
  ∀ (ok : VnodeV → Prop) (r c : Loc) (cv : github_com.armon.go_chord.Config) (t : Loc),
  crypto.fips140.GodebugFips140Off → cfgOk cv → cv.hashBits' = W64 160 →
    ownVnodes ok cv.Hostname' → threadBound GF ≤ 2 ^ 30 →
  {{ isPkgInit (PROP := IProp GF) pkg ∗ r ↦ (_root_.Perennial.zero_val github_com.armon.go_chord.Ring) ∗ c ↦ cv ∗
      isTCP ok t }}
    (App (App (Val (r @!! go.GoType.PointerType github_com.armon.go_chord.Ring.ty @!! go!"init"))
      (Val #c)) (Val #(tcpTransportVal t)))
  {{ RET #(); ∃ (lt : Loc) (vsl : GoSlice) (lvs : List Loc) (γs : List GName),
      isRingSharedAt ok r lt t ∗ c ↦□ cv ∗ r.[Ring, go!"vnodes"] ↦ vsl ∗ vsl ↦* lvs ∗
      ⌜lvs.length = 8⌝ ∗ ([∗list] lv ∈ lvs, vnLocal ok r lv) ∗
      [∗list] lv; γ ∈ lvs; γs, vnLocalG ok r lv γ ∗ dghostVar γ (DFrac.own (1 : Qp).half) false }}

end spec

end github_com.armon.go_chord

end Perennial
