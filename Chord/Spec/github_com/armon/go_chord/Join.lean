/- Lean-first (no Rocq counterpart).

`chord.Join(conf, trans, existing)` (`chord.go`): a ring of the host `conf.Hostname`'s vnodes,
joined through the node at `existing` (an address that speaks the wire with the vnodes `ok`), over
the TCP transport `t` (as a `Transport`); or an error (the join failed: the network, or a node with
no answer yet). As `Create.spec`, the configuration is go-chord's default but for its stabilization
interval, every vnode of the host is `ok`, and SHA-1 must not panic. The transport is go-chord's TCP transport only (`tcpTransportVal`), the one chordnet uses: a
scope restriction of the spec, not of go-chord (phase 2 interface,
`notes/chord-plain-plan.md` §7).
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
abbrev Join.spec : Prop :=
  ∀ (ok : VnodeV → Prop) (c : Loc) (cv : github_com.armon.go_chord.Config) (t : Loc)
    (existing : GoString),
  crypto.fips140.GodebugFips140Off → cfgOk cv → ownVnodes ok cv.Hostname' → threadBound GF ≤ 2 ^ 30 →
  {{ isPkgInit (PROP := IProp GF) pkg ∗ c ↦ cv ∗ isTCP ok t ∗ threadTok ∗
      chordAddr (Gg := hG.goose_globalGS) ok existing }}
    (App (App (App (Val (@! github_com.armon.go_chord.Join)) (Val #c)) (Val #(tcpTransportVal t)))
      (Val #existing))
  {{ (r : Loc) (err : GoInterface), RET (PairV #r #err);
      threadTok ∗ (⌜err ≠ interface.nil⌝ ∨ (⌜err = interface.nil⌝ ∗ isRing ok r)) }}

end spec

end github_com.armon.go_chord

end Perennial
