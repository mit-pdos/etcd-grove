/- Lean-first (no Rocq counterpart).

`chord.Create(conf, trans)` (`chord.go`): a new ring of the host `conf.Hostname`'s vnodes, over the
TCP transport `t` (as a `Transport`). The configuration is go-chord's default but for its
stabilization interval (`cfgOk`), and the ring keeps it. Every vnode of the host is `ok`
(`ownVnodes`), so that the ring's vnodes, and so every vnode it ever holds, are `ok` (`isRing ok r`,
persistent). SHA-1 must not panic: the `fips140` GODEBUG setting is unset or `off`.
The transport is go-chord's TCP transport only (`tcpTransportVal`), the one chordnet uses: a
scope restriction of the spec, not of go-chord (phase 2 interface, `notes/chord-plain-plan.md` §7).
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
abbrev Create.spec : Prop :=
  ∀ (ok : VnodeV → Prop) (c : Loc) (cv : github_com.armon.go_chord.Config) (t : Loc),
  crypto.fips140.GodebugFips140Off → cfgOk cv → ownVnodes ok cv.Hostname' → threadBound GF ≤ 2 ^ 30 →
  {{ isPkgInit (PROP := IProp GF) pkg ∗ c ↦ cv ∗ isTCP ok t ∗ threadTok }}
    (App (App (Val (@! github_com.armon.go_chord.Create)) (Val #c)) (Val #(tcpTransportVal t)))
  {{ (r : Loc) (err : GoInterface), RET (PairV #r #err);
      threadTok ∗ ⌜err = interface.nil⌝ ∗ isRing ok r }}

end spec

end github_com.armon.go_chord

end Perennial
