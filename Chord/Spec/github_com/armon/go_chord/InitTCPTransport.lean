/- Lean-first (no Rocq counterpart).

`chord.InitTCPTransport(listen, timeout)` (`net.go`): a TCP transport listening at `listen`, an
address that speaks go-chord's wire with the vnodes `ok` (`chordAddr ok listen`), in a world where
every `ok` vnode's host does (`chordNet ok`); or an error (the listen failed). The transport
(`isTCP ok t`, persistent) is what `Create` and `Join` take, as many times as the caller likes
(phase 2 interface, `notes/chord-plain-plan.md` §7).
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
abbrev InitTCPTransport.spec : Prop :=
  ∀ (ok : VnodeV → Prop) (listen : GoString) (tmo : time.Duration),
  threadBound GF ≤ 2 ^ 30 →
  {{ isPkgInit (PROP := IProp GF) pkg ∗ chordNet (Gg := hG.goose_globalGS) ok ∗
      chordAddr (Gg := hG.goose_globalGS) ok listen }}
    (App (App (Val (@! github_com.armon.go_chord.InitTCPTransport)) (Val #listen)) (Val #tmo))
  {{ (t : Loc) (err : GoInterface), RET (PairV #t #err);
      ⌜err ≠ interface.nil⌝ ∨ (⌜err = interface.nil⌝ ∗ isTCP ok t) }}

end spec

end github_com.armon.go_chord

end Perennial
