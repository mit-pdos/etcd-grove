/- Lean-first (no Rocq counterpart).

`chordnet.join(d, i, trans, create)` (`chordnet.go`): node `i`'s ring over the TCP transport `t`, a ring
of the deployment's vnodes (`isRing (isDeplVnode d)`), created or joined through another node of the
well-formed deployment (whose addresses speak the wire: `chordNet`); joining retries until a join
succeeds, so it may run forever. SHA-1 must not panic. The caller's thread token is passed to `Create`/`Join`
(which pay for the transport's reader slots with it, H1) and returned.
-/
module

public import Chord.Proof.github_com.armon.go_chord.examples.chordnet.DeployDefs
public import Perennial.TrustedCode.crypto.fips140

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Net

namespace github_com.armon.go_chord.examples.chordnet

open github_com.armon.go_chord

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.examples.chordnet.Assumptions]
variable [π : NetProtoGS]

local notation "kpkg" => pkg_id.github_com.armon.go_chord.examples.chordnet

/-- See the file header. -/
abbrev join.spec : Prop :=
  ∀ (v : github_com.armon.go_chord.examples.chordnet.Deployment) (d : chord_dist.Deployment)
    (i : w64) (t : Loc) (create : Bool),
  crypto.fips140.GodebugFips140Off → d.WF → uint.nat i < d.nodes.length →
  threadBound GF ≤ 2 ^ 30 →
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ chord_dist.deployRepr v d ∗
      isTCP (chord_dist.isDeplVnode d) t ∗
      chordNet (Gg := hG.goose_globalGS) (chord_dist.isDeplVnode d) ∗ threadTok }}
    (App (App (App (App (Val (@! github_com.armon.go_chord.examples.chordnet.join)) (Val #v)) (Val #i))
      (Val #(tcpTransportVal t))) (Val #create))
  {{ (r : Loc), RET #r; threadTok ∗ isRing (chord_dist.isDeplVnode d) r }}

end spec

end github_com.armon.go_chord.examples.chordnet

end Perennial
