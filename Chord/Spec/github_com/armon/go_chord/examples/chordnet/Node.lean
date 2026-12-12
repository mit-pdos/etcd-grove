/- Lean-first (no Rocq counterpart).

`chordnet.Node(d, i)` (`chordnet.go`): node `i`'s program (phase 2 interface,
`notes/chord-plain-plan.md` §7). On a well-formed deployment (`d.WF`), every node's address speaks
go-chord's wire with the deployment's vnodes (`chordNet (isDeplVnode d)`, from the deployment's
start, and again after every restart: it is persistent); `Node` then runs its rounds forever, each
lookup's check (`LookupOk`) passing, or returns (its transport could not listen). On a malformed
deployment, or an index that is no node's, it returns at once, and needs nothing. SHA-1 must not
panic: the `fips140` GODEBUG setting is unset or `off` (the statement's premise).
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
abbrev Node.spec : Prop :=
  ∀ (d : chord_dist.Deployment) (v : github_com.armon.go_chord.examples.chordnet.Deployment)
    (i : w64),
  crypto.fips140.GodebugFips140Off → threadBound GF ≤ 2 ^ 30 →
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ chord_dist.deployRepr v d ∗ threadTok ∗
      □ (⌜d.WF⌝ -∗ chordNet (Gg := hG.goose_globalGS) (chord_dist.isDeplVnode d)) }}
    (App (App (Val (@! github_com.armon.go_chord.examples.chordnet.Node)) (Val #v)) (Val #i))
  {{ RET #(); True }}

end spec

end github_com.armon.go_chord.examples.chordnet

end Perennial
