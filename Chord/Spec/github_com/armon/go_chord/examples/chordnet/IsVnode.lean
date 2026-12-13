/- Lean-first (no Rocq counterpart).

`chordnet.IsVnode(d, vn)` (`chordnet.go`): whether the vnode `vn` points to (read-only, with its id's
bytes) is a vnode of the deployment (`isDeplVnode d`), exactly. SHA-1 must not panic.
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
abbrev IsVnode.spec : Prop :=
  ∀ (v : github_com.armon.go_chord.examples.chordnet.Deployment) (d : chord_dist.Deployment)
    (p : Loc) (vn : github_com.armon.go_chord.Vnode) (id : List w8),
  crypto.fips140.GodebugFips140Off →
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ chord_dist.deployRepr v d ∗ p ↦□ vn ∗ vn.Id' ↦*□ id }}
    (App (App (Val (@! github_com.armon.go_chord.examples.chordnet.IsVnode)) (Val #v)) (Val #p))
  {{ RET #(open Classical in decide (chord_dist.isDeplVnode d ⟨id, vn.Host'⟩)); True }}

end spec

end github_com.armon.go_chord.examples.chordnet

end Perennial
