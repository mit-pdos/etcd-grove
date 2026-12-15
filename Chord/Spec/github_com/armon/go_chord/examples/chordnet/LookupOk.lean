/- Lean-first (no Rocq counterpart).

`chordnet.LookupOk(d, n, key, res)` (`chordnet.go`): the check of a lookup's answer passes on 1 to
`n` vnodes of the deployment (`vnodePtr (isDeplVnode d)`) sorted clockwise from the key's SHA-1 hash
(`ptrsSorted`), what `Ring.Lookup` gives; the key is read only. SHA-1 must not panic.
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
abbrev LookupOk.spec : Prop :=
  ∀ (v : github_com.armon.go_chord.examples.chordnet.Deployment) (d : chord_dist.Deployment)
    (n : w64) (key : GoSlice) (kb : List w8) (dq : DFrac) (res : GoSlice) (ps : List Loc),
  crypto.fips140.GodebugFips140Off → 1 ≤ ps.length → ps.length ≤ uint.nat n →
  {{ isPkgInit (PROP := IProp GF) kpkg ∗ chord_dist.deployRepr v d ∗ key ↦*{dq} kb ∗ res ↦*□ ps ∗
      ([∗list] p ∈ ps, vnodePtr (chord_dist.isDeplVnode d) p) ∗ ptrsSorted (crypto.sha1.sha1 kb) ps }}
    (App (App (App (App (Val (@! github_com.armon.go_chord.examples.chordnet.LookupOk)) (Val #v))
      (Val #n)) (Val #key)) (Val #res))
  {{ RET #true; key ↦*{dq} kb }}

end spec

end github_com.armon.go_chord.examples.chordnet

end Perennial
