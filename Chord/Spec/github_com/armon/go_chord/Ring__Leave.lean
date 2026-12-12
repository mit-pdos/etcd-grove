/- Lean-first (no Rocq counterpart).

`r.Leave()` (`chord.go`): the ring `r` stops its vnodes' stabilization and tells their neighbors it
leaves; it returns an error or none. The transport stays, for another `Create` or `Join` (phase 2
interface, `notes/chord-plain-plan.md` §7).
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
abbrev Ring.Leave.spec : Prop :=
  ∀ (ok : VnodeV → Prop) (r : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg ∗ isRing ok r ∗ threadTok }}
    (App (Val (r @!! go.GoType.PointerType github_com.armon.go_chord.Ring.ty @!! go!"Leave")) (Val #()))
  {{ (err : GoInterface), RET #err; threadTok }}

end spec

end github_com.armon.go_chord

end Perennial
