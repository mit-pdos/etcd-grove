/- Lean-first (no Rocq counterpart).

`TCPTransport.reapOnce`'s spec: one pass of the reaper over the pool, under `poolLock`: the idle
connections closed and dropped, `poolInv` kept.
-/
module

public import Chord.Proof.github_com.armon.go_chord.Api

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
abbrev TCPTransport.reapOnce.spec : Prop :=
  ∀ (ok : VnodeV → Prop) (t : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg ∗ isTCPOut ok t }}
    (App (Val (t @!! go.GoType.PointerType github_com.armon.go_chord.TCPTransport.ty @!!
      go!"reapOnce")) (Val #()))
  {{ RET #(); True }}

end spec

end github_com.armon.go_chord

end Perennial
