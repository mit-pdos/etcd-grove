/- Lean-first (no Rocq counterpart).

`localVnode.schedule`'s spec: a vnode core arms its stabilization timer (`time.AfterFunc` with
`vn.stabilize`, under its lock).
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
abbrev localVnode.schedule.spec : Prop :=
  ∀ (ok : VnodeV → Prop) (lv : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg ∗ isVnodeCore ok lv }}
    (App (Val (lv @!! go.GoType.PointerType github_com.armon.go_chord.localVnode.ty @!!
      go!"schedule")) (Val #()))
  {{ RET #(); True }}

/-- `localVnode.schedule.spec`, for one `ok`, as a (persistent) proposition: the hypothesis of
`localVnode.stabilize.specL`, which `schedule`'s proof gets by Löb induction (`stabilize`
reschedules itself through `defer vn.schedule()`, and `schedule` arms a timer that runs
`stabilize`). -/
def localVnode.scheduleI (ok : VnodeV → Prop) : IProp GF :=
  iprop(∀ lv : Loc,
    {{ isPkgInit (PROP := IProp GF) pkg ∗ isVnodeCore ok lv }}
      (App (Val (lv @!! go.GoType.PointerType github_com.armon.go_chord.localVnode.ty @!!
        go!"schedule")) (Val #()))
    {{ RET #(); True }})

instance localVnode.scheduleI_persistent (ok : VnodeV → Prop) :
    Persistent (localVnode.scheduleI (GF := GF) (hG := hG) ok) := by
  unfold localVnode.scheduleI; infer_instance

end spec

end github_com.armon.go_chord

end Perennial
