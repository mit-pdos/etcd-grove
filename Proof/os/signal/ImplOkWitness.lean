/-
**Witness of `os/signal`'s `implOk` axioms** (etcd-grove#94 N10, 2026-12-15): `NotifyQuiet.implSpec` of a
concrete model body, for every signal list, proved in every semantics instance with Lean's three axioms
only, so that reading the opaque `Notify.impl` as the model turns both axioms into theorems
(coordinator-E 7742304004, 7742502006). The model returns at once, registering nothing: what the real
`Notify` amounts to for the triple when none of the signals is sent (the environment claim, `Notify.lean`).
-/
module

public import Proof.os.signal.ImplOk

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial.os.signal

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section witnesses
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]

/-- `Notify`'s model: it returns. -/
theorem Notify.implOk_witness (sigs : List os.Signal) :
    NotifyQuiet.implSpec (GF := GF) (λ: "c", λ: "sig", #() : val) sigs := by
  intro _ c sig dq _
  wp_start as Hs
  iapply HΦ
  iexact Hs

/-- `Notify.implOkQuietSigs`'s witness: the model above at `quietSigs` (the pin gate looks for `<axiom>_witness`). -/
theorem Notify.implOkQuietSigs_witness :
    NotifyQuiet.implSpec (GF := GF) (λ: "c", λ: "sig", #() : val) quietSigs :=
  Notify.implOk_witness quietSigs

/-- `Notify.implOkUsr1Sigs`'s witness: the model above at `usr1Sigs`. -/
theorem Notify.implOkUsr1Sigs_witness :
    NotifyQuiet.implSpec (GF := GF) (λ: "c", λ: "sig", #() : val) usr1Sigs :=
  Notify.implOk_witness usr1Sigs

end witnesses

end Perennial.os.signal
