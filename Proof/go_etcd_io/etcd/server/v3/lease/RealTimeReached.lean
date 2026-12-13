/-
**Real time has reached a bound** (`reachedBy`, `realTimeLbX`): the lease timing stage's clock facts that the request
path carries (#90). Moved down out of `lease/InvLessor.lean` (#90 R2, session 5, 2026-12-12), texts unchanged, so that
`rafthttp`'s peer protocol can name `realTimeLbX` (the `/leases` request's send time, ledger "2026-12-11 R2", text 3)
without importing the lessor's invariant.
-/
module

public import GooseLang.Ext.Clock.RealTime

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace lease

open Iris Iris.BI Iris.ProofMode

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- (#90 pg43, S7c; design `notes/lease-promise-ghost-s78.md` §1.1 (e), coordinator-E #84 7597332174) **Real time
has reached `X`** (persistent; instance-free, as `xAnchor`): at the program's clock semantics, the extension's real
time is past `X`, so every later reading is. What `Promote`'s start is compared with. -/
def reachedBy (X : Rat) : IProp GF :=
  BIBase.exists fun (S : ExtSemantics clockExt) => BIBase.exists fun (_ : @ClockSemOk S) =>
    BIBase.exists fun (hX : HasExt clockExt) =>
      iprop(∃ n : Nat, realTimeLb (G := hG.goose_globalGS) n ∗ ⌜X ≤ (n : Rat)⌝)

instance reachedBy_persistent (X : Rat) : Persistent (reachedBy (GF := GF) X) := by
  unfold reachedBy
  refine BI.exists_persistent (h := fun S => ?_) _
  refine BI.exists_persistent (h := fun hok => ?_) _
  refine BI.exists_persistent (h := fun hX => ?_) _
  infer_instance

/-- (#90 pg46, S8b) **An optional real-time bound** (persistent; instance-free, through `reachedBy`): none, or
real time has reached `τ0` (a client's send time, `Renew`'s and its callers' `oτ0`). -/
def realTimeLbX (oτ0 : Option Nat) : IProp GF :=
  match oτ0 with
  | none => iprop(True)
  | some τ0 => reachedBy ((τ0 : Nat) : Rat)

instance realTimeLbX_persistent (oτ0 : Option Nat) : Persistent (realTimeLbX (GF := GF) oτ0) := by
  cases oτ0 <;> unfold realTimeLbX <;> infer_instance

end defs

end lease
end EtcdGrove
end Perennial

end
