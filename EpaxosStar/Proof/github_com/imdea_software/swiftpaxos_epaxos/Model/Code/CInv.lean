/-
**The code-level invariant holds of every reachable code-level system** (notes/epaxos-optimized-quorum-
plan.md §12.4): `InvExec` is kept by every `CStep` (`invExec_step`), given M2's Agreement and
Visibility of reachable cores (`PHyp`); with M2's invariant of reachable cores, `CInv`.
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Code.Propose
public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.Model.Code.ExecDone

@[expose] public section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos.model
variable [EpN]

namespace ExecOrd

/-- **Every code-level step keeps `InvExec`.** -/
theorem invExec_step (hP : PHyp) {S S' : CSys} (hR : Reachable S.core) (hX : InvExec S)
    (h : CStep S S') : InvExec S' := by
  have h0 : PH S := PH.of hP hR
  cases h with
  | clientPropose i p _ hp hok => exact invExec_clientPropose hX hp hok
  | propose i alive batch hi _ hbne hsub _ hnone => exact invExec_propose hP h0 hX hi hsub hbne hnone
  | deliver fr to alive m rest hto _ hnet hh => exact invExec_deliver hP h0 hX hto hnet hh
  | lose fr to m rest hnet hh => exact invExec_lose hX hnet hh
  | hand i to m rest hm => exact invExec_hand hX hm
  | recover i alive x hi _ hq hx => exact invExec_recover hP h0 hX hi hq hx
  | beLeader i hi => exact invExec_beLeader hP h0 hX hi
  | execSCC i C hi hidle hC => exact invExec_execSCC h0 hX hi hidle hC
  | execCmd i x rest w hi hcur hw hidx => exact invExec_execCmd h0 hX hi hcur hw hidx
  | instDone i x rest w hi hcur hw hidx => exact invExec_instDone h0 hX hi hcur hw hidx
  | execBump i q _ _ he => exact invExec_execBump hX he

/-- **`InvExec` holds of every reachable code-level system**, given M2's Agreement and Visibility. -/
theorem invExec_reachable (hP : PHyp) {S : CSys} (h : CReachable S) : InvExec S := by
  obtain ⟨t, h⟩ := h
  induction h with
  | refl => exact invExec_init t
  | step S1 S2 h12 hs ih => exact invExec_step hP (CReachable.core ⟨t, h12⟩) ih hs

/-- **`CInv` holds of every reachable code-level system**, given M2's invariant of reachable
cores. -/
theorem cInv_reachable (hI : ∀ T : Sys WCmd, Reachable T → Inv T) {S : CSys} (h : CReachable S) :
    CInv S :=
  ⟨hI _ h.core, invExec_reachable ⟨fun T hT => (hI T hT).agreement, fun T hT => (hI T hT).visibility⟩ h⟩

end ExecOrd

end Perennial.github_com.imdea_software.swiftpaxos_epaxos.model
