/-
Lean-first (no Rocq counterpart).

The proof of perclient's `Run`: `History` (`perclient/History.lean`), whose trace is linearizable and
satisfies porcupine's premise, then porcupine's check of it (`checkResult_complete`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.lintest.perclient.Run
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.lintest.perclient.History
public import Spec.github_com.anishathalye.porcupine.CheckOperationsVerbose
public import Proof.github_com.anishathalye.porcupine.Soundness

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace perclient

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory lintest

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.lintest.perclient.Assumptions]

theorem Run.wp_proof
    (wp_History : History.spec (GF := GF) (hG := hG))
    (wp_CheckOperationsVerbose : porcupine.CheckOperationsVerbose.spec (GF := GF) (hG := hG)) :
    Run.spec (GF := GF) (hG := hG) :=
    fun σ F m apply gen clock inOk libState P clockVal t0 Eapp Eclk clients ops dur => by
  wp_start as ⟨#Hcc, #Hmodel, #Happly, #Hgen, #Hclock, Hlib, Hclk, Hcalls, %Hpre⟩
  wp_auto
  obtain ⟨HEapp, HEclk, Hc0, Hc31, Hops0, Hbound⟩ := Hpre
  wp_apply wp_History σ F apply gen clock inOk (fun _ _ _ => iprop(True)) libState P clockVal t0 Eapp Eclk clients ops
    false $$ [Hlib Hclk Hcalls] as %osl %hs ⟨%L, Hops, -, #Hio, -, -, -, %Hh⟩
  · iframe #
    iframe
    isplitr
    · simp only [addBudget, Bool.false_eq_true, ↓reduceIte]
      ipureintro; exact Hc31
    ipureintro; exact ⟨HEapp, HEclk, Hc0, Hops0, Hbound⟩
  imod ownSlice_persist osl _ _ $$ Hops with #Hops
  ihave #HmL := Hmodel $$ %L
  wp_apply wp_CheckOperationsVerbose σ (F.S L) m osl hs DFrac.discard dur $$ [$Hops]
    as %r %info ⟨%Hr, Hli⟩
  · iframe #; ipureintro; exact Hh.1
  have Hres := checkResult_complete Hr Hh.2.1
  have Hpost : r ≠ go!"Illegal" ∧ (sint.Z dur ≤ 0 → r = go!"Ok") := by
    rcases Hres with rfl | ⟨rfl, Hd⟩
    · exact ⟨by decide, fun _ => rfl⟩
    · exact ⟨by decide, fun h => absurd Hd (by omega)⟩
  iapply HΦ
  ipureintro; exact Hpost

end proof

end perclient
end EtcdGrove
end Perennial
