/-
Package `replica`: the recorders' addresses and names (`recAddr`, `recLis`, their validity) and the
package fact `srcState` (the `Consensus` descriptor). The serve loop over the main tree's gRPC is
`ServeGrpc.lean` (quepaxa-plain plan §8 step 5; the old byte-level one, over the gRPC hypotheses,
went with the switch).
-/
module

public import Dsverify.Proof.raxos.Replica.Fetch
public import Dsverify.Proof.raxos.Proposer.Strings
public import Dsverify.Proof.raxos.LibDeps
public import Perennial.Proof.time.Link
public import GooseLang.Ext.Net.Decide

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace Perennial.raxos

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open Perennial.raxos.pure Perennial.raxos.msg
open raxos.replica.src
open hyp.strconv (smallDigits decVal)

/-! ## Addresses and names -/

theorem digitChar_1 : Nat.digitChar 1 = '1' := Nat.digitChar_eq_one.2 rfl
theorem digitChar_2 : Nat.digitChar 2 = '2' := Nat.digitChar_eq_two.2 rfl
theorem digitChar_3 : Nat.digitChar 3 = '3' := Nat.digitChar_eq_three.2 rfl
theorem digitChar_4 : Nat.digitChar 4 = '4' := Nat.digitChar_eq_four.2 rfl
theorem digitChar_5 : Nat.digitChar 5 = '5' := Nat.digitChar_eq_five.2 rfl

theorem decStr_1 : decStr 1 = go!"1" := by
  simp only [decStr, Nat.toString_eq_ofList_toDigits, String.toUTF8_eq_toByteArray,
    String.toByteArray_ofList]
  rw [Nat.toDigits_of_lt_base (by omega), digitChar_1]
  decide +kernel
theorem decStr_2 : decStr 2 = go!"2" := by
  simp only [decStr, Nat.toString_eq_ofList_toDigits, String.toUTF8_eq_toByteArray,
    String.toByteArray_ofList]
  rw [Nat.toDigits_of_lt_base (by omega), digitChar_2]
  decide +kernel
theorem decStr_3 : decStr 3 = go!"3" := by
  simp only [decStr, Nat.toString_eq_ofList_toDigits, String.toUTF8_eq_toByteArray,
    String.toByteArray_ofList]
  rw [Nat.toDigits_of_lt_base (by omega), digitChar_3]
  decide +kernel
theorem decStr_4 : decStr 4 = go!"4" := by
  simp only [decStr, Nat.toString_eq_ofList_toDigits, String.toUTF8_eq_toByteArray,
    String.toByteArray_ofList]
  rw [Nat.toDigits_of_lt_base (by omega), digitChar_4]
  decide +kernel
theorem decStr_5 : decStr 5 = go!"5" := by
  simp only [decStr, Nat.toString_eq_ofList_toDigits, String.toUTF8_eq_toByteArray,
    String.toByteArray_ofList]
  rw [Nat.toDigits_of_lt_base (by omega), digitChar_5]
  decide +kernel

/-- A replica's name (`peersCfg`'s `Name`) is a small decimal (`Atoi`'s hypothesis). -/
theorem decStr_small (k : Nat) (hk : 1 ≤ k ∧ k ≤ 5) :
    smallDigits (decStr k) ∧ decVal (decStr k) = k := by
  obtain ⟨h1, h5⟩ := hk
  rcases (show k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with rfl | rfl | rfl | rfl | rfl
  · rw [decStr_1]; unfold smallDigits decVal; decide
  · rw [decStr_2]; unfold smallDigits decVal; decide
  · rw [decStr_3]; unfold smallDigits decVal; decide
  · rw [decStr_4]; unfold smallDigits decVal; decide
  · rw [decStr_5]; unfold smallDigits decVal; decide

theorem recLis_1 : recLis 1 = go!"0.0.0.0:7627" := by
  unfold recLis
  rw [prop.decStr_four _ 7 6 2 7 '7' '6' '2' '7' rfl (by omega) (by omega)
    (by omega) (by omega) (by simp) (by simp) (by simp) (by simp)]
  decide
theorem recLis_2 : recLis 2 = go!"0.0.0.0:7628" := by
  unfold recLis
  rw [prop.decStr_four _ 7 6 2 8 '7' '6' '2' '8' rfl (by omega) (by omega)
    (by omega) (by omega) (by simp) (by simp) (by simp) (by simp)]
  decide
theorem recLis_3 : recLis 3 = go!"0.0.0.0:7629" := by
  unfold recLis
  rw [prop.decStr_four _ 7 6 2 9 '7' '6' '2' '9' rfl (by omega) (by omega)
    (by omega) (by omega) (by simp) (by simp) (by simp) (by simp)]
  decide
theorem recLis_4 : recLis 4 = go!"0.0.0.0:7630" := by
  unfold recLis
  rw [prop.decStr_four _ 7 6 3 0 '7' '6' '3' '0' rfl (by omega) (by omega)
    (by omega) (by omega) (by simp) (by simp) (by simp) (by simp)]
  decide
theorem recLis_5 : recLis 5 = go!"0.0.0.0:7631" := by
  unfold recLis
  rw [prop.decStr_four _ 7 6 3 1 '7' '6' '3' '1' rfl (by omega) (by omega)
    (by omega) (by omega) (by simp) (by simp) (by simp) (by simp)]
  decide

/-- Recorder `r`'s dialed address is valid and its wildcard takes it. -/
theorem recAddr_ok (r : Nat) (hr : 1 ≤ r ∧ r ≤ 5) :
    addrOk (recAddr r) = true ∧ lisAccepts (recLis r) (recAddr r) := by
  rw [← lisAcceptsB_iff]
  obtain ⟨h1, h5⟩ := hr
  rcases (show r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 by omega) with rfl | rfl | rfl | rfl | rfl
  · rw [prop.recAddr_1, recLis_1]; decide
  · rw [prop.recAddr_2, recLis_2]; decide
  · rw [prop.recAddr_3, recLis_3]; decide
  · rw [prop.recAddr_4, recLis_4]; decide
  · rw [prop.recAddr_5, recLis_5]; decide

/-- Recorder `r`'s wildcard is a valid listening address. -/
theorem recLis_listenOk (r : Nat) (hr : 1 ≤ r ∧ r ≤ 5) : listenOk (recLis r) = true := by
  obtain ⟨h1, h5⟩ := hr
  rcases (show r = 1 ∨ r = 2 ∨ r = 3 ∨ r = 4 ∨ r = 5 by omega) with rfl | rfl | rfl | rfl | rfl
  · rw [recLis_1]; decide
  · rw [recLis_2]; decide
  · rw [recLis_3]; decide
  · rw [recLis_4]; decide
  · rw [recLis_5]; decide


/-! ## The descriptor -/

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [π : NetProtoGS]
variable [raxos.replica.src.Assumptions] [raxos.proto.client.Assumptions]
  [raxos.examples.quepaxanet.Assumptions]

attribute [local instance] hyp.qpCodec

set_option goose.wp.extras true

/-- The package fact: the descriptor. -/
theorem src_state :
    isPkgInit (PROP := IProp GF) pkg_id.raxos.replica.src ⊢ srcState := by
  iintro #H
  iapply isPkgInit_access $$ H

end proof


end Perennial.raxos
