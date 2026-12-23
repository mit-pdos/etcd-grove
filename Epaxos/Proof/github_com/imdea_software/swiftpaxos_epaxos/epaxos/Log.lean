/-
The framework's logger, for the lines epaxos logs (`r.Printf`, `r.Println`: the methods of the
`*dlog.Logger` embedded in the `*replica.Replica` that epaxos embeds; `replica/Log.lean`).
-/
module

public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.epaxos.EpBase

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos
variable [Perennial.github_com.imdea_software.swiftpaxos_epaxos.model.EpN]

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Net github_com.imdea_software.swiftpaxos_epaxos.kvs
open model epaxosProof

attribute [local instance] GooseGlobalGS.gooseInvGS

variable [GooseExts]

section heap
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [go.Semantics]
variable [EpCfg]
variable [epaxos.Assumptions] [HasExt netExt] [π : NetProtoGS]
variable [state.Assumptions] [github_com.emirpasic.gods.maps.treemap.Assumptions] [TH : StateTreemap GF]

theorem dlog.Logger.Printf.wp_proofDlog : dlog.Logger.Printf.spec (GF := GF) := by
  intro l lg fmt v
  wp_start as #Hl
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hl
  wp_auto
  wp_if_destruct
  · exact (Hnn rfl).elim
  iStructNamed Hl
  wp_auto
  wp_end

/-- The logger of the framework (an unfold of `fwRO`, see `notes/prove-epaxos.md`). -/
theorem fwRO_logger (γ : EpNames) (rr : Loc) (i : Nat) (L : List GoString) (p : FwPtrs) :
    fwRO (GF := GF) γ rr i L p ⊢ fld rr go!"Logger" ↦□ p.logger ∗
      p.logger ↦□ dlog.Logger.mk null false := by
  rw [fwRO_unseal]; unfold fwRODef
  iintro ⟨#Hl, #Hlg, -⟩
  rw [dlog_zero_logger] at *
  iframe Hl Hlg

end heap

end Perennial.github_com.imdea_software.swiftpaxos_epaxos
