-- The copy for the part `EpaxosStar/` of `Epaxos/Proof/github_com/imdea_software/swiftpaxos_epaxos/master/New.lean` (etc/copy-part.py; rerun it, do not edit).
/-
`master.New(N, masterPort, cfg, logger)`: the fresh master (`masterFresh`).
-/
module

public import EpaxosStar.Proof.github_com.imdea_software.swiftpaxos_epaxos.master.Defs

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos
variable [Perennial.github_com.imdea_software.swiftpaxos_epaxos.model.EpN] [Perennial.github_com.imdea_software.swiftpaxos_epaxos.model.EpBound]

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Net

attribute [local instance] GooseGlobalGS.gooseInvGS

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [EpCfg]
variable [sem : go.Semantics]
variable [net.rpc.Assumptions] [π : NetProtoGS]
variable [master.Assumptions] [examples.epaxosnet.Assumptions]

set_option goose.wp.extras true in
theorem master.New.wp_proof : master.New.specM (GF := GF) := by
  intro cfg logger c
  wp_start as ⟨#Hcfg, %Hl, #Hlog⟩
  have hn5 := model.nR_ge
  have hn7 := model.nR_le
  have hN : sint.nat (W64 (model.nR : Int)) = model.nR := by word
  have hNz : sint.Z (W64 (model.nR : Int)) = model.nR := by word
  wp_auto
  wp_apply (wp_slice_make3 (V := GoString) (W64 0) (W64 (model.nR : Int)) (by constructor <;> word)) as %nl ⟨Hnl, Hnlc, %Hnlcap⟩
  wp_apply (wp_slice_make3 (V := GoString) (W64 0) (W64 (model.nR : Int)) (by constructor <;> word)) as %al ⟨Hal, Halc, %Halcap⟩
  wp_apply (wp_slice_make3 (V := w64) (W64 0) (W64 (model.nR : Int)) (by constructor <;> word)) as %pl ⟨Hpl, Hplc, %Hplcap⟩
  wp_apply (wp_slice_make2 (V := Loc) (W64 (model.nR : Int))) $$ [] as %nds ⟨Hnds, -⟩
  · ipureintro; word
  wp_apply (wp_slice_make2 (V := Bool) (W64 (model.nR : Int))) $$ [] as %lds ⟨Hlds, -⟩
  · ipureintro; word
  wp_apply (wp_slice_make2 (V := Bool) (W64 (model.nR : Int))) $$ [] as %als ⟨Hals, -⟩
  · ipureintro; word
  wp_apply (wp_slice_make2 (V := w64) (W64 (model.nR : Int))) $$ [] as %lts ⟨Hlts, -⟩
  · ipureintro; word
  wp_apply sync.wp_NewCond as %ic #Hic
  iapply HΦ
  unfold masterFresh
  iexists _, c
  iframe
  simp only [List.replicate_zero, hN]
  iframe
  isplitr
  · ipureintro; simp only [Hnlcap, Halcap, Hplcap, true_and]; word
  isplitl
  · iexact Hic
  iframe Hlog Hcfg
  ipureintro; exact Hl

end proof

end Perennial.github_com.imdea_software.swiftpaxos_epaxos
