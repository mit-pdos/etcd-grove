/-
Package `proxy`: `handleDecisionNotification` (`proxysmrhandler.go`): sends the decided slots to
piggyback (if any) to the proposer, then resets them.
-/
module

public import QuePaxa.Proof.raxos.Proxy.RunDefs

@[expose] public section

variable [Perennial.raxos.QpCfg]

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.raxos


open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net
open Perennial.raxos.pure Perennial.raxos.msg
open raxos.replica.src

section proofs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [π : NetProtoGS]
variable [raxos.replica.src.Assumptions] [raxos.proto.client.Assumptions]

attribute [local instance] HeapGS.goose_globalGS

instance rn_decidedSlotsP_persistent (γ : QNames) (a b c : GoSlice) :
    Persistent (decidedSlotsP (GF := GF) γ a b c) := by
  unfold decidedSlotsP; infer_instance

/-- The empty decided slots. -/
theorem rn_decidedSlotsP_empty (γ : QNames) (a b c : GoSlice) :
    ⊢@{IProp GF} a ↦* ([] : List w64) -∗ b ↦* ([] : List w32) -∗ c ↦* ([] : List GoSlice) ==∗
      decidedSlotsP γ a b c := by
  iintro Ha Hb Hc
  imod (ownSlice_persist _ _ _) $$ Ha with Ha
  imod (ownSlice_persist _ _ _) $$ Hb with Hb
  imod (ownSlice_persist _ _ _) $$ Hc with Hc
  imodintro
  iunfold decidedSlotsP
  iexists [], [], [], []
  iframe Ha Hb Hc
  isplitr
  · ipureintro; simp
  iapply BigSepL.bigSepL_nil.2; iempintro

/-- Fresh, empty decided slots (the reset; the receipts stay). -/
theorem rn_decState_reset (γ : QNames) (k : Nat) (pr : Loc) (a b c : GoSlice) (rs : List Int) :
    ⊢@{IProp GF} pr.[Proxy, go!"lastDecidedIndexes"] ↦ a -∗
      pr.[Proxy, go!"lastDecidedProposers"] ↦ b -∗ pr.[Proxy, go!"lastDecidedDecisions"] ↦ c -∗
      a ↦* ([] : List w64) -∗ b ↦* ([] : List w32) -∗ c ↦* ([] : List GoSlice) -∗
      ownSliceCap w64 a (DFrac.own 1) -∗ ownSliceCap w32 b (DFrac.own 1) -∗
      ownSliceCap GoSlice c (DFrac.own 1) -∗ ([∗list] r ∈ rs, respTok γ k r) ==∗ decState γ k pr := by
  iintro Hl Hp Hd Ha Hb Hc Hca Hcb Hcc Hrs
  ihave %Ha0 := ownSlice_len $$ Ha
  imod (rn_decidedSlotsP_empty γ a b c) $$ Ha Hb Hc with #Hds
  imodintro
  iunfold decState
  iexists a, b, c, rs
  iframe
  iframe #
  try (ipureintro; simp at Ha0; omega)

theorem Proxy.handleDecisionNotification.wp_proof : handleDecisionNotification_spec (GF := GF) (hG := hG) := by
  intro γ k pr
  wp_start as ⟨#Hch, Hds⟩
  iunfold chanField at Hch
  icases Hch with ⟨%ch, %γc, #Hchf, #Hbag⟩
  iunfold decState at Hds
  icases Hds with ⟨%ls, %ps, %ds, %rs, Hl, Hp, Hd, #Hsl, Hca, Hcb, Hcc, Hrs, %Hrsl⟩
  ihave #Hsl' := Hsl
  iunfold decidedSlotsP at Hsl'
  icases Hsl' with ⟨%is, %pps, %dsls, %dds, #His, #Hps, #Hdsl, %Hlens, #Hel⟩
  ihave %Hilen := ownSlice_len _ _ _ $$ His
  wp_auto
  wp_if_destruct
  · iapply HΦ
    iunfold decState
    iexists ls, ps, ds, rs
    iframe
    iframe #
    ipureintro; exact Hrsl
  · wp_apply wp_bag_send $$ [Hbag]
    · iframe Hbag
      iunfold decisionP
      dsimp only
      isplitl []
      · iexact Hsl
      · ipureintro; word
    wp_apply (wp_slice_make2 (V := w64)) as %a ⟨Ha, Hcap_a⟩
    · ipureintro; word
    wp_apply (wp_slice_make2 (V := w32)) as %b ⟨Hb, Hcap_b⟩
    · ipureintro; word
    wp_apply +noauto (wp_slice_make2 (V := GoSlice)) as %c ⟨Hc, Hcap_c⟩
    · ipureintro; word
    simp only [List.replicate_zero]
    ihave %Ha0 := ownSlice_len $$ Ha
    imod (rn_decidedSlotsP_empty γ a b c) $$ Ha Hb Hc with #Hds
    wp_auto
    iapply HΦ
    iunfold decState
    iexists a, b, c, rs
    iframe
    iframe #
    try (ipureintro; simp at Ha0; omega)

end proofs

end Perennial.raxos
