/-
Ported from dsverify-lab examples/hraft/proof/HrVerify/Proof/github_com/hashicorp/raft/Raft__compactLogsWithTrailing.lean (241f27e).
-/
/-
The proof of `raft.(*Raft).compactLogsWithTrailing` (stage 3).
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.Raft__compactLogsWithTrailing
public import Dsverify.Proof.github_com.hashicorp.raft.InstallBase
public import Dsverify.Spec.github_com.hashicorp.raft.min

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.Assumptions]
variable [hRB : ReceiptBoundLe GF (2 ^ 62)]

open github_com.hashicorp.raft proto gprot

theorem github_com.hashicorp.raft.Raft.compactLogsWithTrailing.wp_proof
    (wp_min : github_com.hashicorp.raft.min.spec (GF := GF) (hG := hG)) :
    github_com.hashicorp.raft.Raft.compactLogsWithTrailing.spec (GF := GF) (hG := hG) :=
  fun r γ rc i x li tl tid => by
  wp_start as ⟨#Hr, #Hcx, #Hlx, #Hdx, %Hx, Htok⟩
  ihave ⟨%lsx, #Hlsf, #Hls, #Hfx⟩ := isRaft_logStoreFx r γ rc i $$ Hr
  ihave #HlogC := isRaft_durInv r γ rc i $$ Hr
  unfold isLogStoreH
  icases Hls with ⟨-, #HFirst, -, -, -, #HDel, -⟩
  wp_auto
  -- (hraft_robust lo) the first index: with `rc.fx`, the exact one (`loLb` of it, or `≤ 1`)
  wp_bind (App (Val #(methods _ _ _)) _)
  iapply (wp_wand (Φ := fun v => iprop(rtok tid ∗ ∃ mn : w64, ⌜v = PairV #mn #interface.nil⌝ ∗
      (⌜rc.fx = false⌝ ∨ ⌜uint.nat mn ≤ 1⌝ ∨ loLb rc (uint.nat mn))))) $$ [Htok] [-]
  · icases Hfx with (%hfx | ⟨%hfx, #HFI⟩)
    · iapply HFirst $$ Htok
      iintro %r Htok
      iframe; iexists r; isplitr; · ipureintro; rfl
      ileft; ipureintro; exact hfx
    · unfold isLogStoreFirst
      iapply HFI $$ Htok
      iapply (snapProof.logCell_first γ rc i hfx
        (fun r => iprop(rtok tid -∗ rtok tid ∗ ∃ mn : w64, ⌜PairV #r #interface.nil = PairV #mn #interface.nil⌝ ∗
          (⌜rc.fx = false⌝ ∨ ⌜uint.nat mn ≤ 1⌝ ∨ loLb rc (uint.nat mn)))))
      iframe HlogC
      iintro %r Hr0 Htok
      isplitl [Htok]; · iexact Htok
      iexists r; isplitr; · ipureintro; rfl
      iright; iexact Hr0
  iintro %v ⟨Htok, %mn, %hv, #Hmn⟩
  subst hv
  wp_auto
  wp_if_destruct
  · iapply HΦ; iframe; ipureintro; rfl
  wp_apply wp_min
  obtain ⟨mx, Hmx⟩ : ∃ mx : w64, mx = (if uint.Z x ≤ uint.Z (li - tl) then x else li - tl) := ⟨_, rfl⟩
  rw [← Hmx]
  have Hmxx : uint.nat mx ≤ uint.nat x := by
    rw [Hmx]; split <;> word
  wp_if_destruct
  · iapply HΦ; iframe; ipureintro; rfl
  -- (#68 H2b, helper fm) a snapshot exists (`latLb x`, `1 ≤ x`), so the hook `noSnap` is off
  ihave #Hsnn := isRaft_snapNone r γ rc i $$ Hr
  iapply wp_ncfupd _ _ rfl
  iintro Hnc
  imod (latLb_noSnap γ rc i (uint.nat x) Hx.1) $$ [$HlogC $Hsnn $Hlx] Hnc with ⟨Hnc, %hns⟩
  iframe Hnc
  imodintro
  wp_bind
  ihave #Hpk := logPeek_dur γ rc i $$ HlogC
  iapply HDel $$ %false %mn %mx %tid %_ [] Htok Hpk []
  · ipureintro; omega
  · unfold logWin; iright; iexists (uint.nat mn), (uint.nat mx)
    isplitr; · ipureintro; rfl
    isplitr; · ipureintro; exact hns
    unfold compLb latLb
    isplitr
    · iapply monoNatLbOwn_le (uint.nat mx) Hmxx $$ Hcx
    isplitr
    · iapply monoNatLbOwn_le (uint.nat mx) Hmxx $$ Hlx
    isplitr
    · iapply durLb_mono γ i (uint.nat x) (uint.nat mx) Hmxx $$ Hdx
    iexact Hmn
  iintro -
  ihave #Hcm : compLb rc (uint.nat mx) $$ []
  · unfold compLb; iapply monoNatLbOwn_le (uint.nat mx) Hmxx $$ Hcx
  ihave #Hlm : latLb rc (uint.nat mx) $$ []
  · unfold latLb; iapply monoNatLbOwn_le (uint.nat mx) Hmxx $$ Hlx
  iapply (snapProof.logCell_compact γ rc i (uint.nat mn) (uint.nat mx) (uint.nat x) Hx.1 _)
  iframe HlogC Hcm Hlm Hlx Hmn
  iintro Htok
  wp_auto
  iapply HΦ; iframe; ipureintro; rfl

end proof

end Perennial
