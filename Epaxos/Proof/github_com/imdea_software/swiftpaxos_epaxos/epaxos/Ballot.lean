/-
`nextBallot`, `makeBallot` against the model's `nextBallot` (`makeBallotZ`).
-/
module

public import Epaxos.Proof.github_com.imdea_software.swiftpaxos_epaxos.epaxos.HCtx

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial.github_com.imdea_software.swiftpaxos_epaxos
variable [Perennial.github_com.imdea_software.swiftpaxos_epaxos.model.EpN]

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Net github_com.imdea_software.swiftpaxos_epaxos.kvs
open model epaxosProof

attribute [local instance] GooseGlobalGS.gooseInvGS

variable [GooseExts]

theorem makeBallotZ_eq (σ : RState) (bal lt : w32) : makeBallotZ σ bal lt =
    if σ.isLeader ∧ (max (max (sint.Z bal) (sint.Z lt)) 0 / (nR : Int) + 1) * (nR : Int) + σ.id <
        sint.Z σ.maxRecvBallot then
      (max (max (sint.Z bal) (sint.Z lt)) 0 / (nR : Int) + 1) * (nR : Int) + σ.id +
        (nR : Int) * ((sint.Z σ.maxRecvBallot - ((max (max (sint.Z bal) (sint.Z lt)) 0 / (nR : Int) + 1) *
          (nR : Int) + σ.id) + (nR : Int) - 1) / (nR : Int))
    else (max (max (sint.Z bal) (sint.Z lt)) 0 / (nR : Int) + 1) * (nR : Int) + σ.id := rfl

section heap
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [go.Semantics]
variable [EpCfg]
variable [epaxos.Assumptions] [HasExt netExt] [π : NetProtoGS]
variable [state.Assumptions] [github_com.emirpasic.gods.maps.treemap.Assumptions] [TH : StateTreemap GF]

/-- `nextBallot(inst, lastTried)` (`inst.bal` read). -/
theorem Replica.nextBallot.wp_proof
    (γ : EpNames) (i : Nat) (r rr : Loc) (L : List GoString) (p : FwPtrs)
    (σ : RState) (hid : σ.id = i) (pt : Loc) (y : epaxos.Instance) (dq : DFrac) (lt : w32) :
    {{ pkgInit_epaxos (GF := GF) ∗ efld r go!"Replica" ↦□ rr ∗ fwRO γ rr i L p ∗ pt ↦{dq} y ∗
        efld r go!"IsLeader" ↦ σ.isLeader ∗ efld r go!"maxRecvBallot" ↦ σ.maxRecvBallot }}
      (App (App (Val (r @!! go.GoType.PointerType epaxos.Replica.ty @!! go!"nextBallot"))
        (Val #pt)) (Val #lt))
    {{ RET (PairV #((nextBallot σ y.bal' lt).getD (W32 0)) #(nextBallot σ y.bal' lt).isSome);
        pt ↦{dq} y ∗ efld r go!"IsLeader" ↦ σ.isLeader ∗
        efld r go!"maxRecvBallot" ↦ σ.maxRecvBallot }} := by
  wp_start as ⟨#Hrr, #Hfro, Hpt, Hlead, Hmrb⟩
  ihave ⟨#HN, -, #HId, -, -, -, -, -, -, -, -, -, -, %HLn⟩ := fwRO_fields _ _ _ _ _ $$ Hfro
  have hL5 : L.length = nR := HLn.1
  have hi : i < nR := by have := HLn.2; rw [hL5] at this; exact this
  have hnR5 := nR_ge
  have hnR7 := nR_le
  rw [hL5]
  ihave %Hptnn := typedPointsto_not_null _ _ _ $$ Hpt
  iStructNamed Hpt
  wp_auto
  wp_join iprop(b_ptr ↦ W64 (max (sint.Z y.bal') (sint.Z lt))) with [b lastTried] as Hb
  · have h : sint.Z y.bal' < sint.Z lt := by word
    rw [Int.max_eq_right (Int.le_of_lt h)]
    iframe
  · have h : sint.Z lt ≤ sint.Z y.bal' := by word
    rw [Int.max_eq_left h]
    iframe
  wp_join iprop(b_ptr ↦ W64 (max (max (sint.Z y.bal') (sint.Z lt)) 0)) with [Hb] as Hb
  · have h : max (sint.Z y.bal') (sint.Z lt) < 0 := by
      have := Int.le_max_left (sint.Z y.bal') (sint.Z lt)
      have := Int.le_max_right (sint.Z y.bal') (sint.Z lt)
      word
    rw [Int.max_eq_right (Int.le_of_lt h)]
    iframe
  · have h : 0 ≤ max (sint.Z y.bal') (sint.Z lt) := by
      have := Int.le_max_left (sint.Z y.bal') (sint.Z lt)
      have := Int.le_max_right (sint.Z y.bal') (sint.Z lt)
      word
    rw [Int.max_eq_left h]
    iframe
  -- the first candidate
  have hb0 : 0 ≤ max (max (sint.Z y.bal') (sint.Z lt)) 0 := Int.le_max_right _ _
  have hb1 : max (max (sint.Z y.bal') (sint.Z lt)) 0 < 2 ^ 31 := by
    have := Int.max_le.mpr ⟨Int.max_le.mpr ⟨(show sint.Z y.bal' ≤ 2^31 - 1 by word),
      (show sint.Z lt ≤ 2^31 - 1 by word)⟩, (show (0:Int) ≤ 2^31 - 1 by decide)⟩
    omega
  rw [sintZ_nR, if_neg (by omega)]
  try wp_auto
  have hn0 : sint.Z ((BitVec.sdiv (W64 (max (max (sint.Z y.bal') (sint.Z lt)) 0)) (W64 (nR : Int)) +
      W64 1) * W64 (nR : Int) + W64 (sint.Z (W32 (i : Int)))) =
      (max (max (sint.Z y.bal') (sint.Z lt)) 0 / (nR : Int) + 1) * (nR : Int) + i := by
    generalize max (max (sint.Z y.bal') (sint.Z lt)) 0 = bZ at hb0 hb1 ⊢
    rcases nR_cases with h | h <;> (rw [h] at hi ⊢; push_cast; word)
  generalize ((BitVec.sdiv (W64 (max (max (sint.Z y.bal') (sint.Z lt)) 0)) (W64 (nR : Int)) +
      W64 1) * W64 (nR : Int) + W64 (sint.Z (W32 (i : Int)))) = n0 at hn0 ⊢
  generalize hbz : max (max (sint.Z y.bal') (sint.Z lt)) 0 = bZ at hb0 hb1 hn0
  have hZ : makeBallotZ σ y.bal' lt =
      if σ.isLeader ∧ sint.Z n0 < sint.Z σ.maxRecvBallot then
        sint.Z n0 + (nR : Int) * ((sint.Z σ.maxRecvBallot - sint.Z n0 + (nR : Int) - 1) / (nR : Int))
      else sint.Z n0 := by
    rw [makeBallotZ_eq, hbz, hid, hn0]
  have hmrb := (show -2^31 ≤ sint.Z σ.maxRecvBallot ∧ sint.Z σ.maxRecvBallot < 2^31 by
    constructor <;> word)
  have hn0b : 0 ≤ sint.Z n0 ∧ sint.Z n0 < 2^31 + 16 := by
    rw [hn0]; rcases nR_cases with h | h <;> (rw [h] at hi ⊢; push_cast; constructor <;> omega)
  wp_join iprop(∃ nf : w64, n_ptr ↦ nf ∗ r_ptr ↦ r ∗ efld r go!"maxRecvBallot" ↦ σ.maxRecvBallot ∗
      ⌜sint.Z nf = makeBallotZ σ y.bal' lt⌝) at (if: _ then _ else _) with [n r Hmrb]
      as ⟨%nf, n, r, Hmrb, %Hnf⟩
  · rcases hl : σ.isLeader
    · wp_auto
      wp_join_done
      iexists n0; iframe; ipureintro; rw [hZ, hl]; simp
    · wp_auto
      ihave HL : (∃ (m : Nat) (nf : w64), "n" ∷ n_ptr ↦ nf ∗
          "%Hm" ∷ ⌜sint.Z nf = sint.Z n0 + (nR : Int) * m ∧
            (m = 0 ∨ sint.Z n0 + (nR : Int) * ((m : Int) - 1) < sint.Z σ.maxRecvBallot)⌝ : IProp GF)
          $$ [n]
      · iexists 0, n0; iframe; ipureintro; exact ⟨by omega, Or.inl rfl⟩
      wp_for HL
      wp_if_destruct
      · wp_for_post
        iframe
        iexists m + 1, nf + W64 (nR : Int)
        iframe
        ipureintro
        have he : sint.Z (W64 (sint.Z σ.maxRecvBallot)) = sint.Z σ.maxRecvBallot := by word
        rw [he] at Hif
        have hs : sint.Z (nf + W64 (nR : Int)) = sint.Z nf + nR := by
          have := Hm.1; word
        rw [hs, Hm.1]
        constructor
        · push_cast; rw [Int.mul_add, Int.mul_one]; omega
        · right; push_cast; rw [Int.add_sub_cancel]; omega
      · wp_join_done
        iexists nf; iframe; ipureintro
        rw [hZ, hl]
        have he : sint.Z (W64 (sint.Z σ.maxRecvBallot)) = sint.Z σ.maxRecvBallot := by word
        rw [he] at Hif
        have key := Hm
        by_cases hc : sint.Z n0 < sint.Z σ.maxRecvBallot
        · rw [if_pos ⟨rfl, hc⟩]
          rcases nR_cases with hN | hN <;> simp only [hN] at key ⊢ <;> (try push_cast at key ⊢) <;>
            omega
        · rw [if_neg (fun h => hc h.2)]
          rcases nR_cases with hN | hN <;> simp only [hN] at key ⊢ <;> (try push_cast at key ⊢) <;>
            omega
  have hm : sint.Z (W64 2147483647) = 2 ^ 31 - 1 := by word
  rw [hm]
  ihave Hpt : pt ↦{dq} y $$ [Cmds bal vbal Status Seq Deps lb Index Lowlink bfilter proposeTime id]
  · iapply typedPointsto_combine _ _ _ Hptnn
    simp only [TypedPointsto.typedPointstoDef]
    iframe
  wp_if_destruct
  · have hnb : nextBallot σ y.bal' lt = none := by
      unfold nextBallot; rw [if_pos (by rw [← Hnf]; exact Hif)]
    rw [hnb]
    simp only [Option.getD_none, Option.isSome_none]
    iapply HΦ; iframe
  · have hnb : nextBallot σ y.bal' lt = some (W32 (sint.Z nf)) := by
      unfold nextBallot; rw [if_neg (by rw [← Hnf]; exact Hif), Hnf]
    rw [hnb]
    simp only [Option.getD_some, Option.isSome_some]
    iapply HΦ; iframe

end heap

end Perennial.github_com.imdea_software.swiftpaxos_epaxos
