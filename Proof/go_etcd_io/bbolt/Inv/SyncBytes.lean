/-
**The file's bytes for `DB.Sync`** (R4-A, `fdatasync.spec` at the coverage `whole`): the idle writer side's page-cache bytes
(the metas, `metaOsBytes`; the `W` slots and its half of the synced freelist page, `wBytesX`) and the
store's (its slots, its half of the freelist page: `store_borrow`), whole pages (`wdbOK`, the file
system not failing), as one run of the file's bytes from offset 0, `size` long; and back, from any run
holding the same values (the sync makes the bytes durable without changing their values). The
forward direction is `close_file_bytes`' (`Open/CloseFile.lean`); the run here is split back into the
same pieces.
-/
module

public import Proof.go_etcd_io.bbolt.Open.CloseBytes
public import Proof.go_etcd_io.bbolt.Open.CloseFlx

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt

section syncbytes
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [hos : HasExt fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- A list without repeats whose members are in `W` is, up to order, a prefix of it. -/
theorem perm_append_of_sub : ∀ (S W : List Nat), S.Nodup → (∀ s ∈ S, s ∈ W) →
    ∃ R : List Nat, W.Perm (S ++ R)
  | [], W, _, _ => ⟨W, .rfl⟩
  | a :: S, W, hn, hs => by
    have ha : a ∈ W := hs a (List.mem_cons_self ..)
    have hn' := List.nodup_cons.1 hn
    obtain ⟨R, hR⟩ := perm_append_of_sub S (W.erase a) hn'.2 (fun s h =>
      (List.mem_erase_of_ne (by rintro rfl; exact hn'.1 h)).2 (hs s (List.mem_cons_of_mem _ h)))
    exact ⟨R, (List.perm_cons_erase ha).trans (hR.cons a)⟩

/-- `n` page-long slots, flattened: `4096 · n` bytes. -/
theorem flatMap_slots_len (g : Nat → List w8) :
    ∀ n, (∀ s, s < n → (g s).length = 4096) → ((List.range' 0 n).flatMap g).length = 4096 * n
  | 0, _ => by simp
  | n + 1, hg => by
    rw [show List.range' 0 (n + 1) = List.range' 0 n ++ List.range' (0 + n) 1 from
          List.range'_append_1.symm, List.flatMap_append, List.range'_one, List.flatMap_cons,
        List.flatMap_nil, List.append_nil, Nat.zero_add, List.length_append,
        flatMap_slots_len g n (fun s hs => hg s (by omega)), hg n (by omega)]
    omega

/-- **The file's first `4096 · n` bytes as slots `0 … n - 1`** (`osSlots_range` backwards): any run
whose values are the slots' `g`. -/
theorem osSlots_range_rev (p : BFile) (g : Nat → List w8) :
    ∀ n, (∀ s, s < n → (g s).length = 4096) → ∀ ys : List ByteG,
    ys.map Prod.fst = (List.range' 0 n).flatMap g →
    bBytes (GF := GF) p 0 (DFrac.own 1) ys ⊢ [∗list] s ∈ List.range n, osSlot p s (g s)
  | 0, _, ys, h => by
    have : ys = [] := by
      have := congrArg List.length h
      simp only [List.length_map, List.range'_zero, List.flatMap_nil, List.length_nil] at this
      exact List.eq_nil_of_length_eq_zero this
    subst this
    rw [List.range_zero]
    iintro -
    iapply BigSepL.bigSepL_nil.2; iempintro
  | n + 1, hg, ys, h => by
    have hfm : (List.range' 0 (n + 1)).flatMap g = (List.range' 0 n).flatMap g ++ g n := by
      rw [show List.range' 0 (n + 1) = List.range' 0 n ++ List.range' (0 + n) 1 from
            List.range'_append_1.symm, List.flatMap_append, List.range'_one, List.flatMap_cons,
          List.flatMap_nil, List.append_nil, Nat.zero_add]
    have hl := flatMap_slots_len g n (fun s hs => hg s (by omega))
    rw [hfm] at h
    have htake : (ys.take (4096 * n)).map Prod.fst = (List.range' 0 n).flatMap g := by
      rw [List.map_take, h, ← hl, List.take_left]
    have hdrop : (ys.drop (4096 * n)).map Prod.fst = g n := by
      rw [List.map_drop, h, ← hl, List.drop_left]
    have htl : (ys.take (4096 * n)).length = 4096 * n := by
      rw [← List.length_map (f := Prod.fst), htake, hl]
    rw [List.range_succ, ← List.take_append_drop (4096 * n) ys]
    iintro H
    icases osBytes_split' p 0 _ (ys.take (4096 * n)) (ys.drop (4096 * n)) $$ H with ⟨Ha, Hb⟩
    iapply BigSepL.bigSepL_append.2
    isplitl [Ha]
    · iapply osSlots_range_rev p g n (fun s hs => hg s (by omega)) _ htake $$ Ha
    · iapply BigSepL.bigSepL_singleton.2
      unfold osSlot
      iexists ys.drop (4096 * n)
      rw [Nat.zero_add, htl]
      iframe Hb
      ipureintro; exact hdrop

/-- **Slots 0 and 1 as the metas' bytes** (`metaOsBytes_slots` backwards). -/
theorem metaOsBytes_of_slots (p : BFile) (C : CommitSt) (h0 : C.m0.length = 4096) :
    osSlot (GF := GF) p 0 C.m0 ∗ osSlot p 1 C.m1 ⊢ metaOsBytes p (DFrac.own 1) C := by
  unfold osSlot metaOsBytes
  iintro ⟨⟨%xs, Hx, %hx⟩, ⟨%ys, Hy, %hy⟩⟩
  have hxl : xs.length = 4096 := by rw [← List.length_map (f := Prod.fst), hx, h0]
  iexists xs ++ ys
  isplitl [Hx Hy]
  · iapply osBytes_app' p 0 _ xs ys
    rw [Nat.mul_zero] at *
    iframe Hx
    rw [Nat.zero_add, hxl]; iexact Hy
  · ipureintro; rw [List.map_append, hx, hy]

/-- **The file's bytes, for `DB.Sync`** (see the file header): the metas, the writer side's `W` slots
and its half of the synced freelist page, the store's slots `bs` and its half of the freelist page,
of an idle writer side `w` (`wdbOK`) whose file is whole pages (`hal`), as one run from offset 0,
`w.m.size` long; and back from any run holding the same values. -/
theorem sync_file_bytes (p : BFile) (w : WDb) (hok : wdbOK w) (bs : Nat → List w8)
    (hmo : w.C.metaOk) (hbs : ∀ s ∈ slotsOf w.C w.fl, 2 ≤ s ∧ (bs s).length = 4096)
    (hfx : ∀ f, w.C.flpg = some f → ∀ s ∈ flExt bs f, (bs s).length = 4096)
    (h2 : 2 ≤ w.m.size / 4096) (hal : w.m.size % 4096 = 0) :
    metaOsBytes (GF := GF) p (DFrac.own 1) w.C ∗
      wBytesX p w.W (flxS w.C w.fl w.wb) w.wb w.m.size ∗
      ([∗list] s ∈ slotsOf w.C w.fl, osSlot p s (bs s)) ∗
      ([∗list] s ∈ flxS w.C w.fl bs, osSlotH p s (bs s)) ⊢
    ∃ xs : List ByteG, bBytes p 0 (DFrac.own 1) xs ∗ ⌜xs.length = w.m.size⌝ ∗
      (∀ ys : List ByteG, ⌜ys.map Prod.fst = xs.map Prod.fst⌝ -∗ bBytes p 0 (DFrac.own 1) ys -∗
        metaOsBytes p (DFrac.own 1) w.C ∗
        wBytesX p w.W (flxS w.C w.fl w.wb) w.wb w.m.size ∗
        ([∗list] s ∈ slotsOf w.C w.fl, osSlot p s (bs s)) ∗
        ([∗list] s ∈ flxS w.C w.fl bs, osSlotH p s (bs s))) := by
  have hwx := wdbOK_flxS w hok
  iintro ⟨Hmob, Hwb, HS, HX⟩
  iunfold wBytesX at Hwb
  icases Hwb with ⟨Hwb0, Hwbx⟩
  -- the two halves of the synced freelist page have the same extent (as in `DB.Close`)
  icases flxS_agree_same p w.C w.fl bs w.wb (fun f hf _ => hfx f hf)
    (fun f hf hp s hs => by
      have : s ∈ flxS w.C w.fl w.wb := by unfold flxS; rw [hf]; simp only [hp, ↓reduceIte]; exact hs
      exact (hwx s this).2.2) $$ [HX Hwbx] with ⟨HX, Hwbx, %hag⟩
  · iframe
  have hXe : flxS w.C w.fl bs = flxS w.C w.fl w.wb := by
    unfold flxS
    rcases hf : w.C.flpg with _ | f
    · rfl
    · by_cases hp : f ∈ pendSlots w.fl
      · simp only [hp, ↓reduceIte]
      · simp only [hp, ↓reduceIte]; exact ((hag f hf hp).1).symm
  rw [hXe]
  generalize hX : flxS w.C w.fl w.wb = X at *
  have hXl : ∀ s ∈ X, (w.wb s).length = (bs s).length := by
    intro s hs0
    rw [(hwx s hs0).2.2]
    have hs : s ∈ flxS w.C w.fl w.wb := hX ▸ hs0
    rcases hf : w.C.flpg with _ | f
    · unfold flxS at hs; rw [hf] at hs; cases hs
    · refine (hfx f hf s ?_).symm
      unfold flxS at hs; rw [hf] at hs
      by_cases hp : f ∈ pendSlots w.fl
      · simp only [hp, ↓reduceIte] at hs; cases hs
      · simp only [hp, ↓reduceIte] at hs; rw [← (hag f hf hp).1]; exact hs
  have hXin : ∀ s ∈ X, s ∈ w.W ∧ 4096 * (s + 1) ≤ w.m.size := by
    intro s hs; exact ⟨(hwx s hs).1, (hwx s hs).2.1⟩
  icases osSlotsH_join p w.wb bs X hXl $$ [Hwbx HX] with ⟨HXw, %hXbs⟩
  · iframe
  -- the slots
  have hsz : w.m.size = 4096 * (w.m.size / 4096) := by omega
  generalize hn : w.m.size / 4096 = n at *
  have hWS : ∀ s, s ∈ wSlots n w.C w.fl → s ∈ w.W := by
    intro s hs
    obtain ⟨a, b, c⟩ := (mem_wSlots _ _ _ s).1 hs
    refine (wdbOK_mem_W w hok s).2 ⟨a, ?_, c⟩
    have := Nat.le_max_right (mapLen w.ms) w.m.size
    have : n ≤ max (mapLen w.ms) w.m.size / 4096 := by
      rw [← hn]; exact Nat.div_le_div_right this
    omega
  have hSb : ∀ s ∈ slotsOf w.C w.fl, 2 ≤ s ∧ s < n := by
    intro s hs
    refine ⟨(hbs s hs).1, ?_⟩
    have h1 := hok.2.2.2.2.2.2.2.2.2.2.1 s ((mem_slotsOf _ _ s).1 hs)
    have h3 := hok.2.2.1
    have : w.C.hwm ≤ n := by
      rw [← hn]; exact (Nat.le_div_iff_mul_le (by decide)).2 (by omega)
    omega
  have hP := slots_partition n (slotsOf w.C w.fl) (wSlots n w.C w.fl) h2 (slotsOf_nodup _ _)
    (wSlots_nodup _ _ _) hSb (fun s => mem_wSlots _ _ _ s)
  have hWin : ∀ s ∈ wSlots n w.C w.fl, 4096 * (s + 1) ≤ w.m.size := by
    intro s hs; have := ((mem_wSlots _ _ _ s).1 hs).2.1; omega
  -- `W` but `X`, then `X`, holds the `W` slots inside the file (and more, outside it)
  obtain ⟨R, hR⟩ := perm_append_of_sub (wSlots n w.C w.fl)
    (w.W.filter (fun s => decide (s ∉ X)) ++ X) (wSlots_nodup _ _ _)
    (fun s hs => mem_filter_append _ _ s (hWS s hs))
  have hWsplit : wBytes (GF := GF) p (w.W.filter (fun s => decide (s ∉ X)) ++ X) w.wb w.m.size ⊣⊢
      ([∗list] s ∈ wSlots n w.C w.fl, osSlot p s (w.wb s)) ∗ wBytes p R w.wb w.m.size := by
    refine (show wBytes (GF := GF) p (w.W.filter (fun s => decide (s ∉ X)) ++ X) w.wb w.m.size ⊣⊢
        wBytes p (wSlots n w.C w.fl ++ R) w.wb w.m.size from by
      unfold wBytes; exact BigSepL.bigSepL_perm hR).trans ?_
    refine (show wBytes (GF := GF) p (wSlots n w.C w.fl ++ R) w.wb w.m.size ⊣⊢
        wBytes p (wSlots n w.C w.fl) w.wb w.m.size ∗ wBytes p R w.wb w.m.size from by
      unfold wBytes; exact BigSepL.bigSepL_append).trans ?_
    exact ⟨sep_mono (wBytes_inside p _ w.wb w.m.size hWin).1 .rfl,
      sep_mono (wBytes_inside p _ w.wb w.m.size hWin).2 .rfl⟩
  have hWX : wBytes (GF := GF) p (w.W.filter (fun s => decide (s ∉ X)) ++ X) w.wb w.m.size ⊣⊢
      wBytes p (w.W.filter (fun s => decide (s ∉ X))) w.wb w.m.size ∗
        [∗list] s ∈ X, osSlot p s (w.wb s) := by
    refine (show wBytes (GF := GF) p (w.W.filter (fun s => decide (s ∉ X)) ++ X) w.wb w.m.size ⊣⊢
        wBytes p (w.W.filter (fun s => decide (s ∉ X))) w.wb w.m.size ∗ wBytes p X w.wb w.m.size from by
      unfold wBytes; exact BigSepL.bigSepL_append).trans ?_
    exact ⟨sep_mono .rfl (wBytes_inside p X w.wb w.m.size (fun s hs => (hXin s hs).2)).1,
      sep_mono .rfl (wBytes_inside p X w.wb w.m.size (fun s hs => (hXin s hs).2)).2⟩
  ihave HW := hWX.2 $$ [Hwb0 HXw]
  · iframe
  icases hWsplit.1 $$ HW with ⟨HSw, HR⟩
  -- each slot's bytes, as `closeSlot`'s
  have hcs : ∀ s ∈ slotsOf w.C w.fl, closeSlot w.C w.fl bs w.wb s = bs s := by
    intro s hs
    have := (hbs s hs).1
    unfold closeSlot; rw [if_neg (by omega), if_neg (by omega), if_pos hs]
  have hcw : ∀ s ∈ wSlots n w.C w.fl, closeSlot w.C w.fl bs w.wb s = w.wb s := by
    intro s hs
    obtain ⟨a, -, c⟩ := (mem_wSlots _ _ _ s).1 hs
    unfold closeSlot; rw [if_neg (by omega), if_neg (by omega), if_neg c]
  have hlen : ∀ s, s < n → (closeSlot w.C w.fl bs w.wb s).length = 4096 := by
    intro s hs
    unfold closeSlot
    by_cases h0 : s = 0
    · rw [if_pos h0]; exact hmo.1
    rw [if_neg h0]
    by_cases h1 : s = 1
    · rw [if_pos h1]; exact hmo.2.1
    rw [if_neg h1]
    by_cases h2' : s ∈ slotsOf w.C w.fl
    · rw [if_pos h2']; exact (hbs s h2').2
    · rw [if_neg h2']
      exact hok.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 s (hWS s ((mem_wSlots _ _ _ s).2 ⟨by omega, hs, h2'⟩))
        (by omega)
  have hslots : ([∗list] s ∈ List.range n, osSlot (GF := GF) p s (closeSlot w.C w.fl bs w.wb s)) ⊣⊢
      osSlot p 0 w.C.m0 ∗ osSlot p 1 w.C.m1 ∗
        ([∗list] s ∈ slotsOf w.C w.fl, osSlot p s (bs s)) ∗
        ([∗list] s ∈ wSlots n w.C w.fl, osSlot p s (w.wb s)) := by
    refine (BigSepL.bigSepL_perm hP).symm.trans ?_
    refine BigSepL.bigSepL_cons.trans ?_
    refine (sep_congr (by unfold closeSlot; simp only [↓reduceIte]; exact .rfl) .rfl).trans ?_
    refine (sep_congr .rfl BigSepL.bigSepL_cons).trans ?_
    refine (sep_congr .rfl (sep_congr (by
      unfold closeSlot; simp only [show (1 : Nat) ≠ 0 from by decide, ↓reduceIte]; exact .rfl) .rfl)).trans ?_
    refine sep_congr .rfl (sep_congr .rfl (BigSepL.bigSepL_append.trans (sep_congr ?_ ?_)))
    · exact ⟨bigSepL_mono_mem' fun s hs => by rw [hcs s hs],
        bigSepL_mono_mem' fun s hs => by rw [hcs s hs]⟩
    · exact ⟨bigSepL_mono_mem' fun s hs => by rw [hcw s hs],
        bigSepL_mono_mem' fun s hs => by rw [hcw s hs]⟩
  icases metaOsBytes_slots p w.C hmo.1 hmo.2.1 $$ Hmob with ⟨H0, H1⟩
  ihave Hall := hslots.2 $$ [H0 H1 HS HSw]
  · iframe
  icases osSlots_range p (closeSlot w.C w.fl bs w.wb) n hlen $$ Hall with ⟨%xs, Hxs, %hxs⟩
  iexists xs
  iframe Hxs
  isplitr
  · ipureintro; rw [hxs.2, hsz]
  iintro %ys %hys Hys
  ihave Hall := osSlots_range_rev p (closeSlot w.C w.fl bs w.wb) n hlen ys (by rw [hys, hxs.1]) $$ Hys
  icases hslots.1 $$ Hall with ⟨H0, H1, HS, HSw⟩
  ihave Hmob := metaOsBytes_of_slots p w.C hmo.1 $$ [H0 H1]
  · iframe
  ihave HW := hWsplit.2 $$ [HSw HR]
  · iframe
  icases hWX.1 $$ HW with ⟨Hwb0, HXw⟩
  icases osSlots_halves p w.wb X $$ HXw with ⟨HX1, HX2⟩
  iframe Hmob HS
  isplitl [Hwb0 HX1]
  · iunfold wBytesX; iframe
  · iapply bigSepL_mono_mem' (fun s hs => by rw [hXbs s hs]) $$ HX2

end syncbytes

end bbolt
end EtcdGrove
end Perennial
