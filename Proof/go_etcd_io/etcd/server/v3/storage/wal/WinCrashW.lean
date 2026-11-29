/- Lean-first (no Rocq counterpart).

# The crash condition across a truncate from a window (I3b, `wal-tc7`; pure)

The truncate's first step from any tail (exact or in a window) and its landing, as the layouts'
static relations take them (W1-L: the crash steps decode over the new layout's own candidates,
`tailCrashStep_any`/`crashOkA_tailRep`; the old `crashOkA_rz`/`crashOkA_rzStart`, which moved W1 back to
the exact tail through the resize stamps, are deleted):

* `segBytesX_rzSeg`: the announced tail's bytes past the write position;
* `rzLand`, `segBytesX_rzLand`: the landed tail's.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.WinCrash
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.RzStepPure

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace WalFs

open Iris Fs WalEnc go_etcd_io.raft.v3

section winw
variable [GooseExts]

theorem tcz_pc {m : OsMeta} (h : m.TcZ) {z b : Nat} (hz : m.zf = some z) (hzb : z ≤ b)
    (hsb : m.size ≤ b) : m.pc b = some [((0 : w8), 0)] := by
  unfold OsMeta.pc
  cases ht : m.tc !! b with
  | some c => rw [h.2 z b c hz hzb hsb ht]
  | none => simp [hz, hzb]

/-- The truncate's first step's bytes, below the target the old ones, from it on with the zero
stamped `n` appended (`rzSeg`'s). -/
theorem rzBytes_getElem {bs : List ByteG} {tg n k : Nat} (htg : tg ≤ bs.length)
    (hk : k < (bs.take tg ++ rsAnn n (bs.drop tg)).length) :
    (bs.take tg ++ rsAnn n (bs.drop tg))[k] =
      if k < tg then bs[k]'(by simp at hk; omega)
      else ((bs[k]'(by simp at hk; omega)).1, (bs[k]'(by simp at hk; omega)).2 ++ [((0 : w8), n)]) := by
  by_cases hkt : k < tg
  · rw [if_pos hkt, List.getElem_append_left (by simp; omega), List.getElem_take]
  · rw [if_neg hkt, List.getElem_append_right (by simp; omega)]
    simp only [rsAnn, List.getElem_map, List.getElem_drop, List.length_take, Nat.min_eq_left htg]
    have e : tg + (k - tg) = k := by omega
    simp only [e]

/-- `pcRunN` of an `OsMeta` that knows each byte's candidates as another, changed (`F`). -/
theorem pcRunN_map {m m' : OsMeta} {F : Nat → Cands → Cands} :
    ∀ {b k : Nat}, (∀ j, b ≤ j → j < b + k → m'.pc j = (m.pc j).map (F j)) →
      ∀ i, (pcRunN m' b k)[i]? = ((pcRunN m b k)[i]?).map (fun y => (y.1, F (b + i) y.2))
  | _, 0, _, i => by simp [pcRunN]
  | b, k + 1, h, i => by
    have hb := h b (Nat.le_refl _) (by omega)
    have ih := pcRunN_map (m := m) (m' := m') (F := F) (b := b + 1) (k := k)
      (fun j h1 h2 => h j (by omega) (by omega))
    unfold pcRunN
    cases hc : m.pc b with
    | none => rw [hc] at hb; simp [hb]
    | some c =>
      rw [hc] at hb
      simp only [Option.map_some] at hb
      rw [hb]
      cases i with
      | zero => simp
      | succ i =>
        simp only [List.getElem?_cons_succ]
        rw [ih i, show b + 1 + i = b + (i + 1) by omega]

/-- **The tail's ghost bytes past the size, as a truncate's first step announces them**: what the
`OsMeta` knew, with the zero stamped `n` appended inside the announced range. -/
theorem rzMeta_pc {m : OsMeta} {tg n j : Nat} (hzf : ∀ z, m.zf = some z → m.size ≤ z)
    (hj : m.size ≤ j) :
    (rzMeta true m tg n).pc j = (m.pc j).map (fun c =>
      if min m.size tg ≤ j ∧ j < rsHi true m.size tg then c ++ [((0 : w8), n)] else c) := by
  have hz' : (rzMeta true m tg n).zf = m.zf.map
      (fun z => if min m.size tg < rsHi true m.size tg then max z (rsHi true m.size tg) else z) := rfl
  by_cases hin : min m.size tg ≤ j ∧ j < rsHi true m.size tg
  · have htc : (rzMeta true m tg n).tc !! j = (m.pc j).map (· ++ [((0 : w8), n)]) := by
      show rsTail true m tg m.size n [] !! j = _
      rw [rsTail_lookup, if_pos ⟨hin.1, hin.2, hj⟩, if_neg (by omega)]
    cases hp : m.pc j with
    | some c =>
      unfold OsMeta.pc; rw [htc, hp]; simp [hin]
    | none =>
      rw [hp] at htc
      unfold OsMeta.pc at hp ⊢
      rw [htc, hz']
      simp only [Option.map_none]
      cases ht : m.tc !! j with
      | some c => rw [ht] at hp; cases hp
      | none =>
        rw [ht] at hp
        cases hz : m.zf with
        | none => rfl
        | some z =>
          rw [hz] at hp
          simp only at hp
          split at hp
          · cases hp
          · simp only [Option.map_some, if_pos (show min m.size tg < rsHi true m.size tg by omega)]
            rw [if_neg (by omega)]
  · have htc : (rzMeta true m tg n).tc !! j = m.tc !! j := by
      show rsTail true m tg m.size n [] !! j = _
      rw [rsTail_lookup, if_neg (fun h => hin ⟨h.1, h.2.1⟩), announce_tc,
        if_neg (by simp only [inRange, Bool.and_eq_true, decide_eq_true_eq]; omega)]
    unfold OsMeta.pc
    rw [htc, hz']
    cases ht : m.tc !! j with
    | some c => simp [hin]
    | none =>
      cases hz : m.zf with
      | none => rfl
      | some z =>
        simp only [Option.map_some]
        by_cases hzj : z ≤ j
        · rw [if_pos hzj]; simp only [Option.map_some, hin, if_false]
          rw [if_pos (by split <;> omega)]
        · rw [if_neg hzj]; simp only [Option.map_none]
          rw [if_neg (by split <;> omega)]

/-- **`segBytesX` across a truncate's first step** (`rzSeg`): as long, each byte's candidates the
old ones or with the truncate's zero (stamped `n > 0`, a stamp `rzMeta` knows) appended. -/
theorem segBytesX_rzSeg {g0 : SegG} {tg n : Nat} (hn : 0 < n) (htg : tg ≤ g0.om.size)
    (hlen : g0.bs.length = g0.om.size) (hhi : g0.om.size ≤ g0.om.hi)
    (hzf : ∀ z, g0.om.zf = some z → g0.om.size ≤ z) :
    (segBytesX (rzSeg g0 true tg n)).length = (segBytesX g0).length ∧
    ∀ b, b < (segBytesX g0).length → RzCands (rzSeg g0 true tg n).om.rz
      ((segBytesX g0).getD b (0, [])).2 ((segBytesX (rzSeg g0 true tg n)).getD b (0, [])).2 := by
  have hl := rzSeg_length g0 true tg n
  have hhi' : (rzSeg g0 true tg n).om.hi = g0.om.hi := by
    show max g0.om.hi tg = _; omega
  have hpc := pcRunN_map (m := g0.om) (m' := (rzSeg g0 true tg n).om)
    (F := fun j c => if min g0.om.size tg ≤ j ∧ j < rsHi true g0.om.size tg then c ++ [((0 : w8), n)]
      else c) (b := g0.bs.length) (k := g0.om.hi - g0.bs.length)
    (fun j h1 _ => rzMeta_pc hzf (by omega))
  have hrun : ∀ i, (pcRun (rzSeg g0 true tg n).om (rzSeg g0 true tg n).bs.length)[i]? =
      ((pcRun g0.om g0.bs.length)[i]?).map (fun y => (y.1,
        if min g0.om.size tg ≤ g0.bs.length + i ∧ g0.bs.length + i < rsHi true g0.om.size tg then
          y.2 ++ [((0 : w8), n)] else y.2)) := by
    intro i; unfold pcRun; rw [hl, hhi']; exact hpc i
  generalize hR : pcRun (rzSeg g0 true tg n).om (rzSeg g0 true tg n).bs.length = R at hrun
  generalize hR0 : pcRun g0.om g0.bs.length = R0 at hrun
  have hRl : R.length = R0.length := by
    apply Nat.le_antisymm
    · have h := hrun R0.length
      rw [List.getElem?_eq_none (Nat.le_refl _), Option.map_none] at h
      exact List.getElem?_eq_none_iff.1 h
    · have h := hrun R.length
      rw [List.getElem?_eq_none (Nat.le_refl _)] at h
      exact List.getElem?_eq_none_iff.1 (Option.map_eq_none_iff.1 h.symm)
  have hX : segBytesX (rzSeg g0 true tg n) = (rzSeg g0 true tg n).bs ++ R := by rw [← hR]; rfl
  have hX0 : segBytesX g0 = g0.bs ++ R0 := by rw [← hR0]; rfl
  have hmin : min g0.om.size tg = tg := Nat.min_eq_right htg
  refine ⟨by rw [hX, hX0, List.length_append, List.length_append, hl, hRl], fun b hb => ?_⟩
  have hrz : n ∈ (rzSeg g0 true tg n).om.rz := by simp [rzSeg, rzMeta]
  rw [hX, hX0]
  by_cases hbs : b < g0.bs.length
  · have hbr : b < (rzSeg g0 true tg n).bs.length := by omega
    have hbr' : b < (g0.bs.take tg ++ rsAnn n (g0.bs.drop tg)).length := by
      simp only [rzSeg, hmin] at hbr; exact hbr
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left hbs, List.getElem?_eq_getElem hbs,
      List.getD_eq_getElem?_getD, List.getElem?_append_left hbr, List.getElem?_eq_getElem hbr]
    simp only [Option.getD_some]
    have e : (rzSeg g0 true tg n).bs[b]'hbr = (g0.bs.take tg ++ rsAnn n (g0.bs.drop tg))[b]'hbr' := by
      simp only [rzSeg, hmin]
    rw [e, rzBytes_getElem (by omega) hbr']
    split
    · exact .inl rfl
    · exact .inr ⟨n, hn, hrz, rfl⟩
  · have hi := hrun (b - g0.bs.length)
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega),
      List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl]
    cases hy : R0[b - g0.bs.length]? with
    | none =>
      exfalso
      have := List.getElem?_eq_none_iff.1 hy
      rw [hX0, List.length_append] at hb; omega
    | some y =>
      rw [hy] at hi
      rw [hi]
      simp only [Option.map_some, Option.getD_some]
      split
      · exact .inr ⟨n, hn, hrz, rfl⟩
      · exact .inl rfl

/-- The tail as a truncate to `tg` landed (`rsPostK true`: the owner's half, which knows the cut-off
bytes' candidates and the stamp `n`), its bytes those below the target. -/
def rzLand (g0 : SegG) (tg n : Nat) : SegG :=
  { g0 with om := rsPostK true true g0.om tg tg n (g0.bs.drop tg), bs := g0.bs.take tg }

theorem pcRunN_congr {m m' : OsMeta} : ∀ {b k : Nat},
    (∀ j, b ≤ j → j < b + k → m'.pc j = m.pc j) → pcRunN m' b k = pcRunN m b k
  | _, 0, _ => rfl
  | b, k + 1, h => by
    unfold pcRunN
    rw [h b (Nat.le_refl _) (by omega),
      pcRunN_congr (b := b + 1) (k := k) (fun j h1 h2 => h j (by omega) (by omega))]

theorem pcRunN_succ_some {m : OsMeta} {b k : Nat} {c : Cands} (h : m.pc b = some c) :
    pcRunN m b (k + 1) = ((0 : w8), c) :: pcRunN m (b + 1) k := by
  simp [pcRunN, h]

/-- `pcRunN` over a run of known bytes, then the rest. -/
theorem pcRunN_known {m : OsMeta} {F : Nat → Cands} : ∀ {b k1 : Nat} (k2 : Nat),
    (∀ i, i < k1 → m.pc (b + i) = some (F i)) →
    pcRunN m b (k1 + k2) = (List.range k1).map (fun i => ((0 : w8), F i)) ++ pcRunN m (b + k1) k2
  | b, 0, k2, _ => by simp
  | b, k1 + 1, k2, h => by
    rw [show k1 + 1 + k2 = (k1 + k2) + 1 by omega]
    rw [pcRunN_succ_some (show m.pc b = some (F 0) by simpa using h 0 (by omega))]
    have ih := pcRunN_known (m := m) (F := fun i => F (i + 1)) (b := b + 1) (k1 := k1) k2
      (fun i hi => by rw [show b + 1 + i = b + (i + 1) by omega]; exact h (i + 1) (by omega))
    rw [ih, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp only [List.cons_append, show b + 1 + k1 = b + (k1 + 1) by omega]
    rfl

/-- **What the landed truncate knows past the old size is what its first step knew.** -/
theorem rsPostK_pc_ge {m : OsMeta} {tg n b : Nat} {xs : List ByteG} (htg : tg ≤ m.size)
    (hb : m.size ≤ b) : (rsPostK true true m tg tg n xs).pc b = (rzMeta true m tg n).pc b := by
  have htc : (rsPostK true true m tg tg n xs).tc !! b = (rzMeta true m tg n).tc !! b := by
    show rsTail true m tg tg n xs !! b = rsTail true m tg m.size n [] !! b
    rw [rsTail_lookup, rsTail_lookup]
    by_cases h : min m.size tg ≤ b ∧ b < rsHi true m.size tg
    · rw [if_pos (show min m.size tg ≤ b ∧ b < rsHi true m.size tg ∧ tg ≤ b from ⟨h.1, h.2, by omega⟩),
        if_pos (show min m.size tg ≤ b ∧ b < rsHi true m.size tg ∧ m.size ≤ b from ⟨h.1, h.2, hb⟩),
        if_neg (show ¬ b < m.size by omega), if_neg (show ¬ b < m.size by omega)]
    · rw [if_neg (fun h' => h ⟨h'.1, h'.2.1⟩), if_neg (fun h' => h ⟨h'.1, h'.2.1⟩)]
  unfold OsMeta.pc; rw [htc]; rfl

/-- **What the landed truncate knows of a byte it cut off**: its candidates before, then the zero. -/
theorem rsPostK_pc_mid {m : OsMeta} {tg n b : Nat} {xs : List ByteG} (htg : tg ≤ m.size)
    (hb1 : tg ≤ b) (hb2 : b < m.size) :
    (rsPostK true true m tg tg n xs).pc b = some ((xs.getD (b - tg) (0, [])).2 ++ [((0 : w8), n)]) := by
  have hrs := le_rsHi true m.size tg
  have htc : (rsPostK true true m tg tg n xs).tc !! b =
      some ((xs.getD (b - tg) (0, [])).2 ++ [((0 : w8), n)]) := by
    show rsTail true m tg tg n xs !! b = _
    rw [rsTail_lookup, if_pos ⟨by omega, by omega, hb1⟩, if_pos hb2, Nat.min_eq_right htg]
  unfold OsMeta.pc; rw [htc]

/-- **The landing keeps the tail's candidates** (`crashOkA_same`'s): `segBytesX` of the landed tail
(`rzLand`) has the candidates of `segBytesX` of the in-flight one (`rzSeg`), position by position. -/
theorem segBytesX_rzLand {g0 : SegG} {tg n : Nat} (htg : tg ≤ g0.om.size)
    (hlen : g0.bs.length = g0.om.size) (hhi : g0.om.size ≤ g0.om.hi) :
    (segBytesX (rzLand g0 tg n)).map (·.2) = (segBytesX (rzSeg g0 true tg n)).map (·.2) := by
  have hmin : min g0.om.size tg = tg := Nat.min_eq_right htg
  have hl2 : (rzLand g0 tg n).bs.length = tg := by simp [rzLand]; omega
  have hhi2 : (rzLand g0 tg n).om.hi = g0.om.hi := by
    show max g0.om.hi tg = _; omega
  have hhi1 : (rzSeg g0 true tg n).om.hi = g0.om.hi := by
    show max g0.om.hi tg = _; omega
  have hl1 := rzSeg_length g0 true tg n
  have e2 : pcRun (rzLand g0 tg n).om (rzLand g0 tg n).bs.length =
      (List.range (g0.om.size - tg)).map (fun i => ((0 : w8),
        ((g0.bs.drop tg).getD i (0, [])).2 ++ [((0 : w8), n)])) ++
      pcRunN (rzSeg g0 true tg n).om g0.om.size (g0.om.hi - g0.om.size) := by
    unfold pcRun
    rw [hl2, hhi2, show g0.om.hi - tg = (g0.om.size - tg) + (g0.om.hi - g0.om.size) by omega]
    rw [pcRunN_known (m := (rzLand g0 tg n).om)
      (F := fun i => ((g0.bs.drop tg).getD i (0, [])).2 ++ [((0 : w8), n)]) _
      (fun i hi => by
        show (rsPostK true true g0.om tg tg n (g0.bs.drop tg)).pc (tg + i) = _
        rw [rsPostK_pc_mid htg (by omega) (by omega), show tg + i - tg = i by omega])]
    rw [show tg + (g0.om.size - tg) = g0.om.size by omega]
    congr 1
    exact pcRunN_congr (fun j h1 _ => rsPostK_pc_ge htg h1)
  have e1 : pcRun (rzSeg g0 true tg n).om (rzSeg g0 true tg n).bs.length =
      pcRunN (rzSeg g0 true tg n).om g0.om.size (g0.om.hi - g0.om.size) := by
    unfold pcRun; rw [hl1, hhi1, hlen]
  unfold segBytesX
  rw [e1, e2]
  simp only [rzLand, rzSeg, hmin, List.map_append, List.append_assoc]
  congr 1
  congr 1
  simp only [rsAnn, List.map_map]
  apply List.ext_getElem (by simp; omega)
  intro i h1 h2
  simp only [List.getElem_map, List.getElem_range, Function.comp]
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by simp at h1 ⊢; omega)]
  rfl

end winw

end WalFs
end EtcdGrove
end Perennial

end
