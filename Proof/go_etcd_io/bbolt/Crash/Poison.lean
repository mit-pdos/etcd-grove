/- Lean-first (no Rocq counterpart).

# bbolt's crash invariant: `Open`'s poisoning of an invalid meta slot (T1b)

`Open` (bbolt `c7bf5a9`, `DB.poisonInvalidMeta`), before its early `fdatasync`, rewrites the meta
slot `j = pzSlot C` (the one not holding the current meta of the committed state `C`) when its meta
is invalid: the page's checksum is replaced, the page written back whole, and `Open`'s `fdatasync`
makes it durable. The idle facts (`IdleOk`) admit no write to the meta pages, and the committing
phase's write is of a newer meta (txid one more), so the poisoning has its phase (`BPhase.poison`,
`PoisonOk`, `Crash/Dur.lean`), with `xprev` the poisoned image `Xn`:

| step | lemma | phase |
|---|---|---|
| before the page's `pwrite` | `bDur_poison_start` | idle → poison |
| the page's one 4096-byte `pwrite`, in flight and landed | `bDur_write_poison` | poison |
| `Open`'s `fdatasync` | `bDur_sync_poison` | poison → idle, at `C.setSlot j pg` |

The new committed state `C.setSlot j pg` has the same data and txid (`treeData_setSlot`,
`setSlot_txid`); its reference image is `Xn` (`refImg_poison`).

What the poisoned page `pg` must be is `PzPg C pg`: 4096 bytes, `C`'s slot `j` but on its meta bytes
(`[16, 80)`), and no per-byte mix of `C`'s slot `j` and `pg` holds a valid meta (true of the page
`poisonInvalidMeta` writes when slot `j`'s meta is invalid).
-/
module

public import Proof.go_etcd_io.bbolt.Crash.Phases

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs
open go_etcd_io.bbolt.internal.common

section poison
variable [GooseExts]

theorem bDur_poison_iff {a : BAbs} {s : CSt} (ha : a.phase = .poison) :
    BDur a s ↔ BWf s ∧ PoisonOk a.cur a.xcur a.xprev s := by
  unfold BDur; rw [ha]

/-! ## The committed state with a slot replaced -/

/-- `C` with the page `pg` at slot `i`. -/
def CommitSt.setSlot (C : CommitSt) (i : Nat) (pg : List w8) : CommitSt :=
  if i % 2 = 0 then { C with m0 := pg } else { C with m1 := pg }

theorem setSlot_slot (C : CommitSt) (i : Nat) (pg : List w8) (k : Nat) :
    (C.setSlot i pg).slot k = if k % 2 = i % 2 then pg else C.slot k := by
  unfold CommitSt.setSlot CommitSt.slot
  rcases Nat.mod_two_eq_zero_or_one i with h | h <;>
  rcases Nat.mod_two_eq_zero_or_one k with h' | h' <;> simp [h, h']

theorem setSlot_txid (C : CommitSt) (i : Nat) (pg : List w8) : (C.setSlot i pg).txid = C.txid := by
  unfold CommitSt.setSlot; split <;> rfl

theorem setSlot_pages (C : CommitSt) (i : Nat) (pg : List w8) : (C.setSlot i pg).pages = C.pages := by
  unfold CommitSt.setSlot; split <;> rfl

theorem setSlot_root (C : CommitSt) (i : Nat) (pg : List w8) : (C.setSlot i pg).root = C.root := by
  unfold CommitSt.setSlot; split <;> rfl

theorem setSlot_hwm (C : CommitSt) (i : Nat) (pg : List w8) : (C.setSlot i pg).hwm = C.hwm := by
  unfold CommitSt.setSlot; split <;> rfl

theorem setSlot_flpg (C : CommitSt) (i : Nat) (pg : List w8) : (C.setSlot i pg).flpg = C.flpg := by
  unfold CommitSt.setSlot; split <;> rfl

/-- **The poisoned state holds the same data.** -/
theorem treeData_setSlot (C : CommitSt) (i : Nat) (pg : List w8) :
    treeData (C.setSlot i pg) = treeData C := by
  unfold treeData; rw [setSlot_pages, setSlot_root]

/-! ## The poisoned page -/

/-- **What the poisoned page `pg` of slot `pzSlot C` is** (see the file header). -/
def PzPg (C : CommitSt) (pg : List w8) : Prop :=
  pg.length = 4096 ∧
    (∀ k < 4096, ¬ (16 ≤ k ∧ k < 80) → xb pg k = xb (C.slot (pzSlot C)) k) ∧
    (∀ q : List w8, q.length = 4096 → (∀ k < 4096, xb q k = xb (C.slot (pzSlot C)) k ∨
      xb q k = xb pg k) → ¬ metaValid (metaOf q))

/-- The facts of `PoisonOk` on the poisoned image, from those of the page: an image `Xn` that is
`X` but on slot `j`'s page, which is `pg`. -/
theorem pzImg_facts {C : CommitSt} {X Xn pg : List w8} (hR : RefImg X C) (hpg : PzPg C pg)
    (hl : Xn.length = X.length)
    (hxn : ∀ b, xb Xn b = if 4096 * pzSlot C ≤ b ∧ b < 4096 * pzSlot C + 4096 then
      xb pg (b - 4096 * pzSlot C) else xb X b) :
    (∀ b, ¬ (4096 * pzSlot C + 16 ≤ b ∧ b < 4096 * pzSlot C + 80) → xb Xn b = xb X b) ∧
    (∀ q : List w8, q.length = 4096 → (∀ k < 4096, xb q k = xb X (4096 * pzSlot C + k) ∨
      xb q k = xb Xn (4096 * pzSlot C + k)) → ¬ metaValid (metaOf q)) := by
  obtain ⟨hpl, hag, hmix⟩ := hpg
  have h3 := refImg_hwm hR
  have hXl := hR.len
  have hj2 : pzSlot C < 2 := Nat.mod_lt _ (by omega)
  have hsl : ∀ k < 4096, xb X (4096 * pzSlot C + k) = xb (C.slot (pzSlot C)) k := by
    intro k hk
    rw [refImg_slot hR, Nat.mod_eq_of_lt hj2]
    show _ = (bytesAt X (4096 * pzSlot C) 4096).getD k 0
    rw [bytesAt_getD X _ k hk (by omega)]
  refine ⟨fun b hb => ?_, fun q hq hm => hmix q hq fun k hk => ?_⟩
  · rw [hxn b]
    split
    · rename_i hin
      rw [hag _ (by omega) (by omega), ← hsl _ (by omega),
        show 4096 * pzSlot C + (b - 4096 * pzSlot C) = b by omega]
    · rfl
  · rcases hm k hk with e | e
    · left; rw [e, hsl k hk]
    · right; rw [e, hxn, if_pos (by omega), show 4096 * pzSlot C + k - 4096 * pzSlot C = k by omega]

/-! ## The start -/

/-- **The poisoning starts** (`Open`, before `poisonInvalidMeta`'s `pwrite`): from the idle facts,
with nothing in flight and the size not moved since the last sync, the poison facts towards the
image `Xn` (the poisoned page at slot `pzSlot C`, see `pzImg_facts`). -/
theorem bDur_poison_start (a : BAbs) (ha : a.phase = .idle) (s : CSt) (hb : s.busy = .idle)
    (h : BDur a s) (Xn : List w8) (hl : Xn.length = a.xcur.length)
    (hag : ∀ b, ¬ (4096 * pzSlot a.cur + 16 ≤ b ∧ b < 4096 * pzSlot a.cur + 80) →
      xb Xn b = xb a.xcur b)
    (hmix : ∀ q : List w8, q.length = 4096 → (∀ k < 4096,
      xb q k = xb a.xcur (4096 * pzSlot a.cur + k) ∨ xb q k = xb Xn (4096 * pzSlot a.cur + k)) →
      ¬ metaValid (metaOf q))
    (hlo : s.m.lo = s.m.size) (hhi : s.m.hi = s.m.size) :
    BDur { cur := a.cur, prev := a.prev, xcur := a.xcur, xprev := Xn, phase := .poison } s := by
  rw [bDur_idle_iff ha] at h
  rw [bDur_poison_iff rfl]
  obtain ⟨hW, hR, hm, hd, hh, hal, hwr, -⟩ := h
  have hvm : s.vmeta = s.m := by unfold CSt.vmeta; rw [hb]
  have hj2 : pzSlot a.cur < 2 := Nat.mod_lt _ (by omega)
  refine ⟨hW, hR, hl, hag, hmix, fun k hk => hm _ (by omega), ⟨none, fun k hk => ?_⟩, hd,
    hh, hal, by rw [hvm, hlo], by rw [hvm, hhi], hwr⟩
  obtain ⟨hc, -⟩ := psync_cands hW (hm (4096 * pzSlot a.cur + k) (by omega))
  exact ⟨_, hc, [], rfl, by simp, rfl⟩

/-! ## The write -/

/-- **`poisonInvalidMeta`'s `pwrite` keeps the poison facts**: the one 4096-byte write of the
poisoned page `pg` (the image `xprev`'s slot) at slot `pzSlot a.cur`, in every state of `WReach`,
idle and with the next attempt in flight. -/
theorem bDur_write_poison (a : BAbs) (ha : a.phase = .poison) (pg : List w8)
    (hpl : pg.length = 4096)
    (hdat : ∀ k < 4096, pg.getD k 0 = xb a.xprev (4096 * pzSlot a.cur + k))
    (m : OsMeta) (bs : List ByteG)
    (fa fb : Nat) (h : BDur a ⟨m, bs, fa, fb, .idle⟩) (nn : Nat) (m' : OsMeta) (bs' : List ByteG)
    (hR : WReach m bs (4096 * pzSlot a.cur) pg nn m' bs') :
    BDur a ⟨m', bs', fa, fb, .idle⟩ ∧ (nn < pg.length → ∀ t n,
      PwFresh m' bs' (4096 * pzSlot a.cur + nn) (pg.drop nn) n →
      BDur a ⟨m', bs', fa, fb, .write t (4096 * pzSlot a.cur + nn) (pg.drop nn) n⟩) := by
  simp only [bDur_poison_iff ha] at h ⊢
  generalize a.cur = C at h hR hdat ⊢
  generalize a.xcur = X at h ⊢
  generalize a.xprev = Xn at h hdat ⊢
  obtain ⟨hW, hRx, hXl, hagX, hmix, hslotc, ⟨N, hfl⟩, hd, hh, hal, hvlo, hvhi, -⟩ := h
  have hl : bs.length = m.size := hW.1
  have hlo : m.lo ≤ m.size := hW.2.2.1
  have hhi : m.size ≤ m.hi := hW.2.2.2
  have hvlo' : m.lo = m.size := hvlo
  have hvhi' : m.hi = m.size := hvhi
  have hh' : C.hwm * 4096 ≤ m.lo := hh
  have hal' : m.size % 4096 = 0 := hal
  have h3 := refImg_hwm hRx
  have hj2 : pzSlot C < 2 := Nat.mod_lt _ (by omega)
  have hc2 : C.txid % 2 < 2 := Nat.mod_lt _ (by omega)
  have hin : 4096 * pzSlot C + pg.length ≤ m.size := by
    rw [hpl]; have := Nat.mul_le_mul_right 4096 h3; omega
  obtain ⟨hs, hlo', hhi', hl', hnn, hout, hxs'⟩ := wreach_inside hR hin hl hlo hhi
  -- the bytes out of slot `pzSlot C`
  have hprot : ∀ b, (protData X C b ∨
      (4096 * (C.txid % 2) ≤ b ∧ b < 4096 * (C.txid % 2) + 4096)) →
      b < 4096 * pzSlot C ∨ 4096 * pzSlot C + pg.length ≤ b := by
    intro b hb
    rw [hpl]
    rcases hb with hb | hb
    · have := (protData_range hRx hb).1; omega
    · unfold pzSlot; omega
  have hpsync : ∀ b v, (protData X C b ∨
      (4096 * (C.txid % 2) ≤ b ∧ b < 4096 * (C.txid % 2) + 4096)) →
      PSync ⟨m, bs, fa, fb, .idle⟩ b v → ∀ busy : CBusy,
      (∀ t off data n, busy = .write t off data n →
        4096 * pzSlot C ≤ off ∧ off + data.length ≤ 4096 * pzSlot C + 4096) →
      PSync ⟨m', bs', fa, fb, busy⟩ b v := by
    intro b v hb hps busy hbusy
    refine ⟨?_, fun t off data n he => ?_⟩
    · have h1 : bs[b]? = some (durB v) := hps.1
      show bs'[b]? = _; rw [hout b (hprot b hb)]; exact h1
    · have := hprot b hb; have := hbusy t off data n he; omega
  -- the slot's bytes in the reached state
  have hslot : ∃ N' : Option Nat, (N' = none → nn = 0) ∧ ∀ k < 4096, ∃ x,
      bs'[4096 * pzSlot C + k]? = some x ∧
      CandOV x.2 (xb X (4096 * pzSlot C + k)) (xb Xn (4096 * pzSlot C + k)) N' := by
    clear hpsync hout hs hlo' hhi' hl' hnn hxs'
    induction hR with
    | refl =>
      refine ⟨N, fun _ => rfl, fun k hk => ?_⟩
      obtain ⟨c, hc, hov⟩ := hfl k hk
      rw [crashCands_lt ⟨m, bs, fa, fb, .idle⟩ rfl _ (by show _ < m.size; omega)] at hc
      obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hc
      exact ⟨x, hx, hov⟩
    | @step nn0 m0 bs0 k nn' n zs hW0 hnn hk hnn' hzs hZ hPF ih =>
      obtain ⟨N', hN', hsl'⟩ := ih
      obtain ⟨hs0, -, -, hl0, -, -, -⟩ := wreach_inside hW0 hin hl hlo hhi
      exact ⟨some (N'.getD n), (fun h => by cases h),
        metaSlot_step (o := fun j => xb X (4096 * pzSlot C + j))
          (v := fun j => xb Xn (4096 * pzSlot C + j)) (by omega) hpl (by omega)
          (by rw [hpl] at hnn; exact hnn) hk hdat hN' hPF hsl'⟩
  obtain ⟨N', hN', hsl'⟩ := hslot
  have hd' : (pg.drop nn).length = 4096 - nn := by simp [hpl]
  refine ⟨⟨⟨by show bs'.length = m'.size; rw [hs]; exact hl', trivial, by show m'.lo ≤ m'.size; omega,
      by show m'.size ≤ m'.hi; omega⟩, hRx, hXl, hagX, hmix,
    fun k hk => hpsync _ _ (.inr ⟨by omega, by omega⟩) (hslotc k hk) _
      (fun _ _ _ _ h => by cases h),
    ⟨N', fun k hk => ?_⟩,
    fun b hb => hpsync _ _ (.inl hb) (hd b hb) _ (fun _ _ _ _ h => by cases h),
    Nat.le_trans hh' (Nat.le_of_eq hlo'.symm),
    by show m'.size % 4096 = 0; rw [hs]; exact hal',
    by show m'.lo = m'.size; omega, by show m'.hi = m'.size; omega, fun _ _ _ _ h => by cases h⟩,
    fun hlt t n hPF => ⟨⟨by show bs'.length = m'.size; rw [hs]; exact hl', by show _ ≤ m'.size; omega,
      by show m'.lo ≤ m'.size; omega, by show m'.size ≤ m'.hi; omega⟩, hRx, hXl, hagX, hmix,
    fun k hk => hpsync _ _ (.inr ⟨by omega, by omega⟩) (hslotc k hk) _
      (fun _ _ _ _ he => by cases he; rw [hd']; omega),
    ⟨some (N'.getD n), fun k hk => ?_⟩,
    fun b hb => hpsync _ _ (.inl hb) (hd b hb) _ (fun _ _ _ _ he => by cases he; rw [hd']; omega),
    Nat.le_trans hh' (Nat.le_of_eq hlo'.symm),
    by show m'.size % 4096 = 0; rw [hs]; exact hal',
    by show (cfMeta m' _ _).lo = m'.size; rw [cfMeta_lo, hd']; omega,
    by show (cfMeta m' _ _).hi = m'.size; rw [cfMeta_hi, hd']; omega,
    fun t' off' data' n' he => by
      cases he; show _ + (pg.drop nn).length ≤ m'.size; rw [hd']; omega⟩⟩
  · obtain ⟨x, hx, hov⟩ := hsl' k hk
    refine ⟨x.2, ?_, hov⟩
    rw [crashCands_lt ⟨m', bs', fa, fb, .idle⟩ rfl _ (by show _ < m'.size; omega)]
    show (bs'[_]?).map Prod.snd = _
    rw [hx]; rfl
  · obtain ⟨x, hx, hov⟩ := hsl' k hk
    have hbase : crashCands ⟨m', bs', fa, fb, .idle⟩ (4096 * pzSlot C + k) = some x.2 := by
      rw [crashCands_lt ⟨m', bs', fa, fb, .idle⟩ rfl _ (by show _ < m'.size; omega)]
      show (bs'[_]?).map Prod.snd = _
      rw [hx]; rfl
    rw [crashCands_write, hbase]
    by_cases hkn : nn ≤ k
    · rw [if_pos (by
        simp only [inRange, Bool.and_eq_true, decide_eq_true_eq]
        rw [Nat.min_eq_left (by omega), hd']; omega), if_pos (by omega)]
      refine ⟨_, rfl, ?_⟩
      have hv : (pg.drop nn).getD (4096 * pzSlot C + k -
          (4096 * pzSlot C + nn)) 0 = xb Xn (4096 * pzSlot C + k) := by
        rw [List.getD_eq_getElem?_getD, List.getElem?_drop,
          show nn + (4096 * pzSlot C + k - (4096 * pzSlot C + nn)) = k by omega,
          ← List.getD_eq_getElem?_getD, hdat k hk]
      rw [hv]
      have hxr : (cfRange m' bs' (4096 * pzSlot C + nn)
          (pg.drop nn).length).getD (k - nn) (0, []) = x := by
        rw [cfRange_getD (by omega) (by omega) (by rw [hd']; omega)]
        rw [List.getElem?_eq_getElem (by omega)] at hx
        simp only [Option.some.injEq] at hx
        simp only [show 4096 * pzSlot C + nn + (k - nn) = 4096 * pzSlot C + k by omega]
        exact hx
      refine candOV_snoc hov (fun q hq => hPF.1 x ?_ q hq)
      rw [← hxr]
      exact getD_mem' _ _ _ (by rw [cfRange_length (by omega) (by omega), hd']; omega)
    · rw [if_neg (by
        simp only [inRange, Bool.and_eq_true, decide_eq_true_eq]
        rw [Nat.min_eq_left (by omega)]; omega)]
      refine ⟨x.2, rfl, ?_⟩
      cases N' with
      | none => exact absurd (hN' rfl) (by omega)
      | some N0 => exact hov

/-! ## The sync -/

/-- **The poisoned state's reference image is `Xn`.** -/
theorem refImg_poison {C : CommitSt} {X Xn : List w8} (hR : RefImg X C)
    (hl : Xn.length = X.length)
    (hag : ∀ b, ¬ (4096 * pzSlot C + 16 ≤ b ∧ b < 4096 * pzSlot C + 80) → xb Xn b = xb X b)
    (hinv : ¬ metaValid (metaOf (bytesAt Xn (4096 * pzSlot C) 4096))) :
    RefImg Xn (C.setSlot (pzSlot C) (bytesAt Xn (4096 * pzSlot C) 4096)) ∧
      ∀ b, protData Xn (C.setSlot (pzSlot C) (bytesAt Xn (4096 * pzSlot C) 4096)) b →
        protData X C b := by
  have h3 := refImg_hwm hR
  have hXl := hR.len
  have hj2 : pzSlot C < 2 := Nat.mod_lt _ (by omega)
  have hc2 : C.txid % 2 < 2 := Nat.mod_lt _ (by omega)
  have hag? : ∀ b, ¬ (4096 * pzSlot C + 16 ≤ b ∧ b < 4096 * pzSlot C + 80) → Xn[b]? = X[b]? := by
    intro b hb
    by_cases hbl : b < X.length
    · rw [← xb_some X b hbl, ← xb_some Xn b (by omega), hag b hb]
    · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by omega)]
  have hagp : ∀ b, protData X C b → Xn[b]? = X[b]? := fun b hb =>
    hag? b (by have := (protData_range hR hb).1; unfold pzSlot at *; omega)
  -- the two slots as the image's bytes
  have hcur : bytesAt Xn (4096 * (C.txid % 2)) 4096 = C.slot C.txid := by
    rw [refImg_slot hR]
    exact bytesAt_congr X Xn _ 4096 (by omega) (by omega)
      (fun b _ _ => hag? b (by unfold pzSlot; omega))
  have hset : C.setSlot (pzSlot C) (bytesAt Xn (4096 * pzSlot C) 4096) =
      { C with m0 := bytesAt Xn 0 4096, m1 := bytesAt Xn 4096 4096 } := by
    have e0 := hR.img.1
    have e1 := hR.img.2.1
    unfold CommitSt.setSlot pzSlot at *
    rcases Nat.mod_two_eq_zero_or_one C.txid with h | h
    · have hj : (C.txid + 1) % 2 = 1 := by omega
      rw [hj, if_neg (by omega)]
      rw [h] at hcur
      have : C.m0 = bytesAt Xn 0 4096 := by
        rw [show C.m0 = C.slot C.txid by unfold CommitSt.slot; rw [if_pos h]]; exact hcur.symm
      rw [← this]
    · have hj : (C.txid + 1) % 2 = 0 := by omega
      rw [hj, if_pos rfl]
      rw [h] at hcur
      have : C.m1 = bytesAt Xn 4096 4096 := by
        rw [show C.m1 = C.slot C.txid by unfold CommitSt.slot; rw [if_neg (by omega)]]
        exact hcur.symm
      rw [← this]
  -- the image's meta tails
  have htz : metaTailsZero Xn := by
    intro jj hjj k hk1 hk2 v hv
    have hb : 4096 * jj + k < Xn.length := (List.getElem?_eq_some_iff.1 hv).1
    rw [hag? _ (by unfold pzSlot; omega)] at hv
    exact hR.tails jj hjj k hk1 hk2 v hv
  obtain ⟨-, -, hCps, -, -, hCv, hCis, -⟩ := hR.mok
  have hlen0 : (bytesAt Xn 0 4096).length = 4096 := bytesAt_length' _ _ _ (by omega)
  have hlen1 : (bytesAt Xn 4096 4096).length = 4096 := bytesAt_length' _ _ _ (by omega)
  rw [hset]
  refine ⟨⟨⟨rfl, rfl, (treePages_transfer X Xn C hR (by omega) hagp).symm⟩, ?_, hR.tree, ?_,
    by show C.hwm * 4096 ≤ Xn.length; omega, hR.tx1, hR.tx2⟩, ?_⟩
  · apply metaOk_mk _ hlen0 hlen1
    · rw [slot_with]; show metaValid (metaOf (bytesAt Xn (4096 * (C.txid % 2)) 4096))
      rw [hcur]; exact hCv
    · rw [slot_with]
      show (metaOf (bytesAt Xn (4096 * (C.txid % 2)) 4096)).pageSize'.toNat = 4096
      rw [hcur]; exact hCps _ hCv
    · rw [slot_with]; show C.isMeta (metaOf (bytesAt Xn (4096 * (C.txid % 2)) 4096))
      rw [hcur]; exact hCis
    · rw [slot_with]
      show metaValid (metaOf (bytesAt Xn (4096 * ((C.txid + 1) % 2)) 4096)) → _
      intro h; exact absurd h hinv
    · exact metaTailsZero_slot _ htz 0 (by omega)
    · exact metaTailsZero_slot _ htz 1 (by omega)
  · intro f hf
    have h := hR.fl f hf
    rw [filePage_fl_transfer X Xn C hR (by omega) hagp f hf]
    exact h
  · intro b hb
    rcases hb with hb | ⟨f, hf, h1, h2⟩
    · exact .inl hb
    · right
      refine ⟨f, hf, h1, ?_⟩
      rw [filePage_fl_transfer X Xn C hR (by omega) hagp f hf] at h2
      exact h2

/-- **`Open`'s `fdatasync` ends the poisoning**: from the poison facts, the poisoned page written
whole (its page-cache bytes `xprev`'s), a sync gives the idle facts of `cur` with its slot
`pzSlot cur` the poisoned page, of reference image `xprev`. -/
theorem bDur_sync_poison (a : BAbs) (ha : a.phase = .poison) (m : OsMeta) (H F T : List ByteG)
    (fa fb : Nat) (hF : ∀ y ∈ F, y = durB y.1) (h : BDur a ⟨m, H ++ (F ++ T), fa, fb, .idle⟩)
    (hw : ∀ k < 4096, ((H ++ (F ++ T))[4096 * pzSlot a.cur + k]?).map Prod.fst =
      some (xb a.xprev (4096 * pzSlot a.cur + k))) :
    BDur (⟨a.cur.setSlot (pzSlot a.cur) (bytesAt a.xprev (4096 * pzSlot a.cur) 4096),
        a.prev, a.xprev, a.xprev, .idle⟩ : BAbs) (csSynced m H F T fa fb) := by
  rw [bDur_poison_iff ha] at h
  rw [bDur_idle_iff rfl]
  show BWf _ ∧
    IdleOk (a.cur.setSlot (pzSlot a.cur) (bytesAt a.xprev (4096 * pzSlot a.cur) 4096)) a.xprev _
  generalize a.cur = C at h hw ⊢
  generalize a.xcur = X at h ⊢
  generalize a.xprev = Xn at h hw ⊢
  obtain ⟨hW, hR, hXl, hagX, hmix, hslotc, -, hd, hh, hal, hvlo, hvhi, -⟩ := h
  have hl : (H ++ (F ++ T)).length = m.size := hW.1
  have hvlo' : m.lo = m.size := hvlo
  have hh' : C.hwm * 4096 ≤ m.lo := hh
  have hal' : m.size % 4096 = 0 := hal
  have h3 := refImg_hwm hR
  have hXl' := hR.len
  have hj2 : pzSlot C < 2 := Nat.mod_lt _ (by omega)
  have hc2 : C.txid % 2 < 2 := Nat.mod_lt _ (by omega)
  have hsb := csSynced_bs m H F T fa fb hF
  have hinv : ¬ metaValid (metaOf (bytesAt Xn (4096 * pzSlot C) 4096)) := by
    apply hmix _ (bytesAt_length' _ _ _ (by omega))
    intro k hk; right
    show (bytesAt Xn (4096 * pzSlot C) 4096).getD k 0 = _
    exact bytesAt_getD Xn _ k hk (by omega)
  obtain ⟨hR', hpd⟩ := refImg_poison hR hXl hagX hinv
  refine ⟨csSynced_bwf m H F T fa fb hl, hR', fun b hb => ⟨?_, fun _ _ _ _ h => by cases h⟩,
    fun b hb => ⟨?_, fun _ _ _ _ h => by cases h⟩, ?_, hal',
    (fun _ _ _ _ h => by cases h), csSynced_xsAl m H F T fa fb hal'⟩
  · rw [hsb]
    rcases (show (4096 * (C.txid % 2) ≤ b ∧ b < 4096 * (C.txid % 2) + 4096) ∨
        (4096 * pzSlot C ≤ b ∧ b < 4096 * pzSlot C + 4096) by unfold pzSlot; omega) with hb' | hb'
    · have hx : (H ++ (F ++ T))[b]? = some (durB (xb X b)) := by
        have := (hslotc (b - 4096 * (C.txid % 2)) (by omega)).1
        rw [show 4096 * (C.txid % 2) + (b - 4096 * (C.txid % 2)) = b by omega] at this
        exact this
      rw [hx, hagX b (by unfold pzSlot; omega)]; rfl
    · have := hw (b - 4096 * pzSlot C) (by omega)
      rw [show 4096 * pzSlot C + (b - 4096 * pzSlot C) = b by omega] at this
      obtain ⟨x, hx, hx1⟩ := Option.map_eq_some_iff.1 this
      rw [hx]; simp only [Option.map_some, hx1]
  · have hb0 := hpd b hb
    have hx : (H ++ (F ++ T))[b]? = some (durB (xb X b)) := (hd b hb0).1
    have := (protData_range hR hb0).1
    rw [hsb, hx, hagX b (by unfold pzSlot; omega)]; rfl
  · show (C.setSlot _ _).hwm * 4096 ≤ _
    rw [setSlot_hwm]; exact Nat.le_trans hh' (Nat.le_of_eq hvlo')

end poison

end bbolt
end EtcdGrove
end Perennial
