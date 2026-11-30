/-
`Open`'s poisoning of an invalid meta slot (T1b, bbolt `c7bf5a9`'s `DB.poisonInvalidMeta`), the
crash side's pure facts: the page it writes (`pzPage`), what the crash invariant needs of it
(`PzPg`, `Crash/Poison.lean`) and the opened file's facts after it (`openOK_setSlot`).

`pzMixInvalid` is the one byte-level fact about the poisoned page the crash side takes as a premise
(the plain side's lemma: no per-byte mix of an invalid meta page and its poisoned image has a valid
meta; to discharge at the merge with the plain side).
-/
module

public import Proof.go_etcd_io.bbolt.Inv.BFilePoison
public import Proof.go_etcd_io.bbolt.Open.Facts

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs
open go_etcd_io.bbolt.internal.common

section pure
variable [GooseExts]

/-- **The page `poisonInvalidMeta` writes over a meta page `old`**: its meta's checksum set to the
bitwise complement of its fields' sum (`m.SetChecksum(^m.Sum64())` over the page's meta view). -/
def pzPage (old : List w8) : List w8 :=
  replaceBytes old 16 (encode ({ metaOf old with checksum' := ~~~ (metaSum (metaOf old)) } : Meta))

/-- **No per-byte mix of an invalid meta page and its poisoned image has a valid meta** (the plain
side's lemma; a premise of the crash side until the merge). -/
def pzMixInvalid : Prop :=
  ∀ old : List w8, old.length = 4096 → ¬ metaValid (metaOf old) →
    ∀ q : List w8, q.length = 4096 → (∀ k < 4096, xb q k = xb old k ∨ xb q k = xb (pzPage old) k) →
      ¬ metaValid (metaOf q)

theorem pzPage_length (old : List w8) (h : old.length = 4096) : (pzPage old).length = 4096 := by
  unfold pzPage
  rw [replaceBytes_length _ _ _ (by simp [ByteEncoding.encode_length, h]), h]

/-- **The poisoned page of an invalid slot is what the crash invariant needs** (`PzPg`). -/
theorem pzPage_PzPg (hmix : pzMixInvalid) (C : CommitSt) (hC : C.metaOk)
    (hinv : ¬ metaValid (metaOf (C.slot (pzSlot C)))) : PzPg C (pzPage (C.slot (pzSlot C))) := by
  have hl : (C.slot (pzSlot C)).length = 4096 := slot_length hC _
  refine ⟨pzPage_length _ hl, fun k hk hk' => ?_, fun q hq hm => hmix _ hl hinv q hq hm⟩
  unfold pzPage
  rw [xb_replaceBytes _ _ _ _ (by simp [ByteEncoding.encode_length, hl]), ByteEncoding.encode_length,
    if_neg (by omega)]

/-- **The opened file's facts after the poisoning**: the bytes `xs'` are `xs` with the poisoned page
at slot `pzSlot C`, an image of `C` with that slot the page; the same data. -/
theorem openOK_setSlot {C : CommitSt} {D : Data} {m m' : OsMeta} {xs xs' : List ByteG}
    {pg : List w8} [ExtSemantics Fs.fsExt] [Fs.FsSemOk] (h : openOK C D m xs) (hl : xs.length = m.size)
    (hpg : PzPg C pg)
    (hx : xs'.map Prod.fst = replaceBytes (xs.map Prod.fst) (4096 * pzSlot C) pg)
    (hsz : m'.size = m.size) : openOK (C.setSlot (pzSlot C) pg) D m' xs' := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ := h
  have hR : RefImg (xs.map Prod.fst) C :=
    ⟨h1, h2, h3, h4, by rw [List.length_map, hl]; exact h5, h6, h7⟩
  have h3' := refImg_hwm hR
  have hin : 4096 * pzSlot C + pg.length ≤ (xs.map Prod.fst).length := by
    rw [hpg.1, List.length_map, hl]; have := Nat.mul_le_mul_right 4096 h3'; unfold pzSlot; omega
  have hXnl : (replaceBytes (xs.map Prod.fst) (4096 * pzSlot C) pg).length =
      (xs.map Prod.fst).length := replaceBytes_length _ _ _ hin
  have hxn := fun b => xb_replaceBytes (xs.map Prod.fst) pg (4096 * pzSlot C) b hin
  rw [hpg.1] at hxn
  obtain ⟨hag, -⟩ := pzImg_facts hR hpg hXnl hxn
  have hbp : bytesAt (replaceBytes (xs.map Prod.fst) (4096 * pzSlot C) pg) (4096 * pzSlot C) 4096 =
      pg := by
    have e := bytesAt_replaceBytes (xs.map Prod.fst) pg (4096 * pzSlot C) hin
    rw [hpg.1] at e; exact e
  have hinv : ¬ metaValid (metaOf (bytesAt (replaceBytes (xs.map Prod.fst) (4096 * pzSlot C) pg)
      (4096 * pzSlot C) 4096)) := by
    rw [hbp]; exact hpg.2.2 pg hpg.1 (fun k _ => .inr rfl)
  obtain ⟨hR', -⟩ := refImg_poison hR hXnl hag hinv
  rw [hbp, ← hx] at hR'
  exact ⟨hR'.img, hR'.mok, hR'.tree, hR'.fl, by rw [setSlot_hwm, hsz]; exact h5, hR'.tx1, hR'.tx2,
    by rw [treeData_setSlot]; exact h8⟩

end pure

end bbolt
end EtcdGrove
end Perennial
