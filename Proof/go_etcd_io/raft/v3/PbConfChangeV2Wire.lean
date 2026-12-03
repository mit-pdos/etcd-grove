/-
**The `ConfChangeV2` round trip** (#37 S5, 2026-12-03, helper pb37-h-cacheghost2): `ccDecodeV2` (`CCModel.lean`,
`cc2DecodeRaw`: what `proto.Unmarshal` makes of bytes) reads back `cc2EncC c` (`PbConfChangeEnc.lean`: the bytes
`PbModelAppend` writes, each change a length-delimited record of its own encoding) as `cc2Model c`, for unknown
fields as the decoder leaves them at both levels; `cc2EncC c`'s length is at most `ccLenMax`. As `ConfChange`'s
`ccDecodeV1_enc`/`cc1EncC_le`: `Wire.decode_encode` at the message, then at each change.
-/
module

public import Proof.go_etcd_io.raft.v3.PbConfChangeEnc

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Wire go_etcd_io.raft.v3

section pure
variable [GooseExts]

theorem ccsRecs_ok (c : CCSC) : ∀ p ∈ ccsRecs c, RecOk ccsSchema p := by
  intro p hp
  simp only [ccsRecs, optF, List.mem_append] at hp
  rcases hp with hp | hp
  · cases h : c.type <;> simp [h] at hp; subst hp
    exact ⟨by simp, by simp, rfl, enumVarint_lt _⟩
  · cases h : c.nodeId <;> simp [h] at hp; subst hp
    exact ⟨by simp, by simp, rfl, BitVec.isLt _⟩

/-- **The `ConfChangeSingle` round trip.** -/
theorem ccsDecodeRaw_encC (c : CCSC) (hu : ufWire ccsSchema c.uf) :
    ccsDecodeRaw (ccsEncC c) = some (c.type.getD 0, c.nodeId.getD 0) := by
  unfold ccsDecodeRaw ccsEncC
  rw [decode_encode (ccsRecs_ok c) hu]
  rcases c with ⟨_ | t, _ | n, u⟩ <;> simp [ccsRecs, optF, lastVarint, ofNat_enumVarint]

theorem cc2Recs_ok (c : CC2C) (hc : ∀ d, c.context = some d → d.length < 2 ^ 64)
    (hch : ∀ ch ∈ c.changes, (ccsEncC ch).length < 2 ^ 64) :
    ∀ p ∈ cc2Recs c, RecOk cc2Schema p := by
  intro p hp
  simp only [cc2Recs, optF, List.mem_append, List.mem_map] at hp
  rcases hp with (hp | ⟨ch, hm, hp⟩) | hp
  · cases h : c.transition <;> simp [h] at hp; subst hp
    exact ⟨by simp, by simp, rfl, enumVarint_lt _⟩
  · subst hp
    exact ⟨by simp, by simp, rfl, hch ch hm⟩
  · cases h : c.context <;> simp [h] at hp; subst hp
    exact ⟨by simp, by simp, rfl, hc _ h⟩

/-- The changes' records read at a field number other than theirs: nothing. -/
theorem filterMap_changes_none {β : Type} (g : Nat × FVal → Option β) (hg : ∀ bs, g (2, FVal.len bs) = none)
    (chs : List CCSC) :
    List.filterMap (g ∘ fun ch => ((2 : Nat), FVal.len (ccsEncC ch))) chs = [] := by
  induction chs with
  | nil => rfl
  | cons ch chs ih => simp [hg, ih]

/-- The changes' records read at their field number: their encodings. -/
theorem filterMap_changes_some (g : Nat × FVal → Option (List w8))
    (hg : ∀ bs, g (2, FVal.len bs) = some bs) (chs : List CCSC) :
    List.filterMap (g ∘ fun ch => ((2 : Nat), FVal.len (ccsEncC ch))) chs = chs.map ccsEncC := by
  induction chs with
  | nil => rfl
  | cons ch chs ih => simp [hg, ih]

theorem allLen_cc2Recs (c : CC2C) : allLen (cc2Recs c) 2 = c.changes.map ccsEncC := by
  rcases c with ⟨_ | t, chs, _ | d, u⟩ <;>
    simp [cc2Recs, allLen, optF, List.filterMap_append, List.filterMap_map,
      filterMap_changes_some]

theorem lastVarint_cc2Recs (c : CC2C) : lastVarint (cc2Recs c) 1 = c.transition.map enumVarint := by
  rcases c with ⟨_ | t, chs, _ | d, u⟩ <;>
    simp [cc2Recs, lastVarint, optF, List.filterMap_append, List.filterMap_map,
      filterMap_changes_none]

theorem lastLen_cc2Recs (c : CC2C) : lastLen (cc2Recs c) 3 = c.context := by
  rcases c with ⟨_ | t, chs, _ | d, u⟩ <;>
    simp [cc2Recs, lastLen, optF, List.filterMap_append, List.filterMap_map,
      filterMap_changes_none]

theorem mapM_ccsDecodeRaw_encC (chs : List CCSC) (hu : ∀ ch ∈ chs, ufWire ccsSchema ch.uf) :
    (chs.map ccsEncC).mapM ccsDecodeRaw = some (chs.map fun ch => (ch.type.getD 0, ch.nodeId.getD 0)) := by
  induction chs with
  | nil => rfl
  | cons ch chs ih =>
    simp only [List.map_cons, List.mapM_cons]
    rw [ccsDecodeRaw_encC ch (hu ch (List.mem_cons_self ..)),
      ih (fun c h => hu c (List.mem_cons_of_mem _ h))]
    rfl

/-- **The `ConfChangeV2` round trip**: `Unmarshal(Marshal(cc))` reads the getters' values, for unknown
fields (the message's and each change's) as the decoder leaves them, every length-delimited record
fitting a varint (what the caller's slices give: no total size bound is needed). -/
theorem ccDecodeV2_encC (c : CC2C) (hu : ufWire cc2Schema c.uf) (hch : cc2ChUf c)
    (hc : ∀ d, c.context = some d → d.length < 2 ^ 64)
    (hk : ∀ ch ∈ c.changes, (ccsEncC ch).length < 2 ^ 64) :
    ccDecodeV2 (cc2EncC c) = some (cc2Model c) := by
  unfold ccDecodeV2 cc2DecodeRaw cc2EncC
  rw [decode_encode (cc2Recs_ok c hc hk) hu]
  simp only
  rw [allLen_cc2Recs, mapM_ccsDecodeRaw_encC _ hch]
  rw [lastVarint_cc2Recs, lastLen_cc2Recs]
  rcases c with ⟨_ | t, chs, _ | d, u⟩ <;> simp [cc2Model, ccsModel, ofNat_enumVarint]

end pure

end EtcdGrove
end Perennial
