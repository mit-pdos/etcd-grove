/- Lean-first (no Rocq counterpart).

# W1 across a resize's zeros (I3b, `wal-tc5`; pure)

A truncate announces the bytes it cuts off with the zero stamped by its change number `n`
(`rsAnn`), and `n` is among the resize stamps the layout's `OsMeta` knows (`rzMeta`, `rsPostK true`;
`segRzOf`). W1's change disjunct (`AsOfW`) excludes a candidate of a known resize stamp, so W1 over
the bytes with the zero appended gives W1 over the bytes without it: a frame as of a change at or
after `n` would read the truncate's zero (excluded), one as of a change before `n` reads what the
bytes had before (`latestAt_append_lt`), and as of the last sync the zero stamped `n > 0` is not
read (`valAt_append_pos`).

* `AsOfW.drop_rz`, `W1G.drop_rz`: the transport from the window's bytes to the exact tail's.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Abs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace WalFs

open Fs WalEnc

theorem latestAt_append_lt (c : Cands) (x : w8) {n k : Nat} (hk : k < n) :
    latestAt (c ++ [(x, n)]) k = latestAt c k := by
  simp [latestAt, List.filter_append, show ¬ n ≤ k by omega]

theorem valAt_append_pos (c : Cands) (x : w8) {n : Nat} (hn : 0 < n) :
    valAt (c ++ [(x, n)]) 0 = valAt c 0 := by
  rw [valAt_latestAt, valAt_latestAt, latestAt_append_lt c x hn]

/-- A byte's candidates `cs' b`: those of `cs b`, or those with a resize's zero appended, its stamp
`n > 0` among the resize stamps `rz`. -/
def RzCands (rz : List Nat) (cs cs' : Cands) : Prop :=
  cs' = cs ∨ ∃ n, 0 < n ∧ n ∈ rz ∧ cs' = cs ++ [(0, n)]

section wc
variable [GooseExts]

/-- **A window's candidates across a step that appends known resizes' zeros** (a resize's first step,
`segBytesX_rzSeg`/`_rzGrow`): `segBytesX` as long, `hi` no higher, each candidate list the old one or
with a zero stamped by a resize `g'` knows; `g'` knows `g`'s stamps; the stream zero from `wr` on (W1-K:
the resize's zeros past the stream). -/
theorem WinCands.rz {S old : List w8} {wr : Nat} {g g' : SegG} (h : WinCands S old wr g)
    (hhi : g'.om.hi ≤ g.om.hi) (hlen : (segBytesX g').length = (segBytesX g).length)
    (hcand : ∀ b, b < (segBytesX g).length →
      RzCands g'.om.rz ((segBytesX g).getD b (0, [])).2 ((segBytesX g').getD b (0, [])).2)
    (hrz : ∀ s ∈ g.om.rz, s ∈ g'.om.rz) (hS : ∀ b, wr ≤ b → S.getD b 0 = 0) :
    WinCands S old wr g' := by
  obtain ⟨h1, h2⟩ := h
  refine ⟨by omega, fun b hb1 hb2 q hq => ?_⟩
  rw [hlen] at hb2
  rcases hcand b hb2 with e | ⟨n, -, hn, e⟩
  · rw [e] at hq; exact (h2 b hb1 hb2 q hq).mono_rz hrz
  · rw [e] at hq
    rcases List.mem_append.1 hq with hq | hq
    · exact (h2 b hb1 hb2 q hq).mono_rz hrz
    · simp only [List.mem_singleton] at hq; subst hq; exact winShape_rz hn (hS b hb1)

/-- **A window's candidates across a step that keeps `segBytesX`'s candidates** (a resize's landing,
`segBytesX_rzLand`/`_rzLandG`): the old candidates a prefix of the new ones' (position by position),
`hi` no higher and the new bytes within it (so `segBytesX` no longer), the stamps known kept. -/
theorem WinCands.same {S old : List w8} {wr : Nat} {g g' : SegG} (h : WinCands S old wr g)
    (hhi : g'.om.hi ≤ g.om.hi) (hbs : g'.bs.length ≤ g'.om.hi)
    (hlen : (segBytesX g).length ≤ (segBytesX g').length)
    (hcand : ∀ b, b < (segBytesX g).length →
      ((segBytesX g').getD b (0, [])).2 = ((segBytesX g).getD b (0, [])).2)
    (hrz : ∀ s ∈ g.om.rz, s ∈ g'.om.rz) : WinCands S old wr g' := by
  obtain ⟨h1, h2⟩ := h
  have hmax := segBytesX_length_le_max g'
  have hl : (segBytesX g').length = (segBytesX g).length := by omega
  refine ⟨by omega, fun b hb1 hb2 q hq => ?_⟩
  rw [hl] at hb2
  rw [hcand b hb2] at hq
  exact (h2 b hb1 hb2 q hq).mono_rz hrz

end wc

/-- **W1 over the candidates with a known resize's zeros appended gives W1 without them.** -/
theorem AsOfW.drop_rz {cs cs' : Nat → Cands} {rz : List Nat} {v : Nat → w8} {o len : Nat}
    (hc : ∀ b, o ≤ b → b < o + len → RzCands rz (cs b) (cs' b))
    (h : AsOfW cs' rz v o len) : AsOfW cs rz v o len := by
  rcases h with h | ⟨k, hk, h⟩
  · left; intro b h1 h2
    rw [h b h1 h2]
    rcases hc b h1 h2 with e | ⟨n, hn, -, e⟩
    · rw [e]
    · rw [e, valAt_append_pos _ _ hn]
  · right; refine ⟨k, hk, fun b h1 h2 => ?_⟩
    obtain ⟨p, hp, hv, hp0, hpr⟩ := h b h1 h2
    rcases hc b h1 h2 with e | ⟨n, hn, hnr, e⟩
    · rw [e] at hp; exact ⟨p, hp, hv, hp0, hpr⟩
    · rw [e] at hp
      by_cases hnk : n ≤ k
      · rw [latestAt_append_last _ _ hnk] at hp
        cases hp; exact absurd hnr hpr
      · rw [latestAt_append_lt _ _ (by omega)] at hp
        exact ⟨p, hp, hv, hp0, hpr⟩

/-- **`W1G` over a layout's bytes with known resizes' zeros appended gives `W1G` over the bytes
without them** (the bytes with the zeros at least as long: past the shorter bytes `W1G` says nothing). -/
theorem W1G.drop_rz {C : WalCodec} {js : List Ino} {img : Ino → List w8}
    {bsOf bsOf' : Ino → Option (List ByteG)} {rzOf : Ino → List Nat}
    (h : W1G C js img bsOf' rzOf)
    (hb : ∀ i bs, bsOf i = some bs → ∃ bs', bsOf' i = some bs' ∧ bs.length ≤ bs'.length ∧
      ∀ b, b < bs.length → RzCands (rzOf i) (bs.getD b (0, [])).2 (bs'.getD b (0, [])).2) :
    W1G C js img bsOf rzOf := by
  intro k p hp i bs hi hbs hsz
  obtain ⟨bs', hbs', hl, hc⟩ := hb i bs hbs
  have h1 := h k p hp i bs' hi hbs' (by omega)
  exact AsOfW.drop_rz (fun b h1 h2 => hc b (by omega)) h1

end WalFs
end EtcdGrove
end Perennial

end
