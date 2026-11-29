/- Lean-first (no Rocq counterpart).

# W1 across a resize's zeros (I3b, `wal-tc5`; pure)

A truncate announces the bytes it cuts off with the zero stamped by its change number `n`
(`rsAnn`), and `n` is among the resize stamps the layout's `OsMeta` knows (`rzMeta`, `rsPostK true`;
`segRzOf`). W1's change disjunct (`AsOfW`) excludes a candidate of a known resize stamp, so W1 over
the bytes with the zero appended gives W1 over the bytes without it: a frame as of a change at or
after `n` would read the truncate's zero (excluded), one as of a change before `n` reads what the
bytes had before (`latestAt_append_lt`), and as of the last sync the zero stamped `n > 0` is not
read (`valAt_append_pos`).

* `W1G.prefix`: W1 over bytes with the same candidates, no longer (W1-L: `drop_rz` deleted).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Abs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace WalFs

open Fs WalEnc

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

/-- **`W1G` over a layout's bytes gives `W1G` over bytes with the same candidates, no longer** (past the
shorter bytes `W1G` says nothing; a landing's crash step, `crashOkA_same`). W1-L: in place of the
transport `W1G.drop_rz` over appended resize zeros, which W1 without `rz` does not allow. -/
theorem W1G.prefix {C : WalCodec} {js : List Ino} {img : Ino → List w8}
    {bsOf bsOf' : Ino → Option (List ByteG)} {rzOf : Ino → List Nat}
    (h : W1G C js img bsOf' rzOf)
    (hb : ∀ i bs, bsOf i = some bs → ∃ bs', bsOf' i = some bs' ∧ bs.length ≤ bs'.length ∧
      ∀ b, b < bs.length → (bs'.getD b (0, [])).2 = (bs.getD b (0, [])).2) :
    W1G C js img bsOf rzOf := by
  intro k p hp i bs hi hbs hsz
  obtain ⟨bs', hbs', hl, hc⟩ := hb i bs hbs
  exact AsOfW.congr (fun b _ h2 => hc b (by omega)) (fun _ _ _ => rfl) (fun _ h => h)
    (h k p hp i bs' hi hbs' (by omega))

end WalFs
end EtcdGrove
end Perennial

end
