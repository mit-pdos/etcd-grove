/-
**The expiry tie** (lease timing stage B, #90, step 4 item 2; `notes/lease-stage-b.md` §1.2 [M3.3], §5; ruling 2
of #90 7522595641, per segment). Lean-first (no Rocq counterpart).

`le.mu` relates each live lease's expiry (the words `v` of the expiry map `xe`, `xv`) to the lease's expiry history
`h` (`LessorTime.lean`), at the lessor's epoch `ε`, `time`'s `startNano` `s`, whether the lessor is primary
(`demotec ≠ nil`, `pr`) and the lease's TTL `t` (its `l.ttl`, `xTtlTie`). Three arms (`xTie`):
- **forever**: the expiry is the zero time (`Demote`, `Recover`, `NewLessor`, a non-primary `Grant`);
- **no monotonic reading**: the expiry's wall word lacks the flag, and the history's last entry is unreachable,
  `m ≥ 2^62` (the clock stays below; `notes/lease-stage-b.md` §1.2, "Leases without a monotonic reading");
- **the current entry**: the expiry has a monotonic reading, the lessor is primary, and the history's last entry
  is of the current epoch `ε`, with monotonic value `ext' + s` and the lease's TTL. Being the last entry, it is the
  last of `ε`'s current segment: what the seal and `Renew`'s re-check read.

Each writer keeps it (the lemmas below): `Grant` appends a `.grant` entry (primary, `lessorTimeMuT_grant`) or writes
`forever`; `Renew` appends a `.renew` entry (`lessorTimeMuT_renew`, anchored at `keepAnchor` of the last entry's
anchor and the new reading, so that it grows with no drift bound), the lease frozen before its re-check
(`lessorTimeMuT_peek`: the seal freeze, so that no seal of its segment is minted in between); `Promote`'s bump loosens every tie to `xTieLoose`
(the entry's epoch `≤ ε`), and its `.promote` entry, in the fresh epoch, restores it; `Demote` writes `forever`
everywhere and then may leave the primary state; `Revoke` drops the lease (its history stays); `Recover` writes
`forever`; `Checkpoint` writes no expiry. The Iris side is `lessorTimeMuT` (to replace `lessorTimeMu` in
`lessorMu` once every writer keeps it, `notes/STATUS.md`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.LessorTimeAppend
public import GooseLang.Ext.Clock.ReadingDrift
public import Proof.go_etcd_io.etcd.server.v3.lease.LeaseRealTime
public import Proof.go_etcd_io.etcd.server.v3.lease.PromoteFloor
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorGrantOnce

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace lease

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.lease

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]

theorem xvMono_xv (e : _root_.Perennial.time.Time) : xvMono (xv e) ↔ e.hasMono = true := by
  unfold xvMono xv _root_.Perennial.time.Time.hasMono; simp

/-- `forever` has no monotonic reading. -/
theorem xvMono_forever : ¬ xvMono xvForever := by
  have h : xvForever.1 = W64 0 := rfl
  unfold xvMono; rw [h]; intro hm; exact hm (by decide)

/-- **`forever` is never after a time with a monotonic reading** (#90 r20; `Renew`'s `refreshKeepLater` writes
its new value `n` only if `n.After(e)`, and the old `e` has a monotonic reading there): `forever`'s seconds are 0,
`e`'s at least `wallToInternal`. So `Renew`'s record is not `forever` (`lessorTimeMuT_renew`'s `hw`). -/
theorem after_forever_false (n e : _root_.Perennial.time.Time) (he : e.hasMono = true) (hn : xv n = xvForever) :
    _root_.Perennial.time.Time.after n e = false := by
  have hw : n.wall' = W64 0 := congrArg Prod.fst hn
  have hx : n.ext' = W64 0 := congrArg Prod.snd hn
  have hnm : n.hasMono = false := by
    simp only [_root_.Perennial.time.Time.hasMono, hw]; decide
  have hsn : n.secOf = W64 0 := by
    simp only [_root_.Perennial.time.Time.secOf, hnm, Bool.false_eq_true, ↓reduceIte, hx]
  have hws := _root_.Perennial.time.Time.wallSec_lt e
  have hse : e.secOf = W64 59453308800 + e.wallSec := by
    simp only [_root_.Perennial.time.Time.secOf, he, ↓reduceIte, _root_.Perennial.time.Time.wallSec]
  have hpos : 0 < sint.Z e.secOf := by rw [hse]; word
  simp only [_root_.Perennial.time.Time.after, _root_.Perennial.time.Time.before, he, hnm, Bool.and_false,
    Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, not_or, not_and, hsn]
  have h0 : sint.Z (W64 0 : w64) = 0 := by decide
  refine ⟨by omega, fun h => ?_⟩
  rw [h] at hpos; omega

/-- (#90 r33) **`After` between two times with a monotonic reading compares them** (`Renew`'s `hlater`: the kept
or replaced record's monotonic value is not below the old one's). -/
theorem after_mono_lt (n e : _root_.Perennial.time.Time) (hn : n.hasMono = true) (he : e.hasMono = true)
    (h : _root_.Perennial.time.Time.after n e = true) : sint.Z e.ext' < sint.Z n.ext' := by
  simp only [_root_.Perennial.time.Time.after, _root_.Perennial.time.Time.before, hn, he, Bool.and_self,
    ↓reduceIte, decide_eq_true_eq] at h
  exact h

/-- **`Promote`'s loosened tie** (between its epoch bump and the lease's `.promote` entry): as `xTie`, the third
arm's entry of an epoch `≤ ε` and the primacy dropped. -/
def xTieLoose (s : Int) (ε : Nat) (t : Int) (v : w64 × w64) (h : List XEntry) : Prop :=
  xS3 → v = xvForever ∨
  (¬ xvMono v ∧ ∃ x, h.getLast? = some x ∧ 2 ^ 62 ≤ x.m) ∨
  (xvMono v ∧ ∃ x, h.getLast? = some x ∧ x.ep ≤ ε ∧ x.m = sint.Z v.2 + s ∧ x.t = t)

/-- **A primary `Grant`'s entry** (`ls:313`'s `refresh(0)`): of the epoch `ε`, at the monotonic value `m`, anchored
at the refresh's reading `a`, with the lease's TTL `t`. -/
abbrev grantEntry (ε : Nat) (a : w64 × Nat) (m t : Int) : XEntry :=
  { ep := ε, kind := .grant, m := m, E := Clock.reachBound a m, a := a, t := t }

/-- **`Renew`'s entry** (`refreshKeepLater`): of the epoch `ε`, at the monotonic value `m`, anchored at whichever of
the last entry `y`'s anchor and the new reading `a` gives the larger bound of `m` (`keepAnchor`, H1), with the
lease's TTL `t`. Anchoring at the larger of the two makes the entry grow over `y` with no drift bound
(`renew_ok`). -/
abbrev renewEntry (ε : Nat) (y : XEntry) (a : w64 × Nat) (m t : Int) : XEntry :=
  { ep := ε, kind := .renew, m := m, E := Clock.reachBound (keepAnchor y.a a m) m, a := keepAnchor y.a a m,
    t := t }

end defs

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]

/-- **A time with a monotonic reading is not `After` a record whose wall is past Go's window** (#90 r24 item 2
(b)): its seconds since year 1 are `wallToInternal` plus its 33-bit seconds field, below the record's. So
`Renew`'s `refreshKeepLater` keeps such a record (`lessorTimeMuT_renew`'s `hv`). -/
theorem after_wall_false (n e : _root_.Perennial.time.Time) (hn : n.hasMono = true) (he : e.hasMono = false)
    (hw : xWall (xv e)) : _root_.Perennial.time.Time.after n e = false := by
  have hws := _root_.Perennial.time.Time.wallSec_lt n
  have hsn : n.secOf = W64 59453308800 + n.wallSec := by
    simp only [_root_.Perennial.time.Time.secOf, hn, ↓reduceIte, _root_.Perennial.time.Time.wallSec]
  have hse : e.secOf = e.ext' := by
    simp only [_root_.Perennial.time.Time.secOf, he, Bool.false_eq_true, ↓reduceIte]
  have hlt : sint.Z n.secOf < 59453308800 + 2 ^ 33 := by rw [hsn]; word
  have hw' : 59453308800 + 2 ^ 33 ≤ sint.Z e.secOf := by rw [hse]; exact hw.1
  simp only [_root_.Perennial.time.Time.after, _root_.Perennial.time.Time.before, he, hn, Bool.false_and,
    Bool.and_false, Bool.false_eq_true, ↓reduceIte, decide_eq_false_iff_not, not_or, not_and]
  refine ⟨by omega, fun h => ?_⟩
  rw [h] at hw'; omega

/-- (#90 r53) **A record without a monotonic reading whose wall is past Go's window is at or past 2125**
(`xWallT`, what `time.Until`'s wall branch asks): its seconds since year 1 are its `ext` word, at least
`59453308800 + 2^33` (`xWall`), above `wallLimitSec + 62135596800`; its nanoseconds are `xWall`'s. -/
theorem xWallT_of_xWall (e : _root_.Perennial.time.Time) (he : e.hasMono = false) (hw : xWall (xv e)) : xWallT e := by
  have hse : e.secOf = e.ext' := by
    simp only [_root_.Perennial.time.Time.secOf, he, Bool.false_eq_true, ↓reduceIte]
  obtain ⟨h1, h2⟩ := hw
  simp only [xv] at h1 h2
  unfold xWallT
  refine ⟨h2, ?_⟩
  rw [hse]; unfold Clock.wallLimitSec; omega

/-- A record written to the leases `Z`'s map keeps `xWallOn` if it does. -/
theorem xWallOn_insert {Z : w64 → Prop} {X : GMap w64 (w64 × w64)} {id : w64} {w : w64 × w64}
    (h : xWallOn Z X) (hw : xS3 → Z id → w ≠ xvForever → ¬ xvMono w → xWall w) : xWallOn Z (X.insert id w) := by
  intro hS k u hku hz hne hm
  by_cases hik : id = k
  · subst hik; simp at hku; subst hku; exact hw hS hz hne hm
  · rw [GMap.lookup_insert_ne _ _ hik] at hku; exact h hS k u hku hz hne hm

theorem xWallOn_delete {Z : w64 → Prop} {X : GMap w64 (w64 × w64)} {id : w64} (h : xWallOn Z X) :
    xWallOn Z (X.delete id) := by
  intro hS k u hku hz hne hm
  by_cases hik : id = k
  · subst hik; simp at hku
  · rw [GMap.lookup_delete_ne _ hik] at hku; exact h hS k u hku hz hne hm

theorem xWallOn_forever {Z : w64 → Prop} {X : GMap w64 (w64 × w64)} {id : w64} (h : xWallOn Z X) :
    xWallOn Z (X.insert id xvForever) :=
  xWallOn_insert h (fun _ _ hne => absurd rfl hne)

theorem xWallOn_noS3 {Z : w64 → Prop} {X : GMap w64 (w64 × w64)} (hS : ¬ xS3) : xWallOn Z X :=
  fun h => absurd h hS

/-- (#90 r24 item 2 (b)) **A refresh with a TTL in fix12's cap keeps the wall bound** (`Grant`'s, fix12's `MaxLeaseTTL`;
`Renew`'s, its stored `l.ttl`): with no extension, the monotonic sum `ext + ttl·10^9` does not overflow (the reading
under `2^62`, `startNano` not negative), so `Lease.refresh.spec`'s r23 post (`hstrip`) puts a stripped record's wall
past Go's window. -/
theorem refresh_wall {mono s tt : Int} {w : w64 × w64} (hm : mono < 2 ^ 62) (hs : 0 ≤ s) (ht0 : 0 ≤ tt)
    (ht : tt ≤ 946080000)
    (hstrip : ¬ xvMono w → mono - s + addDurationSatZ 0 (ttlDurationZ tt) < 2 ^ 63 → xWall w) :
    ¬ xvMono w → xWall w := by
  intro hw
  apply hstrip hw
  have hT : ttlDurationZ tt = tt * 1000000000 := by
    simp only [ttlDurationZ, clampI64, maxI64, minI64]; omega
  have hS : addDurationSatZ 0 (ttlDurationZ tt) = tt * 1000000000 := by
    rw [hT]
    have h1 := addDurationSatZ_cases 0 (tt * 1000000000)
    simp only [maxI64, minI64] at *
    omega
  rw [hS]; omega

/-- `forever` keeps the tie (`Demote`, `Recover`, `NewLessor`, a non-primary `Grant`). -/
theorem xTie_forever (s : Int) (ε : Nat) (pr : Prop) (t : Int) (h : List XEntry) : xTie s ε pr t xvForever h :=
  fun _ => Or.inl rfl

/-- **An entry appended with a monotonic expiry** (`Grant` primary, `Renew`): of the current epoch, the lessor
primary, at the expiry's monotonic value, with the lease's TTL. -/
theorem xTie_snoc_mono {s : Int} {ε : Nat} {pr : Prop} {t : Int} {v : w64 × w64} (h : List XEntry) (x : XEntry)
    (hv : xvMono v) (hpr : pr) (hep : x.ep = ε) (hm : x.m = sint.Z v.2 + s) (ht : x.t = t) :
    xTie s ε pr t v (h ++ [x]) :=
  fun _ => Or.inr (Or.inr ⟨hv, hpr, x, by simp, hep, hm, ht⟩)

/-- **An entry appended with an expiry without a monotonic reading**: unreachable; of the current epoch while
primary. -/
theorem xTie_snoc_nomono {s : Int} {ε : Nat} {pr : Prop} {t : Int} {v : w64 × w64} (h : List XEntry) (x : XEntry)
    (hv : ¬ xvMono v) (hm : 2 ^ 62 ≤ x.m) (hep : pr → x.ep = ε) : xTie s ε pr t v (h ++ [x]) :=
  fun _ => Or.inr (Or.inl ⟨hv, x, by simp, hm, hep⟩)

/-- **A written expiry and its appended entry**: `m` is the expiry's monotonic value if it has one, an
unreachable value otherwise (`notes/lease-stage-b.md` §1.2). -/
theorem xTie_snoc {s : Int} {ε : Nat} {pr : Prop} {t : Int} {v : w64 × w64} (h : List XEntry) (x : XEntry)
    (hpr : pr) (hep : x.ep = ε) (hm : if xvMono v then x.m = sint.Z v.2 + s else 2 ^ 62 ≤ x.m) (ht : x.t = t) :
    xTie s ε pr t v (h ++ [x]) := by
  by_cases hv : xvMono v
  · rw [if_pos hv] at hm; exact xTie_snoc_mono h x hv hpr hep hm ht
  · rw [if_neg hv] at hm; exact xTie_snoc_nomono h x hv hm (fun _ => hep)

/-- The tie does not need primacy once the lessor's expiries are all `forever` or without a monotonic reading
(`Demote` leaves the primary state after writing `forever` everywhere). -/
theorem xTie_unprimary {s : Int} {ε : Nat} {pr pr' : Prop} {t : Int} {v : w64 × w64} {h : List XEntry}
    (ht : xTie s ε pr t v h) (hv : ¬ xvMono v) (hp : ¬ pr') : xTie s ε pr' t v h := by
  intro hS
  rcases ht hS with ht | ⟨hnm, x, hx, hxm, -⟩ | ⟨hm, -⟩
  · exact Or.inl ht
  · exact Or.inr (Or.inl ⟨hnm, x, hx, hxm, fun h => absurd h hp⟩)
  · exact absurd hm hv

/-- Primacy gained keeps the tie (`Promote`'s fresh `demotec`), a record without a monotonic reading if its last
entry is of the epoch. -/
theorem xTie_primary {s : Int} {ε : Nat} {pr pr' : Prop} {t : Int} {v : w64 × w64} {h : List XEntry}
    (ht : xTie s ε pr t v h) (hp : pr') (hep : ∀ x, h.getLast? = some x → x.ep = ε) : xTie s ε pr' t v h := by
  intro hS
  rcases ht hS with ht | ⟨hnm, x, hx, hxm, -⟩ | ⟨hm, -, hx⟩
  · exact Or.inl ht
  · exact Or.inr (Or.inl ⟨hnm, x, hx, hxm, fun _ => hep x hx⟩)
  · exact Or.inr (Or.inr ⟨hm, hp, hx⟩)

/-- **`Promote`'s bump loosens the tie**: an entry of `ε` is of an epoch `≤ ε + 1`. -/
theorem xTie_bump {s : Int} {ε : Nat} {pr : Prop} {t : Int} {v : w64 × w64} {h : List XEntry}
    (ht : xTie s ε pr t v h) : xTieLoose s (ε + 1) t v h := by
  intro hS
  rcases ht hS with ht | ⟨hnm, x, hx, hxm, -⟩ | ⟨hm, -, x, hl, hep, hxm, hxt⟩
  · exact Or.inl ht
  · exact Or.inr (Or.inl ⟨hnm, x, hx, hxm⟩)
  · exact Or.inr (Or.inr ⟨hm, x, hl, by omega, hxm, hxt⟩)

/-- A tie is a loosened one at the same epoch. -/
theorem xTie_loose {s : Int} {ε : Nat} {pr : Prop} {t : Int} {v : w64 × w64} {h : List XEntry}
    (ht : xTie s ε pr t v h) : xTieLoose s ε t v h := by
  intro hS
  rcases ht hS with ht | ⟨hnm, x, hx, hxm, -⟩ | ⟨hm, -, x, hl, hep, hxm, hxt⟩
  · exact Or.inl ht
  · exact Or.inr (Or.inl ⟨hnm, x, hx, hxm⟩)
  · exact Or.inr (Or.inr ⟨hm, x, hl, by omega, hxm, hxt⟩)

/-- **The tie at a lease's record after a write to another lease's record** (insert, update or delete at
`id ≠ id'`): unchanged. -/
theorem xTieAt_insert_ne {s : Int} {ε : Nat} {pr : Prop} {t : Int} (X : GMap w64 (w64 × w64)) (id id' : w64)
    (w : w64 × w64) (h : List XEntry) (hne : id ≠ id') (ht : xTieAt s ε pr t (X.lookup id') h) :
    xTieAt s ε pr t ((X.insert id w).lookup id') h := by
  rw [GMap.lookup_insert_ne _ _ hne]; exact ht

theorem xTieAt_delete {s : Int} {ε : Nat} {pr : Prop} {t : Int} (X : GMap w64 (w64 × w64)) (id id' : w64)
    (h : List XEntry) (ht : xTieAt s ε pr t (X.lookup id') h) : xTieAt s ε pr t ((X.delete id).lookup id') h := by
  by_cases hne : id = id'
  · subst hne; exact ⟨fun v hv => (by simp at hv), ht.2⟩
  · rw [GMap.lookup_delete_ne _ hne]; exact ht

/-- The tie at a lease's own new record. -/
theorem xTieAt_insert_eq {s : Int} {ε : Nat} {pr : Prop} {t : Int} (X : GMap w64 (w64 × w64)) (id : w64)
    (w : w64 × w64) (h : List XEntry) (ht : xTie s ε pr t w h) (hb : epochBelow (ε + 1) h) :
    xTieAt s ε pr t ((X.insert id w).lookup id) h :=
  ⟨fun v hv => (by simp at hv; subst hv; exact ht), hb⟩

/-- No record, no tie (a lease not live: its history is free to grow, e.g. by a re-grant's entry). -/
theorem xTieAt_none {s : Int} {ε : Nat} {pr : Prop} {t : Int} (h : List XEntry) (hb : epochBelow (ε + 1) h) :
    xTieAt s ε pr t none h :=
  ⟨fun v hv => (by cases hv), hb⟩

/-- (#90 r11 item 2) An entry of the current epoch appended keeps the epoch bound. -/
theorem epochBelow_snoc {ε : Nat} {h : List XEntry} {x : XEntry} (hb : epochBelow (ε + 1) h) (hx : x.ep = ε) :
    epochBelow (ε + 1) (h ++ [x]) := by
  intro y hy
  rcases List.mem_append.1 hy with hy | hy
  · exact hb y hy
  · rw [List.mem_singleton] at hy; subst hy; omega

/-! ### The appended entries' facts (what the append core asks of them) -/

/-- The last entry of a history is the last of its epoch. -/
theorem lastInEpoch_of_getLast {h : List XEntry} {y : XEntry} (hy : h.getLast? = some y) :
    lastInEpoch h y.ep = some y := by
  obtain ⟨ys, rfl⟩ := List.getLast?_eq_some_iff.mp hy
  exact lastInEpoch_snoc_eq ys y

/-- A grant starts a new segment, which is not a promoted one. -/
theorem not_promotedIn_snoc_grant (h : List XEntry) (x : XEntry) (hk : x.kind = .grant) :
    ¬ promotedIn (h ++ [x]) x.ep := by
  rintro ⟨y, hy, hyk⟩
  have hseg : segIn (h ++ [x]) x.ep = [x] := by
    simp only [segIn]; rw [entriesIn_snoc_eq, lastSeg_snoc, if_pos hk]
  rw [segFirst, hseg] at hy
  simp only [List.head?_cons, Option.some.injEq] at hy
  subst hy; rw [hk] at hyk; cases hyk

/-- An append that is not a grant, to a nonempty segment, keeps the segment's first entry: a promoted segment after
it was one before. -/
theorem promotedIn_of_snoc (h : List XEntry) (x : XEntry) (hk : x.kind ≠ .grant) (hne : segIn h x.ep ≠ [])
    (hp : promotedIn (h ++ [x]) x.ep) : promotedIn h x.ep := by
  obtain ⟨y, hy, hyk⟩ := hp
  refine ⟨y, ?_, hyk⟩
  have hseg : segIn (h ++ [x]) x.ep = segIn h x.ep ++ [x] := by
    simp only [segIn]; rw [entriesIn_snoc_eq, lastSeg_snoc, if_neg hk]
  unfold segFirst at hy ⊢
  rw [hseg] at hy
  cases hl : segIn h x.ep with
  | nil => exact absurd hl hne
  | cons a l => rw [hl] at hy; simpa using hy

/-- The bound a reading gives grows with the deadline. -/
theorem reachBound_mono (a : w64 × Nat) {m m' : Int} (hm : m ≤ m') :
    Clock.reachBound a m ≤ Clock.reachBound a m' := by
  unfold Clock.reachBound
  have h : ((m - sint.Z a.1 : Int) : Rat) ≤ ((m' - sint.Z a.1 : Int) : Rat) := by
    exact_mod_cast (by omega : m - sint.Z a.1 ≤ m' - sint.Z a.1)
  unfold Clock.rho
  grind

/-- The floor holds of an entry at least a floored one, with the same TTL. -/
theorem floorOk_of_le {τs : Rat} {D : Int} {x y : XEntry} (hy : floorOk τs D y) (ht : x.t = y.t)
    (hE : y.E ≤ x.E) : floorOk τs D x := by
  unfold floorOk at hy ⊢; rw [ht]; grind

/-- **A primary `Grant`'s entry keeps the history's facts**: its bound is its anchor's; it is a grant (no growth
asked); it starts a new segment, which is not promoted (the floor is vacuous). -/
theorem grant_ok (h1 : List XEntry) (ε : Nat) (a : w64 × Nat) (m t : Int) :
    entryOk (grantEntry ε a m t) ∧
      ((grantEntry ε a m t).kind ≠ .grant → ∀ z, lastInEpoch h1 (grantEntry ε a m t).ep = some z →
        z.E ≤ (grantEntry ε a m t).E) ∧
      ∀ (τs : Rat) (D : Int), epochFloor h1 (grantEntry ε a m t).ep τs D →
        epochFloor (h1 ++ [grantEntry ε a m t]) (grantEntry ε a m t).ep τs D :=
  ⟨rfl, fun hk => absurd rfl hk, fun τs D hf => epochFloor_snoc h1 _ _ τs D hf
    (fun _ hp => absurd hp (not_promotedIn_snoc_grant h1 _ rfl))⟩

/-- **`Renew`'s entry keeps the history's facts** (`notes/lease-stage-b.md` §4: "`refreshKeepLater`: the new value
is later than the last entry, the kept one has `E ≥ E_o`"), given the last entry `y` of `h1` (of the epoch `ε`, the
lease's TTL `t`, its bound its anchor's) and a deadline `m` at least `y`'s: its bound is its anchor's; it is at least
`y`, the epoch's last (`keepAnchor_ge_old` and `reachBound_mono`: no drift bound); and it keeps the floor (a promoted
segment stays promoted, and `y` is floored with the same TTL). -/
theorem renew_ok {h1 : List XEntry} {y : XEntry} {ε : Nat} {a : w64 × Nat} {m t : Int}
    (hy : h1.getLast? = some y) (hyep : y.ep = ε) (hyt : y.t = t) (hyE : entryOk y) (hm : y.m ≤ m) :
    entryOk (renewEntry ε y a m t) ∧
      ((renewEntry ε y a m t).kind ≠ .grant → ∀ z, lastInEpoch h1 (renewEntry ε y a m t).ep = some z →
        z.E ≤ (renewEntry ε y a m t).E) ∧
      ∀ (τs : Rat) (D : Int), epochFloor h1 (renewEntry ε y a m t).ep τs D →
        epochFloor (h1 ++ [renewEntry ε y a m t]) (renewEntry ε y a m t).ep τs D := by
  have hl : lastInEpoch h1 ε = some y := by rw [← hyep]; exact lastInEpoch_of_getLast hy
  have hle : y.E ≤ (renewEntry ε y a m t).E := by
    have h1' := reachBound_mono y.a hm
    have h2 := keepAnchor_ge_old y.a a m
    unfold entryOk at hyE
    show y.E ≤ Clock.reachBound (keepAnchor y.a a m) m
    rw [hyE]; grind
  refine ⟨rfl, fun _ z hz => ?_, fun τs D hf => ?_⟩
  · have hz' : lastInEpoch h1 ε = some z := hz
    rw [hl] at hz'
    cases hz'
    exact hle
  · apply epochFloor_snoc h1 _ _ τs D hf
    intro _ hp
    have hne : segIn h1 ε ≠ [] := by
      intro he; have := lastInEpoch_mem_segIn hl; rw [he] at this; cases this
    have hp' := promotedIn_of_snoc h1 (renewEntry ε y a m t) (fun h => by cases h) hne hp
    exact floorOk_of_le (epochFloor_last hf hp' hl) hyt.symm hle

/-- (#90 pg48, S8b) The floor holds of an entry whose deadline is past a floored one's by at least the TTLs'
difference, from the same anchor. -/
theorem floorOk_of_shift {τs : Rat} {D : Int} {x y : XEntry} {m : Int} (hy : floorOk τs D y)
    (hyE : entryOk y) (hE : Clock.reachBound y.a m ≤ x.E) (hmt : y.m + (x.t - y.t) * 1000000000 ≤ m) :
    floorOk τs D x := by
  unfold floorOk at hy ⊢
  unfold entryOk Clock.reachBound at hyE
  unfold Clock.reachBound at hE
  generalize (1000000000 : Int) = K at hy hmt ⊢
  rw [Int.sub_mul] at hmt
  have hi : D + x.t * K + (y.m - sint.Z y.a.1) ≤ (D + y.t * K) + (m - sint.Z y.a.1) := by
    omega
  have hr : ((D + x.t * K + (y.m - sint.Z y.a.1) : Int) : Rat) ≤
      ((D + y.t * K + (m - sint.Z y.a.1) : Int) : Rat) := by exact_mod_cast hi
  push_cast at hr hy hyE hE ⊢
  unfold Clock.rho at *
  grind

/-- (#90 pg48, S8b) **`Renew`'s entry over a kept record without a monotonic reading** (`renew_ok` without the
TTL's equality): the deadline `m` at least the last entry `y`'s, past it by the TTLs' difference, keeps the floor
(`floorOk_of_shift`). -/
theorem renewKeep_ok {h1 : List XEntry} {y : XEntry} {ε : Nat} {a : w64 × Nat} {m t : Int}
    (hy : h1.getLast? = some y) (hyep : y.ep = ε) (hyE : entryOk y) (hm : y.m ≤ m)
    (hmt : y.m + (t - y.t) * 1000000000 ≤ m) :
    entryOk (renewEntry ε y a m t) ∧
      ((renewEntry ε y a m t).kind ≠ .grant → ∀ z, lastInEpoch h1 (renewEntry ε y a m t).ep = some z →
        z.E ≤ (renewEntry ε y a m t).E) ∧
      ∀ (τs : Rat) (D : Int), epochFloor h1 (renewEntry ε y a m t).ep τs D →
        epochFloor (h1 ++ [renewEntry ε y a m t]) (renewEntry ε y a m t).ep τs D := by
  have hl : lastInEpoch h1 ε = some y := by rw [← hyep]; exact lastInEpoch_of_getLast hy
  have hge : Clock.reachBound y.a m ≤ (renewEntry ε y a m t).E := keepAnchor_ge_old y.a a m
  have hle : y.E ≤ (renewEntry ε y a m t).E := by
    have h1' := reachBound_mono y.a hm
    unfold entryOk at hyE
    rw [hyE]; grind
  refine ⟨rfl, fun _ z hz => ?_, fun τs D hf => ?_⟩
  · have hz' : lastInEpoch h1 ε = some z := hz
    rw [hl] at hz'
    cases hz'
    exact hle
  · apply epochFloor_snoc h1 _ _ τs D hf
    intro _ hp
    have hne : segIn h1 ε ≠ [] := by
      intro he; have := lastInEpoch_mem_segIn hl; rw [he] at this; cases this
    have hp' := promotedIn_of_snoc h1 (renewEntry ε y a m t) (fun h => by cases h) hne hp
    exact floorOk_of_shift (epochFloor_last hf hp' hl) hyE hge hmt

/-- **The last reading of a chain satisfies its condition.** -/
theorem clockChain_last {R : Option (w64 × Nat) → ClockRead → Prop} :
    ∀ {p : Option (w64 × Nat)} {l : List ClockRead} {x : ClockRead},
      clockChain R p l → l.getLast? = some x → ∃ q, R q x
  | _, [], _, _, h => by simp at h
  | p, [y], x, hc, h => by
    simp only [List.getLast?_singleton, Option.some.injEq] at h
    subst h
    simp only [clockChain] at hc
    exact ⟨p, hc.1⟩
  | _, y :: z :: l, x, hc, h => by
    rw [List.getLast?_cons_cons] at h
    have hc' : clockChain R (some y.key) (z :: l) := by simp only [clockChain] at hc ⊢; exact hc.2
    exact clockChain_last hc' h

end lemmas

/-! ### `le.mu`'s time share with the ties (the Iris side; not yet `lessorMu`'s, see the module doc) -/

section iris
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]

theorem primTie_nil_intro (γt : LessorTimeNames) (ε : Nat) (q : Qp) :
    (ε ↪[γt.ee]□ () : IProp GF) ⊢ primTie γt ε chan.nil q := by
  unfold primTie; rw [if_pos rfl]

theorem primTie_own (γt : LessorTimeNames) (ε : Nat) (dc : GoChan) (q : Qp) (hdc : dc ≠ chan.nil) :
    primTie (GF := GF) γt ε dc q ⊢ ε ↪[γt.ee]{#q} () := by
  unfold primTie; rw [if_neg hdc]

/-- The primacy element persisted: the epoch ended (`Demote`, and `Promote` closing the old `demotec`). -/
theorem primTie_end (γt : LessorTimeNames) (ε : Nat) (dc : GoChan) :
    primTie (GF := GF) γt ε dc 1 ⊢ |==> ε ↪[γt.ee]□ () := by
  unfold primTie
  split
  · iintro #H; imodintro; iexact H
  · iintro H
    imod (ghostMapElem_persist (GF := GF) ε γt.ee (DFrac.own 1) ()) $$ H with #H
    imodintro; iexact H

theorem xTtlTie_lookup (M : GMap w64 Loc) (T : GMap w64 Int) (id : w64) (l : Loc) (tw : w64)
    (hM : M.lookup id = some l) :
    xTtlTie (GF := GF) M T ∗ lsF go!"ttl" l ↦□ tw ⊢ xTtlTie M T ∗ ⌜T.lookup id = some (sint.Z tw)⌝ := by
  unfold xTtlTie
  iintro ⟨HT, #Htw⟩
  icases (BigSepM.bigSepM_lookup_acc (Φ := fun i l => xTtlAt (GF := GF) T i l) hM).1 $$ HT with ⟨Hb, Hacc⟩
  iunfold xTtlAt at Hb
  icases Hb with ⟨%tw', #H1, %HT1⟩
  icombine H1 Htw gives %E
  subst E
  ihave HT := Hacc $$ []
  · iunfold xTtlAt; iexists tw'; iframe H1; ipureintro; exact HT1
  iframe HT; ipureintro; exact HT1

theorem xTtlTie_delete (M : GMap w64 Loc) (T : GMap w64 Int) (id : w64) (l : Loc) (hM : M.lookup id = some l) :
    xTtlTie (GF := GF) M T ⊢ xTtlTie (M.delete id) T := by
  unfold xTtlTie
  iintro HT
  icases (BigSepM.bigSepM_delete (Φ := fun i l => xTtlAt (GF := GF) T i l) hM).1 $$ HT with ⟨-, HT⟩
  iexact HT

theorem xTtlTie_insert (M : GMap w64 Loc) (T : GMap w64 Int) (id : w64) (l : Loc) (tw : w64)
    (hM : M.lookup id = none) :
    xTtlTie (GF := GF) M T ∗ lsF go!"ttl" l ↦□ tw ⊢ xTtlTie (M.insert id l) (T.insert id (sint.Z tw)) := by
  unfold xTtlTie
  iintro ⟨HT, #Htw⟩
  iapply (BigSepM.bigSepM_insert (Φ := fun i l => xTtlAt (GF := GF) (T.insert id (sint.Z tw)) i l) hM).2
  isplitr
  · iunfold xTtlAt; iexists tw; iframe Htw; ipureintro; simp [GMap.lookup_insert]
  iapply (BigSepM.bigSepM_mono (Φ := fun i l => xTtlAt (GF := GF) T i l)
    (Ψ := fun i l => xTtlAt (GF := GF) (T.insert id (sint.Z tw)) i l) (fun {k v} hk => ?_)) $$ HT
  have hne : id ≠ k := by
    intro e; subst e
    have hk' : M.lookup id = some v := hk
    rw [hM] at hk'; cases hk'
  unfold xTtlAt
  iintro ⟨%tw', #H1, %HT1⟩
  iexists tw'; iframe H1; ipureintro; rw [GMap.lookup_insert_ne _ _ hne]; exact HT1

theorem epochEsMuW_mono {R : Prop} (γt : LessorTimeNames) (q : Qp) (ε : Nat) (P P' : Prop) (h : P → P') :
    epochEsMuW (GF := GF) γt q ε P R ⊢ epochEsMuW γt q ε P' R := by
  unfold epochEsMuW
  iintro ⟨%Es, Ha, %HEs, %HP, He, #Hst⟩
  iexists Es; iframe Ha He Hst; ipureintro; exact ⟨HEs, fun S hS => h (HP.1 S hS), fun hn => h (HP.2 hn)⟩

/-- (#90 r28) `epochEsMuW` at a weaker condition of the start (`Demote`'s: not primary, no start asked). -/
theorem epochEsMuW_weakR {P : Prop} (γt : LessorTimeNames) (q : Qp) (ε : Nat) (R R' : Prop) (h : R' → R) :
    epochEsMuW (GF := GF) γt q ε P R ⊢ epochEsMuW γt q ε P R' := by
  unfold epochEsMuW epochStartedIf
  iintro ⟨%Es, Ha, %HEs, %HP, He, #Hst⟩
  iexists Es; iframe Ha He
  isplitr
  · ipureintro; exact HEs
  isplitr
  · ipureintro; exact HP
  icases Hst with (%Hn | #Hst)
  · ileft; ipureintro; exact fun hR' => Hn (h hR')
  · iright; iexact Hst

/-! #### The TTL cap (#90 r34) -/

theorem xTtlCap_nil (M : GMap w64 Loc) (T : GMap w64 Int) : xTtlCap chan.nil M T :=
  fun _ hdc => absurd rfl hdc

theorem xTtlCap_delete {dc : GoChan} {M : GMap w64 Loc} {T : GMap w64 Int} (id : w64) (h : xTtlCap dc M T) :
    xTtlCap dc (M.delete id) T := by
  intro hS hdc k t hk ht
  by_cases hik : id = k
  · subst hik; simp at hk
  · rw [GMap.lookup_delete_ne _ hik] at hk; exact h hS hdc k t hk ht

theorem xTtlCap_insert {dc : GoChan} {M : GMap w64 Loc} {T : GMap w64 Int} (id : w64) (l : Loc) (t : Int)
    (h : xTtlCap dc M T) (ht : xS3 → dc ≠ chan.nil → 0 ≤ t ∧ t ≤ 946080000) :
    xTtlCap dc (M.insert id l) (T.insert id t) := by
  intro hS hdc k u hk hu
  by_cases hik : id = k
  · subst hik
    rw [GMap.lookup_insert] at hu
    cases hu
    exact ht hS hdc
  · rw [GMap.lookup_insert_ne _ _ hik] at hk
    rw [GMap.lookup_insert_ne _ _ hik] at hu
    exact h hS hdc k u hk hu

/-! #### The monotonic-reading clause (#90 D1a P3a2b) -/

theorem xMonoCap_false {pr : Prop} {Z : w64 → Prop} {X : GMap w64 (w64 × w64)} : xMonoCap false pr Z X :=
  fun _ hc => by cases hc

theorem xMonoCap_Z {c : Bool} {pr : Prop} {Z Z' : w64 → Prop} {X : GMap w64 (w64 × w64)}
    (hZ : ∀ k, ¬ Z' k → ¬ Z k) (h : xMonoCap c pr Z X) : xMonoCap c pr Z' X :=
  fun hS hc hp k v hv hz hf => h hS hc hp k v hv (hZ k hz) hf

theorem xMonoCap_pr {c : Bool} {pr pr' : Prop} {Z : w64 → Prop} {X : GMap w64 (w64 × w64)}
    (hp : pr' → pr) (h : xMonoCap c pr Z X) : xMonoCap c pr' Z X :=
  fun hS hc hp' => h hS hc (hp hp')

theorem xMonoCap_insert {c : Bool} {pr : Prop} {Z : w64 → Prop} {X : GMap w64 (w64 × w64)} {id : w64}
    {w : w64 × w64} (h : xMonoCap c pr Z X)
    (hw : xS3 → c = true → pr → ¬ Z id → w ≠ xvForever → xvMono w ∨ xWall w) : xMonoCap c pr Z (X.insert id w) := by
  intro hS hc hp k v hkv hz hf
  by_cases hik : id = k
  · subst hik; simp at hkv; subst hkv; exact hw hS hc hp hz hf
  · rw [GMap.lookup_insert_ne _ _ hik] at hkv; exact h hS hc hp k v hkv hz hf

theorem xMonoCap_forever {c : Bool} {pr : Prop} {Z : w64 → Prop} {X : GMap w64 (w64 × w64)} {id : w64}
    (h : xMonoCap c pr Z X) : xMonoCap c pr Z (X.insert id xvForever) :=
  xMonoCap_insert h (fun _ _ _ _ hf => absurd rfl hf)

theorem xMonoCap_delete {c : Bool} {pr : Prop} {Z : w64 → Prop} {X : GMap w64 (w64 × w64)} (id : w64)
    (h : xMonoCap c pr Z X) : xMonoCap c pr Z (X.delete id) := by
  intro hS hc hp k v hkv hz hf
  by_cases hik : id = k
  · subst hik; simp at hkv
  · rw [GMap.lookup_delete_ne _ hik] at hkv; exact h hS hc hp k v hkv hz hf

/-- **The cap read at one live lease** (pure): its TTL word, which `xTtlTie` puts in `T`. -/
theorem xTtlCap_at {dc : GoChan} {M : GMap w64 Loc} {T : GMap w64 Int} {id : w64} {l : Loc} {tw : w64}
    (h : xTtlCap dc M T) (hS : xS3) (hdc : dc ≠ chan.nil) (hM : M.lookup id = some l)
    (hT : T.lookup id = some (sint.Z tw)) : 0 ≤ sint.Z tw ∧ sint.Z tw ≤ 946080000 :=
  h hS hdc id _ (by rw [hM]; rfl) hT

/-- (#90 r34) **Every live lease's TTL word in the cap, under S3** (persistent): what `Promote` gives
`lessorTimeMuT_bump` (from `xClass`'s per-lease part) for the tie's `xTtlCap` at the new `demotec`. -/
def xTtlsCapped (M : GMap w64 Loc) : IProp GF :=
  iprop([∗map] _id ↦ l ∈ M, ∃ tw : w64, lsF go!"ttl" l ↦□ tw ∗ ⌜xS3 → 0 ≤ sint.Z tw ∧ sint.Z tw ≤ 946080000⌝)

instance xTtlsCapped_persistent (M : GMap w64 Loc) : Persistent (xTtlsCapped (GF := GF) M) := by
  unfold xTtlsCapped; infer_instance

/-- (#90 r38) **`xTtlsCapped` from the lessor's TTL invariant** (`lessorTtls`, in `lessorExtra`) and its `minLeaseTTL`
in the cap (`Promote`'s premise). -/
theorem lessorTtls_capped (lp : Loc) (M : GMap w64 Loc) (mt : w64) (h0 : 0 ≤ sint.Z mt)
    (h1 : sint.Z mt ≤ 946080000) :
    lessorTtls (GF := GF) lp M ∗ lF go!"minLeaseTTL" lp ↦□ mt ⊢ xTtlsCapped M := by
  unfold lessorTtls xTtlsCapped
  iintro ⟨#H, #Hm⟩
  iapply BigSepM.bigSepM_impl $$ H
  iintro !> %k %l %_ ⟨%tw, %mt', #Ht, #Hm', %hi⟩
  icombine Hm Hm' gives %E
  subst E
  iexists tw; iframe Ht; ipureintro; intro _; exact ttlInv_cap hi h0 h1

/-- The tie's TTL map under `xTtlsCapped`: every live lease's TTL in the cap, under S3. -/
theorem xTtlTie_cap (M : GMap w64 Loc) (T : GMap w64 Int) :
    xTtlTie (GF := GF) M T ∗ xTtlsCapped M ⊢
      ⌜∀ (id : w64) (t : Int), (M.lookup id).isSome → T.lookup id = some t → xS3 → 0 ≤ t ∧ t ≤ 946080000⌝ := by
  induction M using GMap.map_ind with
  | h0 =>
    iintro -
    ipureintro; intro id t h; simp at h
  | hins k v m hk ih =>
    unfold xTtlTie xTtlsCapped at ih ⊢
    iintro ⟨H1, H2⟩
    icases (BigSepM.bigSepM_insert (Φ := fun i l => xTtlAt (GF := GF) T i l) hk).1 $$ H1 with ⟨Ha1, H1⟩
    icases (BigSepM.bigSepM_insert (Φ := fun _i l => iprop(∃ tw : w64, lsF go!"ttl" l ↦□ tw ∗
      ⌜xS3 → 0 ≤ sint.Z tw ∧ sint.Z tw ≤ 946080000⌝)) hk).1 $$ H2 with ⟨Ha2, H2⟩
    iunfold xTtlAt at Ha1
    icases Ha1 with ⟨%t1, #Ht1, %HT1⟩
    icases Ha2 with ⟨%t2, #Ht2, %HT2⟩
    icombine Ht1 Ht2 gives %E
    subst E
    ihave %Hr := ih $$ [$H1 $H2]
    ipureintro
    intro id t hid ht
    by_cases hki : k = id
    · subst hki; rw [HT1] at ht; cases ht; exact HT2
    · rw [GMap.lookup_insert_ne _ _ hki] at hid; exact Hr id t hid ht

/-- **`le.mu`'s whole time share, the lease `id` frozen** (`Renew`, from before its re-check to its append): as
`lessorTimeMuT … 1`, its half of the freeze at `some id` (the time invariant keeps `id`'s current segment unsealed,
`fzOk`). -/
def lessorTimeMuF (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (id : w64) : IProp GF :=
  iprop(∃ (γt : LessorTimeNames) (ε : Nat) (X : GMap w64 (w64 × w64)) (H : GMap w64 GName) (s : w64)
      (T : GMap w64 Int),
    lessorPinT γl γt ∗
    monoNatAuthOwn γt.ep (1 : Qp).half ε ∗ ghostMapAuth γt.xe 1 X ∗
    ⌜∀ id : w64, (X.lookup id).isSome = (M.lookup id).isSome⌝ ∗
    ghostMapAuth γt.xh (1 : Qp).half H ∗
    ([∗map] id ↦ γh ∈ H, xhistMu γt.xh
      (xTieAt (sint.Z s) ε (dc ≠ chan.nil) ((T.lookup id).getD 0) (X.lookup id)) id γh 1) ∗
    ⌜∀ (id : w64) (v : w64 × w64), X.lookup id = some v → v ≠ xvForever → (H.lookup id).isSome⌝ ∗
    ⌜(xS3 → dc ≠ chan.nil → ∀ (id : w64) (v : w64 × w64), X.lookup id = some v → v ≠ xvForever) ∧
      xTtlCap dc M T ∧ xMonoCap γt.cap (dc ≠ chan.nil) (fun _ => False) X⌝ ∗
    xTtlTie M T ∗
    globalAddr _root_.Perennial.time.startNano ↦□ s ∗ primTie γt ε dc 1 ∗
    dghostVar γt.fz (DFrac.own (1 : Qp).half) (some id) ∗
      epochEsMuW γt 1 ε (xWallOk X) (xS3 ∧ γt.nx = false ∧ dc ≠ chan.nil))

/-- (#90 pg95, ledger pg93 (c′)) **`le.mu`'s whole time share, the lease `id` with a history and no `.grant` entry in
it** (`Grant`, from before its reader append to its time append, which needs it for `xhistOk`'s count): as
`lessorTimeMuT … 1`, `id`'s history's property also "no `.grant`" (`lessorTimeMuT_noGrant`). Plumbing, as
`lessorTimeMuF`. -/
def lessorTimeMuNG (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (id : w64) : IProp GF :=
  iprop(∃ (γt : LessorTimeNames) (ε : Nat) (X : GMap w64 (w64 × w64)) (H : GMap w64 GName) (s : w64)
      (T : GMap w64 Int),
    lessorPinT γl γt ∗
    monoNatAuthOwn γt.ep (1 : Qp).half ε ∗ ghostMapAuth γt.xe 1 X ∗
    ⌜∀ id : w64, (X.lookup id).isSome = (M.lookup id).isSome⌝ ∗
    ghostMapAuth γt.xh (1 : Qp).half H ∗
    ([∗map] i ↦ γh ∈ H, xhistMu γt.xh
      (fun h => xTieAt (sint.Z s) ε (dc ≠ chan.nil) ((T.lookup i).getD 0) (X.lookup i) h ∧
        (i = id → h = [])) i γh 1) ∗
    ⌜∀ (id : w64) (v : w64 × w64), X.lookup id = some v → v ≠ xvForever → (H.lookup id).isSome⌝ ∗
    ⌜(xS3 → dc ≠ chan.nil → ∀ (id : w64) (v : w64 × w64), X.lookup id = some v → ¬ False → v ≠ xvForever) ∧
      xTtlCap dc M T ∧ xMonoCap γt.cap (dc ≠ chan.nil) (fun _ => False) X⌝ ∗
    xTtlTie M T ∗
    globalAddr _root_.Perennial.time.startNano ↦□ s ∗ primTie γt ε dc 1 ∗
    dghostVar γt.fz (DFrac.own (1 : Qp).half) (none : Option w64) ∗
      epochEsMuW γt 1 ε (xWallOk X) (xS3 ∧ γt.nx = false ∧ dc ≠ chan.nil) ∗
    ⌜(H.lookup id).isSome⌝)

/-- (#90 pg95) `lessorTimeMuNG` forgets its count. -/
theorem lessorTimeMuNG_weak (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (id : w64) :
    lessorTimeMuNG (GF := GF) γl M dc id ⊢ lessorTimeMuT γl M dc 1 := by
  iintro Hmu
  iunfold lessorTimeMuNG at Hmu
  icases Hmu with ⟨%γt, %ε, %X, %H, %s, %T, #Hp, Hep, HX, %HXM, Hxh, Hhs, %HXH, %HPF, HT, #Hs, Hpt, Hfz, Hes, -⟩
  ihave Hhs := xhists_mono (GF := GF) γt.xh H
    (fun i h => xTieAt (sint.Z s) ε (dc ≠ chan.nil) ((T.lookup i).getD 0) (X.lookup i) h ∧
      (i = id → h = []))
    (fun i => xTieAt (sint.Z s) ε (dc ≠ chan.nil) ((T.lookup i).getD 0) (X.lookup i)) 1
    (fun _ _ hk => hk.1) $$ Hhs
  iunfold lessorTimeMuT
  iunfold lessorTimeMuX
  iexists γt, ε, X, H, s, T
  iframe Hp Hep HX Hxh Hhs HT Hs Hpt Hfz Hes
  ipureintro; exact ⟨HXM, HXH, HPF⟩

/-- **The loose share from the tight one**: any leases exempt. -/
theorem lessorTimeMuT_loose (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (q : Qp) (Z : w64 → Prop) :
    lessorTimeMuT (GF := GF) γl M dc q ⊢ lessorTimeMuX γl M dc q Z := by
  unfold lessorTimeMuT lessorTimeMuX
  iintro ⟨%γt, %ε, %X, %H, %s, %T, #Hp, Hep, HX, %HXM, Hxh, Hhs, %HXH, %HPF, HT, #Hs, Hpt, Hfz, Hes⟩
  iexists γt, ε, X, H, s, T
  iframe Hp Hep HX Hxh Hhs HT Hs Hpt Hfz Hes
  ipureintro
  exact ⟨HXM, HXH, fun hS hdc id v hv _ => HPF.1 hS hdc id v hv (fun h => h), HPF.2.1,
    xMonoCap_Z (fun _ _ h => h) HPF.2.2⟩

/-- **The tight share back** (the end of `Demote`'s and `Promote`'s loops): once no live lease is exempt, or the
lessor is not primary. -/
theorem lessorTimeMuX_tight (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (q : Qp) (Z : w64 → Prop)
    (hZ : dc ≠ chan.nil → ∀ id, (M.lookup id).isSome → ¬ Z id) :
    lessorTimeMuX (GF := GF) γl M dc q Z ⊢ lessorTimeMuT γl M dc q := by
  unfold lessorTimeMuT lessorTimeMuX
  iintro ⟨%γt, %ε, %X, %H, %s, %T, #Hp, Hep, HX, %HXM, Hxh, Hhs, %HXH, %HPF, HT, #Hs, Hpt, Hfz, Hes⟩
  iexists γt, ε, X, H, s, T
  iframe Hp Hep HX Hxh Hhs HT Hs Hpt Hfz Hes
  ipureintro
  refine ⟨HXM, HXH, fun hS hdc id v hv _ => HPF.1 hS hdc id v hv (hZ hdc id ?_), HPF.2.1,
    fun hS hc hp k v' hv' _ hf => HPF.2.2 hS hc hp k v' hv' (hZ hp k ?_) hf⟩
  · rw [← HXM id, hv]; rfl
  · rw [← HXM k, hv']; rfl

/-- **`Renew`'s case (i) refuted** (#90 r20): under S3, while primary, a live lease's record is not `forever`. -/
theorem lessorTimeMuT_notForever (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (id : w64) (v : w64 × w64) :
    lessorTimeMuT (GF := GF) γl M dc 1 ∗ xexpFrag γl id 1 v ⊢
      lessorTimeMuT γl M dc 1 ∗ xexpFrag γl id 1 v ∗ ⌜xS3 → dc ≠ chan.nil → v ≠ xvForever⌝ := by
  unfold lessorTimeMuT lessorTimeMuX xexpFrag
  iintro ⟨⟨%γt, %ε, %X, %H, %s, %T, #Hp, Hep, HX, %HXM, Hxh, Hhs, %HXH, %HPF, HT, #Hs, Hpt, Hfz, Hes⟩, ⟨%γt', #Hp', Hx⟩⟩
  ihave %E := lessorPinT_agree γl γt γt' $$ [$Hp $Hp']
  subst E
  icombine HX Hx gives %Hl
  isplitl [Hep HX Hxh Hhs HT Hpt Hfz Hes]
  · iexists γt, ε, X, H, s, T
    iframe Hp Hep HX Hxh Hhs HT Hs Hpt Hfz Hes
    ipureintro; exact ⟨HXM, HXH, HPF⟩
  isplitl [Hx]
  · iexists γt; iframe Hp Hx
  ipureintro
  exact fun hS hdc => HPF.1 hS hdc id v Hl (fun h => h)

/-- (#90 r53) **A live lease's record without a monotonic reading has its wall past Go's window** while leases
expire, under S3 (`epochEsMuW`'s unconditional `xWallOk`), `forever` aside; at any share. What `Expired`'s seal reads
(`lessor.Expired.seal`). -/
theorem lessorTimeMuT_wallAny (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (q qv : Qp) (id : w64) (v : w64 × w64) :
    lessorTimeMuT (GF := GF) γl M dc q ∗ xexpFrag γl id qv v ∗ lessorNx γl false ⊢
      lessorTimeMuT γl M dc q ∗ xexpFrag γl id qv v ∗
        ⌜xS3 → v ≠ xvForever → ¬ xvMono v → xWall v⌝ := by
  unfold lessorTimeMuT lessorTimeMuX xexpFrag
  iintro ⟨⟨%γt, %ε, %X, %H, %s, %T, #Hp, Hep, HX, %HXM, Hxh, Hhs, %HXH, %HPF, HT, #Hs, Hpt, Hfz, Hes⟩, ⟨%γt', #Hp', Hx⟩, #Hnx⟩
  ihave %E := lessorPinT_agree γl γt γt' $$ [$Hp $Hp']
  subst E
  ihave %hnx := lessorNx_pinT γl γt false $$ [$Hp $Hnx]
  icombine HX Hx gives %Hl
  iunfold epochEsMuW at Hes
  icases Hes with ⟨%Es0, Hes, %HEs0, %HW0, HeeM, #Hst⟩
  ihave Hes : epochEsMuW (GF := GF) γt q ε (xWallOk X) (xS3 ∧ γt.nx = false ∧ dc ≠ chan.nil) $$ [Hes HeeM]
  · iunfold epochEsMuW; iexists Es0; iframe Hes HeeM Hst; ipureintro; exact ⟨HEs0, HW0⟩
  isplitl [Hep HX Hxh Hhs HT Hpt Hfz Hes]
  · iexists γt, ε, X, H, s, T
    iframe Hp Hep HX Hxh Hhs HT Hs Hpt Hfz Hes
    ipureintro; exact ⟨HXM, HXH, HPF⟩
  isplitl [Hx]
  · iexists γt; iframe Hp Hx
  ipureintro
  exact fun hS hvF hnm => HW0.2 hnx hS id v Hl trivial hvF hnm

/-- (#90 r34) **The TTL cap read at a live lease** (`Renew`'s refresh TTL): under S3, while primary, its `l.ttl` is in
fix12's cap (`xTtlCap`). -/
theorem lessorTimeMuT_ttl (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (q : Qp) (id : w64) (l : Loc) (tw : w64)
    (hS : xS3) (hdc : dc ≠ chan.nil) (hM : M.lookup id = some l) :
    lessorTimeMuT (GF := GF) γl M dc q ∗ lsF go!"ttl" l ↦□ tw ⊢
      lessorTimeMuT γl M dc q ∗ ⌜0 ≤ sint.Z tw ∧ sint.Z tw ≤ 946080000⌝ := by
  unfold lessorTimeMuT lessorTimeMuX
  iintro ⟨⟨%γt, %ε, %X, %H, %s, %T, #Hp, Hep, HX, %HXM, Hxh, Hhs, %HXH, %HPF, HT, #Hs, Hpt, Hfz, Hes⟩, #Htw⟩
  icases (xTtlTie_lookup (GF := GF) M T id l tw hM) $$ [$HT $Htw] with ⟨HT, %HTt⟩
  isplitl [Hep HX Hxh Hhs HT Hpt Hfz Hes]
  · iexists γt, ε, X, H, s, T
    iframe Hp Hep HX Hxh Hhs HT Hs Hpt Hfz Hes
    ipureintro; exact ⟨HXM, HXH, HPF⟩
  ipureintro; exact xTtlCap_at HPF.2.1 hS hdc hM HTt

/-- (#90 r34) `lessorTimeMuT_ttl` on the frozen share. -/
theorem lessorTimeMuF_ttl (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (id' : w64) (id : w64) (l : Loc)
    (tw : w64) (hS : xS3) (hdc : dc ≠ chan.nil) (hM : M.lookup id = some l) :
    lessorTimeMuF (GF := GF) γl M dc id' ∗ lsF go!"ttl" l ↦□ tw ⊢
      lessorTimeMuF γl M dc id' ∗ ⌜0 ≤ sint.Z tw ∧ sint.Z tw ≤ 946080000⌝ := by
  unfold lessorTimeMuF
  iintro ⟨⟨%γt, %ε, %X, %H, %s, %T, #Hp, Hep, HX, %HXM, Hxh, Hhs, %HXH, %HPF, HT, #Hs, Hpt, Hfz, Hes⟩, #Htw⟩
  icases (xTtlTie_lookup (GF := GF) M T id l tw hM) $$ [$HT $Htw] with ⟨HT, %HTt⟩
  isplitl [Hep HX Hxh Hhs HT Hpt Hfz Hes]
  · iexists γt, ε, X, H, s, T
    iframe Hp Hep HX Hxh Hhs HT Hs Hpt Hfz Hes
    ipureintro; exact ⟨HXM, HXH, HPF⟩
  ipureintro; exact xTtlCap_at HPF.2.1 hS hdc hM HTt

/-- **A lease's expiry to `forever`** (`Demote`'s, `Recover`'s writes) keeps the ties; the lease joins the exempt
ones (`Recover`, not primary, tightens back with `lessorTimeMuX_tight`). -/
theorem lessorTimeMuX_forever (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (Z : w64 → Prop) (id : w64)
    (v : w64 × w64) :
    lessorTimeMuX (GF := GF) γl M dc 1 Z ∗ xexpFrag γl id 1 v ⊢
      |==> (lessorTimeMuX γl M dc 1 (fun k => Z k ∨ k = id) ∗ xexpFrag γl id 1 xvForever) := by
  unfold lessorTimeMuX xexpFrag
  iintro ⟨⟨%γt, %ε, %X, %H, %s, %T, #Hp, Hep, HX, %HXM, Hxh, Hhs, %HXH, %HPF, HT, #Hs, Hpt, Hfz, Hes⟩, ⟨%γt', #Hp', Hx⟩⟩
  ihave %E := lessorPinT_agree γl γt γt' $$ [$Hp $Hp']
  subst E
  icombine HX Hx gives %Hl
  imod (ghost_map_update (GF := GF) (γ := γt.xe) xvForever) $$ HX Hx with ⟨HX, Hx⟩
  ihave Hes := epochEsMuW_mono (GF := GF) γt 1 ε _ _ xWallOn_forever $$ Hes
  ihave Hhs := xhists_mono (GF := GF) γt.xh H _
    (fun k => xTieAt (sint.Z s) ε (dc ≠ chan.nil) ((T.lookup k).getD 0) ((X.insert id xvForever).lookup k)) 1
    ?_ $$ Hhs
  · intro k l hk
    by_cases hik : id = k
    · subst hik; exact xTieAt_insert_eq X id _ l (xTie_forever _ _ _ _ l) hk.2
    · exact xTieAt_insert_ne X id k _ l hik hk
  imodintro
  isplitl [Hep HX Hxh Hhs HT Hpt Hfz Hes]
  · iexists γt, ε, X.insert id xvForever, H, s, T
    iframe Hp Hep HX Hxh Hhs HT Hs Hpt Hfz Hes
    ipureintro
    refine ⟨fun k => ?_, fun k w hkw hne => ?_, fun hS hdc' k w hkw hZ => ?_, HPF.2.1,
      xMonoCap_Z (fun _ hk h => hk (Or.inl h)) (xMonoCap_forever HPF.2.2)⟩
    · by_cases hk : id = k
      · subst hk; rw [← HXM id, Hl]; simp
      · rw [GMap.lookup_insert_ne _ _ hk]; exact HXM k
    · by_cases hik : id = k
      · subst hik; simp at hkw; exact absurd hkw.symm hne
      · rw [GMap.lookup_insert_ne _ _ hik] at hkw; exact HXH k w hkw hne
    · by_cases hik : id = k
      · subst hik; exact absurd (Or.inr rfl) hZ
      · rw [GMap.lookup_insert_ne _ _ hik] at hkw; exact HPF.1 hS hdc' k w hkw (fun h => hZ (Or.inl h))
  · iexists γt; iframe Hp Hx

/-- **A revoked lease's record goes** (`Revoke`): the ties of the others stay, its history stays. -/
theorem lessorTimeMuX_delete (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (Z : w64 → Prop) (id : w64)
    (v : w64 × w64) :
    lessorTimeMuX (GF := GF) γl M dc 1 Z ∗ xexpFrag γl id 1 v ⊢ |==> lessorTimeMuX γl (M.delete id) dc 1 Z := by
  unfold lessorTimeMuX xexpFrag
  iintro ⟨⟨%γt, %ε, %X, %H, %s, %T, #Hp, Hep, HX, %HXM, Hxh, Hhs, %HXH, %HPF, HT, #Hs, Hpt, Hfz, Hes⟩, ⟨%γt', #Hp', Hx⟩⟩
  ihave %E := lessorPinT_agree γl γt γt' $$ [$Hp $Hp']
  subst E
  icombine HX Hx gives %Hl
  have hMs : (M.lookup id).isSome := by rw [← HXM id, Hl]; rfl
  obtain ⟨l, hMl⟩ := Option.isSome_iff_exists.mp hMs
  ihave HT := xTtlTie_delete (GF := GF) M T id l hMl $$ HT
  imod (ghost_map_delete (GF := GF) (γ := γt.xe)) $$ HX Hx with HX
  ihave Hes := epochEsMuW_mono (GF := GF) γt 1 ε _ _ xWallOn_delete $$ Hes
  ihave Hhs := xhists_mono (GF := GF) γt.xh H _
    (fun k => xTieAt (sint.Z s) ε (dc ≠ chan.nil) ((T.lookup k).getD 0) ((X.delete id).lookup k)) 1
    (fun k l hk => xTieAt_delete X id k l hk) $$ Hhs
  imodintro
  iexists γt, ε, X.delete id, H, s, T
  iframe Hp Hep HX Hxh Hhs HT Hs Hpt Hfz Hes
  ipureintro
  refine ⟨fun k => ?_, fun k w hkw hne => ?_, fun hS hdc' k w hkw hZ => ?_, xTtlCap_delete id HPF.2.1,
    xMonoCap_delete id HPF.2.2⟩
  · by_cases hk : id = k
    · subst hk; simp
    · rw [GMap.lookup_delete_ne _ hk, GMap.lookup_delete_ne _ hk]; exact HXM k
  · by_cases hik : id = k
    · subst hik; simp at hkw
    · rw [GMap.lookup_delete_ne _ hik] at hkw; exact HXH k w hkw hne
  · by_cases hik : id = k
    · subst hik; simp at hkw
    · rw [GMap.lookup_delete_ne _ hik] at hkw; exact HPF.1 hS hdc' k w hkw hZ

theorem lessorTimeMuT_delete (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (id : w64) (v : w64 × w64) :
    lessorTimeMuT (GF := GF) γl M dc 1 ∗ xexpFrag γl id 1 v ⊢ |==> lessorTimeMuT γl (M.delete id) dc 1 :=
  lessorTimeMuX_delete γl M dc (fun _ => False) id v

/-- **A new lease's record at `forever`** (`Grant` when not primary, `ls:313`), with its TTL. -/
theorem lessorTimeMuT_insert_forever (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (id : w64) (l : Loc)
    (tw : w64) (hM : M.lookup id = none) (hdc : dc = chan.nil) :
    lessorTimeMuT (GF := GF) γl M dc 1 ∗ lsF go!"ttl" l ↦□ tw ⊢
      |==> (lessorTimeMuT γl (M.insert id l) dc 1 ∗ xexpFrag γl id 1 xvForever) := by
  unfold lessorTimeMuT lessorTimeMuX xexpFrag
  iintro ⟨⟨%γt, %ε, %X, %H, %s, %T, #Hp, Hep, HX, %HXM, Hxh, Hhs, %HXH, %HPF, HT, #Hs, Hpt, Hfz, Hes⟩, #Htw⟩
  have hX : X.lookup id = none := by
    have := HXM id; rw [hM] at this; simpa using this
  imod (ghost_map_insert (GF := GF) (γ := γt.xe) id xvForever hX) $$ HX with ⟨HX, Hx⟩
  ihave Hes := epochEsMuW_mono (GF := GF) γt 1 ε _ _ xWallOn_forever $$ Hes
  ihave HT := xTtlTie_insert (GF := GF) M T id l tw hM $$ [$HT $Htw]
  ihave Hhs := xhists_mono (GF := GF) γt.xh H _
    (fun k => xTieAt (sint.Z s) ε (dc ≠ chan.nil) (((T.insert id (sint.Z tw)).lookup k).getD 0)
      ((X.insert id xvForever).lookup k)) 1 ?_ $$ Hhs
  · intro k l' hk
    by_cases hik : id = k
    · subst hik; exact xTieAt_insert_eq X id _ l' (xTie_forever _ _ _ _ l') hk.2
    · simp only [GMap.lookup_insert_ne _ _ hik]; exact hk
  imodintro
  isplitl [Hep HX Hxh Hhs HT Hpt Hfz Hes]
  · iexists γt, ε, X.insert id xvForever, H, s, T.insert id (sint.Z tw)
    iframe Hp Hep HX Hxh Hhs HT Hs Hpt Hfz Hes
    ipureintro
    refine ⟨fun k => ?_, fun k w hkw hne => ?_, fun _ hdc' => absurd hdc hdc', fun _ hdc' => absurd hdc hdc',
      fun _ _ hdc' => absurd hdc hdc'⟩
    · by_cases hk : id = k
      · subst hk; simp
      · rw [GMap.lookup_insert_ne _ _ hk, GMap.lookup_insert_ne _ _ hk]; exact HXM k
    · by_cases hik : id = k
      · subst hik; simp at hkw; exact absurd hkw.symm hne
      · rw [GMap.lookup_insert_ne _ _ hik] at hkw; exact HXH k w hkw hne
  · iexists γt; iframe Hp Hx

/-- Every lease of `M` whose record share is held at `w` has the record `w`. -/
theorem xexp_all (γl : GName) (γt : LessorTimeNames) (w : w64 × w64) (M : GMap w64 Loc) :
    ∀ X : GMap w64 (w64 × w64),
      lessorPinT (GF := GF) γl γt ∗ ghostMapAuth γt.xe 1 X ∗ ([∗map] id ↦ _l ∈ M, xexpFrag γl id 1 w) ⊢
        ⌜∀ id, (M.lookup id).isSome → X.lookup id = some w⌝ := by
  induction M using GMap.map_ind with
  | h0 =>
    intro X
    iintro -
    ipureintro; intro id h; simp at h
  | hins k v m hk ih =>
    intro X
    iintro ⟨#Hp, HX, Hm⟩
    icases (BigSepM.bigSepM_insert (Φ := fun i _ => xexpFrag (GF := GF) γl i 1 w) hk).1 $$ Hm with ⟨Hv, Hm⟩
    iunfold xexpFrag at Hv
    icases Hv with ⟨%γt', #Hp', Hx⟩
    ihave %E := lessorPinT_agree γl γt γt' $$ [$Hp $Hp']
    subst E
    icombine HX Hx gives %Hl
    ihave %Hr := ih X $$ [$Hp $HX $Hm]
    ipureintro
    intro id hid
    by_cases hki : k = id
    · subst hki; exact Hl
    · rw [GMap.lookup_insert_ne _ _ hki] at hid; exact Hr id hid

/-- **`Demote`'s leave of the primary state**, once every live lease's expiry is `forever` (its loop's writes):
the ties need no primacy, and the epoch's primacy element is persisted (`epochEnded`, `ls:587-590`). -/
theorem lessorTimeMuX_demote (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (Z : w64 → Prop) :
    lessorTimeMuX (GF := GF) γl M dc 1 Z ∗ ([∗map] id ↦ _l ∈ M, xexpFrag γl id 1 xvForever) ⊢
      |==> (lessorTimeMuT γl M chan.nil 1 ∗ [∗map] id ↦ _l ∈ M, xexpFrag γl id 1 xvForever) := by
  unfold lessorTimeMuT lessorTimeMuX
  iintro ⟨⟨%γt, %ε, %X, %H, %s, %T, #Hp, Hep, HX, %HXM, Hxh, Hhs, %HXH, %HPF, HT, #Hs, Hpt, Hfz, Hes⟩, Hm⟩
  ihave %Hall := xexp_all γl γt xvForever M X $$ [$Hp $HX $Hm]
  have hf : ∀ k v, X.lookup k = some v → v = xvForever := by
    intro k v hkv
    have h1 : (M.lookup k).isSome := by rw [← HXM k, hkv]; rfl
    rw [Hall k h1] at hkv; exact (Option.some.inj hkv).symm
  ihave Hhs := xhists_mono (GF := GF) γt.xh H _
    (fun k => xTieAt (sint.Z s) ε (chan.nil ≠ chan.nil) ((T.lookup k).getD 0) (X.lookup k)) 1 ?_ $$ Hhs
  · intro k l hk; exact ⟨fun v hv => (by rw [hf k v hv]; exact xTie_forever _ _ _ _ l), hk.2⟩
  imod (primTie_end γt ε dc) $$ Hpt with #Hpt
  ihave Hes := epochEsMuW_weakR (GF := GF) γt 1 ε _ (xS3 ∧ γt.nx = false ∧ chan.nil ≠ chan.nil) (fun h => absurd rfl h.2.2) $$ Hes
  imodintro
  iframe Hm
  iexists γt, ε, X, H, s, T
  iframe Hp Hep HX Hxh Hhs HT Hs Hfz Hes
  isplitr
  · ipureintro; exact HXM
  isplitr
  · ipureintro; exact HXH
  isplitr
  · ipureintro; exact ⟨fun _ h => absurd rfl h, xTtlCap_nil M T, fun _ _ h => absurd rfl h⟩
  iapply primTie_nil_intro
  iexact Hpt

theorem lessorTimeMuT_demote (γl : GName) (M : GMap w64 Loc) (dc : GoChan) :
    lessorTimeMuT (GF := GF) γl M dc 1 ∗ ([∗map] id ↦ _l ∈ M, xexpFrag γl id 1 xvForever) ⊢
      |==> (lessorTimeMuT γl M chan.nil 1 ∗ [∗map] id ↦ _l ∈ M, xexpFrag γl id 1 xvForever) :=
  lessorTimeMuX_demote γl M dc (fun _ => False)

/-- **Primacy refutes the end of the epoch** (`Grant`'s primary arm, §1.2 [M3.1]): under the write lock, the
apply thread's epoch half at `ε` and `epochEnded γl ε` mean the lessor is not primary. -/
theorem lessorTimeMuT_ended (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (ε : Nat) :
    lessorTimeMuT (GF := GF) γl M dc 1 ∗ epochHalf γl ε ∗ epochEnded γl ε ⊢ ⌜dc = chan.nil⌝ := by
  unfold lessorTimeMuT lessorTimeMuX epochHalf epochEnded
  iintro ⟨⟨%γt, %ε0, %X, %H, %s, %T, #Hp, Hep, -, -, -, -, -, -, -, -, Hpt, -, -⟩, ⟨%γt1, #Hp1, Ha⟩,
    ⟨%γt2, #Hp2, #Hee⟩⟩
  ihave %E1 := lessorPinT_agree γl γt γt1 $$ [$Hp $Hp1]
  ihave %E2 := lessorPinT_agree γl γt γt2 $$ [$Hp $Hp2]
  subst E1 E2
  ihave %Eε := monoNatAuthOwn_agree γt.ep (1 : Qp).half (1 : Qp).half ε0 ε $$ Hep Ha
  obtain ⟨-, rfl⟩ := Eε
  by_cases hdc : dc = chan.nil
  · ipureintro; exact hdc
  · ihave Hpt := primTie_own γt ε0 dc 1 hdc $$ Hpt
    icases ghostMapElem_valid_2 (K := Nat) (V := Unit) ε0 γt.ee (DFrac.own 1) DFrac.discard () () $$ Hpt Hee
      with %Hv
    exact (dfrac_own_one_op_invalid _ Hv.1).elim

/-- (#90 r32) **More leases exempt** (`Demote`'s loop: every lease exempt from the primacy conjunct while it writes
`forever` lease by lease). -/
theorem lessorTimeMuX_widen (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (q : Qp) (Z Z' : w64 → Prop)
    (h : ∀ k, Z k → Z' k) :
    lessorTimeMuX (GF := GF) γl M dc q Z ⊢ lessorTimeMuX γl M dc q Z' := by
  unfold lessorTimeMuX
  iintro ⟨%γt, %ε, %X, %H, %s, %T, #Hp, Hep, HX, %HXM, Hxh, Hhs, %HXH, %HPF, HT, #Hs, Hpt, Hfz, Hes⟩
  iexists γt, ε, X, H, s, T
  iframe Hp Hep HX Hxh Hhs HT Hs Hpt Hfz Hes
  ipureintro
  exact ⟨HXM, HXH, fun hS hdc id v hv hZ => HPF.1 hS hdc id v hv (fun hz => hZ (h id hz)), HPF.2.1,
    xMonoCap_Z (fun k hk hz => hk (h k hz)) HPF.2.2⟩

theorem primTie_nil_elim (γt : LessorTimeNames) (ε : Nat) (q : Qp) :
    primTie (GF := GF) γt ε chan.nil q ⊢ ε ↪[γt.ee]□ () := by
  unfold primTie; rw [if_pos rfl]

/-- (#90 r32) **Not primary, the epoch ended** (`Demote`'s post, §2.1): with `demotec` nil, the apply thread's epoch
half at `ε` gives `epochEnded γl ε` (the primacy element is persistent). -/
theorem lessorTimeMuT_nil_ended (γl : GName) (M : GMap w64 Loc) (ε : Nat) :
    lessorTimeMuT (GF := GF) γl M chan.nil 1 ∗ epochHalf γl ε ⊢
      lessorTimeMuT γl M chan.nil 1 ∗ epochHalf γl ε ∗ epochEnded γl ε := by
  unfold lessorTimeMuT lessorTimeMuX
  iintro ⟨⟨%γt, %ε0, %X, %H, %s, %T, #Hp, Hep, HX, %HXM, Hxh, Hhs, %HXH, %HPF, HT, #Hs, Hpt, Hfz, Hes⟩, Hhalf⟩
  iunfold epochHalf at Hhalf
  icases Hhalf with ⟨%γt1, #Hp1, Ha⟩
  ihave %E1 := lessorPinT_agree γl γt γt1 $$ [$Hp $Hp1]
  subst E1
  ihave %Eε := monoNatAuthOwn_agree γt.ep (1 : Qp).half (1 : Qp).half ε0 ε $$ Hep Ha
  obtain ⟨-, hε⟩ := Eε
  subst hε
  ihave #Hee := primTie_nil_elim (GF := GF) γt ε0 1 $$ Hpt
  isplitl [Hep HX Hxh Hhs HT Hfz Hes]
  · iexists γt, ε0, X, H, s, T
    iframe Hp Hep HX Hxh Hhs HT Hs Hfz Hes
    isplitr
    · ipureintro; exact HXM
    isplitr
    · ipureintro; exact HXH
    isplitr
    · ipureintro; exact HPF
    iapply primTie_nil_intro
    iexact Hee
  isplitl [Ha]
  · iunfold epochHalf; iexists γt; iframe Hp Ha
  iunfold epochEnded; iexists γt; iframe Hp Hee

theorem epochHalfO_some (γl : GName) (ε : Nat) : epochHalfO (GF := GF) γl (some ε) ⊢ epochHalf γl ε := .rfl

theorem epochHalfO_some_intro (γl : GName) (ε : Nat) : epochHalf (GF := GF) γl ε ⊢ epochHalfO γl (some ε) := .rfl

/-! ### The appends: `Grant` (primary) and `Renew` -/

/-- **The lease `id` has a history** under the ties (made empty if it had none: a lease without one has the
record `forever` or none, whose tie holds of the empty history). -/
theorem lessorTimeMuX_hist (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (Z : w64 → Prop) (id : w64) (E : CoPset)
    (hE : ↑lessorTimeN ⊆ E) :
    lessorRdInv (GF := GF) γl ∗ lessorTimeMuX γl M dc 1 Z ⊢
      |={E}=> lessorTimeMuX γl M dc 1 Z ∗ xhistLb γl id [] := by
  unfold lessorTimeMuX
  iintro ⟨#Hri, ⟨%γt, %ε, %X, %H, %s, %T, #Hp, Hep, HX, %HXM, Hxh, Hhs, %HXH, %HPF, HT, #Hs, Hpt, Hfz, Hes⟩⟩
  cases hid : H.lookup id with
  | some γh =>
    icases (BigSepM.bigSepM_lookup_acc
      (Φ := fun i x => xhistMu (GF := GF) γt.xh
        (xTieAt (sint.Z s) ε (dc ≠ chan.nil) ((T.lookup i).getD 0) (X.lookup i)) i x 1) hid).1 $$ Hhs
      with ⟨Hb, Hacc⟩
    iunfold xhistMu at Hb
    icases Hb with ⟨#He, %h, Ha, %Hφ⟩
    imod (monoListLbOwn_nil (GF := GF) (A := XEntry) γh) with #Hlb
    ihave Hhs := Hacc $$ [Ha]
    · iunfold xhistMu; iframe He; iexists h
      isplitl [Ha]
      · iexact Ha
      ipureintro; exact Hφ
    imodintro
    isplitl [Hep HX Hxh Hhs HT Hpt Hfz Hes]
    · iexists γt, ε, X, H, s, T; iframe Hp Hep HX Hxh Hhs HT Hs Hpt Hfz Hes; ipureintro
      exact ⟨HXM, HXH, HPF⟩
    iunfold xhistLb
    iexists γt, γh; iframe Hp He Hlb
  | none =>
    imod (xhist_new_core γl γt H id E hE hid) $$ [$Hri $Hp $Hxh] with ⟨%γh, Hxh, #He, Ha2, #Hlb⟩
    imodintro
    isplitl [Hep HX Hxh Hhs Ha2 HT Hpt Hfz Hes]
    · iexists γt, ε, X, H.insert id γh, s, T
      iframe Hp Hep HX Hxh HT Hs Hpt Hfz Hes
      isplitr
      · ipureintro; exact HXM
      isplitl [Hhs Ha2]
      · iapply (BigSepM.bigSepM_insert
          (Φ := fun i x => xhistMu (GF := GF) γt.xh
            (xTieAt (sint.Z s) ε (dc ≠ chan.nil) ((T.lookup i).getD 0) (X.lookup i)) i x 1) hid).2
        iframe Hhs
        iunfold xhistMu
        iframe He
        iexists []
        isplitl [Ha2]
        · iexact Ha2
        ipureintro
        refine ⟨fun v hv => ?_, fun x hx => (by cases hx)⟩
        have hvF : v = xvForever := Classical.byContradiction fun hne => by
          have := HXH id v hv hne
          rw [hid] at this; cases this
        subst hvF; exact xTie_forever _ _ _ _ _
      ipureintro
      refine ⟨fun k w hkw hne => ?_, HPF⟩
      by_cases hik : id = k
      · subst hik; simp
      · rw [GMap.lookup_insert_ne _ _ hik]; exact HXH k w hkw hne
    iunfold xhistLb
    iexists γt, γh; iframe Hp He Hlb

theorem lessorTimeMuT_hist (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (id : w64) (E : CoPset)
    (hE : ↑lessorTimeN ⊆ E) :
    lessorRdInv (GF := GF) γl ∗ lessorTimeMuT γl M dc 1 ⊢
      |={E}=> lessorTimeMuT γl M dc 1 ∗ xhistLb γl id [] :=
  lessorTimeMuX_hist γl M dc (fun _ => False) id E hE

/-- **Without S3, any record write keeps the ties** (#90 r19; ruling Q1 of #84 7532176176: a writer splits on `xS3`
classically, and without it the tie is vacuous). The lease gets a history first if it had none
(`lessorTimeMuT_hist`: a record that is not `forever` has one). -/
theorem lessorTimeMuX_update_noS3 (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (Z Z' : w64 → Prop) (id : w64)
    (v w : w64 × w64) (E : CoPset) (hE : ↑lessorTimeN ⊆ E) (hS : ¬ xS3) :
    lessorRdInv (GF := GF) γl ∗ lessorTimeMuX γl M dc 1 Z ∗ xexpFrag γl id 1 v ⊢
      |={E}=> lessorTimeMuX γl M dc 1 Z' ∗ xexpFrag γl id 1 w := by
  iintro ⟨#Hri, Hmu, Hx⟩
  imod (lessorTimeMuX_hist γl M dc Z id E hE) $$ [$Hri $Hmu] with ⟨Hmu, #Hlb0⟩
  iunfold lessorTimeMuX at Hmu
  icases Hmu with ⟨%γt, %ε, %X, %H, %s, %T, #Hp, Hep, HX, %HXM, Hxh, Hhs, %HXH, %HPF, HT, #Hs, Hpt, Hfz, Hes⟩
  iunfold xhistLb at Hlb0
  icases Hlb0 with ⟨%γt0, %γh, #Hp0, #He0, -⟩
  ihave %E0 := lessorPinT_agree γl γt γt0 $$ [$Hp $Hp0]
  subst E0
  ihave %hid := ghost_map_lookup $$ Hxh He0
  iunfold xexpFrag at Hx
  icases Hx with ⟨%γt', #Hp', Hx⟩
  ihave %E' := lessorPinT_agree γl γt γt' $$ [$Hp $Hp']
  subst E'
  icombine HX Hx gives %Hl
  imod (ghost_map_update (GF := GF) (γ := γt.xe) w) $$ HX Hx with ⟨HX, Hx⟩
  ihave Hes := epochEsMuW_mono (GF := GF) γt 1 ε _ (xWallOk (X.insert id w)) (fun _ => xWallOn_noS3 hS) $$ Hes
  ihave Hhs := xhists_mono (GF := GF) γt.xh H _
    (fun k => xTieAt (sint.Z s) ε (dc ≠ chan.nil) ((T.lookup k).getD 0) ((X.insert id w).lookup k)) 1
    ?_ $$ Hhs
  · intro k l hk
    by_cases hik : id = k
    · subst hik; exact xTieAt_insert_eq X id _ l (fun h => absurd h hS) hk.2
    · exact xTieAt_insert_ne X id k _ l hik hk
  imodintro
  isplitl [Hep HX Hxh Hhs HT Hpt Hfz Hes]
  · iunfold lessorTimeMuX
    iexists γt, ε, X.insert id w, H, s, T
    iframe Hp Hep HX Hxh Hhs HT Hs Hpt Hfz Hes
    ipureintro
    refine ⟨fun k => ?_, fun k u hku hne => ?_, fun h => absurd h hS, fun h => absurd h hS,
      fun h => absurd h hS⟩
    · by_cases hk : id = k
      · subst hk; rw [← HXM id, Hl]; simp
      · rw [GMap.lookup_insert_ne _ _ hk]; exact HXM k
    · by_cases hik : id = k
      · subst hik; simp [hid]
      · rw [GMap.lookup_insert_ne _ _ hik] at hku; exact HXH k u hku hne
  · iunfold xexpFrag; iexists γt; iframe Hp Hx

theorem lessorTimeMuT_update_noS3 (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (id : w64) (v w : w64 × w64)
    (E : CoPset) (hE : ↑lessorTimeN ⊆ E) (hS : ¬ xS3) :
    lessorRdInv (GF := GF) γl ∗ lessorTimeMuT γl M dc 1 ∗ xexpFrag γl id 1 v ⊢
      |={E}=> lessorTimeMuT γl M dc 1 ∗ xexpFrag γl id 1 w :=
  lessorTimeMuX_update_noS3 γl M dc (fun _ => False) (fun _ => False) id v w E hE hS

/-- **An anchor's monotonic value is below `2^62`**, under S3's restriction of the clock (`ClockStepSat
ReadingCond`: the anchor is a reading of this boot, and S3's condition holds of every reading, `readingCond_mono`).
What `renewNoWrap` asks of a refresh's reading (`Grant`'s and `Renew`'s entries' `m = mono + ttl·10⁹`). -/
theorem leaseAnchor_mono_lt [S : ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (a : Clock.ClockAnchor) :
    leaseAnchor (GF := GF) (some a) ⊢
      ⌜ClockStepSat Clock.ReadingCond → 0 < sint.Z a.mono ∧ sint.Z a.mono < 2 ^ 62⌝ := by
  iintro #Han
  ihave #Hb := leaseAnchor_some_reading a $$ Han
  iunfold Clock.bootReading at Hb
  icases Hb with ⟨%l, -, %hl, %hc⟩
  ipureintro
  intro hS
  cases hx : l.getLast? with
  | none => rw [hx] at hl; cases hl
  | some x =>
    rw [hx] at hl
    have hkey : x.key = (a.mono, a.τ) := Option.some.inj hl
    obtain ⟨q, hq⟩ := clockChain_last (hc _ hS) hx
    have h := Clock.readingCond_mono hq
    have hm : x.2.2.1 = a.mono := congrArg Prod.fst hkey
    rw [hm] at h
    exact h

/-- (#90 r41) **An anchor's monotonic value is below `2^60` under S3** (`readingCond_eq`'s bound; as
`leaseAnchor_mono_lt`): what `promote_no_overflow_piled` takes of a piled refresh's reading. -/
theorem leaseAnchor_mono_lt60 [S : ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] (a : Clock.ClockAnchor) :
    leaseAnchor (GF := GF) (some a) ⊢ ⌜ClockStepSat Clock.ReadingCond → sint.Z a.mono < 2 ^ 60⌝ := by
  iintro #Han
  ihave #Hb := leaseAnchor_some_reading a $$ Han
  iunfold Clock.bootReading at Hb
  icases Hb with ⟨%l, -, %hl, %hc⟩
  ipureintro
  intro hS
  cases hx : l.getLast? with
  | none => rw [hx] at hl; cases hl
  | some x =>
    rw [hx] at hl
    have hkey : x.key = (a.mono, a.τ) := Option.some.inj hl
    obtain ⟨q, hq⟩ := clockChain_last (hc _ hS) hx
    have h := ((Clock.readingCond_eq _ _).1 hq).2.2.1
    have hm : x.2.2.1 = a.mono := congrArg Prod.fst hkey
    rw [hm] at h
    exact h

/-- **An entry's anchor's monotonic value is below `2^62` under S3** (`leaseAnchor_mono_lt` at the clock semantics
the anchor was read at, so with no instance of the clock in scope). -/
theorem xAnchor_mono_lt (a : w64 × Nat) :
    xAnchor (GF := GF) a ⊢ ⌜xS3 → 0 < sint.Z a.1 ∧ sint.Z a.1 < 2 ^ 62⌝ := by
  unfold xAnchor
  iintro ⟨%S, %hok, %hX, #Hb, -⟩
  letI := S; haveI := hok; haveI := hX
  iunfold Clock.bootReading at Hb
  icases Hb with ⟨%l, -, %hl, %hc⟩
  ipureintro
  intro hS
  have hS' := @hS S hok hX
  cases hx : l.getLast? with
  | none => rw [hx] at hl; cases hl
  | some x =>
    rw [hx] at hl
    have hkey : x.key = a := Option.some.inj hl
    obtain ⟨q, hq⟩ := clockChain_last (hc _ hS') hx
    have h := Clock.readingCond_mono hq
    have hm : x.2.2.1 = a.1 := congrArg Prod.fst hkey
    rw [hm] at h
    exact h

theorem xPayload_grant (γl : GName) (id : w64) (x : XEntry) (hk : x.kind = .grant) :
    xPayload (GF := GF) γl id x = iprop((∃ τ0 : Rat, ⌜τ0 ≤ (x.a.2 : Rat) ∧
      (xS3 → sint.Z x.a.1 + x.t * 1000000000 ≤ x.m)⌝ ∗ lessorWg γl id x.ep τ0) ∗
      ∃ (i : Nat) (σ : LSnap), lessorAt γl i σ ∗ ⌜(σ.1.lookup id).isSome⌝) := by
  unfold xPayload; rw [hk]

theorem xPayload_renew (γl : GName) (id : w64) (x : XEntry) (hk : x.kind = .renew) :
    xPayload (GF := GF) γl id x =
      iprop(∃ b : w64 × Nat, xAnchor b ∗ ⌜xS3 → sint.Z b.1 + x.t * 1000000000 ≤ x.m⌝) := by
  unfold xPayload; rw [hk]

/-- (#90 pg104) A promote entry's payload's `Wp`. -/
theorem xPayload_promote_wp (γl : GName) (id : w64) (x : XEntry) (hk : x.kind = .promote) :
    xPayload (GF := GF) γl id x ⊢ lessorWp γl id x.ep := by
  unfold xPayload; rw [hk]
  iintro ⟨H, -⟩
  iexact H

/-- `keepAnchor` of two readings of this boot is one. -/
theorem xAnchor_keep (o a : w64 × Nat) (m : Int) :
    xAnchor (GF := GF) o ∗ xAnchor a ⊢ xAnchor (keepAnchor o a m) := by
  unfold keepAnchor
  split
  · iintro ⟨-, H⟩; iexact H
  · iintro ⟨H, -⟩; iexact H

/-- (#90 pg95) A grant entry's payload's reader-history witness. -/
theorem xPayload_grant_wit (γl : GName) (id : w64) (x : XEntry) (hk : x.kind = .grant) :
    xPayload (GF := GF) γl id x ⊢ ∃ (i : Nat) (σ : LSnap), lessorAt γl i σ ∗ ⌜(σ.1.lookup id).isSome⌝ := by
  rw [xPayload_grant γl id x hk]
  iintro ⟨-, H⟩
  iexact H

/-- (#90 pg104, ledger pg103 T-pg103a) A grant or promote entry's payload's reader-history witness. -/
theorem xPayload_wit (γl : GName) (id : w64) (x : XEntry) (hk : x.kind = .grant ∨ x.kind = .promote) :
    xPayload (GF := GF) γl id x ⊢ ∃ (i : Nat) (σ : LSnap), lessorAt γl i σ ∗ ⌜(σ.1.lookup id).isSome⌝ := by
  rcases hk with hk | hk
  · exact xPayload_grant_wit γl id x hk
  · unfold xPayload; rw [hk]
    iintro ⟨-, H, -⟩
    iexact H

/-- (#90 pg95, ledger pg93 (c′); pg104, ledger pg103 T-pg103a) **No `.grant` or `.promote` entry of an id no snapshot
has**: each `.grant` entry's payload holds a
snapshot of the reader history `hs` where `id` is live (`xPayload`), which the history's authority finds in `hs`. -/
theorem xhist_noGrant_core (γl : GName) (γr : LessorRdNames) (id : w64) (q : Qp) (hs : List LSnap)
    (hev : ¬ everIn hs id) (h : List XEntry) :
    lessorPinR (GF := GF) γl γr ∗ monoListAuthOwn γr.1 q hs ∗
      ([∗list] y ∈ h, ⌜entryOk y⌝ ∗ xAnchor y.a ∗ xPayload γl id y ∗ ttlRec γl id y.t) ⊢
      ([∗list] y ∈ h, ⌜entryOk y⌝ ∗ xAnchor y.a ∗ xPayload γl id y ∗ ttlRec γl id y.t) ∗
        monoListAuthOwn γr.1 q hs ∗ ⌜∀ y ∈ h, y.kind = .renew⌝ := by
  induction h with
  | nil =>
    iintro ⟨-, Ha, Hl⟩
    iframe Ha Hl
    ipureintro; simp
  | cons x t ih =>
    iintro ⟨#Hp, Ha, Hl⟩
    icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hl with ⟨Hx, Hl⟩
    icases ih $$ [$Hp $Ha $Hl] with ⟨Hl, Ha, %Hc⟩
    by_cases hk : x.kind = .grant ∨ x.kind = .promote
    · icases Hx with ⟨-, -, #Hpay, -⟩
      icases (xPayload_wit γl id x hk) $$ Hpay with ⟨%i, %σ, #Hat, %hσ⟩
      iunfold lessorAt at Hat
      icases Hat with ⟨%γr', #Hp', #Hidx⟩
      ihave %E := lessorPinR_agree γl γr γr' $$ [$Hp $Hp']
      subst E
      ihave %Hlk := mono_list_auth_idx_lookup γr.1 q hs i σ $$ Ha Hidx
      exact absurd ⟨i, σ, Hlk, hσ⟩ hev
    · iframe Ha
      isplitl [Hx Hl]
      · iapply (BigSepL.bigSepL_cons (PROP := IProp GF)).2
        iframe Hx Hl
      ipureintro
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · cases hy' : y.kind <;> simp_all
      · exact Hc y hy

/-- (#90 pg95, ledger pg93 (c′)) **A history of an id no snapshot has has no `.grant` entry**, read under the time
invariant (`xhist_noGrant_core`) through `le.mu`'s half of the history. -/
theorem xhist_noGrant (γl : GName) (γt : LessorTimeNames) (H : GMap w64 GName) (id : w64) (γh : GName)
    (h1 : List XEntry) (γr0 : LessorRdNames) (q : Qp) (hs : List LSnap) (E : CoPset) (hE : ↑lessorTimeN ⊆ E)
    (hid : H.lookup id = some γh) (hev : ¬ everIn hs id) :
    lessorRdInv (GF := GF) γl ∗ lessorPinT γl γt ∗ ghostMapAuth γt.xh (1 : Qp).half H ∗
      monoListAuthOwn γh (1 : Qp).half h1 ∗ lessorPinR γl γr0 ∗ monoListAuthOwn γr0.1 q hs ⊢
      |={E}=> ghostMapAuth γt.xh (1 : Qp).half H ∗ monoListAuthOwn γh (1 : Qp).half h1 ∗
        monoListAuthOwn γr0.1 q hs ∗ ⌜h1 = []⌝ := by
  iintro ⟨#Hri, #Hp, Hxh, Hm, #HpR0, Hrh⟩
  iunfold lessorRdInv at Hri
  icases Hri with ⟨%γr, #HpR, -, -, #Hti⟩
  ihave %Eγ := lessorPinR_T γl γr γt $$ [$HpR $Hp]
  subst Eγ
  iinv Hti with Hb Hclose
  all_goals (try exact hE)
  iunfold lessorTimeInv at Hb
  icases Hb with ⟨%H', %Sl, %Ee, %Es, %f, >Hxh', >Hsl, >Hee, >HesI, >Hfz', Hbs, >%HSlH, Hsls, Hwss⟩
  icases ghostMapAuth_agree_k (lrnTime γr).xh (1 : Qp).half (1 : Qp).half H H' $$ [$Hxh $Hxh'] with
    ⟨%EH, Hxh, Hxh'⟩
  subst EH
  ihave Hbs := (BigSepM.bigSepM_later (PROP := IProp GF)).1 $$ Hbs
  icases (BigSepM.bigSepM_lookup_acc hid).1 $$ Hbs with ⟨Hb, Hacc⟩
  icases Hb with ⟨%h, >Hi, Hok, >%Hslf⟩
  ihave %Eh := monoListAuthOwn_agree γh _ _ h1 h $$ Hm Hi
  obtain ⟨-, rfl⟩ := Eh
  iunfold xhistOk at Hok
  icases Hok with ⟨>%Hpure, Hl, Hsa⟩
  ihave Hr : ▷ (([∗list] y ∈ h1, ⌜entryOk y⌝ ∗ xAnchor y.a ∗ xPayload γl id y ∗ ttlRec γl id y.t) ∗
      monoListAuthOwn γr0.1 q hs ∗ ⌜∀ y ∈ h1, y.kind = .renew⌝) $$ [Hl Hrh]
  · inext
    iapply (xhist_noGrant_core (GF := GF) γl γr0 id q hs hev h1)
    iframe HpR0 Hrh Hl
  icases Hr with ⟨Hl, >Hrh, >%Hc⟩
  ihave Hbs := Hacc $$ [Hi Hl Hsa]
  · inext
    iexists h1
    iframe Hi
    isplitl [Hl Hsa]
    · iunfold xhistOk
      isplitr
      · ipureintro; exact Hpure
      iframe Hl Hsa
    ipureintro; exact Hslf
  ihave Hbs := (BigSepM.bigSepM_later (PROP := IProp GF)).2 $$ Hbs
  imod Hclose $$ [Hxh' Hsl Hee HesI Hfz' Hbs Hsls Hwss] with -
  · inext
    iunfold lessorTimeInv
    iexists H, Sl, Ee, Es, f
    iframe Hxh' Hsl Hee HesI Hfz' Hbs Hsls Hwss
    ipureintro; exact HSlH
  imodintro
  iframe Hxh Hm Hrh
  ipureintro; exact epochFirstOk_allRenew_nil Hpure.2.2.1 Hc

/-- (#90 pg95, ledger pg93 (c′)) **`Grant`'s "no grant yet"**: under the write lock (its whole time share and its
quarter of the reader history `hs`), an id no snapshot of `hs` has (`lessor_fresh_absent`) gets a history with no
`.grant` entry; kept to the time append in `lessorTimeMuNG`. -/
theorem lessorTimeMuT_noGrant (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (id : w64) (γr : LessorRdNames)
    (q : Qp) (hs : List LSnap) (E : CoPset) (hE : ↑lessorTimeN ⊆ E) (hev : ¬ everIn hs id) :
    lessorRdInv (GF := GF) γl ∗ lessorTimeMuT γl M dc 1 ∗ lessorPinR γl γr ∗ monoListAuthOwn γr.1 q hs ⊢
      |={E}=> lessorTimeMuNG γl M dc id ∗ monoListAuthOwn γr.1 q hs := by
  iintro ⟨#Hri, Hmu, #HpR0, Hrh⟩
  imod (lessorTimeMuT_hist γl M dc id E hE) $$ [$Hri $Hmu] with ⟨Hmu, #Hlb0⟩
  iunfold lessorTimeMuT at Hmu
  iunfold lessorTimeMuX at Hmu
  icases Hmu with ⟨%γt, %ε, %X, %H, %s, %T, #Hp, Hep, HX, %HXM, Hxh, Hhs, %HXH, %HPF, HT, #Hs, Hpt, Hfz, Hes⟩
  iunfold xhistLb at Hlb0
  icases Hlb0 with ⟨%γt0, %γh, #Hp0, #He0, -⟩
  ihave %E0 := lessorPinT_agree γl γt γt0 $$ [$Hp $Hp0]
  subst E0
  ihave %hid := ghost_map_lookup $$ Hxh He0
  icases (BigSepM.bigSepM_delete
    (Φ := fun i x => xhistMu (GF := GF) γt.xh
      (xTieAt (sint.Z s) ε (dc ≠ chan.nil) ((T.lookup i).getD 0) (X.lookup i)) i x 1) hid).1 $$ Hhs
    with ⟨Hb, Hhs⟩
  iunfold xhistMu at Hb
  icases Hb with ⟨-, %h1, Hm, %Hφ1⟩
  imod (xhist_noGrant γl γt H id γh h1 γr q hs E hE hid hev) $$ [$Hri $Hp $Hxh $Hm $HpR0 $Hrh]
    with ⟨Hxh, Hm, Hrh, %Hc⟩
  ihave Hhs := xhists_mono_del (GF := GF) γt.xh H id
    (fun k => xTieAt (sint.Z s) ε (dc ≠ chan.nil) ((T.lookup k).getD 0) (X.lookup k))
    (fun k h => xTieAt (sint.Z s) ε (dc ≠ chan.nil) ((T.lookup k).getD 0) (X.lookup k) h ∧
      (k = id → h = [])) 1
    (fun k l hne hk => ⟨hk, fun e => absurd e.symm hne⟩) $$ Hhs
  imodintro
  iframe Hrh
  iunfold lessorTimeMuNG
  iexists γt, ε, X, H, s, T
  iframe Hp Hep HX Hxh HT Hs Hpt Hfz Hes
  isplitr
  · ipureintro; exact HXM
  isplitl [Hhs Hm]
  · iapply (BigSepM.bigSepM_delete (Φ := fun i x => xhistMu (GF := GF) γt.xh
      (fun h => xTieAt (sint.Z s) ε (dc ≠ chan.nil) ((T.lookup i).getD 0) (X.lookup i) h ∧
        (i = id → h = [])) i x 1) hid).2
    iframe Hhs
    iunfold xhistMu
    iframe He0
    iexists h1
    iframe Hm
    ipureintro; exact ⟨Hφ1, fun _ => Hc⟩
  ipureintro
  exact ⟨HXH, HPF, by rw [hid]; rfl⟩

/-- **A primary `Grant`'s write** (`ls:313`, `refresh(0)` after the primacy check; step 4 item 2,
`notes/lease-stage-b.md` §2.1): under the write lock and the time invariant, with the apply thread's epoch half
at `ε` and the payload `Wg γl id ε` (`Grant`'s, once `lessorTimeMuT_ended` refutes its `epochEnded` arm), a lease `id`
not in the map gets the record `w` (the refresh's expiry, read at the anchor `a`), and its history the entry
`grantEntry ε a m t` (the TTL `t` its `l.ttl`, `m` the expiry's monotonic value `ext' + s`, or an unreachable one if
it has none). The anchor's `startNano` is the lock's (`↦□` agreement), so `m` is stated at `a.s`. A grant starts
a new segment: no growth, no floor, no seal to refute. (#90 r24 item 2 (b)) The refresh's TTL `tt` is in fix12's
cap and `startNano` is not negative, so with `Lease.refresh.spec`'s r23 post (`hstrip`) a record without a monotonic
reading has its wall past Go's window (`refresh_wall`): the started-epoch conjunct is kept. -/
theorem lessorTimeMuT_grant (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (id : w64) (l : Loc) (tw : w64)
    (ε : Nat) (w : w64 × w64) (a : Clock.ClockAnchor) (m : Int) (E : CoPset) (hE : ↑lessorTimeN ⊆ E)
    (hM : M.lookup id = none) (hdc : dc ≠ chan.nil) (hw : xS3 → w ≠ xvForever)
    (hm : if xvMono w then m = sint.Z w.2 + sint.Z a.s else 2 ^ 62 ≤ m)
    (tt : Int) (ht0 : 0 ≤ tt) (ht : tt ≤ 946080000) (hs0 : 0 ≤ sint.Z a.s)
    (hstrip : xS3 → ¬ xvMono w →
      sint.Z a.mono - sint.Z a.s + addDurationSatZ 0 (ttlDurationZ tt) < 2 ^ 63 → xWall w)
    (htw : xS3 → 0 ≤ sint.Z tw ∧ sint.Z tw ≤ 946080000) (τ0 : Rat) (hτ0 : τ0 ≤ (a.τ : Rat))
    (hnw : xS3 → sint.Z a.mono + sint.Z tw * 1000000000 ≤ m) (hmono : xS3 → xvMono w) :
    lessorRdInv (GF := GF) γl ∗ lessorTimeMuNG γl M dc id ∗ epochHalf γl ε ∗ lessorWg γl id ε τ0 ∗
      lsF go!"ttl" l ↦□ tw ∗ leaseAnchor (some a) ∗ ▷ ttlRec γl id (sint.Z tw) ∗
      (∃ (i : Nat) (σ : LSnap), lessorAt γl i σ ∗ ⌜(σ.1.lookup id).isSome⌝) ⊢
      |={E}=> lessorTimeMuT γl (M.insert id l) dc 1 ∗ xexpFrag γl id 1 w ∗ epochHalf γl ε ∗
        ∃ h : List XEntry, xhistLb γl id (h ++ [grantEntry ε (a.mono, a.τ) m (sint.Z tw)]) := by
  iintro ⟨#Hri, Hmu, Hhalf, #Hwg, #Htw, #Han, #Httl, ⟨%iw, %σw, #Hwit, %hσw⟩⟩
  icases (leaseAnchor_xAnchor (GF := GF) a) $$ Han with ⟨#Hax, #Hsa⟩
  ihave %Hmo := xAnchor_mono_lt (GF := GF) (a.mono, a.τ) $$ Hax
  have hwall : xS3 → ¬ xvMono w → xWall w := fun hS => refresh_wall (Hmo hS).2 hs0 ht0 ht (hstrip hS)
  iunfold lessorTimeMuNG at Hmu
  icases Hmu with
    ⟨%γt, %ε0, %X, %H, %s, %T, #Hp, Hep, HX, %HXM, Hxh, Hhs, %HXH, %HPF, HT, #Hs, Hpt, Hfz, Hes, %HidH⟩
  iunfold epochHalf at Hhalf
  icases Hhalf with ⟨%γt1, #Hp1, Ha⟩
  ihave %E1 := lessorPinT_agree γl γt γt1 $$ [$Hp $Hp1]
  subst E1
  ihave %Eε := monoNatAuthOwn_agree γt.ep (1 : Qp).half (1 : Qp).half ε0 ε $$ Hep Ha
  obtain ⟨-, hε⟩ := Eε
  subst ε0
  icombine Hs Hsa gives %Es
  subst Es
  obtain ⟨γh, hid⟩ := Option.isSome_iff_exists.mp HidH
  have hX : X.lookup id = none := by
    have := HXM id; rw [hM] at this; simpa using this
  icases (BigSepM.bigSepM_delete
    (Φ := fun i x => xhistMu (GF := GF) γt.xh
      (fun h => xTieAt (sint.Z a.s) ε (dc ≠ chan.nil) ((T.lookup i).getD 0) (X.lookup i) h ∧
        (i = id → h = [])) i x 1) hid).1 $$ Hhs
    with ⟨Hb, Hhs⟩
  iunfold xhistMu at Hb
  icases Hb with ⟨#He0, %h1, Hm, %Hφ1⟩
  iunfold epochEsMuW at Hes
  icases Hes with ⟨%Es0, Hes, %HEs0, %HW0, HeeM, #Hst⟩
  ihave #Httlx : ▷ ttlRec (GF := GF) γl id (grantEntry ε (a.mono, a.τ) m (sint.Z tw)).t $$ []
  · iexact Httl
  imod (xhist_append_core γl γt H id γh h1 (grantEntry ε (a.mono, a.τ) m (sint.Z tw)) E hE hid none (Or.inl rfl) Es0
      (fun h => by cases h) (fun h => by cases h) (fun _ => Hφ1.2 rfl))
    $$ [$Hri $Hp $Hxh $Hm $Hfz $Hes $Httlx] with ⟨Hxh, Hm, #Hlb, Hfz, Hes⟩
  · isplitl []
    · iintro Hl
      isplitl [Hl]
      · iexact Hl
      isplitr
      · iexact Hax
      isplitr
      · rw [xPayload_grant γl id (grantEntry ε (a.mono, a.τ) m (sint.Z tw)) rfl]
        isplitl []
        · iexists τ0
          isplitl []
          · ipureintro; exact ⟨hτ0, hnw⟩
          · iexact Hwg
        iexists iw, σw
        iframe Hwit
        ipureintro; exact hσw
      ipureintro
      have g := grant_ok h1 ε (a.mono, a.τ) m (sint.Z tw)
      exact ⟨g.1, fun _ _ => g.2.1, fun τs _ D _ => g.2.2 τs D⟩
    iintro %_ %sx %hk
    exact (hk rfl).elim
  ihave Hes : epochEsMuW (GF := GF) γt 1 ε (xWallOk (X.insert id w)) (xS3 ∧ γt.nx = false ∧ dc ≠ chan.nil) $$ [Hes HeeM]
  · iunfold epochEsMuW; iexists Es0; iframe Hes HeeM Hst; ipureintro
    exact ⟨HEs0, fun S hS => xWallOn_insert (HW0.1 S hS) (fun hS3 _ _ hnm => hwall hS3 hnm),
      fun hn => xWallOn_insert (HW0.2 hn) (fun hS3 _ _ hnm => hwall hS3 hnm)⟩
  imod (ghost_map_insert (GF := GF) (γ := γt.xe) id w hX) $$ HX with ⟨HX, Hx⟩
  ihave HT := xTtlTie_insert (GF := GF) M T id l tw hM $$ [$HT $Htw]
  ihave Hhs := xhists_mono_del (GF := GF) γt.xh H id
    (fun k h => xTieAt (sint.Z a.s) ε (dc ≠ chan.nil) ((T.lookup k).getD 0) (X.lookup k) h ∧
      (k = id → h = []))
    (fun k => xTieAt (sint.Z a.s) ε (dc ≠ chan.nil) (((T.insert id (sint.Z tw)).lookup k).getD 0)
      ((X.insert id w).lookup k)) 1
    (fun k l hne hk => by simp only [GMap.lookup_insert_ne _ _ hne]; exact hk.1) $$ Hhs
  imodintro
  isplitl [Hep HX Hxh Hhs Hm HT Hpt Hfz Hes]
  · iunfold lessorTimeMuT; iunfold lessorTimeMuX; iexists γt, ε, X.insert id w, H, a.s, T.insert id (sint.Z tw)
    iframe Hp Hep HX Hxh HT Hs Hpt Hfz Hes
    isplitr
    · ipureintro
      intro k
      by_cases hk : id = k
      · subst hk; simp
      · rw [GMap.lookup_insert_ne _ _ hk, GMap.lookup_insert_ne _ _ hk]; exact HXM k
    isplitl [Hhs Hm]
    · iapply (BigSepM.bigSepM_delete
        (Φ := fun i x => xhistMu (GF := GF) γt.xh
          (xTieAt (sint.Z a.s) ε (dc ≠ chan.nil) (((T.insert id (sint.Z tw)).lookup i).getD 0)
            ((X.insert id w).lookup i)) i x 1) hid).2
      iframe Hhs
      iunfold xhistMu
      iframe He0
      iexists h1 ++ [grantEntry ε (a.mono, a.τ) m (sint.Z tw)]
      isplitl [Hm]
      · iexact Hm
      ipureintro
      exact xTieAt_insert_eq X id w _
        (xTie_snoc h1 _ hdc rfl hm (by simp [grantEntry, GMap.lookup_insert])) (epochBelow_snoc Hφ1.1.2 rfl)
    ipureintro
    refine ⟨fun k v hkv hne => ?_, fun hS hdc' k v hkv hZ => ?_, xTtlCap_insert id l _ HPF.2.1 (fun hS _ => htw hS),
      xMonoCap_insert HPF.2.2 (fun hS _ _ _ _ => Or.inl (hmono hS))⟩
    · by_cases hik : id = k
      · subst hik; simp [hid]
      · rw [GMap.lookup_insert_ne _ _ hik] at hkv; exact HXH k v hkv hne
    · by_cases hik : id = k
      · subst hik; simp at hkv; subst hkv; exact hw hS
      · rw [GMap.lookup_insert_ne _ _ hik] at hkv; exact HPF.1 hS hdc' k v hkv hZ
  isplitl [Hx]
  · iunfold xexpFrag; iexists γt; iframe Hp Hx
  isplitl [Ha]
  · iunfold epochHalf; iexists γt; iframe Hp Ha
  iexists h1
  iunfold xhistLb
  iexists γt, γh; iframe Hp He0 Hlb

/-- **`Renew`'s peek** (before its re-check under the write lock, `ls:470`; the seal freeze, 2026-12-08): for a live
lease `id` whose record `v` has a monotonic reading, the lessor primary, either the current segment of its history is
sealed, and the seal is its last entry, at `v`'s monotonic value `v.2 + s` (the clock has passed it, `leasesNoExpiry`
is false, after a step: `Renew`'s re-check, at that bound of the clock, refutes it, `xClockPast_lb` and
`seal_notExpired_false`), or it is not, and the
lease is frozen (`lessorTimeMuF`): no seal of that segment can be minted until the append (`lessorTimeMuT_renew`)
lifts the freeze. -/
theorem lessorTimeMuT_peek (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (id : w64) (v : w64 × w64) (E : CoPset)
    (hE : ↑lessorTimeN ⊆ E) (hS : xS3) (hv : xvMono v) :
    lessorRdInv (GF := GF) γl ∗ lessorTimeMuT γl M dc 1 ∗ xexpFrag γl id 1 v ⊢
      |={E}=> xexpFrag γl id 1 v ∗
        ((lessorTimeMuT γl M dc 1 ∗ ∃ s : w64, globalAddr _root_.Perennial.time.startNano ↦□ s ∗
            ▷ (xClockPast (sint.Z v.2 + sint.Z s) ∗ ⌜sint.Z v.2 + sint.Z s < 2 ^ 62⌝)) ∨
          lessorTimeMuF γl M dc id) := by
  iintro ⟨#Hri, Hmu, Hx⟩
  iunfold lessorTimeMuT at Hmu
  iunfold lessorTimeMuX at Hmu
  icases Hmu with ⟨%γt, %ε, %X, %H, %s, %T, #Hp, Hep, HX, %HXM, Hxh, Hhs, %HXH, %HPF, HT, #Hs, Hpt, Hfz, Hes⟩
  iunfold xexpFrag at Hx
  icases Hx with ⟨%γt', #Hp', Hx⟩
  ihave %E' := lessorPinT_agree γl γt γt' $$ [$Hp $Hp']
  subst E'
  icombine HX Hx gives %Hl
  have hvF : v ≠ xvForever := fun e => xvMono_forever (e ▸ hv)
  obtain ⟨γh, hid⟩ := Option.isSome_iff_exists.mp (HXH id v Hl hvF)
  icases (BigSepM.bigSepM_lookup_acc
    (Φ := fun i x => xhistMu (GF := GF) γt.xh
      (xTieAt (sint.Z s) ε (dc ≠ chan.nil) ((T.lookup i).getD 0) (X.lookup i)) i x 1) hid).1 $$ Hhs
    with ⟨Hb, Hacc⟩
  iunfold xhistMu at Hb
  icases Hb with ⟨#He, %h1, Hm, %Htie⟩
  rcases Htie.1 v Hl hS with hF | ⟨hnm, -⟩ | ⟨-, -, y, hy, -, hym, -⟩
  · exact absurd hF hvF
  · exact absurd hv hnm
  -- the time invariant
  iunfold lessorRdInv at Hri
  icases Hri with ⟨%γr, #HpR, -, -, #Hti⟩
  ihave %Eγ := lessorPinR_T γl γr γt $$ [$HpR $Hp]
  subst Eγ
  iinv Hti with Hb Hclose
  all_goals (try exact hE)
  iunfold lessorTimeInv at Hb
  icases Hb with ⟨%H', %Sl, %Ee, %Es, %f, >Hxh', >Hsl, >Hee, >HesI, >Hfz', Hbs, >%HSlH, Hsls, Hwss⟩
  icases ghostMapAuth_agree_k (lrnTime γr).xh (1 : Qp).half (1 : Qp).half H H' $$ [$Hxh $Hxh'] with
    ⟨%EH, Hxh, Hxh'⟩
  subst EH
  ihave %Ef := dghostVar_agree (GF := GF) (lrnTime γr).fz (none : Option w64) _ f _ $$ Hfz Hfz'
  subst Ef
  ihave Hbs := (BigSepM.bigSepM_later (PROP := IProp GF)).1 $$ Hbs
  icases (BigSepM.bigSepM_delete hid).1 $$ Hbs with ⟨Hb, Hbs⟩
  icases Hb with ⟨%h, >Hi, Hok, >%Hslf⟩
  ihave %Eh := monoListAuthOwn_agree γh _ _ h1 h $$ Hm Hi
  obtain ⟨-, rfl⟩ := Eh
  cases Hsk : Sl.lookup (id, y.ep, segIdx h1 y.ep) with
  | some sx =>
    -- sealed: the seal is the last entry `y`
    have hsx : lastInEpoch h1 y.ep = some sx := (Hslf.1 y.ep _ sx Hsk).2.1 rfl
    rw [lastInEpoch_of_getLast hy] at hsx
    cases hsx
    ihave Hsls := (BigSepM.bigSepM_later (PROP := IProp GF)).1 $$ Hsls
    icases (BigSepM.bigSepM_lookup_acc Hsk).1 $$ Hsls with ⟨#Hs1, Hsacc⟩
    ihave Hsls := Hsacc $$ []
    · iexact Hs1
    imod Hclose $$ [Hxh' Hsl Hee HesI Hfz' Hbs Hsls Hwss Hi Hok] with -
    · inext
      iunfold lessorTimeInv
      iexists H, Sl, Ee, Es, none
      iframe Hxh' Hsl Hee HesI Hfz' Hsls Hwss
      isplitl [Hbs Hi Hok]
      · iapply (BigSepM.bigSepM_delete (Φ := fun i γ => iprop(∃ h : List XEntry,
          monoListAuthOwn (GF := GF) γ (1 : Qp).half h ∗ xhistOk γl i h Es ∗
          ⌜sealOk (fun ε n => Sl.lookup (i, ε, n)) h ∧ fzOk none i h (fun ε n => Sl.lookup (i, ε, n))⌝)) hid).2
        iframe Hbs
        iexists h1
        iframe Hi Hok
        ipureintro; exact Hslf
      ipureintro; exact HSlH
    ihave Hhs := Hacc $$ [Hm]
    · iunfold xhistMu; iframe He; iexists h1; iframe Hm; ipureintro; exact Htie
    imodintro
    isplitl [Hx]
    · iunfold xexpFrag; iexists (lrnTime γr); iframe Hp Hx
    ileft
    isplitl [Hep HX Hxh Hhs HT Hpt Hfz Hes]
    · iunfold lessorTimeMuT
      iunfold lessorTimeMuX
      iexists (lrnTime γr), ε, X, H, s, T
      iframe Hp Hep HX Hxh Hhs HT Hs Hpt Hfz Hes
      ipureintro; exact ⟨HXM, HXH, HPF⟩
    iexists s
    iframe Hs
    rw [← hym]
    icases Hs1 with ⟨-, Hs1b⟩
    inext
    icases Hs1b with ⟨Hs1c, %Hs1d⟩
    iframe Hs1c
    ipureintro; exact Hs1d.2
  | none =>
    -- unsealed: freeze `id`
    imod (dghostVar_update_halves (GF := GF) (some id) (lrnTime γr).fz (none : Option w64) none) $$ Hfz Hfz'
      with ⟨Hfz, Hfz'⟩
    imod Hclose $$ [Hxh' Hsl Hee HesI Hfz' Hbs Hsls Hwss Hi Hok] with -
    · inext
      ihave Hbs := xhistInvs_mono_del (GF := GF) γl Es H id
        (fun i h => sealOk (fun ε n => Sl.lookup (i, ε, n)) h ∧ fzOk none i h (fun ε n => Sl.lookup (i, ε, n)))
        (fun i h => sealOk (fun ε n => Sl.lookup (i, ε, n)) h ∧
          fzOk (some id) i h (fun ε n => Sl.lookup (i, ε, n)))
        (fun i l hne hp => ⟨hp.1, fzOk_other l _ (fun e => hne (Option.some.inj e))⟩) $$ Hbs
      iunfold lessorTimeInv
      iexists H, Sl, Ee, Es, some id
      iframe Hxh' Hsl Hee HesI Hfz' Hsls Hwss
      isplitl [Hbs Hi Hok]
      · iapply (BigSepM.bigSepM_delete (Φ := fun i γ => iprop(∃ h : List XEntry,
          monoListAuthOwn (GF := GF) γ (1 : Qp).half h ∗ xhistOk γl i h Es ∗
          ⌜sealOk (fun ε n => Sl.lookup (i, ε, n)) h ∧
            fzOk (some id) i h (fun ε n => Sl.lookup (i, ε, n))⌝)) hid).2
        iframe Hbs
        iexists h1
        iframe Hi Hok
        ipureintro
        refine ⟨Hslf.1, fun _ y' hy' => ?_⟩
        rw [hy] at hy'
        cases hy'
        exact Hsk
      ipureintro; exact HSlH
    ihave Hhs := Hacc $$ [Hm]
    · iunfold xhistMu; iframe He; iexists h1; iframe Hm; ipureintro; exact Htie
    imodintro
    isplitl [Hx]
    · iunfold xexpFrag; iexists (lrnTime γr); iframe Hp Hx
    iright
    iunfold lessorTimeMuF
    iexists (lrnTime γr), ε, X, H, s, T
    iframe Hp Hep HX Hxh Hhs HT Hs Hpt Hfz Hes
    ipureintro; exact ⟨HXM, HXH, fun hS hdc k u hu => HPF.1 hS hdc k u hu (fun h => h), HPF.2⟩

/-- (#90 r26) **`Renew`'s freeze of a record without a monotonic reading** (`lessorTimeMuT_peek`'s second arm alone,
for the `Renew` of such a record, `lessorTimeMuT_renew`'s `¬ xvMono v` case): under S3 and while primary the record
is not `forever` (the primacy conjunct), so the tie's second arm holds: the history's last entry is unreachable
(`m ≥ 2^62`); a seal of its segment would be that entry (`sealOk`), whose value a seal keeps below `2^62`, so there is
none, and `id` is frozen. -/
theorem lessorTimeMuT_freeze (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (id : w64) (v : w64 × w64)
    (E : CoPset) (hE : ↑lessorTimeN ⊆ E) (hS : xS3) (hdc : dc ≠ chan.nil) (hv : ¬ xvMono v) :
    lessorRdInv (GF := GF) γl ∗ lessorTimeMuT γl M dc 1 ∗ xexpFrag γl id 1 v ⊢
      |={E}=> xexpFrag γl id 1 v ∗ lessorTimeMuF γl M dc id := by
  iintro ⟨#Hri, Hmu, Hx⟩
  iunfold lessorTimeMuT at Hmu
  iunfold lessorTimeMuX at Hmu
  icases Hmu with ⟨%γt, %ε, %X, %H, %s, %T, #Hp, Hep, HX, %HXM, Hxh, Hhs, %HXH, %HPF, HT, #Hs, Hpt, Hfz, Hes⟩
  iunfold xexpFrag at Hx
  icases Hx with ⟨%γt', #Hp', Hx⟩
  ihave %E' := lessorPinT_agree γl γt γt' $$ [$Hp $Hp']
  subst E'
  icombine HX Hx gives %Hl
  have hvF : v ≠ xvForever := HPF.1 hS hdc id v Hl (fun h => h)
  obtain ⟨γh, hid⟩ := Option.isSome_iff_exists.mp (HXH id v Hl hvF)
  icases (BigSepM.bigSepM_lookup_acc
    (Φ := fun i x => xhistMu (GF := GF) γt.xh
      (xTieAt (sint.Z s) ε (dc ≠ chan.nil) ((T.lookup i).getD 0) (X.lookup i)) i x 1) hid).1 $$ Hhs
    with ⟨Hb, Hacc⟩
  iunfold xhistMu at Hb
  icases Hb with ⟨#He, %h1, Hm, %Htie⟩
  obtain ⟨y, hy, hym⟩ : ∃ y, h1.getLast? = some y ∧ 2 ^ 62 ≤ y.m := by
    rcases Htie.1 v Hl hS with hF | ⟨-, y, hy, hym, -⟩ | ⟨hvm, -⟩
    · exact absurd hF hvF
    · exact ⟨y, hy, hym⟩
    · exact absurd hvm hv
  -- the time invariant
  iunfold lessorRdInv at Hri
  icases Hri with ⟨%γr, #HpR, -, -, #Hti⟩
  ihave %Eγ := lessorPinR_T γl γr γt $$ [$HpR $Hp]
  subst Eγ
  iinv Hti with Hb Hclose
  all_goals (try exact hE)
  iunfold lessorTimeInv at Hb
  icases Hb with ⟨%H', %Sl, %Ee, %Es, %f, >Hxh', >Hsl, >Hee, >HesI, >Hfz', Hbs, >%HSlH, Hsls, Hwss⟩
  icases ghostMapAuth_agree_k (lrnTime γr).xh (1 : Qp).half (1 : Qp).half H H' $$ [$Hxh $Hxh'] with
    ⟨%EH, Hxh, Hxh'⟩
  subst EH
  ihave %Ef := dghostVar_agree (GF := GF) (lrnTime γr).fz (none : Option w64) _ f _ $$ Hfz Hfz'
  subst Ef
  ihave Hbs := (BigSepM.bigSepM_later (PROP := IProp GF)).1 $$ Hbs
  icases (BigSepM.bigSepM_delete hid).1 $$ Hbs with ⟨Hb, Hbs⟩
  icases Hb with ⟨%h, >Hi, Hok, >%Hslf⟩
  ihave %Eh := monoListAuthOwn_agree γh _ _ h1 h $$ Hm Hi
  obtain ⟨-, rfl⟩ := Eh
  cases Hsk : Sl.lookup (id, y.ep, segIdx h1 y.ep) with
  | some sx =>
    -- a seal would be the last entry `y`, unreachable: none
    have hsx : lastInEpoch h1 y.ep = some sx := (Hslf.1 y.ep _ sx Hsk).2.1 rfl
    rw [lastInEpoch_of_getLast hy] at hsx
    cases hsx
    ihave Hsls := (BigSepM.bigSepM_later (PROP := IProp GF)).1 $$ Hsls
    icases (BigSepM.bigSepM_lookup_acc Hsk).1 $$ Hsls with ⟨#Hs1, -⟩
    icases Hs1 with ⟨-, -, >%Hsp⟩
    exfalso
    have := Hsp.2
    omega
  | none =>
    imod (dghostVar_update_halves (GF := GF) (some id) (lrnTime γr).fz (none : Option w64) none) $$ Hfz Hfz'
      with ⟨Hfz, Hfz'⟩
    imod Hclose $$ [Hxh' Hsl Hee HesI Hfz' Hbs Hsls Hwss Hi Hok] with -
    · inext
      ihave Hbs := xhistInvs_mono_del (GF := GF) γl Es H id
        (fun i h => sealOk (fun ε n => Sl.lookup (i, ε, n)) h ∧ fzOk none i h (fun ε n => Sl.lookup (i, ε, n)))
        (fun i h => sealOk (fun ε n => Sl.lookup (i, ε, n)) h ∧
          fzOk (some id) i h (fun ε n => Sl.lookup (i, ε, n)))
        (fun i l hne hp => ⟨hp.1, fzOk_other l _ (fun e => hne (Option.some.inj e))⟩) $$ Hbs
      iunfold lessorTimeInv
      iexists H, Sl, Ee, Es, some id
      iframe Hxh' Hsl Hee HesI Hfz' Hsls Hwss
      isplitl [Hbs Hi Hok]
      · iapply (BigSepM.bigSepM_delete (Φ := fun i γ => iprop(∃ h : List XEntry,
          monoListAuthOwn (GF := GF) γ (1 : Qp).half h ∗ xhistOk γl i h Es ∗
          ⌜sealOk (fun ε n => Sl.lookup (i, ε, n)) h ∧
            fzOk (some id) i h (fun ε n => Sl.lookup (i, ε, n))⌝)) hid).2
        iframe Hbs
        iexists h1
        iframe Hi Hok
        ipureintro
        refine ⟨Hslf.1, fun _ y' hy' => ?_⟩
        rw [hy] at hy'
        cases hy'
        exact Hsk
      ipureintro; exact HSlH
    ihave Hhs := Hacc $$ [Hm]
    · iunfold xhistMu; iframe He; iexists h1; iframe Hm; ipureintro; exact Htie
    imodintro
    isplitl [Hx]
    · iunfold xexpFrag; iexists (lrnTime γr); iframe Hp Hx
    iunfold lessorTimeMuF
    iexists (lrnTime γr), ε, X, H, s, T
    iframe Hp Hep HX Hxh Hhs HT Hs Hpt Hfz Hes
    ipureintro; exact ⟨HXM, HXH, fun hS hdc k u hu => HPF.1 hS hdc k u hu (fun h => h), HPF.2⟩

/-- (#90 r33) **The freeze lifted with no append** (`Renew`'s re-check finding the lease expired under the write lock,
after `lessorTimeMuT_peek`'s or `_freeze`'s freeze): the invariant's half of the freeze goes back to `none`, where
`fzOk` is trivial. -/
theorem lessorTimeMuF_unfreeze (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (id : w64) (E : CoPset)
    (hE : ↑lessorTimeN ⊆ E) :
    lessorRdInv (GF := GF) γl ∗ lessorTimeMuF γl M dc id ⊢ |={E}=> lessorTimeMuT γl M dc 1 := by
  iintro ⟨#Hri, Hmu⟩
  iunfold lessorTimeMuF at Hmu
  icases Hmu with ⟨%γt, %ε, %X, %H, %s, %T, #Hp, Hep, HX, %HXM, Hxh, Hhs, %HXH, %HPF, HT, #Hs, Hpt, Hfz, Hes⟩
  iunfold lessorRdInv at Hri
  icases Hri with ⟨%γr, #HpR, -, -, #Hti⟩
  ihave %Eγ := lessorPinR_T γl γr γt $$ [$HpR $Hp]
  subst Eγ
  iinv Hti with Hb Hclose
  all_goals (try exact hE)
  iunfold lessorTimeInv at Hb
  icases Hb with ⟨%H', %Sl, %Ee, %Es, %f, >Hxh', >Hsl, >Hee, >HesI, >Hfz', Hbs, >%HSlH, Hsls, Hwss⟩
  ihave %Ef := dghostVar_agree (GF := GF) (lrnTime γr).fz (some id) _ f _ $$ Hfz Hfz'
  subst Ef
  imod (dghostVar_update_halves (GF := GF) (none : Option w64) (lrnTime γr).fz (some id) (some id)) $$ Hfz Hfz'
    with ⟨Hfz, Hfz'⟩
  imod Hclose $$ [Hxh' Hsl Hee HesI Hfz' Hbs Hsls Hwss] with -
  · inext
    ihave Hbs := xhistInvs_mono (GF := GF) γl Es H'
      (fun i h => sealOk (fun ε n => Sl.lookup (i, ε, n)) h ∧ fzOk (some id) i h (fun ε n => Sl.lookup (i, ε, n)))
      (fun i h => sealOk (fun ε n => Sl.lookup (i, ε, n)) h ∧ fzOk none i h (fun ε n => Sl.lookup (i, ε, n)))
      (fun i l hp => ⟨hp.1, fzOk_none i l _⟩) $$ Hbs
    iunfold lessorTimeInv
    iexists H', Sl, Ee, Es, none
    iframe Hxh' Hsl Hee HesI Hfz' Hbs Hsls Hwss
    ipureintro; exact HSlH
  imodintro
  iunfold lessorTimeMuT
  iunfold lessorTimeMuX
  iexists (lrnTime γr), ε, X, H, s, T
  iframe Hp Hep HX Hxh Hhs HT Hs Hpt Hfz Hes
  ipureintro; exact ⟨HXM, HXH, fun hS hdc k u hu _ => HPF.1 hS hdc k u hu, HPF.2⟩

/-- **A seal's clock bound**, under the program's clock (`HasExt clockExt`): a reading `r` past `m`, as
`Lease.Remaining`/`Lease.expired` take it (`machineClockLb r`). -/
theorem xClockPast_lb [hXg : HasExt clockExt] (m : Int) :
    xClockPast (GF := GF) m ⊢ ∃ r : w64, machineClockLb r ∗ ⌜m ≤ sint.Z r⌝ := by
  unfold xClockPast
  iintro ⟨%S', %hok, %hX, %r, #H, %h⟩
  have e := hX.sem_eq.symm.trans hXg.sem_eq
  subst e
  iexists r
  isplitl []
  · iexact H
  ipureintro; exact h

/-- **`Renew`'s re-check refutes a seal** (the peek's sealed arm): the lease found not expired (`notExpiredLb e r`,
`Lease.expired`'s false arm at the clock bound `r`) at a bound `r` past the expiry's monotonic value `e.ext' + s`
(the seal's, `xClockPast_lb`), with `leasesNoExpiry` false (the seal's), is impossible. -/
theorem seal_notExpired_false (e : _root_.Perennial.time.Time) (r s : w64) (he : e.hasMono = true)
    (hle : sint.Z e.ext' + sint.Z s ≤ sint.Z r) :
    globalAddr _root_.Perennial.time.startNano ↦□ s ∗ notExpiredLb (GF := GF) false e r ⊢ False := by
  unfold notExpiredLb
  iintro ⟨#Hs, (%h | ⟨%s', #Hs', %h⟩)⟩
  · exact absurd h (by decide)
  · icombine Hs Hs' gives %Es
    subst Es
    have := h he
    omega

/-- (#90 pg49, S8b) **A segment's first entry's payload is a live-set witness of its epoch**: a `.grant` entry
carries `Wg` (`k = 2`), a `.promote` one `Wp` (`k = 1`), both of the singleton `[id]`. -/
theorem xPayload_first (γl : GName) (id : w64) (x0 : XEntry) (ε : Nat)
    (hk : x0.kind = .grant ∨ x0.kind = .promote) (he : x0.ep = ε) :
    xPayload (GF := GF) γl id x0 ⊢ ∃ k : Nat, lessorWv γl k [id] ε := by
  subst he
  rcases hk with hk | hk
  · rw [xPayload_grant γl id x0 hk]
    iintro #H
    icases H with ⟨⟨%τ0, -, #H⟩, -⟩
    iexists 2
    iunfold lessorWv
    iexists τ0
    iexact H
  · iintro #H
    ihave #H := xPayload_promote_wp γl id x0 hk $$ H
    iexists 1
    iunfold lessorWv
    iexists 0
    iexact H

/-- (#90 pg49, S8b) **A segment's first entry carries the live-set witness** (`Renew`'s `lessorWv`): the current
segment of `ε` in the lease `id`'s history (nonempty: `y` in it) starts with a `.promote` or a `.grant` entry
(`segFirst_kind`, from `epochFirstOk`, which only the time invariant's `xhistOk` holds), whose payload is `Wp` or `Wg`
of `[id]` at `ε` (`xPayload_first`). Read under the invariant, so under a later (the caller spends a credit), through
`le.mu`'s half of the history. -/
theorem xhist_firstW (γl : GName) (γt : LessorTimeNames) (H : GMap w64 GName) (id : w64) (γh : GName)
    (h1 : List XEntry) (ε : Nat) (y : XEntry) (hy : y ∈ segIn h1 ε) (E : CoPset) (hE : ↑lessorTimeN ⊆ E)
    (hid : H.lookup id = some γh) :
    lessorRdInv (GF := GF) γl ∗ lessorPinT γl γt ∗ ghostMapAuth γt.xh (1 : Qp).half H ∗
      monoListAuthOwn γh (1 : Qp).half h1 ⊢
      |={E}=> ghostMapAuth γt.xh (1 : Qp).half H ∗ monoListAuthOwn γh (1 : Qp).half h1 ∗
        ▷ (∃ k : Nat, lessorWv γl k [id] ε) := by
  obtain ⟨x0, hx0⟩ : ∃ x0, segFirst h1 ε = some x0 := by
    unfold segFirst
    cases hs : segIn h1 ε with
    | nil => rw [hs] at hy; cases hy
    | cons a l => exact ⟨a, rfl⟩
  have hmem : x0 ∈ segIn h1 ε := List.mem_of_mem_head? hx0
  have hin : x0 ∈ entriesIn h1 ε := mem_of_mem_lastSeg hmem
  obtain ⟨hx0h, hx0e⟩ : x0 ∈ h1 ∧ x0.ep = ε := by
    unfold entriesIn at hin; simpa using List.mem_filter.mp hin
  iintro ⟨#Hri, #Hp, Hxh, Hm⟩
  iunfold lessorRdInv at Hri
  icases Hri with ⟨%γr, #HpR, -, -, #Hti⟩
  ihave %Eγ := lessorPinR_T γl γr γt $$ [$HpR $Hp]
  subst Eγ
  iinv Hti with Hb Hclose
  all_goals (try exact hE)
  iunfold lessorTimeInv at Hb
  icases Hb with ⟨%H', %Sl, %Ee, %Es, %f, >Hxh', >Hsl, >Hee, >HesI, >Hfz', Hbs, >%HSlH, Hsls, Hwss⟩
  icases ghostMapAuth_agree_k (lrnTime γr).xh (1 : Qp).half (1 : Qp).half H H' $$ [$Hxh $Hxh'] with
    ⟨%EH, Hxh, Hxh'⟩
  subst EH
  ihave Hbs := (BigSepM.bigSepM_later (PROP := IProp GF)).1 $$ Hbs
  icases (BigSepM.bigSepM_lookup_acc hid).1 $$ Hbs with ⟨Hb, Hacc⟩
  icases Hb with ⟨%h, >Hi, Hok, >%Hslf⟩
  ihave %Eh := monoListAuthOwn_agree γh _ _ h1 h $$ Hm Hi
  obtain ⟨-, rfl⟩ := Eh
  iunfold xhistOk at Hok
  icases Hok with ⟨>%Hpure, Hl, Hsa⟩
  ihave Hl := (later_mono (BigSepL.bigSepL_mem_acc (Φ := fun y => iprop(⌜entryOk y⌝ ∗ xAnchor (GF := GF) y.a ∗
      xPayload γl id y ∗ ttlRec γl id y.t)) hx0h)) $$ Hl
  icases Hl with ⟨Hx0, Hlacc⟩
  icases Hx0 with ⟨Hx0e, #Hx0a, #Hpay, #Hx0t⟩
  ihave Hbs := Hacc $$ [Hi Hlacc Hx0e Hsa]
  · inext
    iexists h1
    iframe Hi
    isplitl [Hlacc Hx0e Hsa]
    · iunfold xhistOk
      isplitr
      · ipureintro; exact Hpure
      isplitl [Hlacc Hx0e]
      · iapply Hlacc
        iframe Hx0e Hx0a Hpay Hx0t
      iexact Hsa
    ipureintro; exact Hslf
  ihave Hbs := (BigSepM.bigSepM_later (PROP := IProp GF)).2 $$ Hbs
  imod Hclose $$ [Hxh' Hsl Hee HesI Hfz' Hbs Hsls Hwss] with -
  · inext
    iunfold lessorTimeInv
    iexists H, Sl, Ee, Es, f
    iframe Hxh' Hsl Hee HesI Hfz' Hbs Hsls Hwss
    ipureintro; exact HSlH
  have hk : x0.kind = .grant ∨ x0.kind = .promote := by
    rcases segFirst_kind Hpure.2.2.1 hx0 with hk | ⟨hk, -⟩
    · exact Or.inl hk
    · exact Or.inr hk
  imodintro
  iframe Hxh Hm
  inext
  iapply (xPayload_first (GF := GF) γl id x0 ε hk hx0e)
  iexact Hpay

/-- **`Renew`'s write** (`refreshKeepLater` under the write lock, `ls:483`; step 4 item 2, `notes/lease-stage-b.md`
§2.1, §4): a live lease `id` (its object `l`, its TTL `tw`) whose record `v` has a monotonic reading gets the record
`w` (the refresh's, read at the anchor `a`; `m` its monotonic value, or an unreachable one if it has none, at least
the old one: `refreshKeepLater` keeps the later), and its history a `.renew` entry: of the tie's epoch `ε` (the
last entry's, the lessor primary since), anchored at `keepAnchor` of the last entry's anchor and `a` (so it grows
over the last entry with no drift bound), with the lease's TTL (so it keeps the floor). The seal of the current
segment, if any, is the last entry, at `v`'s monotonic value: the caller froze the lease before its re-check
(`lessorTimeMuT_peek`: `lessorTimeMuF`), so none was minted since, and the peek's answer refuted one there; the append
lifts the freeze. The post gives the entry,
whose bound is at least `a`'s (`keepAnchor_ge_new`: `Renew`'s promise). (#90 r24 item 2) The old record `v` need not
have a monotonic reading (`hv`'s case (ii)): `refreshKeepLater` replaced it, so its wall is not past Go's window
(`hv`, from `after_wall_false`), and so the epoch has no recorded start (`epochEsMuW`): the append asks neither growth
nor a floor, and the tie's no-mono arm gives the last entry of `ε` the freeze asks (r24 (a)). `v` is not `forever`
(the primacy conjunct). The new record keeps the started-epoch conjunct as `Grant`'s does (`tt`, `hstrip`).
(#90 pg49, S8b) The post also gives the segment's live-set witness, under a later (`xhist_firstW`). -/
theorem lessorTimeMuT_renew (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (id : w64) (l : Loc) (tw : w64)
    (v w : w64 × w64) (a : Clock.ClockAnchor) (m : Int) (E : CoPset) (hE : ↑lessorTimeN ⊆ E)
    (hMl : M.lookup id = some l) (hdc : dc ≠ chan.nil) (hS : xS3) (hv : ¬ xvMono v → ¬ xWall v)
    (hw : w ≠ xvForever) (hwm : xvMono w) (hlater : xvMono v → sint.Z v.2 + sint.Z a.s ≤ m)
    (hm : if xvMono w then m = sint.Z w.2 + sint.Z a.s else 2 ^ 62 ≤ m)
    (tt : Int) (ht0 : 0 ≤ tt) (ht : tt ≤ 946080000) (hs0 : 0 ≤ sint.Z a.s)
    (hstrip : xS3 → ¬ xvMono w →
      sint.Z a.mono - sint.Z a.s + addDurationSatZ 0 (ttlDurationZ tt) < 2 ^ 63 → xWall w) (c : Nat)
    (hnw : xS3 → sint.Z a.mono + sint.Z tw * 1000000000 ≤ m) :
    lessorRdInv (GF := GF) γl ∗ lessorTimeMuF γl M dc id ∗ xexpFrag γl id 1 v ∗ lsF go!"ttl" l ↦□ tw ∗
      leaseAnchor (some a) ∗ epochLb γl c ∗ ▷ ttlRec γl id (sint.Z tw) ⊢
      |={E}=> lessorTimeMuT γl M dc 1 ∗ xexpFrag γl id 1 w ∗
        ∃ (ε : Nat) (x : XEntry) (h : List XEntry), xhistLb γl id (h ++ [x]) ∗
          ▷ (∃ k : Nat, lessorWv γl k [id] ε) ∗
          ⌜x.ep = ε ∧ x.kind = .renew ∧ x.m = m ∧ x.t = sint.Z tw ∧
            Clock.reachBound (a.mono, a.τ) m ≤ x.E ∧ c ≤ ε⌝ := by
  iintro ⟨#Hri, Hmu, Hx, #Htw, #Han, #Hc, #Httl⟩
  icases (leaseAnchor_xAnchor (GF := GF) a) $$ Han with ⟨#Hax, #Hsa⟩
  ihave %Hmo := xAnchor_mono_lt (GF := GF) (a.mono, a.τ) $$ Hax
  have hwall : xS3 → ¬ xvMono w → xWall w := fun hS => refresh_wall (Hmo hS).2 hs0 ht0 ht (hstrip hS)
  iunfold lessorTimeMuF at Hmu
  icases Hmu with ⟨%γt, %ε, %X, %H, %s, %T, #Hp, Hep, HX, %HXM, Hxh, Hhs, %HXH, %HPF, HT, #Hs, Hpt, Hfz, Hes⟩
  icombine Hs Hsa gives %Es
  subst Es
  iunfold xexpFrag at Hx
  icases Hx with ⟨%γt', #Hp', Hx⟩
  ihave %E' := lessorPinT_agree γl γt γt' $$ [$Hp $Hp']
  subst E'
  iunfold epochLb at Hc
  icases Hc with ⟨%γt2, #Hp2, #Hclb⟩
  ihave %E2 := lessorPinT_agree γl γt γt2 $$ [$Hp $Hp2]
  subst E2
  ihave %Hcle := monoNatLbOwn_valid $$ Hep Hclb
  icombine HX Hx gives %Hl
  have hvF : v ≠ xvForever := HPF.1 hS hdc id v Hl
  obtain ⟨γh, hid⟩ := Option.isSome_iff_exists.mp (HXH id v Hl hvF)
  icases (xTtlTie_lookup (GF := GF) M T id l tw hMl) $$ [$HT $Htw] with ⟨HT, %HTt⟩
  icases (BigSepM.bigSepM_delete
    (Φ := fun i x => xhistMu (GF := GF) γt.xh
      (xTieAt (sint.Z a.s) ε (dc ≠ chan.nil) ((T.lookup i).getD 0) (X.lookup i)) i x 1) hid).1 $$ Hhs
    with ⟨Hb, Hhs⟩
  iunfold xhistMu at Hb
  icases Hb with ⟨#He, %h1, Hm, %Htie⟩
  have Hty := Htie.1 v Hl hS
  simp only [HTt, Option.getD_some] at Hty
  iunfold epochEsMuW at Hes
  icases Hes with ⟨%Es0, Hes, %HEs0, %HW0, HeeM, #Hst⟩
  -- `y`: the history's last entry, of `ε`; with a monotonic record, at its monotonic value, with the lease's TTL;
  -- without one (#90 r24 item 2), `ε` has no recorded start: a started epoch's records without one have their
  -- wall past Go's window (`HW0`), which `refreshKeepLater` replaced (`hv`: no `n.After(v)` then)
  have hY : ∃ y, h1.getLast? = some y ∧ y.ep = ε ∧ ((y.t = sint.Z tw ∧ y.m ≤ m) ∨ Es0.lookup ε = none) := by
    rcases Hty with hF | ⟨hnm, y, hy, -, hyep⟩ | ⟨hvm, -, y, hy, hyep, hym, hyt⟩
    · exact absurd hF hvF
    · refine ⟨y, hy, hyep hdc, Or.inr ?_⟩
      cases hE0 : Es0.lookup ε with
      | none => rfl
      | some S => exact absurd (HW0.1 S hE0 hS id v Hl trivial hvF hnm) (hv hnm)
    · exact ⟨y, hy, hyep, Or.inl ⟨hyt, by have := hlater hvm; omega⟩⟩
  obtain ⟨y, hy, hyep, hcase⟩ := hY
  have hyS : y ∈ segIn h1 ε := lastInEpoch_mem_segIn (by rw [← hyep]; exact lastInEpoch_of_getLast hy)
  imod (xhist_firstW γl γt H id γh h1 ε y hyS E hE hid) $$ [$Hri $Hp $Hxh $Hm] with ⟨Hxh, Hm, #Hwv⟩
  ihave #Httlx : ▷ ttlRec (GF := GF) γl id (renewEntry ε y (a.mono, a.τ) m (sint.Z tw)).t $$ []
  · iexact Httl
  imod (xhist_append_core γl γt H id γh h1 (renewEntry ε y (a.mono, a.τ) m (sint.Z tw)) E hE hid (some id)
      (Or.inr ⟨rfl, fun _ => ⟨y, hy, hyep⟩⟩) Es0 (fun h => by cases h)
      (fun _ => ⟨y, List.mem_of_getLast? hy, hyep⟩) (fun h => by cases h))
    $$ [$Hri $Hp $Hxh $Hm $Hfz $Hes $Httlx] with ⟨Hxh, Hm, #Hlb, Hfz, Hes⟩
  · isplitl []
    · iintro Hl
      icases (BigSepL.bigSepL_mem_acc (Φ := fun y => iprop(⌜entryOk y⌝ ∗ xAnchor (GF := GF) y.a ∗
          xPayload γl id y ∗ ttlRec γl id y.t)) (List.mem_of_getLast? hy)) $$ Hl with ⟨⟨%hyE, #Hya, #Hyp, #Hyt⟩, Hacc⟩
      ihave Hl := Hacc $$ []
      · isplitr
        · ipureintro; exact hyE
        isplitr
        · iexact Hya
        iframe Hyp Hyt
      isplitl [Hl]
      · iexact Hl
      isplitr
      · ihave Hk := xAnchor_keep (GF := GF) y.a (a.mono, a.τ) m $$ [$Hya $Hax]
        iexact Hk
      isplitr
      · rw [xPayload_renew γl id (renewEntry ε y (a.mono, a.τ) m (sint.Z tw)) rfl]
        iexists (a.mono, a.τ); iframe Hax; ipureintro; exact hnw
      ipureintro
      rcases hcase with ⟨hyt, hym⟩ | hnone
      · have g := renew_ok (a := (a.mono, a.τ)) (m := m) (t := sint.Z tw) hy hyep hyt hyE hym
        exact ⟨g.1, fun _ _ => g.2.1, fun τs _ D _ => g.2.2 τs D⟩
      · refine ⟨rfl, fun S hS => ?_, fun τs ms D hS => ?_⟩
        · have h' : Es0.lookup ε = some S := hS
          rw [hnone] at h'; cases h'
        · have h' : Es0.lookup ε = some (τs, ms, D) := hS
          rw [hnone] at h'; cases h'
    iintro %hf
    cases hf
  ihave Hes : epochEsMuW (GF := GF) γt 1 ε (xWallOk (X.insert id w)) (xS3 ∧ γt.nx = false ∧ dc ≠ chan.nil) $$ [Hes HeeM]
  · iunfold epochEsMuW; iexists Es0; iframe Hes HeeM Hst; ipureintro
    exact ⟨HEs0, fun S hS => xWallOn_insert (HW0.1 S hS) (fun hS3 _ _ hnm => hwall hS3 hnm),
      fun hn => xWallOn_insert (HW0.2 hn) (fun hS3 _ _ hnm => hwall hS3 hnm)⟩
  imod (ghost_map_update (GF := GF) (γ := γt.xe) w) $$ HX Hx with ⟨HX, Hx⟩
  ihave Hhs := xhists_mono_del (GF := GF) γt.xh H id _
    (fun k => xTieAt (sint.Z a.s) ε (dc ≠ chan.nil) ((T.lookup k).getD 0) ((X.insert id w).lookup k)) 1
    (fun k l hne hk => xTieAt_insert_ne X id k w l hne hk) $$ Hhs
  imodintro
  isplitl [Hep HX Hxh Hhs Hm HT Hpt Hfz Hes]
  · iunfold lessorTimeMuT; iunfold lessorTimeMuX; iexists γt, ε, X.insert id w, H, a.s, T
    iframe Hp Hep HX Hxh HT Hs Hpt Hfz Hes
    isplitr
    · ipureintro
      intro k
      by_cases hk : id = k
      · subst hk; simp [hMl]
      · rw [GMap.lookup_insert_ne _ _ hk]; exact HXM k
    isplitl [Hhs Hm]
    · iapply (BigSepM.bigSepM_delete
        (Φ := fun i x => xhistMu (GF := GF) γt.xh
          (xTieAt (sint.Z a.s) ε (dc ≠ chan.nil) ((T.lookup i).getD 0) ((X.insert id w).lookup i)) i x 1) hid).2
      iframe Hhs
      iunfold xhistMu
      iframe He
      iexists h1 ++ [renewEntry ε y (a.mono, a.τ) m (sint.Z tw)]
      isplitl [Hm]
      · iexact Hm
      ipureintro
      exact xTieAt_insert_eq X id w _
        (xTie_snoc h1 _ hdc rfl hm (by simp [renewEntry, HTt])) (epochBelow_snoc Htie.2 rfl)
    ipureintro
    refine ⟨fun k v' hkv hne => ?_, fun hS' hdc' k v' hkv _ => ?_, HPF.2.1,
      xMonoCap_insert HPF.2.2 (fun _ _ _ _ _ => Or.inl hwm)⟩
    · by_cases hik : id = k
      · subst hik; simp [hid]
      · rw [GMap.lookup_insert_ne _ _ hik] at hkv; exact HXH k v' hkv hne
    · by_cases hik : id = k
      · subst hik; simp at hkv; subst hkv; exact hw
      · rw [GMap.lookup_insert_ne _ _ hik] at hkv; exact HPF.1 hS' hdc' k v' hkv
  isplitl [Hx]
  · iunfold xexpFrag; iexists γt; iframe Hp Hx
  iexists ε, renewEntry ε y (a.mono, a.τ) m (sint.Z tw), h1
  isplitr
  · iunfold xhistLb; iexists γt, γh; iframe Hp He Hlb
  isplitr
  · iexact Hwv
  ipureintro
  exact ⟨rfl, rfl, rfl, rfl, keepAnchor_ge_new _ _ _, Hcle.2⟩

/-! ### (#90 r27) The mints: what `Grant` and `Renew` hand to the client (`notes/lease-stage-b.md` §2.1, §3) -/

/-- (#90 r27) **`renewMint`, the lessor's side** (§2.1's `Renew` post, O1): `Renew`'s appended entry `x`
(`lessorTimeMuT_renew`'s post) is a refresh's token of the epoch `ε`, with the lease's TTL, and under S3 every client
send time `τ0` before the refresh's reading `a` is promised at most `x.E`: `promiseUntil τ0 ttl ≤ x.E` (`promiseUntil`'s
body; `promise_le_reach`). `hnw`: the new expiry at least the reading plus the TTL (`renewNoWrap` under S3; the keep
case keeps a later one). -/
theorem renewMint (γl : GName) (id : w64) (ε : Nat) (x : XEntry) (h : List XEntry) (tw : w64)
    (a : w64 × Nat) (m : Int)
    (hx : x.ep = ε ∧ x.kind = .renew ∧ x.m = m ∧ x.t = sint.Z tw ∧ Clock.reachBound a m ≤ x.E)
    (hnw : xS3 → sint.Z a.1 + sint.Z tw * 1000000000 ≤ m) :
    xhistLb (GF := GF) γl id (h ++ [x]) ⊢
      renewTok γl id ε (segIdx (h ++ [x]) ε) x ∗ ⌜x.t = sint.Z tw ∧ (xS3 → ∀ τ0 : Rat, τ0 ≤ (a.2 : Rat) →
        τ0 + ((sint.Z tw * 1000000000 : Int) : Rat) / (1 + Clock.rho) ≤ x.E)⌝ := by
  iintro #Hlb
  isplitl
  · iunfold renewTok; iexists h ++ [x]; iframe Hlb; ipureintro
    have hm := mem_segAt_snoc_self h x
    rw [hx.1] at hm
    exact ⟨hm, hx.1, .inl hx.2.1⟩
  ipureintro
  refine ⟨hx.2.2.2.1, fun hS τ0 hτ => ?_⟩
  have hp := promise_le_reach (a := a) (τ0 := τ0) (T := sint.Z tw * 1000000000) (m := m) hτ (hnw hS)
  have he := hx.2.2.2.2
  grind

/-- (#90 r27) **`grantMint`, the lessor's side** (§2.1's `Grant` post, primary): `Grant`'s appended entry (a
`grantEntry` at the refresh's reading `a`) is a refresh's token of `ε`, of kind `.grant`, with the lease's TTL, and
under S3 promises every send time before the reading at most its bound. -/
theorem grantMint (γl : GName) (id : w64) (ε : Nat) (h : List XEntry) (tw : w64) (a : w64 × Nat) (m : Int)
    (hnw : xS3 → sint.Z a.1 + sint.Z tw * 1000000000 ≤ m) :
    xhistLb (GF := GF) γl id (h ++ [grantEntry ε a m (sint.Z tw)]) ⊢
      ∃ (n : Nat) (x : XEntry), renewTok γl id ε n x ∗ ⌜x.kind = .grant ∧ x.t = sint.Z tw ∧
        (xS3 → ∀ τ0 : Rat, τ0 ≤ (a.2 : Rat) →
          τ0 + ((sint.Z tw * 1000000000 : Int) : Rat) / (1 + Clock.rho) ≤ x.E)⌝ := by
  iintro #Hlb
  iexists segIdx (h ++ [grantEntry ε a m (sint.Z tw)]) ε, grantEntry ε a m (sint.Z tw)
  isplitl
  · iunfold renewTok; iexists h ++ [grantEntry ε a m (sint.Z tw)]; iframe Hlb; ipureintro
    exact ⟨mem_segAt_snoc_self h (grantEntry ε a m (sint.Z tw)), rfl, .inr rfl⟩
  ipureintro
  exact ⟨rfl, rfl, fun hS τ0 hτ =>
    promise_le_reach (a := a) (τ0 := τ0) (T := sint.Z tw * 1000000000) (m := m) hτ (hnw hS)⟩

/-- (#90 r27) **`Grant`'s append with its mint** (`lessorTimeMuT_grant`, then `grantMint`): the post §2.1 gives the
client, from the refresh's reading `a`. -/
theorem lessorTimeMuT_grantMint (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (id : w64) (l : Loc) (tw : w64)
    (ε : Nat) (w : w64 × w64) (a : Clock.ClockAnchor) (m : Int) (E : CoPset) (hE : ↑lessorTimeN ⊆ E)
    (hM : M.lookup id = none) (hdc : dc ≠ chan.nil) (hw : xS3 → w ≠ xvForever)
    (hm : if xvMono w then m = sint.Z w.2 + sint.Z a.s else 2 ^ 62 ≤ m)
    (tt : Int) (ht0 : 0 ≤ tt) (ht : tt ≤ 946080000) (hs0 : 0 ≤ sint.Z a.s)
    (hstrip : xS3 → ¬ xvMono w →
      sint.Z a.mono - sint.Z a.s + addDurationSatZ 0 (ttlDurationZ tt) < 2 ^ 63 → xWall w)
    (htw : xS3 → 0 ≤ sint.Z tw ∧ sint.Z tw ≤ 946080000)
    (hnw : xS3 → sint.Z a.mono + sint.Z tw * 1000000000 ≤ m) (τg : Rat) (hτg : τg ≤ (a.τ : Rat))
    (hmono : xS3 → xvMono w) :
    lessorRdInv (GF := GF) γl ∗ lessorTimeMuNG γl M dc id ∗ epochHalf γl ε ∗ lessorWg γl id ε τg ∗
      lsF go!"ttl" l ↦□ tw ∗ leaseAnchor (some a) ∗ ▷ ttlRec γl id (sint.Z tw) ∗
      (∃ (i : Nat) (σ : LSnap), lessorAt γl i σ ∗ ⌜(σ.1.lookup id).isSome⌝) ⊢
      |={E}=> lessorTimeMuT γl (M.insert id l) dc 1 ∗ xexpFrag γl id 1 w ∗ epochHalf γl ε ∗
        ∃ (n : Nat) (x : XEntry), renewTok γl id ε n x ∗ ⌜x.kind = .grant ∧ x.t = sint.Z tw ∧
          (xS3 → ∀ τ0 : Rat, τ0 ≤ (a.τ : Rat) →
            τ0 + ((sint.Z tw * 1000000000 : Int) : Rat) / (1 + Clock.rho) ≤ x.E)⌝ := by
  iintro H
  imod (lessorTimeMuT_grant γl M dc id l tw ε w a m E hE hM hdc hw hm tt ht0 ht hs0 hstrip htw τg hτg hnw hmono) $$ H with
    ⟨Hmu, Hx, Hh, %h, #Hlb⟩
  ihave Hm := grantMint (GF := GF) γl id ε h tw (a.mono, a.τ) m hnw $$ Hlb
  imodintro
  iframe Hmu Hx Hh
  iexact Hm

/-- (#90 r27) **`Renew`'s append with its mint** (`lessorTimeMuT_renew`, then `renewMint`): the post §2.1 gives the
client (O1), the epoch at least the caller's lower bound `c` [M1]. -/
theorem lessorTimeMuT_renewMint (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (id : w64) (l : Loc) (tw : w64)
    (v w : w64 × w64) (a : Clock.ClockAnchor) (m : Int) (E : CoPset) (hE : ↑lessorTimeN ⊆ E)
    (hMl : M.lookup id = some l) (hdc : dc ≠ chan.nil) (hS : xS3) (hv : ¬ xvMono v → ¬ xWall v)
    (hw : w ≠ xvForever) (hwm : xvMono w) (hlater : xvMono v → sint.Z v.2 + sint.Z a.s ≤ m)
    (hm : if xvMono w then m = sint.Z w.2 + sint.Z a.s else 2 ^ 62 ≤ m)
    (tt : Int) (ht0 : 0 ≤ tt) (ht : tt ≤ 946080000) (hs0 : 0 ≤ sint.Z a.s)
    (hstrip : xS3 → ¬ xvMono w →
      sint.Z a.mono - sint.Z a.s + addDurationSatZ 0 (ttlDurationZ tt) < 2 ^ 63 → xWall w) (c : Nat)
    (hnw : xS3 → sint.Z a.mono + sint.Z tw * 1000000000 ≤ m) :
    lessorRdInv (GF := GF) γl ∗ lessorTimeMuF γl M dc id ∗ xexpFrag γl id 1 v ∗ lsF go!"ttl" l ↦□ tw ∗
      leaseAnchor (some a) ∗ epochLb γl c ∗ ▷ ttlRec γl id (sint.Z tw) ⊢
      |={E}=> lessorTimeMuT γl M dc 1 ∗ xexpFrag γl id 1 w ∗
        ∃ (ε n : Nat) (x : XEntry), renewTok γl id ε n x ∗ ▷ (∃ k : Nat, lessorWv γl k [id] ε) ∗
          ⌜c ≤ ε ∧ x.t = sint.Z tw ∧
          (xS3 → ∀ τ0 : Rat, τ0 ≤ (a.τ : Rat) →
            τ0 + ((sint.Z tw * 1000000000 : Int) : Rat) / (1 + Clock.rho) ≤ x.E)⌝ := by
  iintro H
  imod (lessorTimeMuT_renew γl M dc id l tw v w a m E hE hMl hdc hS hv hw hwm hlater hm tt ht0 ht hs0 hstrip c hnw) $$ H
    with ⟨Hmu, Hx, %ε, %x, %h, #Hlb, #Hwv, %hx⟩
  ihave Hm := renewMint (GF := GF) γl id ε x h tw (a.mono, a.τ) m
    ⟨hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2.1⟩ hnw $$ Hlb
  icases Hm with ⟨#Htok, %hp⟩
  imodintro
  iframe Hmu Hx
  iexists ε, segIdx (h ++ [x]) ε, x
  iframe Htok
  isplitr
  · iexact Hwv
  ipureintro
  exact ⟨hx.2.2.2.2.2, hp⟩

/-- (#90 pg48, S8b) **`Renew`'s append over a kept record without a monotonic reading, with its mint**: under S3, a
frozen record `v` without a monotonic reading that `refreshKeepLater` kept (the refresh not `After` it) stays, and the
history gets a `.renew` entry anyway, at a deadline past the last entry's (unreachable, `≥ 2^62`, as the tie's no-mono
arm asks) by the TTL and the TTLs' difference: it grows over the last entry and keeps the floor (`renewKeep_ok`), and
promises every send time before the refresh's reading `a` (`renewMint`). The record, the expiry map and the epoch's
start are untouched; the append lifts the freeze. (#90 pg49) With the segment's live-set witness, under a later
(`xhist_firstW`). -/
theorem lessorTimeMuT_renewKeepMint (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (id : w64) (l : Loc) (tw : w64)
    (v : w64 × w64) (a : Clock.ClockAnchor) (E : CoPset) (hE : ↑lessorTimeN ⊆ E)
    (hMl : M.lookup id = some l) (hdc : dc ≠ chan.nil) (hS : xS3) (hv : ¬ xvMono v)
    (ht0 : 0 ≤ sint.Z tw) (c : Nat) :
    lessorRdInv (GF := GF) γl ∗ lessorTimeMuF γl M dc id ∗ xexpFrag γl id 1 v ∗ lsF go!"ttl" l ↦□ tw ∗
      leaseAnchor (some a) ∗ epochLb γl c ∗ ▷ ttlRec γl id (sint.Z tw) ⊢
      |={E}=> lessorTimeMuT γl M dc 1 ∗ xexpFrag γl id 1 v ∗
        ∃ (ε n : Nat) (x : XEntry), renewTok γl id ε n x ∗ ▷ (∃ k : Nat, lessorWv γl k [id] ε) ∗
          ⌜c ≤ ε ∧ x.t = sint.Z tw ∧
          (xS3 → ∀ τ0 : Rat, τ0 ≤ (a.τ : Rat) →
            τ0 + ((sint.Z tw * 1000000000 : Int) : Rat) / (1 + Clock.rho) ≤ x.E)⌝ := by
  iintro ⟨#Hri, Hmu, Hx, #Htw, #Han, #Hc, #Httl⟩
  icases (leaseAnchor_xAnchor (GF := GF) a) $$ Han with ⟨#Hax, #Hsa⟩
  ihave %Hmo := xAnchor_mono_lt (GF := GF) (a.mono, a.τ) $$ Hax
  iunfold lessorTimeMuF at Hmu
  icases Hmu with ⟨%γt, %ε, %X, %H, %s, %T, #Hp, Hep, HX, %HXM, Hxh, Hhs, %HXH, %HPF, HT, #Hs, Hpt, Hfz, Hes⟩
  icombine Hs Hsa gives %Es
  subst Es
  iunfold xexpFrag at Hx
  icases Hx with ⟨%γt', #Hp', Hx⟩
  ihave %E' := lessorPinT_agree γl γt γt' $$ [$Hp $Hp']
  subst E'
  iunfold epochLb at Hc
  icases Hc with ⟨%γt2, #Hp2, #Hclb⟩
  ihave %E2 := lessorPinT_agree γl γt γt2 $$ [$Hp $Hp2]
  subst E2
  ihave %Hcle := monoNatLbOwn_valid $$ Hep Hclb
  icombine HX Hx gives %Hl
  have hvF : v ≠ xvForever := HPF.1 hS hdc id v Hl
  obtain ⟨γh, hid⟩ := Option.isSome_iff_exists.mp (HXH id v Hl hvF)
  icases (BigSepM.bigSepM_delete
    (Φ := fun i x => xhistMu (GF := GF) γt.xh
      (xTieAt (sint.Z a.s) ε (dc ≠ chan.nil) ((T.lookup i).getD 0) (X.lookup i)) i x 1) hid).1 $$ Hhs
    with ⟨Hb, Hhs⟩
  iunfold xhistMu at Hb
  icases Hb with ⟨#He, %h1, Hm, %Htie⟩
  have Hty := Htie.1 v Hl hS
  iunfold epochEsMuW at Hes
  icases Hes with ⟨%Es0, Hes, %HEs0, %HW0, HeeM, #Hst⟩
  -- `y`: the history's last entry, of `ε`, unreachable (the tie's no-mono arm)
  obtain ⟨y, hy, hym, hyep⟩ : ∃ y, h1.getLast? = some y ∧ 2 ^ 62 ≤ y.m ∧ y.ep = ε := by
    rcases Hty with hF | ⟨-, y, hy, hym, hyep⟩ | ⟨hvm, -⟩
    · exact absurd hF hvF
    · exact ⟨y, hy, hym, hyep hdc⟩
    · exact absurd hvm hv
  obtain ⟨m, hm1, hm2, hm3⟩ : ∃ m : Int, y.m ≤ m ∧ y.m + (sint.Z tw - y.t) * 1000000000 ≤ m ∧
      y.m + sint.Z tw * 1000000000 ≤ m := by
    by_cases ht : 0 ≤ y.t
    · exact ⟨y.m + sint.Z tw * 1000000000, by omega, by omega, by omega⟩
    · exact ⟨y.m + (sint.Z tw - y.t) * 1000000000, by omega, by omega, by omega⟩
  have hyS : y ∈ segIn h1 ε := lastInEpoch_mem_segIn (by rw [← hyep]; exact lastInEpoch_of_getLast hy)
  imod (xhist_firstW γl γt H id γh h1 ε y hyS E hE hid) $$ [$Hri $Hp $Hxh $Hm] with ⟨Hxh, Hm, #Hwv⟩
  ihave #Httlx : ▷ ttlRec (GF := GF) γl id (renewEntry ε y (a.mono, a.τ) m (sint.Z tw)).t $$ []
  · iexact Httl
  imod (xhist_append_core γl γt H id γh h1 (renewEntry ε y (a.mono, a.τ) m (sint.Z tw)) E hE hid (some id)
      (Or.inr ⟨rfl, fun _ => ⟨y, hy, hyep⟩⟩) Es0 (fun h => by cases h)
      (fun _ => ⟨y, List.mem_of_getLast? hy, hyep⟩) (fun h => by cases h))
    $$ [$Hri $Hp $Hxh $Hm $Hfz $Hes $Httlx] with ⟨Hxh, Hm, #Hlb, Hfz, Hes⟩
  · isplitl []
    · iintro Hl
      icases (BigSepL.bigSepL_mem_acc (Φ := fun y => iprop(⌜entryOk y⌝ ∗ xAnchor (GF := GF) y.a ∗
          xPayload γl id y ∗ ttlRec γl id y.t)) (List.mem_of_getLast? hy)) $$ Hl with ⟨⟨%hyE, #Hya, #Hyp, #Hyt⟩, Hacc⟩
      ihave Hl := Hacc $$ []
      · isplitr
        · ipureintro; exact hyE
        isplitr
        · iexact Hya
        iframe Hyp Hyt
      isplitl [Hl]
      · iexact Hl
      isplitr
      · ihave Hk := xAnchor_keep (GF := GF) y.a (a.mono, a.τ) m $$ [$Hya $Hax]
        iexact Hk
      isplitr
      · rw [xPayload_renew γl id (renewEntry ε y (a.mono, a.τ) m (sint.Z tw)) rfl]
        iexists (a.mono, a.τ); iframe Hax; ipureintro
        -- the kept deadline is unreachable (`y.m ≥ 2^62`), past every reading of the boot under S3
        intro hS3; have h2 := (Hmo hS3).2; try simp only at h2
        show sint.Z a.mono + sint.Z tw * 1000000000 ≤ m; omega
      ipureintro
      have g := renewKeep_ok (a := (a.mono, a.τ)) (m := m) (t := sint.Z tw) hy hyep hyE hm1 hm2
      exact ⟨g.1, fun _ _ => g.2.1, fun τs _ D _ => g.2.2 τs D⟩
    iintro %hf
    cases hf
  ihave Hes : epochEsMuW (GF := GF) γt 1 ε (xWallOk X) (xS3 ∧ γt.nx = false ∧ dc ≠ chan.nil) $$ [Hes HeeM]
  · iunfold epochEsMuW; iexists Es0; iframe Hes HeeM Hst; ipureintro
    exact ⟨HEs0, HW0⟩
  ihave #Hlb' : xhistLb (GF := GF) γl id (h1 ++ [renewEntry ε y (a.mono, a.τ) m (sint.Z tw)]) $$ []
  · iunfold xhistLb; iexists γt, γh; iframe Hp He Hlb
  ihave Hmint := renewMint (GF := GF) γl id ε (renewEntry ε y (a.mono, a.τ) m (sint.Z tw)) h1 tw
    (a.mono, a.τ) m ⟨rfl, rfl, rfl, rfl, keepAnchor_ge_new _ _ _⟩
    (fun hS' => by have := (Hmo hS').2; simp only at this ⊢; omega) $$ Hlb'
  icases Hmint with ⟨#Htok, %hp⟩
  imodintro
  isplitl [Hep HX Hxh Hhs Hm HT Hpt Hfz Hes]
  · iunfold lessorTimeMuT; iunfold lessorTimeMuX; iexists γt, ε, X, H, a.s, T
    iframe Hp Hep HX Hxh HT Hs Hpt Hfz Hes
    isplitr
    · ipureintro; exact HXM
    isplitl [Hhs Hm]
    · iapply (BigSepM.bigSepM_delete
        (Φ := fun i x => xhistMu (GF := GF) γt.xh
          (xTieAt (sint.Z a.s) ε (dc ≠ chan.nil) ((T.lookup i).getD 0) (X.lookup i)) i x 1) hid).2
      iframe Hhs
      iunfold xhistMu
      iframe He
      iexists h1 ++ [renewEntry ε y (a.mono, a.τ) m (sint.Z tw)]
      isplitl [Hm]
      · iexact Hm
      ipureintro
      refine ⟨fun v' hv' _ => ?_, epochBelow_snoc Htie.2 rfl⟩
      rw [Hl] at hv'
      cases hv'
      exact Or.inr (Or.inl ⟨hv, renewEntry ε y (a.mono, a.τ) m (sint.Z tw), by simp,
        show (2 : Int) ^ 62 ≤ m by omega, fun _ => rfl⟩)
    ipureintro
    exact ⟨HXH, fun hS' hdc' k v' hkv _ => HPF.1 hS' hdc' k v' hkv, HPF.2⟩
  isplitl [Hx]
  · iunfold xexpFrag; iexists γt; iframe Hp Hx
  iexists ε, segIdx (h1 ++ [renewEntry ε y (a.mono, a.τ) m (sint.Z tw)]) ε,
    renewEntry ε y (a.mono, a.τ) m (sint.Z tw)
  iframe Htok
  isplitr
  · iexact Hwv
  ipureintro
  exact ⟨Hcle.2, hp⟩

end iris

/-! ### `Promote`'s epoch start, recorded by its first loop (#90 r18) -/

section promoteEnd
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]

/-- (#90 r22, ruling (A) of 7541024087) **The epoch `ε`'s start is recorded** at `(τs, ms, D)` (persistent): the time
invariant's `Es` has it, so every history's segment of `ε` grows (`epochMonoS`) and, if promoted, is floored at it
(`epochFloor`). `epochStart` is this with the start's reading (`epochStart_rec`, `epochRec_start`); a `Promote` over
an empty map, which reads no clock, records it with none (r21 (2a)): its floor is vacuous (no `.promote` entry of
`ε`), its growth is what the client guarantee reads. -/
def epochRec (γl : GName) (ε : Nat) (τs : Rat) (ms D : Int) : IProp GF :=
  iprop(∃ γt : LessorTimeNames, lessorPinT γl γt ∗ ε ↪[γt.es]□ (τs, ms, D))

instance epochRec_persistent (γl : GName) (ε : Nat) (τs : Rat) (ms D : Int) :
    Persistent (epochRec (GF := GF) γl ε τs ms D) := by
  unfold epochRec; infer_instance

theorem epochStart_rec (γl : GName) (ε : Nat) (τs : Rat) (ms D : Int) :
    epochStart (GF := GF) γl ε τs ms D ⊢ epochRec γl ε τs ms D := by
  unfold epochStart epochRec
  iintro ⟨%γt, #Hp, #He, -⟩
  iexists γt; iframe Hp He

/-- (#90 pg101, S9's close; the revoke path's `D`) **An epoch's recorded start and a record of it agree** (the
starts' map `es` holds one element per epoch). -/
theorem epochStart_rec_agree (γl : GName) (ε : Nat) (τs : Rat) (ms D : Int) (τs' : Rat) (ms' D' : Int) :
    epochStart (GF := GF) γl ε τs ms D ∗ epochRec γl ε τs' ms' D' ⊢ ⌜τs = τs' ∧ ms = ms' ∧ D = D'⌝ := by
  unfold epochStart epochRec
  iintro ⟨⟨%γt, #Hp, #He, -⟩, ⟨%γt', #Hp', #He'⟩⟩
  ihave %Eγ := lessorPinT_agree γl γt γt' $$ [$Hp $Hp']
  subst Eγ
  ihave %Hv := ghostMapElem_agree ε γt.es DFrac.discard DFrac.discard _ _ $$ He He'
  ipureintro
  simp only [Prod.mk.injEq] at Hv
  exact Hv

theorem epochRec_start (γl : GName) (ε : Nat) (τs : Rat) (ms D : Int) (a : w64 × Nat)
    (ha : (a.2 : Rat) = τs ∧ sint.Z a.1 = ms) :
    epochRec (GF := GF) γl ε τs ms D ∗ xAnchor a ⊢ epochStart γl ε τs ms D := by
  unfold epochStart epochRec
  iintro ⟨⟨%γt, #Hp, #He⟩, #Ha⟩
  iexists γt; iframe Hp He
  iexists a; iframe Ha; ipureintro; exact ha

/-- (#90 pg86, W4; coordinator-E #84 7616100597, ledger pg86) **A recorded start carries the creator's start pin's
fact** (`lessorTimeInv`'s last conjunct), after a step. -/
theorem epochRec_ws (γl : GName) (ε : Nat) (τs : Rat) (ms D : Int) (E : CoPset) (hE : ↑lessorTimeN ⊆ E) :
    lessorRdInv (GF := GF) γl ∗ epochRec γl ε τs ms D ⊢ |={E}=> ▷ lessorWs γl ε := by
  unfold lessorRdInv epochRec
  iintro ⟨⟨%γr, #HpR, -, -, #Hti⟩, ⟨%γt, #Hp, #HS⟩⟩
  ihave %Eγ := lessorPinR_T γl γr γt $$ [$HpR $Hp]
  subst Eγ
  iinv Hti with Hb Hclose
  all_goals (try exact hE)
  iunfold lessorTimeInv at Hb
  icases Hb with ⟨%H, %Sl, %Ee, %Es, %f, >Hxh, >Hsl, >Hee, >Hes, >Hfz, Hbs, >%HSlH, Hsls, Hwss⟩
  ihave %HSE := ghost_map_lookup $$ Hes HS
  ihave Hwss := (BigSepM.bigSepM_later (PROP := IProp GF)).1 $$ Hwss
  icases (BigSepM.bigSepM_lookup_acc HSE).1 $$ Hwss with ⟨#Hw1, Hwacc⟩
  ihave Hwss := Hwacc $$ []
  · iexact Hw1
  ihave Hwss := (BigSepM.bigSepM_later (PROP := IProp GF)).2 $$ Hwss
  imod Hclose $$ [Hxh Hsl Hee Hes Hfz Hbs Hsls Hwss] with -
  · inext
    iunfold lessorTimeInv
    iexists H, Sl, Ee, Es, f
    iframe Hxh Hsl Hee Hes Hfz Hbs Hsls Hwss
    ipureintro; exact HSlH
  imodintro
  iexact Hw1

/-- (#90 pg86, W4) `epochRec_ws` from the start's reading (`epochStart_rec`). -/
theorem epochStart_ws (γl : GName) (ε : Nat) (τs : Rat) (ms D : Int) (E : CoPset) (hE : ↑lessorTimeN ⊆ E) :
    lessorRdInv (GF := GF) γl ∗ epochStart γl ε τs ms D ⊢ |={E}=> ▷ lessorWs γl ε := by
  iintro ⟨#Hri, #Hst⟩
  ihave #Hrec := epochStart_rec γl ε τs ms D $$ Hst
  iapply (epochRec_ws γl ε τs ms D E hE)
  iframe Hri Hrec

/-- (#90 r28) The start's element, read off `le.mu`'s share of the starts (persistent). -/
theorem epochEsMuW_started (γt : LessorTimeNames) (q : Qp) (ε : Nat) (P R : Prop) :
    epochEsMuW (GF := GF) γt q ε P R ⊢ epochEsMuW γt q ε P R ∗ epochStartedIf γt ε R := by
  unfold epochEsMuW
  iintro ⟨%Es, Ha, %HEs, %HP, He, #Hst⟩
  isplitl [Ha He]
  · iexists Es; iframe Ha He Hst; ipureintro; exact ⟨HEs, HP⟩
  iexact Hst

/-- (#90 r28) A seal minted at the lease `id`'s key keeps its history's `sealOk`: the new seal is its last entry of
`ε`, at the current segment. -/
theorem sealOk_insert_self {Sl : GMap (w64 × Nat × Nat) XEntry} {id : w64} {ε : Nat} {h : List XEntry} {y : XEntry}
    (hs : sealOk (fun e n => Sl.lookup (id, e, n)) h) (hl : lastInEpoch h ε = some y)
    (hb : ∀ z ∈ segAt h ε (segIdx h ε), z.E ≤ y.E) :
    sealOk (fun e n => (Sl.insert (id, ε, segIdx h ε) y).lookup (id, e, n)) h := by
  intro e n x hx
  simp only at hx
  by_cases hk : (id, ε, segIdx h ε) = (id, e, n)
  · simp only [Prod.mk.injEq, true_and] at hk
    obtain ⟨rfl, rfl⟩ := hk
    simp [GMap.lookup_insert] at hx
    subst hx
    exact ⟨Nat.le_refl _, fun _ => hl, hb⟩
  · rw [GMap.lookup_insert_ne _ _ hk] at hx
    exact hs e n x hx

/-- (#90 r28) A seal at the lease `id`'s key leaves another lease's seals as they were. -/
theorem seal_insert_other {Sl : GMap (w64 × Nat × Nat) XEntry} {id i : w64} {ε m : Nat} {y : XEntry} (hne : id ≠ i) :
    (fun e n => (Sl.insert (id, ε, m) y).lookup (i, e, n)) = (fun e n => Sl.lookup (i, e, n)) := by
  funext e n
  exact GMap.lookup_insert_ne _ _ (fun h => hne (congrArg Prod.fst h))

/-- (#90 r29) **What a seal's history says of its segment**, at a started epoch: the seal bounds the segment (what
the invariant's `sealOk` keeps), the segment's first entry is a `.grant` or the epoch's first, a `.promote`
(`epochFirstOk`), and a promoted segment's seal is at least the floor (L1). -/
theorem seal_facts {h : List XEntry} {ε : Nat} {y : XEntry} {Es : GMap Nat (Rat × Int × Int)} {τs : Rat} {ms D : Int}
    (hok : epochMonoS Es h ∧ (∀ (ε : Nat) (τs : Rat) (ms D : Int), Es.lookup ε = some (τs, ms, D) →
      epochFloor h ε τs D) ∧ epochFirstOk h)
    (hE : Es.lookup ε = some (τs, ms, D)) (hl : lastInEpoch h ε = some y) :
    (∀ z ∈ segAt h ε (segIdx h ε), z.E ≤ y.E) ∧ ∃ x0, segFirst h ε = some x0 ∧
      (x0.kind = .grant ∨ (x0.kind = .promote ∧ firstInEpoch h ε = some x0)) ∧ (promotedIn h ε → floorOk τs D y) := by
  refine ⟨fun z hz => ?_, ?_⟩
  · rw [segAt_cur] at hz
    exact pw_le_last (hok.1 ε _ hE) hz (by rw [segIn_getLast]; exact hl)
  · have hm := lastInEpoch_mem_segIn hl
    cases hs : segIn h ε with
    | nil => rw [hs] at hm; cases hm
    | cons x0 t =>
      have hf : segFirst h ε = some x0 := by simp [segFirst, hs]
      exact ⟨x0, hf, segFirst_kind hok.2.2 hf, fun hp => epochFloor_last (hok.2.1 ε τs ms D hE) hp hl⟩

/-- (#90 r28) **`Expired`'s seal mint** (§2.1's post; note r27 (2)): under `RLock`, with a reader's share `q` of
`le.mu`'s time ghost (the freeze at `none`: no `Renew` holds the lease frozen), the lease `id`'s record `v` with a
monotonic reading, under S3, and what `Lease.expired`'s true arm gives (the clock past `v`'s monotonic value `v.2 +
s`, `leasesNoExpiry` false, the value below `2^62`): the tie's third arm makes the lessor primary and the history's
last entry `y` the last of the current epoch `ε`, at `v.2 + s`; its segment is sealed at `y` (minted now, or already:
r28 gap (a), the invariant keeps each seal's element), and the epoch is started (r28 gap (b): under S3, while primary,
`epochStartedIf`), which the r26 conjunct asks of a seal of a `.promote` entry. The caller's `epochLb γl c` gives
`c ≤ ε`. -/
theorem lessorTimeMuT_seal (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (q qv : Qp) (id : w64) (v : w64 × w64)
    (s0 : w64) (c : Nat) (E : CoPset) (hE : ↑lessorTimeN ⊆ E) (hS : xS3) (hv : xvMono v)
    (h62 : sint.Z v.2 + sint.Z s0 < 2 ^ 62) :
    lessorRdInv (GF := GF) γl ∗ lessorTimeMuT γl M dc q ∗ xexpFrag γl id qv v ∗ epochLb γl c ∗
        globalAddr _root_.Perennial.time.startNano ↦□ s0 ∗ xClockPast (sint.Z v.2 + sint.Z s0) ∗ lessorNx γl false ⊢
      |={E}=> lessorTimeMuT γl M dc q ∗ xexpFrag γl id qv v ∗
        ∃ (ε : Nat) (x : XEntry) (h : List XEntry), ⌜c ≤ ε⌝ ∗ sealed γl id ε (segIdx h ε) x ∗ xhistLb γl id h ∗
          ⌜lastInEpoch h ε = some x ∧ x.m = sint.Z v.2 + sint.Z s0⌝ ∗
          ∃ (τs : Rat) (ms D : Int) (x0 : XEntry), epochRec γl ε τs ms D ∗
            ⌜segFirst h ε = some x0 ∧ (x0.kind = .grant ∨ (x0.kind = .promote ∧ firstInEpoch h ε = some x0)) ∧
              (promotedIn h ε → floorOk τs D x)⌝ := by
  iintro ⟨#Hri, Hmu, Hx, #Hc, #Hs0, #Hcp, #Hnx⟩
  iunfold lessorTimeMuT at Hmu
  iunfold lessorTimeMuX at Hmu
  icases Hmu with ⟨%γt, %ε, %X, %H, %s, %T, #Hp, Hep, HX, %HXM, Hxh, Hhs, %HXH, %HPF, HT, #Hs, Hpt, Hfz, Hes⟩
  ihave %hnx := lessorNx_pinT γl γt false $$ [$Hp $Hnx]
  icombine Hs Hs0 gives %E5
  iunfold xexpFrag at Hx
  icases Hx with ⟨%γt', #Hp', Hx⟩
  ihave %E' := lessorPinT_agree γl γt γt' $$ [$Hp $Hp']
  subst E'
  icombine HX Hx gives %Hl
  iunfold epochLb at Hc
  icases Hc with ⟨%γt2, #Hp2, #Hclb⟩
  ihave %E2 := lessorPinT_agree γl γt γt2 $$ [$Hp $Hp2]
  subst E2
  ihave %Hcle := monoNatLbOwn_valid $$ Hep Hclb
  have hvF : v ≠ xvForever := fun e => xvMono_forever (e ▸ hv)
  obtain ⟨γh, hid⟩ := Option.isSome_iff_exists.mp (HXH id v Hl hvF)
  icases (BigSepM.bigSepM_lookup_acc
    (Φ := fun i x => xhistMu (GF := GF) γt.xh
      (xTieAt (sint.Z s) ε (dc ≠ chan.nil) ((T.lookup i).getD 0) (X.lookup i)) i x q) hid).1 $$ Hhs
    with ⟨Hb, Hacc⟩
  iunfold xhistMu at Hb
  icases Hb with ⟨#He, %h1, Hm, %Htie⟩
  rcases Htie.1 v Hl hS with hF | ⟨hnm, -⟩ | ⟨-, hdc, y, hy, hyε, hym, -⟩
  · exact absurd hF hvF
  · exact absurd hv hnm
  have hym0 : y.m = sint.Z v.2 + sint.Z s0 := by rw [hym, E5]
  have hlast : lastInEpoch h1 ε = some y := by rw [← hyε]; exact lastInEpoch_of_getLast hy
  -- the epoch is started (under S3, while primary)
  icases epochEsMuW_started (GF := GF) γt q ε (xWallOk X) (xS3 ∧ γt.nx = false ∧ dc ≠ chan.nil) $$ Hes with ⟨Hes, #Hst⟩
  iunfold epochStartedIf at Hst
  icases Hst with (%Hn | ⟨%S, #HS⟩)
  · exfalso; exact Hn ⟨hS, hnx, hdc⟩
  obtain ⟨τs, ms, D⟩ := S
  -- the time invariant
  iunfold lessorRdInv at Hri
  icases Hri with ⟨%γr, #HpR, -, -, #Hti⟩
  ihave %Eγ := lessorPinR_T γl γr γt $$ [$HpR $Hp]
  subst Eγ
  iinv Hti with Hb Hclose
  all_goals (try exact hE)
  iunfold lessorTimeInv at Hb
  icases Hb with ⟨%H', %Sl, %Ee, %Es, %f, >Hxh', >Hsl, >Hee, >HesI, >Hfz', Hbs, >%HSlH, Hsls, Hwss⟩
  icases ghostMapAuth_agree_k (lrnTime γr).xh q.half (1 : Qp).half H H' $$ [$Hxh $Hxh'] with
    ⟨%EH, Hxh, Hxh'⟩
  subst EH
  ihave %Ef := dghostVar_agree (GF := GF) (lrnTime γr).fz (none : Option w64) _ f _ $$ Hfz Hfz'
  subst Ef
  ihave %HSE := ghost_map_lookup $$ HesI HS
  ihave Hbs := (BigSepM.bigSepM_later (PROP := IProp GF)).1 $$ Hbs
  icases (BigSepM.bigSepM_delete hid).1 $$ Hbs with ⟨Hb, Hbs⟩
  icases Hb with ⟨%h, >Hi, Hok, >%Hslf⟩
  ihave %Eh := monoListAuthOwn_agree γh _ _ h1 h $$ Hm Hi
  obtain ⟨-, rfl⟩ := Eh
  ihave Hm2 := persistent_entails_left (monoListLbOwn_get (GF := GF) γh _ h1) $$ Hm
  icases Hm2 with ⟨Hm, #Hlb⟩
  iunfold xhistOk at Hok
  icases Hok with ⟨>%Hok1, Hl, Hsa⟩
  obtain ⟨hbd, x0, hx0, hx0k, hfl⟩ := seal_facts ⟨Hok1.1, Hok1.2.1, Hok1.2.2.1⟩ HSE hlast
  ihave Hok : ▷ xhistOk γl id h1 Es $$ [Hl Hsa]
  · inext; iunfold xhistOk; iframe Hl Hsa; ipureintro; exact Hok1
  cases Hsk : Sl.lookup (id, ε, segIdx h1 ε) with
  | some sx =>
    -- already sealed: the seal is the last entry `y`; the invariant keeps its element (r28 gap (a))
    have hsx : lastInEpoch h1 ε = some sx := (Hslf.1 ε _ sx Hsk).2.1 rfl
    rw [hlast] at hsx
    cases hsx
    ihave Hsls := (BigSepM.bigSepM_later (PROP := IProp GF)).1 $$ Hsls
    icases (BigSepM.bigSepM_lookup_acc Hsk).1 $$ Hsls with ⟨#Hs1, Hsacc⟩
    ihave Hsls := Hsacc $$ []
    · iexact Hs1
    icases Hs1 with ⟨>#Hel, -⟩
    imod Hclose $$ [Hxh' Hsl Hee HesI Hfz' Hbs Hsls Hwss Hi Hok] with -
    · inext
      iunfold lessorTimeInv
      iexists H, Sl, Ee, Es, none
      iframe Hxh' Hsl Hee HesI Hfz' Hsls Hwss
      isplitl [Hbs Hi Hok]
      · iapply (BigSepM.bigSepM_delete (Φ := fun i γ => iprop(∃ h : List XEntry,
          monoListAuthOwn (GF := GF) γ (1 : Qp).half h ∗ xhistOk γl i h Es ∗
          ⌜sealOk (fun ε n => Sl.lookup (i, ε, n)) h ∧ fzOk none i h (fun ε n => Sl.lookup (i, ε, n))⌝)) hid).2
        iframe Hbs
        iexists h1
        iframe Hi Hok
        ipureintro; exact Hslf
      ipureintro; exact HSlH
    ihave Hhs := Hacc $$ [Hm]
    · iunfold xhistMu; iframe He; iexists h1; iframe Hm; ipureintro; exact Htie
    imodintro
    isplitl [Hep HX Hxh Hhs HT Hpt Hfz Hes]
    · iunfold lessorTimeMuT
      iunfold lessorTimeMuX
      iexists (lrnTime γr), ε, X, H, s, T
      iframe Hp Hep HX Hxh Hhs HT Hs Hpt Hfz Hes
      ipureintro; exact ⟨HXM, HXH, HPF⟩
    isplitl [Hx]
    · iunfold xexpFrag; iexists (lrnTime γr); iframe Hp Hx
    iexists ε, y, h1
    isplitr
    · ipureintro; exact Hcle.2
    isplitr
    · iunfold sealed; iexists (lrnTime γr); iframe Hp Hel
    isplitr
    · iunfold xhistLb; iexists (lrnTime γr), γh; iframe Hp He Hlb
    isplitr
    · ipureintro; exact ⟨hlast, hym0⟩
    iexists τs, ms, D, x0
    isplitl
    · iunfold epochRec; iexists (lrnTime γr); iframe Hp HS
    ipureintro; exact ⟨hx0, hx0k, hfl⟩
  | none =>
    -- mint the seal
    imod (ghost_map_insert_persist (GF := GF) (γ := (lrnTime γr).sl) (id, ε, segIdx h1 ε) y Hsk) $$ Hsl
      with ⟨Hsl, #Hel⟩
    imod Hclose $$ [Hxh' Hsl Hee HesI Hfz' Hbs Hsls Hwss Hi Hok] with -
    · inext
      ihave Hbs := xhistInvs_mono_del (GF := GF) γl Es H id
        (fun i h => sealOk (fun e n => Sl.lookup (i, e, n)) h ∧ fzOk none i h (fun e n => Sl.lookup (i, e, n)))
        (fun i h => sealOk (fun e n => (Sl.insert (id, ε, segIdx h1 ε) y).lookup (i, e, n)) h ∧
          fzOk none i h (fun e n => (Sl.insert (id, ε, segIdx h1 ε) y).lookup (i, e, n)))
        (fun i l hne hp => by rw [seal_insert_other hne]; exact hp) $$ Hbs
      iunfold lessorTimeInv
      iexists H, Sl.insert (id, ε, segIdx h1 ε) y, Ee, Es, none
      iframe Hxh' Hsl Hee HesI Hfz'
      isplitl [Hbs Hi Hok]
      · iapply (BigSepM.bigSepM_delete (Φ := fun i γ => iprop(∃ h : List XEntry,
          monoListAuthOwn (GF := GF) γ (1 : Qp).half h ∗ xhistOk γl i h Es ∗
          ⌜sealOk (fun e n => (Sl.insert (id, ε, segIdx h1 ε) y).lookup (i, e, n)) h ∧
            fzOk none i h (fun e n => (Sl.insert (id, ε, segIdx h1 ε) y).lookup (i, e, n))⌝)) hid).2
        iframe Hbs
        iexists h1
        iframe Hi Hok
        ipureintro
        exact ⟨sealOk_insert_self Hslf.1 hlast hbd, fzOk_none _ _ _⟩
      isplitr
      · ipureintro
        intro k x hk
        by_cases hkk : (id, ε, segIdx h1 ε) = k
        · subst hkk
          simp [GMap.lookup_insert] at hk
          subst hk
          exact ⟨by simp [hid], fun _ => by simp [HSE]⟩
        · rw [GMap.lookup_insert_ne _ _ hkk] at hk
          exact HSlH k x hk
      isplitr [Hwss]
      · iapply (BigSepM.bigSepM_insert (M := GMap (w64 × Nat × Nat))
          (Φ := fun (k : w64 × Nat × Nat) (x : XEntry) => iprop((k ↪[(lrnTime γr).sl]□ x : IProp GF) ∗
            xClockPast x.m ∗ ⌜(lrnTime γr).nx = false ∧ x.m < 2 ^ 62⌝)) Hsk).2
        iframe Hsls Hel
        rw [hym0]
        iframe Hcp
        ipureintro; exact ⟨hnx, h62⟩
      iexact Hwss
    ihave Hhs := Hacc $$ [Hm]
    · iunfold xhistMu; iframe He; iexists h1; iframe Hm; ipureintro; exact Htie
    imodintro
    isplitl [Hep HX Hxh Hhs HT Hpt Hfz Hes]
    · iunfold lessorTimeMuT
      iunfold lessorTimeMuX
      iexists (lrnTime γr), ε, X, H, s, T
      iframe Hp Hep HX Hxh Hhs HT Hs Hpt Hfz Hes
      ipureintro; exact ⟨HXM, HXH, HPF⟩
    isplitl [Hx]
    · iunfold xexpFrag; iexists (lrnTime γr); iframe Hp Hx
    iexists ε, y, h1
    isplitr
    · ipureintro; exact Hcle.2
    isplitr
    · iunfold sealed; iexists (lrnTime γr); iframe Hp Hel
    isplitr
    · iunfold xhistLb; iexists (lrnTime γr), γh; iframe Hp He Hlb
    isplitr
    · ipureintro; exact ⟨hlast, hym0⟩
    iexists τs, ms, D, x0
    isplitl
    · iunfold epochRec; iexists (lrnTime γr); iframe Hp HS
    ipureintro; exact ⟨hx0, hx0k, hfl⟩

/-- (#90 r29) **A refresh token of a sealed segment is at most the seal** (the server's close, `closeOkK_of_seal`'s
`hseg`, note r28-srv (3)): the time invariant's `sealOk` bounds every entry of the seal's segment (`segAt`), an old
segment's too (one a re-grant of the id in the epoch has left), and the token's entry is in its segment of a lower
bound of the history, so of the history's. -/
theorem renewTok_le_seal (γl : GName) (id : w64) (ε n : Nat) (xs x : XEntry) (E : CoPset) (hE : ↑lessorTimeN ⊆ E) :
    lessorRdInv (GF := GF) γl ∗ sealed γl id ε n xs ∗ renewTok γl id ε n x ⊢ |={E}=> ⌜x.E ≤ xs.E⌝ := by
  unfold lessorRdInv sealed renewTok xhistLb
  iintro ⟨⟨%γr, #HpR, -, -, #Hti⟩, ⟨%γt, #Hp, #Hel⟩, ⟨%h, ⟨%γt', %γh, #Hp', #He, #Hlb⟩, %hx⟩⟩
  ihave %Eγ := lessorPinR_T γl γr γt $$ [$HpR $Hp]
  subst Eγ
  ihave %Eγ' := lessorPinR_T γl γr γt' $$ [$HpR $Hp']
  subst Eγ'
  iinv Hti with Hb Hclose
  all_goals (try exact hE)
  iunfold lessorTimeInv at Hb
  icases Hb with ⟨%H, %Sl, %Ee, %Es, %f, >Hxh, >Hsl, >Hee, >Hes, >Hfz, Hbs, >%HSlH, Hsls, Hwss⟩
  ihave %HS := ghost_map_lookup $$ Hsl Hel
  ihave %HH := ghost_map_lookup $$ Hxh He
  ihave Hbs := (BigSepM.bigSepM_later (PROP := IProp GF)).1 $$ Hbs
  icases (BigSepM.bigSepM_lookup_acc HH).1 $$ Hbs with ⟨Hb, Hacc⟩
  icases Hb with ⟨%hc, >Hi, Hok, >%Hslf⟩
  ihave %Hpre := mono_list_auth_lb_valid γh _ hc h $$ Hi Hlb
  have hle : x.E ≤ xs.E := (Hslf.1 ε n xs HS).2.2 x (segAt_mem_prefix Hpre.2 hx.1)
  ihave Hbs := Hacc $$ [Hi Hok]
  · inext; iexists hc; iframe Hi Hok; ipureintro; exact Hslf
  imod Hclose $$ [Hxh Hsl Hee Hes Hfz Hbs Hsls Hwss] with -
  · inext
    iunfold lessorTimeInv
    iexists H, Sl, Ee, Es, f
    iframe Hxh Hsl Hee Hes Hfz Hbs Hsls Hwss
    ipureintro; exact HSlH
  imodintro
  ipureintro; exact hle

/-- (#90 pg95, ledger pg93 (c′), ruled by E #84 7619233366) **Two grant tokens of one lease are one entry**: a
lease's history holds at most one `.grant` entry (`xhistOk`'s count, kept by `Grant`'s "no grant yet",
`lessorTimeMuNG`), and both tokens' histories are prefixes of it (`grant_tokens_eq`), at any mode of the lessor. -/
theorem renewTok_grant_once (γl : GName) (id : w64) (ε ε' n n' : Nat) (x x' : XEntry) (E : CoPset)
    (hE : ↑lessorTimeN ⊆ E) :
    lessorRdInv (GF := GF) γl ∗ renewTok γl id ε n x ∗ renewTok γl id ε' n' x' ∗
      ⌜x.kind = .grant ∧ x'.kind = .grant⌝ ⊢ |={E}=> ⌜ε = ε' ∧ n = n' ∧ x = x'⌝ := by
  unfold lessorRdInv renewTok xhistLb
  iintro ⟨⟨%γr, #HpR, -, -, #Hti⟩, ⟨%h, ⟨%γt, %γh, #Hp, #He, #Hlb⟩, %hx⟩,
    ⟨%h', ⟨%γt', %γh', #Hp', #He', #Hlb'⟩, %hx'⟩, %hk⟩
  ihave %Eγ := lessorPinR_T γl γr γt $$ [$HpR $Hp]
  subst Eγ
  ihave %Eγ' := lessorPinR_T γl γr γt' $$ [$HpR $Hp']
  subst Eγ'
  iinv Hti with Hb Hclose
  all_goals (try exact hE)
  iunfold lessorTimeInv at Hb
  icases Hb with ⟨%H, %Sl, %Ee, %Es, %f, >Hxh, >Hsl, >Hee, >Hes, >Hfz, Hbs, >%HSlH, Hsls, Hwss⟩
  ihave %HH := ghost_map_lookup $$ Hxh He
  ihave %HH' := ghost_map_lookup $$ Hxh He'
  obtain rfl : γh = γh' := Option.some.inj (HH.symm.trans HH')
  ihave Hbs := (BigSepM.bigSepM_later (PROP := IProp GF)).1 $$ Hbs
  icases (BigSepM.bigSepM_lookup_acc HH).1 $$ Hbs with ⟨Hb, Hacc⟩
  icases Hb with ⟨%hc, >Hi, Hok, >%Hslf⟩
  ihave %Hpre := mono_list_auth_lb_valid γh _ hc h $$ Hi Hlb
  ihave %Hpre' := mono_list_auth_lb_valid γh _ hc h' $$ Hi Hlb'
  iunfold xhistOk at Hok
  icases Hok with ⟨>%Hpure, Hl, Hsa⟩
  have heq := grant_tokens_eq Hpure.2.2.2.1 Hpre.2 Hpre'.2 hx.1 hx.2.1 hx'.1 hx'.2.1 hk.1 hk.2
  ihave Hbs := Hacc $$ [Hi Hl Hsa]
  · inext
    iexists hc
    iframe Hi
    isplitl [Hl Hsa]
    · iunfold xhistOk
      isplitr
      · ipureintro; exact Hpure
      iframe Hl Hsa
    ipureintro; exact Hslf
  imod Hclose $$ [Hxh Hsl Hee Hes Hfz Hbs Hsls Hwss] with -
  · inext
    iunfold lessorTimeInv
    iexists H, Sl, Ee, Es, f
    iframe Hxh Hsl Hee Hes Hfz Hbs Hsls Hwss
    ipureintro; exact HSlH
  imodintro
  ipureintro; exact heq

/-- (#90 r22) **What `Promote` gives a history for its epoch `ε`'s start**, if the class `C` is decided true at its
end: its segment of `ε` grows and is floored at `(τs, D)`. (A history whose segment of `ε` is a single `.promote`
entry grows trivially; its floor is r18's per-refresh fact.) -/
def promoteFacts (ε : Nat) (C : Prop) (τs : Rat) (D : Int) (h : List XEntry) : Prop :=
  C → (segIn h ε).Pairwise (fun x y => x.E ≤ y.E) ∧ epochFloor h ε τs D

/-- (#90 r23) **`le.mu`'s whole share of the starts and primacy elements during `Promote`'s appends** (the new epoch
`ε`): no start of `ε` yet (`Es` below `ε`), its primacy element minted (`Ee` below `ε + 1`). -/
def epochEsMuP (γt : LessorTimeNames) (ε : Nat) (P : Prop) : IProp GF :=
  iprop(∃ Es : GMap Nat (Rat × Int × Int), ghostMapAuth γt.es (1 : Qp).half Es ∗
    ⌜∀ (k : Nat) (S : Rat × Int × Int), Es.lookup k = some S → k < ε⌝ ∗ ⌜P⌝ ∗ epochEeMu γt 1 (ε + 1))

theorem epochEsMuP_mono (γt : LessorTimeNames) (ε : Nat) (P P' : Prop) (h : P → P') :
    epochEsMuP (GF := GF) γt ε P ⊢ epochEsMuP γt ε P' := by
  unfold epochEsMuP
  iintro ⟨%Es, Ha, %HEs, %HP, He⟩
  iexists Es; iframe Ha He; ipureintro; exact ⟨HEs, h HP⟩

/-- (#90 r22, ruling (A)) **`le.mu`'s whole time share at `Promote`'s end, before the class is decided**: as
`lessorTimeMuT … 1` at the new epoch `ε` and the new `demotec` `dc`, every lease's `.promote` entry appended (the
ties at `ε`), with no start of `ε` recorded yet (`epochEsMu … ε`), and every history's `promoteFacts` at the class
`C` and the candidate start `(τs, D)`. `lessorTimeMuP_finish` decides `C`. -/
def lessorTimeMuP (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (ε : Nat) (C : Prop) (τs : Rat) (D : Int) :
    IProp GF :=
  iprop(∃ (γt : LessorTimeNames) (X : GMap w64 (w64 × w64)) (H : GMap w64 GName) (s : w64)
      (T : GMap w64 Int),
    lessorPinT γl γt ∗
    monoNatAuthOwn γt.ep (1 : Qp).half ε ∗ ghostMapAuth γt.xe 1 X ∗
    ⌜∀ id : w64, (X.lookup id).isSome = (M.lookup id).isSome⌝ ∗
    ghostMapAuth γt.xh (1 : Qp).half H ∗
    ([∗map] id ↦ γh ∈ H, xhistMu γt.xh
      (fun h => xTieAt (sint.Z s) ε (dc ≠ chan.nil) ((T.lookup id).getD 0) (X.lookup id) h ∧
        promoteFacts ε C τs D h) id γh 1) ∗
    ⌜∀ (id : w64) (v : w64 × w64), X.lookup id = some v → v ≠ xvForever → (H.lookup id).isSome⌝ ∗
    ⌜(xS3 → dc ≠ chan.nil → ∀ (id : w64) (v : w64 × w64), X.lookup id = some v → v ≠ xvForever) ∧
      xTtlCap dc M T ∧ xMonoCap γt.cap (dc ≠ chan.nil) (fun _ => False) X⌝ ∗
    xTtlTie M T ∗
    globalAddr _root_.Perennial.time.startNano ↦□ s ∗ primTie γt ε dc 1 ∗
    dghostVar γt.fz (DFrac.own (1 : Qp).half) (none : Option w64) ∗ epochEsMuP γt ε (C → xWallOk X))

/-- (#90 r22, ruling (A) of 7541024087) **`Promote`'s end decides the class**: classically on `C` (the caller's:
`xClass` and every refresh kept its monotonic reading), the epoch `ε`'s start `(τs, ms, D)` is recorded in the time
invariant (`epochRec`), or nothing is; either way `le.mu`'s tight share comes back. Over an empty map the caller has
no reading and records the start all the same (r21 (2a)); with a reading it adds the anchor (`epochRec_start`).
(#90 r28) The caller proves `C` under S3 with leases expiring (`hSC`; #90 r39), so the share it gives back has the epoch started under S3 while
primary (`epochStartedIf`). -/
theorem lessorTimeMuP_finish (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (ε : Nat) (C : Prop) (τs : Rat)
    (ms D : Int) (a : w64 × Nat) (ha : (a.2 : Rat) = τs ∧ sint.Z a.1 = ms) (E : CoPset) (hE : ↑lessorTimeN ⊆ E)
    (nx : Bool) (hSC : xS3 → nx = false → C) :
    lessorRdInv (GF := GF) γl ∗ xAnchor a ∗ lessorTimeMuP γl M dc ε C τs D ∗
      (epochRec γl ε τs ms D -∗ lessorWs γl ε) ∗ lessorNx γl nx ⊢
      |={E}=> lessorTimeMuT γl M dc 1 ∗ ((⌜C⌝ ∗ epochStart γl ε τs ms D) ∨ ⌜¬ C⌝) := by
  unfold lessorRdInv lessorTimeMuP
  iintro ⟨⟨%γr, #HpR, -, -, #Hti⟩, #Hxa, ⟨%γt, %X, %H, %s, %T, #Hp, Hep, HX, %HXM, Hxh, Hhs, %HXH, %HPF, HT, #Hs,
    Hpt, Hfz, Hes⟩, Hws, #Hnx⟩
  ihave %Eγ := lessorPinR_T γl γr γt $$ [$HpR $Hp]
  subst Eγ
  ihave %hnx := lessorNx_pinT γl (lrnTime γr) nx $$ [$Hp $Hnx]
  subst hnx
  iunfold epochEsMuP at Hes
  icases Hes with ⟨%Es, Hes, %HEs, %HCW, HeeM⟩
  ihave Hhs := xhists_mono (GF := GF) (lrnTime γr).xh H
    (fun id h => xTieAt (sint.Z s) ε (dc ≠ chan.nil) ((T.lookup id).getD 0) (X.lookup id) h ∧
      promoteFacts ε C τs D h)
    (fun id h => xTieAt (sint.Z s) ε (dc ≠ chan.nil) ((T.lookup id).getD 0) (X.lookup id) h ∧
      promoteFacts ε C τs D h) 1 (fun _ _ h => h) $$ Hhs
  by_cases hC : C
  · iinv Hti with Hb Hclose
    all_goals (try exact hE)
    iunfold lessorTimeInv at Hb
    icases Hb with ⟨%H', %Sl, %Ee, %Es', %f, >Hxh', >Hsl, >Hee, >Hes', >Hfz', Hbs, >%HSlH, Hsls, Hwss⟩
    icases ghostMapAuth_agree_k (lrnTime γr).xh (1 : Qp).half (1 : Qp).half H H' $$ [$Hxh $Hxh'] with
      ⟨%EH, Hxh, Hxh'⟩
    subst EH
    icases ghostMapAuth_agree_k (lrnTime γr).es (1 : Qp).half (1 : Qp).half Es Es' $$ [$Hes $Hes'] with
      ⟨%EE, Hes, Hes'⟩
    subst EE
    have hgf := (ghostMapAuth_fractional (GF := GF) (lrnTime γr).es Es).fractional (1 : Qp).half (1 : Qp).half
    rw [Qp.half_add_half] at hgf
    ihave Hfull := hgf.2 $$ [$Hes $Hes']
    have hfresh : Es.lookup ε = none := by
      cases h : Es.lookup ε with
      | none => rfl
      | some S => exact absurd (HEs ε S h) (Nat.lt_irrefl ε)
    imod (ghost_map_insert_persist (GF := GF) (γ := (lrnTime γr).es) ε (τs, ms, D) hfresh) $$ Hfull
      with ⟨Hfull, #Hst⟩
    ihave #Hrec : epochRec (GF := GF) γl ε τs ms D $$ []
    · iunfold epochRec; iexists (lrnTime γr); iframe Hp Hst
    ihave #Hw := Hws $$ Hrec
    icases ((ghostMapAuth_fractional (GF := GF) (lrnTime γr).es (Es.insert ε (τs, ms, D))).fractional
        (1 : Qp).half (1 : Qp).half).1 $$ [Hfull] with ⟨Hes, Hes'⟩
    · rw [Qp.half_add_half]; iexact Hfull
    ihave Hbs := (BigSepM.bigSepM_later (PROP := IProp GF)).1 $$ Hbs
    ihave #HA : startAnch (GF := GF) (τs, ms, D) $$ []
    · iunfold startAnch; iexists a; iframe Hxa; ipureintro; exact ha
    imod (xhists_startP γl (lrnTime γr).xh ε (τs, ms, D) Es
      (fun id h => xTieAt (sint.Z s) ε (dc ≠ chan.nil) ((T.lookup id).getD 0) (X.lookup id) h ∧
        promoteFacts ε C τs D h)
      (fun i h => sealOk (fun ε n => Sl.lookup (i, ε, n)) h ∧ fzOk f i h (fun ε n => Sl.lookup (i, ε, n))) _ H
      (fun _ _ hφ => hφ.2 hC))
      $$ [$HA $Hhs $Hbs] with ⟨Hhs, Hbs⟩
    imod Hclose $$ [Hxh' Hsl Hee Hes' Hfz' Hbs Hsls Hwss] with -
    · inext
      iunfold lessorTimeInv
      iexists H, Sl, Ee, Es.insert ε (τs, ms, D), f
      iframe Hxh' Hsl Hee Hes' Hfz' Hbs Hsls
      isplitr
      · ipureintro; exact sealStart_insert HSlH
      iapply (BigSepM.bigSepM_insert (Φ := fun k (_ : Rat × Int × Int) => lessorWs (GF := GF) γl k) hfresh).2
      iframe Hw Hwss
    imodintro
    isplitl [Hep HX Hxh Hhs HT Hpt Hfz Hes HeeM]
    · iunfold lessorTimeMuT; iunfold lessorTimeMuX
      iexists (lrnTime γr), ε, X, H, s, T
      iframe Hp Hep HX Hxh HT Hs Hpt Hfz
      isplitr
      · ipureintro; exact HXM
      isplitl [Hhs]
      · iapply (xhists_mono (GF := GF) (lrnTime γr).xh H
          (fun id h => xTieAt (sint.Z s) ε (dc ≠ chan.nil) ((T.lookup id).getD 0) (X.lookup id) h ∧
            promoteFacts ε C τs D h)
          (fun id => xTieAt (sint.Z s) ε (dc ≠ chan.nil) ((T.lookup id).getD 0) (X.lookup id)) 1
          (fun _ _ hl => hl.1))
        iexact Hhs
      isplitr
      · ipureintro; exact HXH
      isplitr
      · ipureintro; exact ⟨fun hS hdc id v hv _ => HPF.1 hS hdc id v hv, HPF.2⟩
      ihave #Hsi : epochStartedIf (GF := GF) (lrnTime γr) ε (xS3 ∧ (lrnTime γr).nx = false ∧ dc ≠ chan.nil) $$ []
      · iunfold epochStartedIf; iright; iexists (τs, ms, D); iexact Hst
      iunfold epochEsMuW
      iexists Es.insert ε (τs, ms, D)
      iframe Hes HeeM Hsi
      ipureintro
      refine ⟨fun k S hk => ?_, fun _ _ => HCW hC, fun _ => HCW hC⟩
      by_cases hkε : ε = k
      · omega
      · rw [GMap.lookup_insert_ne _ _ hkε] at hk; exact Nat.lt_succ_of_lt (HEs k S hk)
    · ileft
      isplitr
      · ipureintro; exact hC
      iunfold epochStart; iexists (lrnTime γr); iframe Hp Hst
      iexists a; iframe Hxa; ipureintro; exact ha
  · imodintro
    isplitl [Hep HX Hxh Hhs HT Hpt Hfz Hes HeeM]
    · iunfold lessorTimeMuT; iunfold lessorTimeMuX
      iexists (lrnTime γr), ε, X, H, s, T
      iframe Hp Hep HX Hxh HT Hs Hpt Hfz
      isplitr
      · ipureintro; exact HXM
      isplitl [Hhs]
      · iapply (xhists_mono (GF := GF) (lrnTime γr).xh H
          (fun id h => xTieAt (sint.Z s) ε (dc ≠ chan.nil) ((T.lookup id).getD 0) (X.lookup id) h ∧
            promoteFacts ε C τs D h)
          (fun id => xTieAt (sint.Z s) ε (dc ≠ chan.nil) ((T.lookup id).getD 0) (X.lookup id)) 1
          (fun _ _ hl => hl.1))
        iexact Hhs
      isplitr
      · ipureintro; exact HXH
      isplitr
      · ipureintro; exact ⟨fun hS hdc id v hv _ => HPF.1 hS hdc id v hv, HPF.2⟩
      ihave #Hsi : epochStartedIf (GF := GF) (lrnTime γr) ε (xS3 ∧ (lrnTime γr).nx = false ∧ dc ≠ chan.nil) $$ []
      · iunfold epochStartedIf; ileft; ipureintro; exact fun h => hC (hSC h.1 h.2.1)
      iunfold epochEsMuW
      iexists Es
      iframe Hes HeeM Hsi
      ipureintro
      refine ⟨fun k S hk => Nat.lt_succ_of_lt (HEs k S hk), fun S hk => ?_, fun hn hS => (hC (hSC hS hn)).elim⟩
      exact absurd (HEs ε S hk) (Nat.lt_irrefl ε)
    · iright; ipureintro; exact hC

/-- (#90 r22) A `.promote` entry appended to a history with no entry of its epoch is the epoch's whole segment. -/
theorem segIn_snoc_below {h : List XEntry} {x : XEntry} (hb : epochBelow x.ep h) (hk : x.kind ≠ .grant) :
    segIn (h ++ [x]) x.ep = [x] := by
  have he : segIn h x.ep = [] := segIn_below hb
  simp only [segIn] at he ⊢
  rw [entriesIn_snoc_eq, lastSeg_snoc, if_neg hk, he]; rfl

/-- (#90 r22) No entry of `ε`, no last entry of `ε`. -/
theorem lastInEpoch_below {h : List XEntry} {ε : Nat} (hb : epochBelow ε h) : lastInEpoch h ε = none := by
  have he : entriesIn h ε = [] :=
    List.filter_eq_nil_iff.2 (fun y hy => by simpa using (Nat.ne_of_lt (hb y hy)))
  simp [lastInEpoch, he]

theorem xPayload_promote (γl : GName) (id : w64) (x : XEntry) (hk : x.kind = .promote) :
    xPayload (GF := GF) γl id x = iprop(lessorWp γl id x.ep ∗
      (∃ (i : Nat) (σ : LSnap), lessorAt γl i σ ∗ ⌜(σ.1.lookup id).isSome⌝) ∗
      ∃ b : w64 × Nat, xAnchor b ∗ ⌜xS3 → sint.Z b.1 + x.t * 1000000000 ≤ x.m⌝) := by
  unfold xPayload; rw [hk]

/-- (#90 Session 62, `extend ≥ 0`) **Every entry's deadline is past a reading of the boot by its TTL**, under S3: a
grant entry's anchor's (`Grant`'s `hnw`), a promote or renew entry's some reading (`xPayload`). What `Remaining_pos`
asks of the lease's expiry: a reading `b` (`xAnchor`: of this boot, after the run's start) with `b.mono + t·10⁹ ≤ m`. -/
theorem xPayload_ext (γl : GName) (id : w64) (x : XEntry) :
    xAnchor (GF := GF) x.a ∗ xPayload γl id x ⊢
      ∃ b : w64 × Nat, xAnchor b ∗ ⌜xS3 → sint.Z b.1 + x.t * 1000000000 ≤ x.m⌝ := by
  cases hk : x.kind with
  | grant =>
    rw [xPayload_grant γl id x hk]
    iintro ⟨#Ha, ⟨⟨%τ0, %h, -⟩, -⟩⟩
    iexists x.a; iframe Ha; ipureintro; exact h.2
  | promote =>
    rw [xPayload_promote γl id x hk]
    iintro ⟨-, -, -, H⟩
    iexact H
  | renew =>
    rw [xPayload_renew γl id x hk]
    iintro ⟨-, H⟩
    iexact H

/-- (#90 pg96, S9's close) **The sealed segment's first entry, a `.grant`, is a refresh token of it** (`renewTok`
names its segment; `closeOkK_of_seal`'s `hgr` bounds the grant promise through it, `renewTok_le_seal`). -/
theorem renewTok_segFirst_grant (γl : GName) (id : w64) (h : List XEntry) (ε : Nat) (x0 : XEntry)
    (hf : segFirst h ε = some x0) (hk : x0.kind = .grant) :
    xhistLb (GF := GF) γl id h ⊢ renewTok γl id ε (segIdx h ε) x0 := by
  iintro #Hlb
  iunfold renewTok
  iexists h
  iframe Hlb
  ipureintro
  have hm := segFirst_mem hf
  exact ⟨hm, segAt_ep hm, Or.inr hk⟩

/-- (#90 pg104, S9's close; `closeOkK_of_seal`'s `hinc`, ledger pg102 T-pg102b) **No token of another segment of a
sealed epoch**: with the history's single grant (`xhistOk`'s count) two segments are `0` and `1` (`segAt_two`), so the
epoch began with a `.promote` entry and has a `.grant` entry, which `xhistOk`'s `promoNoGrant` excludes. Pure, read off
the time invariant without a credit (as `renewTok_le_seal`). -/
theorem renewTok_other_seg_false (γl : GName) (id : w64) (ε n n' : Nat) (h : List XEntry) (xs x : XEntry)
    (E : CoPset) (hE : ↑lessorTimeN ⊆ E) (hxs : xs ∈ segAt h ε n) (hn : n ≠ n') :
    lessorRdInv (GF := GF) γl ∗ xhistLb γl id h ∗ renewTok γl id ε n' x ⊢ |={E}=> False := by
  unfold lessorRdInv renewTok xhistLb
  iintro ⟨⟨%γr, #HpR, -, -, #Hti⟩, ⟨%γt, %γh, #Hp, #He, #Hlb⟩,
    ⟨%h', ⟨%γt', %γh', #Hp', #He', #Hlb'⟩, %hx⟩⟩
  ihave %Eγ := lessorPinR_T γl γr γt $$ [$HpR $Hp]
  subst Eγ
  ihave %Eγ' := lessorPinR_T γl γr γt' $$ [$HpR $Hp']
  subst Eγ'
  iinv Hti with Hb Hclose
  all_goals (try exact hE)
  iunfold lessorTimeInv at Hb
  icases Hb with ⟨%H, %Sl, %Ee, %Es, %f, >Hxh, >Hsl, >Hee, >Hes, >Hfz, Hbs, >%HSlH, Hsls, Hwss⟩
  ihave %HH := ghost_map_lookup $$ Hxh He
  ihave %HH' := ghost_map_lookup $$ Hxh He'
  obtain rfl : γh = γh' := Option.some.inj (HH.symm.trans HH')
  ihave Hbs := (BigSepM.bigSepM_later (PROP := IProp GF)).1 $$ Hbs
  icases (BigSepM.bigSepM_lookup_acc HH).1 $$ Hbs with ⟨Hb, Hacc⟩
  icases Hb with ⟨%hc, >Hi, Hok, >%Hslf⟩
  ihave %Hpre := mono_list_auth_lb_valid γh _ hc h $$ Hi Hlb
  ihave %Hpre' := mono_list_auth_lb_valid γh _ hc h' $$ Hi Hlb'
  iunfold xhistOk at Hok
  icases Hok with ⟨>%Hpure, -, -⟩
  exact (segAt_two_false Hpure.2.2.2.1 Hpure.2.2.1 Hpure.2.2.2.2 (segAt_mem_prefix Hpre.2 hxs)
    (segAt_mem_prefix Hpre'.2 hx.1) hn).elim

/-- (#90 pg101, S9's close; `closeOkK_of_seal`'s `hgr`, the grant arm) **An entry of a lower bound of the history is
`entryOk`**, read off the time invariant without a credit (as `renewTok_le_seal` reads `sealOk`: the fact is pure, so
the update strips its later). -/
theorem xhistLb_entryOk (γl : GName) (id : w64) (h : List XEntry) (x : XEntry) (E : CoPset) (hE : ↑lessorTimeN ⊆ E)
    (hx : x ∈ h) :
    lessorRdInv (GF := GF) γl ∗ xhistLb γl id h ⊢ |={E}=> ⌜entryOk x⌝ := by
  unfold lessorRdInv xhistLb
  iintro ⟨⟨%γr, #HpR, -, -, #Hti⟩, ⟨%γt, %γh, #Hp, #He, #Hlb⟩⟩
  ihave %Eγ := lessorPinR_T γl γr γt $$ [$HpR $Hp]
  subst Eγ
  iinv Hti with Hb Hclose
  all_goals (try exact hE)
  iunfold lessorTimeInv at Hb
  icases Hb with ⟨%H, %Sl, %Ee, %Es, %f, >Hxh, >Hsl, >Hee, >Hes, >Hfz, Hbs, >%HSlH, Hsls, Hwss⟩
  ihave %HH := ghost_map_lookup $$ Hxh He
  ihave Hbs := (BigSepM.bigSepM_later (PROP := IProp GF)).1 $$ Hbs
  icases (BigSepM.bigSepM_lookup_acc HH).1 $$ Hbs with ⟨Hb, Hacc⟩
  icases Hb with ⟨%hc, >Hi, Hok, >%Hslf⟩
  ihave %Hpre := mono_list_auth_lb_valid γh _ hc h $$ Hi Hlb
  iunfold xhistOk at Hok
  icases Hok with ⟨>%Hpure, #Hl, Hsa⟩
  ihave Hx := (later_mono (BigSepL.bigSepL_mem_acc (Φ := fun y => iprop(⌜entryOk y⌝ ∗ xAnchor (GF := GF) y.a ∗
      xPayload γl id y ∗ ttlRec γl id y.t)) (Hpre.2.subset hx))) $$ Hl
  icases Hx with ⟨Hx0, -⟩
  icases Hx0 with ⟨>%Hxe, -⟩
  ihave Hbs := Hacc $$ [Hi Hsa]
  · inext
    iexists hc
    iframe Hi
    isplitl [Hsa]
    · iunfold xhistOk
      isplitr
      · ipureintro; exact Hpure
      iframe Hl Hsa
    ipureintro; exact Hslf
  imod Hclose $$ [Hxh Hsl Hee Hes Hfz Hbs Hsls Hwss] with -
  · inext
    iunfold lessorTimeInv
    iexists H, Sl, Ee, Es, f
    iframe Hxh Hsl Hee Hes Hfz Hbs Hsls Hwss
    ipureintro; exact HSlH
  imodintro
  ipureintro; exact Hxe
/-- (#90 Session 62, `extend ≥ 0`) **An entry of a lower bound of the history has its deadline past a reading of the
boot by its TTL** (`xPayload_ext`), read off the time invariant, after a step: what `Lease.Remaining`'s caller gives
`Remaining_pos` (with `xhistOk_ttl_nx`'s TTL). -/
theorem xhistLb_ext (γl : GName) (id : w64) (h : List XEntry) (x : XEntry) (E : CoPset) (hE : ↑lessorTimeN ⊆ E)
    (hx : x ∈ h) :
    lessorRdInv (GF := GF) γl ∗ xhistLb γl id h ⊢
      |={E}=> ▷ ∃ b : w64 × Nat, xAnchor b ∗ ⌜xS3 → sint.Z b.1 + x.t * 1000000000 ≤ x.m⌝ := by
  unfold lessorRdInv xhistLb
  iintro ⟨⟨%γr, #HpR, -, -, #Hti⟩, ⟨%γt, %γh, #Hp, #He, #Hlb⟩⟩
  ihave %Eγ := lessorPinR_T γl γr γt $$ [$HpR $Hp]
  subst Eγ
  iinv Hti with Hb Hclose
  all_goals (try exact hE)
  iunfold lessorTimeInv at Hb
  icases Hb with ⟨%H, %Sl, %Ee, %Es, %f, >Hxh, >Hsl, >Hee, >Hes, >Hfz, Hbs, >%HSlH, Hsls, Hwss⟩
  ihave %HH := ghost_map_lookup $$ Hxh He
  ihave Hbs := (BigSepM.bigSepM_later (PROP := IProp GF)).1 $$ Hbs
  icases (BigSepM.bigSepM_lookup_acc HH).1 $$ Hbs with ⟨Hb, Hacc⟩
  icases Hb with ⟨%hc, >Hi, Hok, >%Hslf⟩
  ihave %Hpre := mono_list_auth_lb_valid γh _ hc h $$ Hi Hlb
  iunfold xhistOk at Hok
  icases Hok with ⟨>%Hpure, #Hl, Hsa⟩
  ihave Hx := (later_mono (BigSepL.bigSepL_mem_acc (Φ := fun y => iprop(⌜entryOk y⌝ ∗ xAnchor (GF := GF) y.a ∗
      xPayload γl id y ∗ ttlRec γl id y.t)) (Hpre.2.subset hx))) $$ Hl
  icases Hx with ⟨Hx0, -⟩
  icases Hx0 with ⟨-, #Ha, #Hpl, -⟩
  ihave #Hb : ▷ (∃ b : w64 × Nat, xAnchor (GF := GF) b ∗ ⌜xS3 → sint.Z b.1 + x.t * 1000000000 ≤ x.m⌝) $$ []
  · inext; iapply (xPayload_ext (GF := GF) γl id x); isplitl []
    · iexact Ha
    iexact Hpl
  ihave Hbs := Hacc $$ [Hi Hsa]
  · inext
    iexists hc
    iframe Hi
    isplitl [Hsa]
    · iunfold xhistOk
      isplitr
      · ipureintro; exact Hpure
      iframe Hl Hsa
    ipureintro; exact Hslf
  imod Hclose $$ [Hxh Hsl Hee Hes Hfz Hbs Hsls Hwss] with -
  · inext
    iunfold lessorTimeInv
    iexists H, Sl, Ee, Es, f
    iframe Hxh Hsl Hee Hes Hfz Hbs Hsls Hwss
    ipureintro; exact HSlH
  imodintro
  iexact Hb

/-- (#90 lease-timing, D1 (a) P3a2g) **`xhistLb_ext` with the entry's TTL** (`ttlRec_nx`, the pin's law at `nx`), in
one opening of the time invariant: what `runTieSrc_of_mu` gives `remRunTie`. Two laters (P3a2h): the entry's `ttlRec` is
under the invariant's, and `ttlRec_nx` adds its own (the saved predicates' agreement). -/
theorem xhistLb_ext_ttl (γl : GName) (Wt : GName → w64 → Int → IProp GF) (nx : Bool) (id : w64) (h : List XEntry)
    (x : XEntry) (E : CoPset) (hE : ↑lessorTimeN ⊆ E) (hx : x ∈ h) :
    lessorRdInv (GF := GF) γl ∗ xhistLb γl id h ∗ lessorTtlPin γl Wt ∗
      □ (∀ (id' : w64) (t' : Int), Wt γl id' t' -∗ ⌜nx = true → t' = 946080000⌝) ⊢
      |={E}=> ▷ ▷ ∃ b : w64 × Nat, xAnchor b ∗ ⌜xS3 → sint.Z b.1 + x.t * 1000000000 ≤ x.m⌝ ∗
        ⌜nx = true → x.t = 946080000⌝ := by
  unfold lessorRdInv xhistLb
  iintro ⟨⟨%γr, #HpR, -, -, #Hti⟩, ⟨%γt, %γh, #Hp, #He, #Hlb⟩, #HWp, #Hlaw⟩
  ihave %Eγ := lessorPinR_T γl γr γt $$ [$HpR $Hp]
  subst Eγ
  iinv Hti with Hb Hclose
  all_goals (try exact hE)
  iunfold lessorTimeInv at Hb
  icases Hb with ⟨%H, %Sl, %Ee, %Es, %f, >Hxh, >Hsl, >Hee, >Hes, >Hfz, Hbs, >%HSlH, Hsls, Hwss⟩
  ihave %HH := ghost_map_lookup $$ Hxh He
  ihave Hbs := (BigSepM.bigSepM_later (PROP := IProp GF)).1 $$ Hbs
  icases (BigSepM.bigSepM_lookup_acc HH).1 $$ Hbs with ⟨Hb, Hacc⟩
  icases Hb with ⟨%hc, >Hi, Hok, >%Hslf⟩
  ihave %Hpre := mono_list_auth_lb_valid γh _ hc h $$ Hi Hlb
  iunfold xhistOk at Hok
  icases Hok with ⟨>%Hpure, #Hl, Hsa⟩
  ihave Hx := (later_mono (BigSepL.bigSepL_mem_acc (Φ := fun y => iprop(⌜entryOk y⌝ ∗ xAnchor (GF := GF) y.a ∗
      xPayload γl id y ∗ ttlRec γl id y.t)) (Hpre.2.subset hx))) $$ Hl
  icases Hx with ⟨Hx0, -⟩
  icases Hx0 with ⟨-, #Ha, #Hpl, #Hr⟩
  ihave #Hb : ▷ ▷ (∃ b : w64 × Nat, xAnchor (GF := GF) b ∗ ⌜xS3 → sint.Z b.1 + x.t * 1000000000 ≤ x.m⌝ ∗
      ⌜nx = true → x.t = 946080000⌝) $$ []
  · inext
    ihave ⟨%b, #Hab, %Hbx⟩ : iprop(∃ b : w64 × Nat, xAnchor (GF := GF) b ∗
        ⌜xS3 → sint.Z b.1 + x.t * 1000000000 ≤ x.m⌝) $$ []
    · iapply (xPayload_ext (GF := GF) γl id x); isplitl []
      · iexact Ha
      iexact Hpl
    ihave #Ht := ttlRec_nx γl Wt nx id x.t $$ [$HWp $Hlaw $Hr]
    inext
    iexists b
    iframe Hab
    isplitr
    · ipureintro; exact Hbx
    iexact Ht
  ihave Hbs := Hacc $$ [Hi Hsa]
  · inext
    iexists hc
    iframe Hi
    isplitl [Hsa]
    · iunfold xhistOk
      isplitr
      · ipureintro; exact Hpure
      iframe Hl Hsa
    ipureintro; exact Hslf
  imod Hclose $$ [Hxh Hsl Hee Hes Hfz Hbs Hsls Hwss] with -
  · inext
    iunfold lessorTimeInv
    iexists H, Sl, Ee, Es, f
    iframe Hxh Hsl Hee Hes Hfz Hbs Hsls Hwss
    ipureintro; exact HSlH
  imodintro
  iexact Hb
/-- (#90 r22) **A history's state during `Promote`'s appends**: once the lease is done (`dn`, its `.promote` entry
appended), the tie at the new epoch `ε` and `promoteFacts`; before, no entry of `ε`. (#90 r25, r26) Once done, the
last entry is a `.promote` entry of `ε` (`Promote`'s, the last append), whose anchor reading is at most `mb` under
`C` (what orders a piled refresh's reading after it, `lessorTimeMuQ_repromote`). -/
def promoteQ (s : Int) (ε : Nat) (pr : Prop) (t : Int) (ov : Option (w64 × w64)) (C : Prop) (τs : Rat) (D : Int)
    (mb : Int) (dn : Prop) (h : List XEntry) : Prop :=
  (dn → xTieAt s ε pr t ov h ∧ promoteFacts ε C τs D h ∧
      ∃ y, h.getLast? = some y ∧ y.ep = ε ∧ y.kind = .promote ∧ (C → sint.Z y.a.1 ≤ mb)) ∧
    (¬ dn → epochBelow ε h)

/-- (#90 r26) `promoteQ` at a larger bound `mb'`. -/
theorem promoteQ_mb {s : Int} {ε : Nat} {pr : Prop} {t : Int} {ov : Option (w64 × w64)} {C : Prop} {τs : Rat}
    {D mb mb' : Int} {dn : Prop} {h : List XEntry} (hmb : mb ≤ mb') (q : promoteQ s ε pr t ov C τs D mb dn h) :
    promoteQ s ε pr t ov C τs D mb' dn h := by
  refine ⟨fun hd => ?_, q.2⟩
  obtain ⟨q1, q2, y, hy, hye, hyk, hyb⟩ := q.1 hd
  exact ⟨q1, q2, y, hy, hye, hyk, fun hC => Int.le_trans (hyb hC) hmb⟩

/-- (#90 r22, item 3) **`le.mu`'s whole time share during `Promote`'s `.promote` appends**: as `lessorTimeMuP`, with
the leases `Dn` done (their entries appended: the ties at `ε`, `promoteFacts`, the primacy conjunct), the others with
no entry of `ε` yet; every live lease done has a history (#90 r23: a lease not done gets one at its append,
`lessorTimeMuQ_hist`). -/
def lessorTimeMuQ (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (ε : Nat) (C : Prop) (τs : Rat) (D : Int)
    (mb : Int) (Dn : w64 → Prop) : IProp GF :=
  iprop(∃ (γt : LessorTimeNames) (X : GMap w64 (w64 × w64)) (H : GMap w64 GName) (s : w64)
      (T : GMap w64 Int),
    lessorPinT γl γt ∗
    monoNatAuthOwn γt.ep (1 : Qp).half ε ∗ ghostMapAuth γt.xe 1 X ∗
    ⌜∀ id : w64, (X.lookup id).isSome = (M.lookup id).isSome⌝ ∗
    ghostMapAuth γt.xh (1 : Qp).half H ∗
    ([∗map] id ↦ γh ∈ H, xhistMu γt.xh
      (promoteQ (sint.Z s) ε (dc ≠ chan.nil) ((T.lookup id).getD 0) (X.lookup id) C τs D mb (Dn id)) id γh 1) ∗
    ⌜∀ id : w64, (X.lookup id).isSome → Dn id → (H.lookup id).isSome⌝ ∗
    ⌜(xS3 → dc ≠ chan.nil → ∀ (id : w64) (v : w64 × w64), X.lookup id = some v → Dn id → v ≠ xvForever) ∧
      xTtlCap dc M T ∧ xMonoCap γt.cap (dc ≠ chan.nil) (fun k => ¬ Dn k) X⌝ ∗
    xTtlTie M T ∗
    globalAddr _root_.Perennial.time.startNano ↦□ s ∗ primTie γt ε dc 1 ∗
    dghostVar γt.fz (DFrac.own (1 : Qp).half) (none : Option w64) ∗ epochEsMuP γt ε (C → xWallOn Dn X))

/-- (#90 r22, item 3) **A lease's `.promote` append**: the live lease `id`, not done, with its record `v` (the
lessor's refreshed expiry), gets the entry `x` of the epoch `ε`: anchored at its refresh's reading `a`, payload
`Wp γl id ε`, at `v`'s monotonic value (or an unreachable one without it), with its TTL; r18's per-refresh floor fact
as `C → floorOk` (the class decided at the end), and the r20 post (`≠ forever` under S3) clears it from the primacy
conjunct. No start of `ε` is recorded yet, so the invariant asks neither growth nor the floor; no seal of `ε` exists
(no entry of `ε`). -/
theorem lessorTimeMuQ_promote (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (ε : Nat) (C : Prop) (τs : Rat)
    (D : Int) (mb mb' : Int) (Dn : w64 → Prop) (id : w64) (l : Loc) (tw s0 : w64) (v : w64 × w64) (a : w64 × Nat)
    (x : XEntry) (E : CoPset) (hE : ↑lessorTimeN ⊆ E) (hdn : ¬ Dn id) (hmb : mb ≤ mb') (hamb : sint.Z a.1 ≤ mb') (hMl : M.lookup id = some l) (hdc : dc ≠ chan.nil)
    (hxe : x.ep = ε) (hxk : x.kind = .promote) (hxok : entryOk x) (hxa : x.a = a) (hxt : x.t = sint.Z tw)
    (hxm : if xvMono v then x.m = sint.Z v.2 + sint.Z s0 else 2 ^ 62 ≤ x.m)
    (hfl : C → floorOk τs D x) (hw : xS3 → v ≠ xvForever)
    (hwall : C → xS3 → v ≠ xvForever → ¬ xvMono v → xWall v) (h0 : List XEntry)
    (hext : xS3 → sint.Z x.a.1 + x.t * 1000000000 ≤ x.m)
    (hvm : xS3 → v ≠ xvForever → xvMono v ∨ xWall v) :
    lessorRdInv (GF := GF) γl ∗ lessorTimeMuQ γl M dc ε C τs D mb Dn ∗ xexpFrag γl id 1 v ∗
      lsF go!"ttl" l ↦□ tw ∗ globalAddr _root_.Perennial.time.startNano ↦□ s0 ∗ xAnchor a ∗ lessorWp γl id ε ∗
      (∃ (i : Nat) (σ : LSnap), lessorAt γl i σ ∗ ⌜(σ.1.lookup id).isSome⌝) ∗ xhistLb γl id h0 ∗ ▷ ttlRec γl id (sint.Z tw) ⊢
      |={E}=> lessorTimeMuQ γl M dc ε C τs D mb' (fun k => k = id ∨ Dn k) ∗ xexpFrag γl id 1 v ∗
        ∃ h : List XEntry, xhistLb γl id (h ++ [x]) := by
  iintro ⟨#Hri, Hmu, Hx, #Htw, #Hs0, #Hax, #Hwp, #Hwit, #Hlb0, #Httl⟩
  iunfold lessorTimeMuQ at Hmu
  icases Hmu with ⟨%γt, %X, %H, %s, %T, #Hp, Hep, HX, %HXM, Hxh, Hhs, %HXH, %HPF, HT, #Hs, Hpt, Hfz, Hes⟩
  icombine Hs Hs0 gives %Es
  subst Es
  iunfold xexpFrag at Hx
  icases Hx with ⟨%γt', #Hp', Hx⟩
  ihave %E' := lessorPinT_agree γl γt γt' $$ [$Hp $Hp']
  subst E'
  icombine HX Hx gives %Hl
  iunfold xhistLb at Hlb0
  icases Hlb0 with ⟨%γt0, %γh, #Hp0, #He0, -⟩
  ihave %E0 := lessorPinT_agree γl γt γt0 $$ [$Hp $Hp0]
  subst E0
  ihave %hid := ghost_map_lookup $$ Hxh He0
  icases (xTtlTie_lookup (GF := GF) M T id l tw hMl) $$ [$HT $Htw] with ⟨HT, %HTt⟩
  icases (BigSepM.bigSepM_delete
    (Φ := fun i y => xhistMu (GF := GF) γt.xh
      (promoteQ (sint.Z s) ε (dc ≠ chan.nil) ((T.lookup i).getD 0) (X.lookup i) C τs D mb (Dn i)) i y 1) hid).1
      $$ Hhs with ⟨Hb, Hhs⟩
  iunfold xhistMu at Hb
  icases Hb with ⟨#He, %h1, Hm, %Hq⟩
  have hb : epochBelow ε h1 := Hq.2 hdn
  iunfold epochEsMuP at Hes
  icases Hes with ⟨%Es0, Hes, %HEs0, %HCW, HeeM⟩
  have hfresh : Es0.lookup ε = none := by
    cases h : Es0.lookup ε with
    | none => rfl
    | some S => exact absurd (HEs0 ε S h) (Nat.lt_irrefl ε)
  ihave #Httlx : ▷ ttlRec (GF := GF) γl id x.t $$ []
  · rw [hxt]; iexact Httl
  imod (xhist_append_core γl γt H id γh h1 x E hE hid none (Or.inl rfl) Es0 (fun _ => by rw [hxe]; exact hfresh)
      (fun h => by rw [hxk] at h; cases h) (fun h => by rw [hxk] at h; cases h))
    $$ [$Hri $Hp $Hxh $Hm $Hfz $Hes $Httlx] with ⟨Hxh, Hm, #Hlb, Hfz, Hes⟩
  · isplitl []
    · iintro Hl
      isplitl [Hl]
      · iexact Hl
      isplitr
      · rw [hxa]; iexact Hax
      isplitr
      · rw [xPayload_promote γl id x hxk, hxe]; isplitr
        · iexact Hwp
        isplitr
        · iexact Hwit
        iexists x.a; isplitr
        · rw [hxa]; iexact Hax
        ipureintro; exact hext
      ipureintro
      refine ⟨hxok, fun S hS => ?_, fun τs' ms' D' hS => ?_⟩
      · rw [hxe, hfresh] at hS; cases hS
      · rw [hxe, hfresh] at hS; cases hS
    iintro %_ %sx %_ %hl
    rw [hxe, lastInEpoch_below hb] at hl
    cases hl
  ihave Hes : epochEsMuP (GF := GF) γt ε (C → xWallOn (fun k => k = id ∨ Dn k) X) $$ [Hes HeeM]
  · iunfold epochEsMuP; iexists Es0; iframe Hes HeeM; ipureintro
    refine ⟨HEs0, fun hC hS k u hku hd hne hnm => ?_⟩
    rcases hd with rfl | hd
    · rw [Hl] at hku; cases hku; exact hwall hC hS hne hnm
    · exact HCW hC hS k u hku hd hne hnm
  have hxg : x.kind ≠ .grant := by rw [hxk]; intro h; cases h
  have hseg : segIn (h1 ++ [x]) ε = [x] := by rw [← hxe]; exact segIn_snoc_below (hxe ▸ hb) hxg
  ihave Hhs := xhists_mono_del (GF := GF) γt.xh H id _
    (fun k => promoteQ (sint.Z s) ε (dc ≠ chan.nil) ((T.lookup k).getD 0) (X.lookup k) C τs D mb' (k = id ∨ Dn k)) 1
    (fun k l hne hk => ⟨fun hd => (promoteQ_mb hmb hk).1 (hd.resolve_left (Ne.symm hne)),
      fun hnd => hk.2 (fun h => hnd (Or.inr h))⟩) $$ Hhs
  imodintro
  isplitl [Hep HX Hxh Hhs Hm HT Hpt Hfz Hes]
  · iunfold lessorTimeMuQ
    iexists γt, X, H, s, T
    iframe Hp Hep HX Hxh HT Hs Hpt Hfz Hes
    isplitr
    · ipureintro; exact HXM
    isplitl [Hhs Hm]
    · iapply (BigSepM.bigSepM_delete
        (Φ := fun i y => xhistMu (GF := GF) γt.xh
          (promoteQ (sint.Z s) ε (dc ≠ chan.nil) ((T.lookup i).getD 0) (X.lookup i) C τs D mb' (i = id ∨ Dn i)) i y 1)
          hid).2
      iframe Hhs
      iunfold xhistMu
      iframe He
      iexists h1 ++ [x]
      isplitl [Hm]
      · iexact Hm
      ipureintro
      refine ⟨fun _ => ⟨⟨fun v' hv' => ?_, epochBelow_snoc (fun y hy => Nat.lt_succ_of_lt (hb y hy)) hxe⟩,
        fun hC => ⟨by rw [hseg]; exact List.pairwise_singleton _ _, fun _ y hy => ?_⟩,
        x, by simp, hxe, hxk, fun _ => by rw [hxa]; exact hamb⟩,
        fun hnd => absurd (Or.inl rfl) hnd⟩
      · rw [Hl] at hv'; cases hv'
        exact xTie_snoc h1 x hdc hxe hxm (by rw [HTt]; exact hxt)
      · rw [hseg, List.mem_singleton] at hy; subst hy; exact hfl hC
    isplitr
    · ipureintro
      intro k hk hd
      rcases hd with rfl | hd
      · rw [hid]; rfl
      · exact HXH k hk hd
    ipureintro
    refine ⟨fun hS hdc' k v' hkv hd => ?_, HPF.2.1, fun hS hc hp k v' hkv hz hf => ?_⟩
    · rcases hd with rfl | hd
      · rw [Hl] at hkv; cases hkv; exact hw hS
      · exact HPF.1 hS hdc' k v' hkv hd
    · by_cases hik : k = id
      · subst hik; rw [Hl] at hkv; cases hkv; exact hvm hS hf
      · exact HPF.2.2 hS hc hp k v' hkv (fun hnd => hz (fun h => h.elim hik hnd)) hf
  isplitl [Hx]
  · iunfold xexpFrag; iexists γt; iframe Hp Hx
  iexists h1
  iunfold xhistLb
  iexists γt, γh; iframe Hp He Hlb

/-- (#90 r22, item 3) **Every live lease done**: `Promote`'s appends end in `lessorTimeMuP`, which
`lessorTimeMuP_finish` decides the class over (the leases not live have no entry of `ε`). -/
theorem lessorTimeMuQ_done (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (ε : Nat) (C : Prop) (τs : Rat) (D : Int)
    (mb : Int) (Dn : w64 → Prop) (hall : ∀ id, (M.lookup id).isSome → Dn id) :
    lessorTimeMuQ (GF := GF) γl M dc ε C τs D mb Dn ⊢ lessorTimeMuP γl M dc ε C τs D := by
  unfold lessorTimeMuQ lessorTimeMuP
  iintro ⟨%γt, %X, %H, %s, %T, #Hp, Hep, HX, %HXM, Hxh, Hhs, %HXH, %HPF, HT, #Hs, Hpt, Hfz, Hes⟩
  have hdn : ∀ id v, X.lookup id = some v → Dn id := fun id v hv =>
    hall id (by rw [← HXM id, hv]; rfl)
  have hmono : ∀ (k : w64) (h : List XEntry),
      promoteQ (sint.Z s) ε (dc ≠ chan.nil) ((T.lookup k).getD 0) (X.lookup k) C τs D mb (Dn k) h →
      xTieAt (sint.Z s) ε (dc ≠ chan.nil) ((T.lookup k).getD 0) (X.lookup k) h ∧ promoteFacts ε C τs D h := by
    intro k h hk
    by_cases hd : Dn k
    · exact ⟨(hk.1 hd).1, (hk.1 hd).2.1⟩
    · have hb := hk.2 hd
      have hX : X.lookup k = none := by
        cases h' : X.lookup k with
        | none => rfl
        | some v => exact absurd (hdn k v h') hd
      refine ⟨by rw [hX]; exact xTieAt_none h (fun y hy => Nat.lt_succ_of_lt (hb y hy)), fun _ => ?_⟩
      exact ⟨by rw [segIn_below hb]; exact List.Pairwise.nil, epochFloor_below hb τs D⟩
  ihave Hes := epochEsMuP_mono (GF := GF) γt ε _ (C → xWallOk X)
    (fun h hC hS k u hku _ => h hC hS k u hku (hdn k u hku)) $$ Hes
  iexists γt, X, H, s, T
  iframe Hp Hep HX Hxh HT Hs Hpt Hfz Hes
  isplitr
  · ipureintro; exact HXM
  isplitl [Hhs]
  · iapply (xhists_mono (GF := GF) γt.xh H
      (fun id => promoteQ (sint.Z s) ε (dc ≠ chan.nil) ((T.lookup id).getD 0) (X.lookup id) C τs D mb (Dn id))
      (fun id h => xTieAt (sint.Z s) ε (dc ≠ chan.nil) ((T.lookup id).getD 0) (X.lookup id) h ∧
        promoteFacts ε C τs D h) 1 hmono)
    iexact Hhs
  isplitr
  · ipureintro; intro id v hv _; exact HXH id (by rw [hv]; rfl) (hdn id v hv)
  ipureintro
  exact ⟨fun hS hdc id v hv => HPF.1 hS hdc id v hv (hdn id v hv), HPF.2.1,
    fun hS hc hp k v hv _ hf => HPF.2.2 hS hc hp k v hv (fun h => h (hdn k v hv)) hf⟩

/-- (#90 r29) **`Promote`'s end over an empty map**: no lease was live, so none was done and no history has an entry
of the new epoch `ε` (`promoteQ`'s not-done arm): in particular no `.promote` entry of `ε` exists, so the start is
recorded with no reading (r21 (2a)), and every later `.promote` append is refused by `xStartA` (`xhist_append_coreR`
asks `Es` without `ε`). -/
theorem lessorTimeMuQ_finish0 (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (ε : Nat) (C : Prop) (τs : Rat)
    (ms D : Int) (mb : Int) (E : CoPset) (hE : ↑lessorTimeN ⊆ E) (hM : ∀ id, M.lookup id = none) :
    lessorRdInv (GF := GF) γl ∗ lessorTimeMuQ γl M dc ε C τs D mb (fun _ => False) ∗
      (epochRec γl ε τs ms D -∗ lessorWs γl ε) ⊢
      |={E}=> lessorTimeMuT γl M dc 1 ∗ epochRec γl ε τs ms D := by
  unfold lessorRdInv lessorTimeMuQ
  iintro ⟨⟨%γr, #HpR, -, -, #Hti⟩, ⟨%γt, %X, %H, %s, %T, #Hp, Hep, HX, %HXM, Hxh, Hhs, %HXH, %HPF, HT, #Hs,
    Hpt, Hfz, Hes⟩, Hws⟩
  ihave %Eγ := lessorPinR_T γl γr γt $$ [$HpR $Hp]
  subst Eγ
  have hX : ∀ id, X.lookup id = none := by
    intro id
    have h1 := HXM id
    rw [hM id] at h1
    cases h2 : X.lookup id with
    | none => rfl
    | some v => rw [h2] at h1; cases h1
  iunfold epochEsMuP at Hes
  icases Hes with ⟨%Es, Hes, %HEs, %HCW, HeeM⟩
  ihave Hhs := xhists_mono (GF := GF) (lrnTime γr).xh H
    (fun id => promoteQ (sint.Z s) ε (dc ≠ chan.nil) ((T.lookup id).getD 0) (X.lookup id) C τs D mb False)
    (fun _ => epochBelow ε) 1 (fun _ _ hq => hq.2 id) $$ Hhs
  iinv Hti with Hb Hclose
  all_goals (try exact hE)
  iunfold lessorTimeInv at Hb
  icases Hb with ⟨%H', %Sl, %Ee, %Es', %f, >Hxh', >Hsl, >Hee, >Hes', >Hfz', Hbs, >%HSlH, Hsls, Hwss⟩
  icases ghostMapAuth_agree_k (lrnTime γr).xh (1 : Qp).half (1 : Qp).half H H' $$ [$Hxh $Hxh'] with
    ⟨%EH, Hxh, Hxh'⟩
  subst EH
  icases ghostMapAuth_agree_k (lrnTime γr).es (1 : Qp).half (1 : Qp).half Es Es' $$ [$Hes $Hes'] with
    ⟨%EE, Hes, Hes'⟩
  subst EE
  have hgf := (ghostMapAuth_fractional (GF := GF) (lrnTime γr).es Es).fractional (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at hgf
  ihave Hfull := hgf.2 $$ [$Hes $Hes']
  have hfresh : Es.lookup ε = none := by
    cases h : Es.lookup ε with
    | none => rfl
    | some S => exact absurd (HEs ε S h) (Nat.lt_irrefl ε)
  imod (ghost_map_insert_persist (GF := GF) (γ := (lrnTime γr).es) ε (τs, ms, D) hfresh) $$ Hfull
    with ⟨Hfull, #Hst⟩
  ihave #Hrec : epochRec (GF := GF) γl ε τs ms D $$ []
  · iunfold epochRec; iexists (lrnTime γr); iframe Hp Hst
  ihave #Hw := Hws $$ Hrec
  icases ((ghostMapAuth_fractional (GF := GF) (lrnTime γr).es (Es.insert ε (τs, ms, D))).fractional
      (1 : Qp).half (1 : Qp).half).1 $$ [Hfull] with ⟨Hes, Hes'⟩
  · rw [Qp.half_add_half]; iexact Hfull
  ihave Hbs := (BigSepM.bigSepM_later (PROP := IProp GF)).1 $$ Hbs
  imod (xhists_start γl (lrnTime γr).xh ε (τs, ms, D) Es
    (fun i h => sealOk (fun ε n => Sl.lookup (i, ε, n)) h ∧ fzOk f i h (fun ε n => Sl.lookup (i, ε, n))) _ H)
    $$ [$Hhs $Hbs] with ⟨Hhs, Hbs⟩
  imod Hclose $$ [Hxh' Hsl Hee Hes' Hfz' Hbs Hsls Hwss] with -
  · inext
    iunfold lessorTimeInv
    iexists H, Sl, Ee, Es.insert ε (τs, ms, D), f
    iframe Hxh' Hsl Hee Hes' Hfz' Hbs Hsls
    isplitr
    · ipureintro; exact sealStart_insert HSlH
    iapply (BigSepM.bigSepM_insert (Φ := fun k (_ : Rat × Int × Int) => lessorWs (GF := GF) γl k) hfresh).2
    iframe Hw Hwss
  imodintro
  isplitl [Hep HX Hxh Hhs HT Hpt Hfz Hes HeeM]
  · iunfold lessorTimeMuT; iunfold lessorTimeMuX
    iexists (lrnTime γr), ε, X, H, s, T
    iframe Hp Hep HX Hxh HT Hs Hpt Hfz
    isplitr
    · ipureintro; exact HXM
    isplitl [Hhs]
    · iapply (xhists_mono (GF := GF) (lrnTime γr).xh H (fun _ => epochBelow ε)
        (fun id => xTieAt (sint.Z s) ε (dc ≠ chan.nil) ((T.lookup id).getD 0) (X.lookup id)) 1
        (fun id l hl => by rw [hX id]; exact xTieAt_none l (fun y hy => Nat.lt_succ_of_lt (hl y hy))))
      iexact Hhs
    isplitr
    · ipureintro; intro id v hv; rw [hX id] at hv; cases hv
    isplitr
    · ipureintro; exact ⟨fun _ _ id v hv => (by rw [hX id] at hv; cases hv), HPF.2.1,
      fun _ _ _ id v hv => (by rw [hX id] at hv; cases hv)⟩
    ihave #Hsi : epochStartedIf (GF := GF) (lrnTime γr) ε (xS3 ∧ (lrnTime γr).nx = false ∧ dc ≠ chan.nil) $$ []
    · iunfold epochStartedIf; iright; iexists (τs, ms, D); iexact Hst
    iunfold epochEsMuW
    iexists Es.insert ε (τs, ms, D)
    iframe Hes HeeM Hsi
    ipureintro
    refine ⟨fun k S hk => ?_, fun _ _ _ id v hv => (by rw [hX id] at hv; cases hv),
      fun _ _ id v hv => (by rw [hX id] at hv; cases hv)⟩
    by_cases hkε : ε = k
    · omega
    · rw [GMap.lookup_insert_ne _ _ hkε] at hk; exact Nat.lt_succ_of_lt (HEs k S hk)
  · iunfold epochRec; iexists (lrnTime γr); iframe Hp Hst

/-- (#90 r23) **A lease not done gets a history** (empty if it had none), for its `.promote` append
(`lessorTimeMuQ_promote` takes its `xhistLb`). -/
theorem lessorTimeMuQ_hist (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (ε : Nat) (C : Prop) (τs : Rat) (D : Int)
    (mb : Int) (Dn : w64 → Prop) (id : w64) (E : CoPset) (hE : ↑lessorTimeN ⊆ E) (hdn : ¬ Dn id) :
    lessorRdInv (GF := GF) γl ∗ lessorTimeMuQ γl M dc ε C τs D mb Dn ⊢
      |={E}=> lessorTimeMuQ γl M dc ε C τs D mb Dn ∗ ∃ h : List XEntry, xhistLb γl id h := by
  unfold lessorTimeMuQ
  iintro ⟨#Hri, ⟨%γt, %X, %H, %s, %T, #Hp, Hep, HX, %HXM, Hxh, Hhs, %HXH, %HPF, HT, #Hs, Hpt, Hfz, Hes⟩⟩
  cases hid : H.lookup id with
  | some γh =>
    icases (BigSepM.bigSepM_lookup_acc
      (Φ := fun i y => xhistMu (GF := GF) γt.xh
        (promoteQ (sint.Z s) ε (dc ≠ chan.nil) ((T.lookup i).getD 0) (X.lookup i) C τs D mb (Dn i)) i y 1) hid).1
      $$ Hhs with ⟨Hb, Hacc⟩
    iunfold xhistMu at Hb
    icases Hb with ⟨#He, %h, Ha, %Hφ⟩
    imod (monoListLbOwn_nil (GF := GF) (A := XEntry) γh) with #Hlb
    ihave Hhs := Hacc $$ [Ha]
    · iunfold xhistMu; iframe He; iexists h
      isplitl [Ha]
      · iexact Ha
      ipureintro; exact Hφ
    imodintro
    isplitl [Hep HX Hxh Hhs HT Hpt Hfz Hes]
    · iexists γt, X, H, s, T; iframe Hp Hep HX Hxh Hhs HT Hs Hpt Hfz Hes; ipureintro
      exact ⟨HXM, HXH, HPF⟩
    iexists []
    iunfold xhistLb
    iexists γt, γh; iframe Hp He Hlb
  | none =>
    imod (xhist_new_core γl γt H id E hE hid) $$ [$Hri $Hp $Hxh] with ⟨%γh, Hxh, #He, Ha2, #Hlb⟩
    imodintro
    isplitl [Hep HX Hxh Hhs Ha2 HT Hpt Hfz Hes]
    · iexists γt, X, H.insert id γh, s, T
      iframe Hp Hep HX Hxh HT Hs Hpt Hfz Hes
      isplitr
      · ipureintro; exact HXM
      isplitl [Hhs Ha2]
      · iapply (BigSepM.bigSepM_insert
          (Φ := fun i y => xhistMu (GF := GF) γt.xh
            (promoteQ (sint.Z s) ε (dc ≠ chan.nil) ((T.lookup i).getD 0) (X.lookup i) C τs D mb (Dn i)) i y 1)
            hid).2
        iframe Hhs
        iunfold xhistMu
        iframe He
        iexists []
        isplitl [Ha2]
        · iexact Ha2
        ipureintro
        exact ⟨fun hd => absurd hd hdn, fun _ y hy => by cases hy⟩
      ipureintro
      refine ⟨fun k hk hd => ?_, HPF⟩
      by_cases hik : id = k
      · subst hik; simp
      · rw [GMap.lookup_insert_ne _ _ hik]; exact HXH k hk hd
    iexists []
    iunfold xhistLb
    iexists γt, γh; iframe Hp He Hlb

/-- (#90 r23) **A record write on a lease not done** (`Promote`'s refresh, before its `.promote` append): its
history has no entry of `ε` and asks nothing of the record. -/
theorem lessorTimeMuQ_update (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (ε : Nat) (C : Prop) (τs : Rat)
    (D : Int) (mb : Int) (Dn : w64 → Prop) (id : w64) (v w : w64 × w64) (E : CoPset) (hdn : ¬ Dn id) :
    lessorTimeMuQ (GF := GF) γl M dc ε C τs D mb Dn ∗ xexpFrag γl id 1 v ⊢
      |={E}=> lessorTimeMuQ γl M dc ε C τs D mb Dn ∗ xexpFrag γl id 1 w := by
  unfold lessorTimeMuQ
  iintro ⟨⟨%γt, %X, %H, %s, %T, #Hp, Hep, HX, %HXM, Hxh, Hhs, %HXH, %HPF, HT, #Hs, Hpt, Hfz, Hes⟩, Hx⟩
  iunfold xexpFrag at Hx
  icases Hx with ⟨%γt', #Hp', Hx⟩
  ihave %E' := lessorPinT_agree γl γt γt' $$ [$Hp $Hp']
  subst E'
  icombine HX Hx gives %Hl
  imod (ghost_map_update (GF := GF) (γ := γt.xe) w) $$ HX Hx with ⟨HX, Hx⟩
  ihave Hes := epochEsMuP_mono (GF := GF) γt ε _ (C → xWallOn Dn (X.insert id w))
    (fun h hC => xWallOn_insert (h hC) (fun _ hd => absurd hd hdn)) $$ Hes
  ihave Hhs := xhists_mono (GF := GF) γt.xh H _
    (fun k => promoteQ (sint.Z s) ε (dc ≠ chan.nil) ((T.lookup k).getD 0) ((X.insert id w).lookup k) C τs D mb
      (Dn k)) 1 ?_ $$ Hhs
  · intro k h hk
    by_cases hik : id = k
    · subst hik; exact ⟨fun hd => absurd hd hdn, hk.2⟩
    · rw [GMap.lookup_insert_ne _ _ hik]; exact hk
  imodintro
  isplitl [Hep HX Hxh Hhs HT Hpt Hfz Hes]
  · iexists γt, X.insert id w, H, s, T
    iframe Hp Hep HX Hxh Hhs HT Hs Hpt Hfz Hes
    ipureintro
    refine ⟨fun k => ?_, fun k hk hd => ?_, fun hS hdc k u hku hd => ?_, HPF.2.1,
      xMonoCap_insert HPF.2.2 (fun _ _ _ hz _ => absurd hdn hz)⟩
    · by_cases hk : id = k
      · subst hk; rw [← HXM id, Hl]; simp
      · rw [GMap.lookup_insert_ne _ _ hk]; exact HXM k
    · by_cases hik : id = k
      · subst hik; exact absurd hd hdn
      · rw [GMap.lookup_insert_ne _ _ hik] at hk; exact HXH k hk hd
    · by_cases hik : id = k
      · subst hik; exact absurd hd hdn
      · rw [GMap.lookup_insert_ne _ _ hik] at hku; exact HPF.1 hS hdc k u hku hd
  · iunfold xexpFrag; iexists γt; iframe Hp Hx

/-- (#90 r41) **`lessorTimeMuQ` at a larger clock bound** (`promoteQ_mb`): `Promote`'s loops raise it with their clock
bound (a `Remaining()` or a lease left alone in the second loop). -/
theorem lessorTimeMuQ_mb (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (ε : Nat) (C : Prop) (τs : Rat) (D : Int)
    (mb mb' : Int) (Dn : w64 → Prop) (hmb : mb ≤ mb') :
    lessorTimeMuQ (GF := GF) γl M dc ε C τs D mb Dn ⊢ lessorTimeMuQ γl M dc ε C τs D mb' Dn := by
  unfold lessorTimeMuQ
  iintro ⟨%γt, %X, %H, %s, %T, #Hp, Hep, HX, %HXM, Hxh, Hhs, %HXH, %HPF, HT, #Hs, Hpt, Hfz, Hes⟩
  ihave Hhs := xhists_mono (GF := GF) γt.xh H
    (fun id => promoteQ (sint.Z s) ε (dc ≠ chan.nil) ((T.lookup id).getD 0) (X.lookup id) C τs D mb (Dn id))
    (fun id => promoteQ (sint.Z s) ε (dc ≠ chan.nil) ((T.lookup id).getD 0) (X.lookup id) C τs D mb' (Dn id)) 1
    (fun _ _ q => promoteQ_mb hmb q) $$ Hhs
  iexists γt, X, H, s, T
  iframe Hp Hep HX Hxh Hhs HT Hs Hpt Hfz Hes
  ipureintro; exact ⟨HXM, HXH, HPF⟩

/-- (#90 r23) **`Promote`'s epoch bump on the tight share** (ruling (A); as `lessorTimeMu_bump`): under the write
lock, with the apply thread's half at `ε`, the epoch moves to `ε + 1` ((#90 r46, ledger 2026-12-09 r46) to any `n > ε`:
the server's claim number); the old epoch's primacy element is persisted
(`epochEnded`: the old `demotec` is closed, or was nil), the new epoch's is minted (no one minted it before:
`epochEeMu`), the new `demotec` `dc'` makes the lessor primary, and every history, all of an epoch `≤ ε`, is not
done (`lessorTimeMuQ … (fun _ => False)`). -/
theorem lessorTimeMuT_bump (γl : GName) (M : GMap w64 Loc) (dc dc' : GoChan) (ε n : Nat) (hn : ε < n) (C : Prop) (τs : Rat)
    (D : Int) (mb : Int) (E : CoPset) (hE : ↑lessorTimeN ⊆ E) (hdc' : dc' ≠ chan.nil) :
    lessorRdInv (GF := GF) γl ∗ lessorTimeMuT γl M dc 1 ∗ epochHalf γl ε ∗ xTtlsCapped M ⊢
      |={E}=> lessorTimeMuQ γl M dc' n C τs D mb (fun _ => False) ∗ epochHalf γl n ∗
        epochLb γl n ∗ epochEnded γl ε := by
  unfold lessorRdInv
  iintro ⟨⟨%γr, #HpR, -, -, #Hti⟩, Hmu, Hh, #Hcap⟩
  iunfold lessorTimeMuT at Hmu; iunfold lessorTimeMuX at Hmu
  icases Hmu with ⟨%γt, %ε0, %X, %H, %s, %T, #Hp, Hep, HX, %HXM, Hxh, Hhs, %HXH, %HPF, #HT, #Hs, Hpt, Hfz, Hes⟩
  ihave %HTc := xTtlTie_cap (GF := GF) M T $$ [$HT $Hcap]
  iunfold epochHalf at Hh
  icases Hh with ⟨%γt', #Hp', Ha⟩
  ihave %E := lessorPinT_agree γl γt γt' $$ [$Hp $Hp']
  subst E
  ihave %Eγ := lessorPinR_T γl γr γt $$ [$HpR $Hp]
  subst Eγ
  ihave %E2 := monoNatAuthOwn_agree (lrnTime γr).ep (1 : Qp).half (1 : Qp).half ε0 ε $$ Hep Ha
  obtain ⟨-, rfl⟩ := E2
  have hf := (monoNatAuthOwn_fractional (GF := GF) (lrnTime γr).ep ε0).fractional (1 : Qp).half (1 : Qp).half
  have hf' := (monoNatAuthOwn_fractional (GF := GF) (lrnTime γr).ep n).fractional (1 : Qp).half
    (1 : Qp).half
  rw [Qp.half_add_half] at hf hf'
  ihave Hfull := hf.2 $$ [Hep Ha]
  · iframe Hep Ha
  ihave Hup := mono_nat_own_update (GF := GF) (γ := (lrnTime γr).ep) n (by omega) $$ Hfull
  imod Hup with ⟨Hfull, #Hlb⟩
  icases hf'.1 $$ Hfull with ⟨H1, H2⟩
  imod (primTie_end (lrnTime γr) ε0 dc) $$ Hpt with #Hend
  iunfold epochEsMuW at Hes
  icases Hes with ⟨%Es, Hes, %HEs, -, HeeM, -⟩
  iunfold epochEeMu at HeeM
  icases HeeM with ⟨%Ee, HeeM, %HEe⟩
  iinv Hti with Hb Hclose
  all_goals (try exact hE)
  iunfold lessorTimeInv at Hb
  icases Hb with ⟨%H', %Sl, %Ee', %Es', %f, >Hxh', >Hsl, >Hee', >Hes', >Hfz', Hbs, >%HSlH, Hsls, Hwss⟩
  icases ghostMapAuth_agree_k (lrnTime γr).ee (1 : Qp).half (1 : Qp).half Ee Ee' $$ [$HeeM $Hee'] with
    ⟨%EE, HeeM, Hee'⟩
  subst EE
  have hgf := (ghostMapAuth_fractional (GF := GF) (lrnTime γr).ee Ee).fractional (1 : Qp).half (1 : Qp).half
  rw [Qp.half_add_half] at hgf
  ihave Heef := hgf.2 $$ [$HeeM $Hee']
  have hfresh : Ee.lookup n = none := by
    cases h : Ee.lookup n with
    | none => rfl
    | some u => have := HEe n u h; omega
  imod (ghost_map_insert (GF := GF) (γ := (lrnTime γr).ee) n () hfresh) $$ Heef with ⟨Heef, Hel⟩
  icases ((ghostMapAuth_fractional (GF := GF) (lrnTime γr).ee (Ee.insert n ())).fractional
      (1 : Qp).half (1 : Qp).half).1 $$ [Heef] with ⟨HeeM, Hee'⟩
  · rw [Qp.half_add_half]; iexact Heef
  imod Hclose $$ [Hxh' Hsl Hee' Hes' Hfz' Hbs Hsls Hwss] with -
  · inext
    iunfold lessorTimeInv
    iexists H', Sl, Ee.insert n (), Es', f
    iframe Hxh' Hsl Hee' Hes' Hfz' Hbs Hsls Hwss
    ipureintro; exact HSlH
  ihave Hhs := xhists_mono (GF := GF) (lrnTime γr).xh H
    (fun id => xTieAt (sint.Z s) ε0 (dc ≠ chan.nil) ((T.lookup id).getD 0) (X.lookup id))
    (fun id => promoteQ (sint.Z s) n (dc' ≠ chan.nil) ((T.lookup id).getD 0) (X.lookup id) C τs D mb False) 1
    (fun _ _ hk => ⟨fun hf => hf.elim, fun _ x hx => by have := hk.2 x hx; omega⟩) $$ Hhs
  imodintro
  isplitl [H1 HX Hxh Hhs Hel Hfz Hes HeeM]
  · iunfold lessorTimeMuQ
    iexists (lrnTime γr), X, H, s, T
    iframe Hp H1 HX Hxh Hhs HT Hs Hfz
    isplitr
    · ipureintro; exact HXM
    isplitr
    · ipureintro; exact fun _ _ hf => hf.elim
    isplitr
    · ipureintro; exact ⟨fun _ _ _ _ _ hf => hf.elim, fun hS _ id t hid ht => HTc id t hid ht hS,
      fun _ _ _ _ _ _ hz _ => (hz (fun h => h)).elim⟩
    isplitl [Hel]
    · unfold primTie; rw [if_neg hdc']; iexact Hel
    iunfold epochEsMuP
    iexists Es
    iframe Hes
    isplitr
    · ipureintro; intro k S hk; have := HEs k S hk; omega
    isplitr
    · ipureintro; exact fun _ _ _ _ _ hf => hf.elim
    iunfold epochEeMu
    iexists Ee.insert n ()
    iframe HeeM
    ipureintro
    intro k u hk
    by_cases hk1 : n = k
    · omega
    · rw [GMap.lookup_insert_ne _ _ hk1] at hk; have := HEe k u hk; omega
  isplitl [H2]
  · iunfold epochHalf; iexists (lrnTime γr); iframe Hp H2
  isplitr
  · iunfold epochLb; iexists (lrnTime γr); iframe Hp Hlb
  iunfold epochEnded; iexists (lrnTime γr); iframe Hp Hend

end promoteEnd

section promoteStart
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]

/-- **`Promote`'s epoch `ε` started** (#90 r18; persistent), by its first loop's first refresh, at the reading `s`
(`epochStart`, with the handover bound `D`): a reading of this boot, real time past it, at or before the clock bound
`m`, and, under S3, at least 1 (the second loop's `pileRange`). -/
def promoteStarted (γl : GName) (ε : Nat) (D : Int) (m : w64) : IProp GF :=
  iprop(∃ s : w64 × Nat, epochStart γl ε (s.2 : Rat) (sint.Z s.1) D ∗ xAnchor s ∗ realTimeLb s.2 ∗
    ⌜sint.Z s.1 ≤ sint.Z m ∧ (xS3 → 1 ≤ sint.Z s.1)⌝)

instance promoteStarted_persistent (γl : GName) (ε : Nat) (D : Int) (m : w64) :
    Persistent (promoteStarted (GF := GF) γl ε D m) := by
  unfold promoteStarted; infer_instance

/-- `promoteStarted` at a later clock bound. -/
theorem promoteStarted_le (γl : GName) (ε : Nat) (D : Int) {m m' : w64} (h : sint.Z m ≤ sint.Z m') :
    promoteStarted (GF := GF) γl ε D m ⊢ promoteStarted γl ε D m' := by
  unfold promoteStarted
  iintro ⟨%s, #Hs, #Hx, #Hr, %hs⟩
  iexists s
  iframe Hs Hx Hr
  ipureintro
  exact ⟨Int.le_trans hs.1 h, hs.2⟩

/-- An entry's anchor is a reading of this boot at the ambient clock semantics (as `leaseAnchor_some_reading`). -/
theorem xAnchor_reading (a : w64 × Nat) : xAnchor (GF := GF) a ⊢ Clock.bootReading a := by
  have hXl : HasExt clockExt := inferInstance
  unfold xAnchor
  iintro ⟨%S', %hok', %hX', H, -⟩
  have e : S' = _ := hX'.sem_eq.symm.trans hXl.sem_eq
  subst e
  iexact H

/-- (#90 r45, H1) **Real time is past an entry's anchor's reading**, at the ambient clock semantics. -/
theorem xAnchor_realTime (a : w64 × Nat) : xAnchor (GF := GF) a ⊢ realTimeLb (G := hG.goose_globalGS) a.2 := by
  have hXl : HasExt clockExt := inferInstance
  unfold xAnchor
  iintro ⟨%S', %hok', %hX', -, H⟩
  have e : S' = _ := hX'.sem_eq.symm.trans hXl.sem_eq
  subst e
  iexact H

/-- **Two anchors of this boot are within the drift bound** (#90 r18), under S3 (`Clock.readingDrift`): what
`promote_floor_first_at`/`promote_floor_piled_at` take of the epoch's start and a refresh's reading. -/
theorem xAnchor_pairOk (x y : w64 × Nat) :
    xAnchor (GF := GF) x ∗ xAnchor y ⊢ ⌜xS3 → Clock.clockPairOk x y⌝ := by
  iintro ⟨#Hx, #Hy⟩
  ihave #Hbx := xAnchor_reading x $$ Hx
  ihave #Hby := xAnchor_reading y $$ Hy
  ihave %Hd := Clock.readingDrift x y $$ [Hbx Hby]
  · isplitl [Hbx]
    · iexact Hbx
    · iexact Hby
  ipureintro
  intro hS
  exact Hd (hS _)

end promoteStart

/-! ### `Promote`'s piled refresh: a second `.promote` append (#90 r26) -/

section promoteRe
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]

/-- (#90 r26) **`epochMono_snoc` at one epoch**: an entry `x` of `ε` at least the epoch's last one (or a grant)
keeps the segment of `ε` growing. -/
theorem segIn_pairwise_snoc {h : List XEntry} {x : XEntry} {ε : Nat}
    (hm : (segIn h ε).Pairwise (fun x y => x.E ≤ y.E)) (hxe : x.ep = ε)
    (hx : x.kind ≠ .grant → ∀ y, lastInEpoch h ε = some y → y.E ≤ x.E) :
    (segIn (h ++ [x]) ε).Pairwise (fun x y => x.E ≤ y.E) := by
  subst hxe
  have hseg : segIn (h ++ [x]) x.ep = if x.kind = .grant then [x] else segIn h x.ep ++ [x] := by
    simp only [segIn]; rw [entriesIn_snoc_eq, lastSeg_snoc]
  rw [hseg]
  split
  · exact List.pairwise_singleton _ _
  · rename_i hk
    rw [List.pairwise_append]
    refine ⟨hm, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb
    rw [hb]
    cases hl : (segIn h x.ep).getLast? with
    | none =>
      have : segIn h x.ep = [] := List.getLast?_eq_none_iff.mp hl
      rw [this] at ha; cases ha
    | some y =>
      have hyx : y.E ≤ x.E := hx hk y (by rw [← segIn_getLast]; exact hl)
      have hay : a.E ≤ y.E := pw_le_last hm ha hl
      grind

/-- (#90 r26) **Two anchors are within the drift bound under S3** (`xAnchor_pairOk`) with no clock instance in
scope: the first anchor's own. -/
theorem xAnchor_pairOkX (x y : w64 × Nat) :
    xAnchor (GF := GF) x ∗ xAnchor y ⊢ ⌜xS3 → Clock.clockPairOk x y⌝ := by
  iintro ⟨#Hx, #Hy⟩
  iunfold xAnchor at Hx
  icases Hx with ⟨%S, %hok, %hX, #Hbx, -⟩
  letI := S; haveI := hok; haveI := hX
  ihave #Hby := xAnchor_reading y $$ Hy
  ihave %Hd := Clock.readingDrift x y $$ [Hbx Hby]
  · isplitl [Hbx]
    · iexact Hbx
    · iexact Hby
  ipureintro
  intro hS
  exact Hd (hS _)

/-- (#90 r26; note r25 (3)) **A piled refresh's `.promote` append** (`Promote`'s second loop, `ls:568`): the lease
`id`, already done (its first-loop `.promote` entry `z` the history's last), its record rewritten from `v0` to `v`
(the piled refresh's), gets the entry `x` of `ε`, anchored at the refresh's reading `a`. The tie moves to `x`; the
segment of `ε` grows under `C`: `z`'s anchor reading is at most `mb` (`promoteQ`), the new one at least `mb`
(`hmba`, the loops' clock bound), so the two readings are in order and, under S3 (`C → xS3`), within the drift
bound (`xAnchor_pairOkX`, `driftOk_of_pair_mono`); `z.m` is `v0`'s monotonic value (the tie, `v0` monotonic under
`C`), at most `x.m` (`hv0`), so `z.E ≤ x.E` (`reachBound_later_ge`). The floor is `hfl` (r18's per-refresh fact, as
`lessorTimeMuQ_promote`'s). No seal of the segment: it would be `z`'s, a `.promote` entry of `ε`, which has no
recorded start (`lessorTimeInv`'s seal conjunct, ledger 2026-12-09 r26). -/
theorem lessorTimeMuQ_repromote (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (ε : Nat) (C : Prop) (τs : Rat)
    (D : Int) (mb mb' : Int) (Dn : w64 → Prop) (id : w64) (l : Loc) (tw s0 : w64) (v0 v : w64 × w64)
    (a : w64 × Nat) (x : XEntry) (E : CoPset) (hE : ↑lessorTimeN ⊆ E) (hdn : Dn id) (hmb : mb ≤ mb')
    (hamb : sint.Z a.1 ≤ mb') (hmba : mb ≤ sint.Z a.1) (hMl : M.lookup id = some l) (hdc : dc ≠ chan.nil)
    (hxe : x.ep = ε) (hxk : x.kind = .promote) (hxok : entryOk x) (hxa : x.a = a) (hxt : x.t = sint.Z tw)
    (hxm : if xvMono v then x.m = sint.Z v.2 + sint.Z s0 else 2 ^ 62 ≤ x.m)
    (hfl : C → floorOk τs D x) (hw : xS3 → v ≠ xvForever)
    (hwall : C → xS3 → v ≠ xvForever → ¬ xvMono v → xWall v)
    (hC3 : C → xS3) (hv0 : xS3 → xvMono v0 ∧ sint.Z v0.2 + sint.Z s0 ≤ x.m)
    (hvm : xS3 → v ≠ xvForever → xvMono v ∨ xWall v) :
    lessorRdInv (GF := GF) γl ∗ lessorTimeMuQ γl M dc ε C τs D mb Dn ∗ xexpFrag γl id 1 v0 ∗
      lsF go!"ttl" l ↦□ tw ∗ globalAddr _root_.Perennial.time.startNano ↦□ s0 ∗ xAnchor a ∗ lessorWp γl id ε ∗
      (∃ (i : Nat) (σ : LSnap), lessorAt γl i σ ∗ ⌜(σ.1.lookup id).isSome⌝) ∗ ▷ ttlRec γl id (sint.Z tw) ⊢
      |={E}=> lessorTimeMuQ γl M dc ε C τs D mb' Dn ∗ xexpFrag γl id 1 v ∗
        ∃ h : List XEntry, xhistLb γl id (h ++ [x]) := by
  iintro ⟨#Hri, Hmu, Hx, #Htw, #Hs0, #Hax, #Hwp, #Hwit, #Httl⟩
  iunfold lessorTimeMuQ at Hmu
  icases Hmu with ⟨%γt, %X, %H, %s, %T, #Hp, Hep, HX, %HXM, Hxh, Hhs, %HXH, %HPF, HT, #Hs, Hpt, Hfz, Hes⟩
  icombine Hs Hs0 gives %Es
  subst Es
  iunfold xexpFrag at Hx
  icases Hx with ⟨%γt', #Hp', Hx⟩
  ihave %E' := lessorPinT_agree γl γt γt' $$ [$Hp $Hp']
  subst E'
  icombine HX Hx gives %Hl
  obtain ⟨γh, hid⟩ := Option.isSome_iff_exists.mp (HXH id (by rw [Hl]; rfl) hdn)
  icases (xTtlTie_lookup (GF := GF) M T id l tw hMl) $$ [$HT $Htw] with ⟨HT, %HTt⟩
  icases (BigSepM.bigSepM_delete
    (Φ := fun i y => xhistMu (GF := GF) γt.xh
      (promoteQ (sint.Z s) ε (dc ≠ chan.nil) ((T.lookup i).getD 0) (X.lookup i) C τs D mb (Dn i)) i y 1) hid).1
      $$ Hhs with ⟨Hb, Hhs⟩
  iunfold xhistMu at Hb
  icases Hb with ⟨#He, %h1, Hm, %Hq⟩
  obtain ⟨⟨htie, hbelow⟩, hpf, z, hz, hze, hzk, hzmb⟩ := Hq.1 hdn
  have hzl : lastInEpoch h1 ε = some z := by rw [← hze]; exact lastInEpoch_of_getLast hz
  -- (#90 Session 62) under S3 (not only `C`): `z`'s deadline at most `x`'s, with the same TTL (the tie's)
  have hzmS : xS3 → z.m ≤ x.m ∧ z.t = x.t := by
    intro hS
    obtain ⟨hmo, hle⟩ := hv0 hS
    rcases htie v0 Hl hS with hF | ⟨hnm, -⟩ | ⟨-, -, y, hy, -, hym, hyt⟩
    · rw [hF] at hmo; exact absurd hmo xvMono_forever
    · exact absurd hmo hnm
    · rw [hz] at hy; cases hy
      refine ⟨by omega, ?_⟩
      rw [hxt, hyt, HTt]; rfl
  have hzm : C → z.m ≤ x.m := fun hC => (hzmS (hC3 hC)).1
  iunfold epochEsMuP at Hes
  icases Hes with ⟨%Es0, Hes, %HEs0, %HCW, HeeM⟩
  have hfresh : Es0.lookup ε = none := by
    cases h : Es0.lookup ε with
    | none => rfl
    | some S => exact absurd (HEs0 ε S h) (Nat.lt_irrefl ε)
  ihave #Httlx : ▷ ttlRec (GF := GF) γl id x.t $$ []
  · rw [hxt]; iexact Httl
  imod (xhist_append_coreR γl γt H id γh h1 x E hE hid none (Or.inl rfl) Es0 (C → z.E ≤ x.E)
      (fun _ => by rw [hxe]; exact hfresh) (fun h => by rw [hxk] at h; cases h)
      (fun h => by rw [hxk] at h; cases h))
    $$ [$Hri $Hp $Hxh $Hm $Hfz $Hes $Httlx] with ⟨Hxh, Hm, #Hlb, Hfz, Hes, %Hzx⟩
  · isplitl []
    · iintro Hl1
      icases (BigSepL.bigSepL_mem_acc (Φ := fun y => iprop(⌜entryOk y⌝ ∗ xAnchor (GF := GF) y.a ∗
          xPayload γl id y ∗ ttlRec γl id y.t)) (List.mem_of_getLast? hz)) $$ Hl1 with ⟨⟨%hzE, #Hza, #Hzp, #Hzt⟩, Hacc⟩
      ihave Hl1 := Hacc $$ []
      · isplitr
        · ipureintro; exact hzE
        isplitr
        · iexact Hza
        iframe Hzp Hzt
      ihave %Hpair := xAnchor_pairOkX (GF := GF) z.a a $$ [$Hza $Hax]
      isplitl [Hl1]
      · iexact Hl1
      isplitr
      · rw [hxa]; iexact Hax
      isplitr
      · rw [xPayload_promote γl id x hxk, hxe]; isplitr
        · iexact Hwp
        isplitr
        · iexact Hwit
        ihave #Hzb := xPayload_ext γl id z $$ [$Hza $Hzp]
        icases Hzb with ⟨%b, #Hb, %hb⟩
        iexists b; iframe Hb; ipureintro
        intro hS; have h1 := hb hS; have h2 := hzmS hS; rw [← h2.2]; omega
      isplitr
      · ipureintro
        refine ⟨hxok, fun S hS => ?_, fun τs' ms' D' hS => ?_⟩
        · rw [hxe, hfresh] at hS; cases hS
        · rw [hxe, hfresh] at hS; cases hS
      ipureintro
      intro hC
      have hd : Clock.driftOk z.a a :=
        driftOk_of_pair_mono (by have := hzmb hC; omega) (Hpair (hC3 hC))
      have hge := reachBound_later_ge hd (hzm hC)
      have e1 : z.E = Clock.reachBound z.a z.m := hzE
      have e2 : x.E = Clock.reachBound x.a x.m := hxok
      rw [e1, e2, hxa]; exact hge
    iintro %_ %sx %_ %hl %hsp
    rw [hxe, hzl] at hl
    cases hl
    rw [hxe, hfresh] at hsp
    exact absurd (hsp hzk) (by simp)
  ihave Hes : epochEsMuP (GF := GF) γt ε (C → xWallOn Dn (X.insert id v)) $$ [Hes HeeM]
  · iunfold epochEsMuP; iexists Es0; iframe Hes HeeM; ipureintro
    exact ⟨HEs0, fun hC => xWallOn_insert (HCW hC) (fun hS _ hne hnm => hwall hC hS hne hnm)⟩
  imod (ghost_map_update (GF := GF) (γ := γt.xe) v) $$ HX Hx with ⟨HX, Hx⟩
  have hxg : x.kind ≠ .grant := by rw [hxk]; intro h; cases h
  ihave Hhs := xhists_mono_del (GF := GF) γt.xh H id _
    (fun k => promoteQ (sint.Z s) ε (dc ≠ chan.nil) ((T.lookup k).getD 0) ((X.insert id v).lookup k) C τs D mb'
      (Dn k)) 1
    (fun k l hne hk => by rw [GMap.lookup_insert_ne _ _ hne]; exact promoteQ_mb hmb hk) $$ Hhs
  imodintro
  isplitl [Hep HX Hxh Hhs Hm HT Hpt Hfz Hes]
  · iunfold lessorTimeMuQ
    iexists γt, X.insert id v, H, s, T
    iframe Hp Hep HX Hxh HT Hs Hpt Hfz Hes
    isplitr
    · ipureintro
      intro k
      by_cases hk : id = k
      · subst hk; rw [← HXM id, Hl]; simp
      · rw [GMap.lookup_insert_ne _ _ hk]; exact HXM k
    isplitl [Hhs Hm]
    · iapply (BigSepM.bigSepM_delete
        (Φ := fun i y => xhistMu (GF := GF) γt.xh
          (promoteQ (sint.Z s) ε (dc ≠ chan.nil) ((T.lookup i).getD 0) ((X.insert id v).lookup i) C τs D mb'
            (Dn i)) i y 1) hid).2
      iframe Hhs
      iunfold xhistMu
      iframe He
      iexists h1 ++ [x]
      isplitl [Hm]
      · iexact Hm
      ipureintro
      refine ⟨fun _ => ⟨xTieAt_insert_eq X id v _
          (xTie_snoc h1 x hdc hxe hxm (by rw [HTt]; exact hxt)) (epochBelow_snoc hbelow hxe),
        fun hC => ⟨segIn_pairwise_snoc (hpf hC).1 hxe (fun _ y hy => by rw [hzl] at hy; cases hy; exact Hzx hC),
          epochFloor_snoc h1 x ε τs D (hpf hC).2 (fun _ _ => hfl hC)⟩,
        x, by simp, hxe, hxk, fun _ => by rw [hxa]; exact hamb⟩,
        fun hnd => absurd hdn hnd⟩
    isplitr
    · ipureintro
      intro k hk hd
      by_cases hik : id = k
      · subst hik; rw [hid]; rfl
      · rw [GMap.lookup_insert_ne _ _ hik] at hk; exact HXH k hk hd
    ipureintro
    refine ⟨fun hS hdc' k v' hkv hd => ?_, HPF.2.1,
      xMonoCap_insert HPF.2.2 (fun hS _ _ _ hf => hvm hS hf)⟩
    by_cases hik : id = k
    · subst hik; simp at hkv; subst hkv; exact hw hS
    · rw [GMap.lookup_insert_ne _ _ hik] at hkv; exact HPF.1 hS hdc' k v' hkv hd
  isplitl [Hx]
  · iunfold xexpFrag; iexists γt; iframe Hp Hx
  iexists h1
  iunfold xhistLb
  iexists γt, γh; iframe Hp He Hlb

end promoteRe

/-! ### (#90 r29) §2.1's seal post: the segment's first entry, its payload and the epoch's start -/

section sealPost
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]

/-- (#90 r29) **An entry of the history, read from the time invariant** (a later credit strips the invariant's `▷`):
its payload (`Wp` for a `.promote` entry, `Wg` for a `.grant`), and, for a `.promote` entry of an epoch whose start
is recorded at `(τs, ms, D)`, the start's reading (`xStartA`): `epochStart`; (#90 r45) and, in the same opening, a
second entry `y`'s bound and anchor (`entryOk`, `xAnchor`: the seal's `x.E ≤ τn`). -/
theorem xhist_entry_read (γl : GName) (id : w64) (h : List XEntry) (x y : XEntry) (τs : Rat) (ms D : Int)
    (E : CoPset) (hE : ↑lessorTimeN ⊆ E) (hx : x ∈ h) (hy : y ∈ h) :
    lessorRdInv (GF := GF) γl ∗ £ 1 ∗ xhistLb γl id h ∗ epochRec γl x.ep τs ms D ⊢
      |={E}=> ⌜entryOk y⌝ ∗ xAnchor y.a ∗ xPayload γl id x ∗ ttlRec γl id x.t ∗ ttlRec γl id y.t ∗
        (⌜x.kind ≠ .promote⌝ ∨ epochStart γl x.ep τs ms D) := by
  unfold lessorRdInv xhistLb epochRec
  iintro ⟨⟨%γr, #HpR, -, -, #Hti⟩, Hlc, ⟨%γt, %γh, #Hp, #He, #Hlb⟩, ⟨%γt2, #Hp2, #HS⟩⟩
  ihave %Eγ := lessorPinR_T γl γr γt $$ [$HpR $Hp]
  subst Eγ
  ihave %Eγ2 := lessorPinR_T γl γr γt2 $$ [$HpR $Hp2]
  subst Eγ2
  iinv Hti with Hb Hclose
  all_goals (try exact hE)
  iunfold lessorTimeInv at Hb
  icases Hb with ⟨%H, %Sl, %Ee, %Es, %f, >Hxh, >Hsl, >Hee, >Hes, >Hfz, Hbs, >%HSlH, Hsls, Hwss⟩
  ihave %HSE := ghost_map_lookup $$ Hes HS
  ihave %HH := ghost_map_lookup $$ Hxh He
  ihave Hbs := (BigSepM.bigSepM_later (PROP := IProp GF)).1 $$ Hbs
  icases (BigSepM.bigSepM_lookup_acc HH).1 $$ Hbs with ⟨Hb, Hacc⟩
  imod lc_fupd_elim_later $$ Hlc Hb with Hb
  icases Hb with ⟨%hc, Hi, Hok, %Hslf⟩
  ihave %Hpre := mono_list_auth_lb_valid γh _ hc h $$ Hi Hlb
  have hxc : x ∈ hc := Hpre.2.subset hx
  have hyc : y ∈ hc := Hpre.2.subset hy
  iunfold xhistOk at Hok
  icases Hok with ⟨%Hok1, Hl, Hsa⟩
  icases (BigSepL.bigSepL_mem_acc (Φ := fun y => iprop(⌜entryOk y⌝ ∗ xAnchor (GF := GF) y.a ∗
      xPayload γl id y ∗ ttlRec γl id y.t)) hxc) $$ Hl with ⟨⟨%hxE, #Hxa, #Hxp, #Hxt⟩, Hlacc⟩
  ihave Hl := Hlacc $$ []
  · iframe Hxa Hxp Hxt; ipureintro; exact hxE
  icases (BigSepL.bigSepL_mem_acc (Φ := fun y => iprop(⌜entryOk y⌝ ∗ xAnchor (GF := GF) y.a ∗
      xPayload γl id y ∗ ttlRec γl id y.t)) hyc) $$ Hl with ⟨⟨%hyE, #Hya, #Hyp, #Hyt⟩, Hlacc⟩
  ihave Hl := Hlacc $$ []
  · iframe Hya Hyp Hyt; ipureintro; exact hyE
  icases (BigSepL.bigSepL_mem_acc (Φ := fun y => xStartA (GF := GF) Es y) hxc) $$ Hsa with ⟨#Hxs, Hsacc⟩
  ihave Hsa := Hsacc $$ Hxs
  ihave Hbs := Hacc $$ [Hi Hl Hsa]
  · inext; iexists hc; iframe Hi; isplitl
    · iunfold xhistOk; iframe Hl Hsa; ipureintro; exact Hok1
    ipureintro; exact Hslf
  imod Hclose $$ [Hxh Hsl Hee Hes Hfz Hbs Hsls Hwss] with -
  · inext
    iunfold lessorTimeInv
    iexists H, Sl, Ee, Es, f
    iframe Hxh Hsl Hee Hes Hfz Hbs Hsls Hwss
    ipureintro; exact HSlH
  imodintro
  isplitr
  · ipureintro; exact hyE
  iframe Hya Hxp Hxt Hyt
  iunfold xStartA at Hxs
  icases Hxs with (%hn | ⟨%τs', %ms', %D', %a, %ha, #Ha⟩)
  · rcases hn with hn | hn
    · ileft; ipureintro; exact hn
    · rw [HSE] at hn; cases hn
  · iright
    obtain ⟨hl, ha1, ha2⟩ := ha
    rw [HSE] at hl
    cases hl
    iunfold epochStart
    iexists (lrnTime γr); iframe Hp HS
    iexists a; iframe Ha; ipureintro; exact ⟨ha1, ha2⟩

/-- (#90 r29) **`Expired`'s seal mint with §2.1's post** (`lessorTimeMuT_seal`, then `xhist_entry_read` at the
sealed segment's first entry, one later credit): the seal, its history, the epoch's recorded start, and the segment's
first entry `x0`: a `.promote` entry (the epoch's first: the lease was live when the epoch began, `□ Wp`), with the
start's reading (`epochStart`, r29: a `.promote` entry exists only for a `Promote` over a non-empty map, which records
its start at its first reading) and the seal at least the floor; or a `.grant` (`□ Wg`: granted in the epoch). -/
theorem lessorTimeMuT_sealP (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (q qv : Qp) (id : w64) (v : w64 × w64)
    (s0 : w64) (c : Nat) (E : CoPset) (hE : ↑lessorTimeN ⊆ E) (hS : xS3) (hv : xvMono v)
    (h62 : sint.Z v.2 + sint.Z s0 < 2 ^ 62) :
    lessorRdInv (GF := GF) γl ∗ £ 1 ∗ lessorTimeMuT γl M dc q ∗ xexpFrag γl id qv v ∗ epochLb γl c ∗
        globalAddr _root_.Perennial.time.startNano ↦□ s0 ∗ xClockPast (sint.Z v.2 + sint.Z s0) ∗ lessorNx γl false ⊢
      |={E}=> lessorTimeMuT γl M dc q ∗ xexpFrag γl id qv v ∗
        ∃ (ε : Nat) (x : XEntry) (h : List XEntry), ⌜c ≤ ε⌝ ∗ sealed γl id ε (segIdx h ε) x ∗ xhistLb γl id h ∗
          ⌜lastInEpoch h ε = some x ∧ x.m = sint.Z v.2 + sint.Z s0⌝ ∗ ⌜entryOk x⌝ ∗ xAnchor x.a ∗ ttlRec γl id x.t ∗
          ∃ (τs : Rat) (ms D : Int) (x0 : XEntry), epochRec γl ε τs ms D ∗ ⌜segFirst h ε = some x0⌝ ∗
            ((⌜x0.kind = .promote ∧ firstInEpoch h ε = some x0 ∧ floorOk τs D x⌝ ∗ □ lessorWp γl id ε ∗
                epochStart γl ε τs ms D) ∨
              (∃ τ0 : Rat, ⌜x0.kind = .grant ∧ τ0 ≤ (x0.a.2 : Rat) ∧
                  (xS3 → sint.Z x0.a.1 + x0.t * 1000000000 ≤ x0.m)⌝ ∗ □ lessorWg γl id ε τ0 ∗ ttlRec γl id x0.t)) := by
  iintro ⟨#Hri, Hlc, Hmu, Hx, #Hc, #Hs0, #Hcp, #Hnx⟩
  imod (lessorTimeMuT_seal γl M dc q qv id v s0 c E hE hS hv h62) $$ [$Hri $Hmu $Hx $Hc $Hs0 $Hcp $Hnx] with
    ⟨Hmu, Hx, %ε, %x, %h, %hcε, #Hsl, #Hlb, %hl, %τs, %ms, %D, %x0, #Hrec, %hx0⟩
  obtain ⟨hf, hk, hfl⟩ := hx0
  have hme : x0 ∈ h ∧ decide (x0.ep = ε) = true :=
    List.mem_filter.1 (mem_of_mem_lastSeg (List.mem_of_mem_head? hf))
  have hx0h : x0 ∈ h := hme.1
  have hx0e : x0.ep = ε := by simpa using hme.2
  ihave #Hrec' : epochRec (GF := GF) γl x0.ep τs ms D $$ []
  · rw [hx0e]; iexact Hrec
  have hxh : x ∈ h := (List.mem_filter.1 (List.mem_of_getLast? hl.1)).1
  imod (xhist_entry_read γl id h x0 x τs ms D E hE hx0h hxh) $$ [$Hri $Hlc $Hlb $Hrec'] with
    ⟨%hxE, #Hxa, #Hpl, #Ht0, #Htx, Hst⟩
  imodintro
  iframe Hmu Hx
  iexists ε, x, h
  iframe Hsl Hlb Hxa
  isplitr
  · ipureintro; exact hcε
  isplitr
  · ipureintro; exact hl
  isplitr
  · ipureintro; exact hxE
  isplitr
  · iexact Htx
  iexists τs, ms, D, x0
  iframe Hrec
  isplitr
  · ipureintro; exact hf
  rcases hk with hk | ⟨hk, hfi⟩
  · iright
    have e : xPayload (GF := GF) γl id x0 =
        iprop((∃ τ0 : Rat, ⌜τ0 ≤ (x0.a.2 : Rat) ∧ (xS3 → sint.Z x0.a.1 + x0.t * 1000000000 ≤ x0.m)⌝ ∗
          lessorWg γl id ε τ0) ∗ ∃ (i : Nat) (σ : LSnap), lessorAt γl i σ ∗ ⌜(σ.1.lookup id).isSome⌝) := by
      unfold xPayload; rw [hk, hx0e]
    ihave #Hw : (∃ τ0 : Rat, ⌜τ0 ≤ (x0.a.2 : Rat) ∧ (xS3 → sint.Z x0.a.1 + x0.t * 1000000000 ≤ x0.m)⌝ ∗
        lessorWg (GF := GF) γl id ε τ0) ∗ ∃ (i : Nat) (σ : LSnap), lessorAt γl i σ ∗ ⌜(σ.1.lookup id).isSome⌝ $$ [Hpl]
    · rw [← e]; iexact Hpl
    icases Hw with ⟨⟨%τ0, %hτ0, #Hw⟩, -⟩
    iexists τ0
    isplitr
    · ipureintro; exact ⟨hk, hτ0.1, hτ0.2⟩
    isplitr
    · imodintro; iexact Hw
    iexact Ht0
  · ileft
    icases Hst with (%hn | #Hst)
    · exact absurd hk hn
    isplitr
    · ipureintro
      exact ⟨hk, hfi, hfl ⟨x0, hf, hk⟩⟩
    ihave #Hw : lessorWp (GF := GF) γl id ε $$ [Hpl]
    · rw [← hx0e]; iapply (xPayload_promote_wp γl id x0 hk); iexact Hpl
    isplitr
    · imodintro; iexact Hw
    ihave #Hst2 : epochStart (GF := GF) γl ε τs ms D $$ [Hst]
    · rw [← hx0e]; iexact Hst
    iexact Hst2

end sealPost

/-! ### The share at `NewLessor` (#90 r31, the swap): every recovered lease at `forever` -/

section alloc
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]

/-- **The recovered leases' records, at `forever`, with their TTLs** (as `xe_record_all`; `leaseMeta0`'s expiry is
the zero `Time`): each new record is `forever`, and the TTL map `T` holds each lease's `ttl`. -/
theorem xe_record_allT (γl : GName) (γt : LessorTimeNames) (M' : GMap w64 Loc) :
    ∀ X : GMap w64 (w64 × w64), (∀ id, (M'.lookup id).isSome → X.lookup id = none) →
      lessorPinT (GF := GF) γl γt ∗ ghostMapAuth γt.xe 1 X ∗ ([∗map] id ↦ l ∈ M', leaseMeta0 γl id l 1) ⊢
      |==> ∃ (X' : GMap w64 (w64 × w64)) (T : GMap w64 Int), ghostMapAuth γt.xe 1 X' ∗
        ⌜∀ id, (X'.lookup id).isSome = ((X.lookup id).isSome || (M'.lookup id).isSome)⌝ ∗
        ⌜∀ id v, X'.lookup id = some v → X.lookup id = some v ∨ v = xvForever⌝ ∗
        xTtlTie M' T ∗ [∗map] id ↦ l ∈ M', leaseMeta γl id l 1 := by
  induction M' using GMap.map_ind with
  | h0 =>
    intro X _
    iintro ⟨-, HX, -⟩
    imodintro
    iexists X, ∅
    iframe HX
    isplitr
    · ipureintro; intro id; simp
    isplitr
    · ipureintro; intro id v h; exact Or.inl h
    isplitr
    · iunfold xTtlTie; iapply BigSepM.bigSepM_empty.2; itrivial
    · iapply BigSepM.bigSepM_empty.2; itrivial
  | hins k v m hk ih =>
    intro X hX
    iintro ⟨#Hp, HX, Hm⟩
    icases (BigSepM.bigSepM_insert (Φ := fun i x => leaseMeta0 (GF := GF) γl i x 1) hk).1 $$ Hm with ⟨Hv, Hm⟩
    have hX' : ∀ id, (m.lookup id).isSome → X.lookup id = none := fun id h => by
      apply hX id
      by_cases hki : k = id
      · subst hki; simp [GMap.lookup_insert]
      · rw [GMap.lookup_insert_ne _ _ hki]; exact h
    imod (ih X hX') $$ [HX Hm] with ⟨%X', %T, HX, %HX', %HXv, HT, Hm⟩
    · iframe Hp HX Hm
    have hk' : X'.lookup k = none := by
      have h1 := HX' k
      have h2 : X.lookup k = none := hX k (by simp [GMap.lookup_insert])
      rw [h2, hk] at h1
      simpa using h1
    iunfold leaseMeta0 at Hv
    icases Hv with ⟨#HID, ⟨%t, #Ht⟩, Hc, Hr, ⟨%oa, He, Ha⟩, #Hg⟩
    imod (ghost_map_insert (GF := GF) (γ := γt.xe) k (xv (zero_val _root_.Perennial.time.Time)) hk') $$ HX
      with ⟨HX, Hx⟩
    ihave HT := xTtlTie_insert m T k v t hk $$ [$HT $Ht]
    imodintro
    iexists X'.insert k (xv (zero_val _root_.Perennial.time.Time)), T.insert k (sint.Z t)
    iframe HX HT
    isplitr
    · ipureintro
      intro id
      by_cases hki : k = id
      · subst hki; simp [GMap.lookup_insert]
      · rw [GMap.lookup_insert_ne _ _ hki, GMap.lookup_insert_ne _ _ hki]; exact HX' id
    isplitr
    · ipureintro
      intro id w hw
      by_cases hki : k = id
      · subst hki; rw [GMap.lookup_insert] at hw; simp at hw; exact Or.inr hw.symm
      · rw [GMap.lookup_insert_ne _ _ hki] at hw; exact HXv id w hw
    iapply (BigSepM.bigSepM_insert (Φ := fun i x => leaseMeta (GF := GF) γl i x 1) hk).2
    iframe Hm
    iunfold leaseMeta
    iframe HID Hc Hr Hg
    isplitr
    · iexists t; iexact Ht
    iexists (zero_val _root_.Perennial.time.Time), oa
    iframe He Ha
    iunfold xexpFrag
    iexists γt; iframe Hp Hx


/-- (#90 r32) **`Recover`'s records under the ties** (as `lessorTimeMu_recover`): not primary (`Recover`'s caller holds
`epochEnded`, `lessorTimeMuT_ended`), the old map's records go and the recovered leases' are made, all `forever`, with
their TTLs; every history keeps its epoch bound, and its tie holds of a `forever` record or none. -/
theorem lessorTimeMuT_recover (γl : GName) (M M' : GMap w64 Loc) :
    lessorTimeMuT (GF := GF) γl M chan.nil 1 ∗ ([∗map] id ↦ l ∈ M, leaseMeta γl id l 1) ∗
      ([∗map] id ↦ l ∈ M', leaseMeta0 γl id l 1) ⊢
      |==> (lessorTimeMuT γl M' chan.nil 1 ∗ [∗map] id ↦ l ∈ M', leaseMeta γl id l 1) := by
  unfold lessorTimeMuT lessorTimeMuX
  iintro ⟨⟨%γt, %ε, %X, %H, %s, %T, #Hp, Hep, HX, %HXM, Hxh, Hhs, %HXH, %HPF, HT, #Hs, Hpt, Hfz, Hes⟩, Hold, Hnew⟩
  imod (xe_unrecord_all (GF := GF) γl γt M X) $$ [HX Hold] with ⟨%X1, HX, %HX1⟩
  · iframe Hp HX Hold
  have h0 : ∀ id, X1.lookup id = none := fun id => by
    have h2 := HX1 id
    rw [HXM id] at h2
    cases h3 : X1.lookup id with
    | none => rfl
    | some _ => rw [h3] at h2; cases hm : (M.lookup id).isSome <;> simp_all
  imod (xe_record_allT (GF := GF) γl γt M' X1 (fun id _ => h0 id)) $$ [HX Hnew]
    with ⟨%X2, %T2, HX, %HX2, %HX2v, HT2, Hnew⟩
  · iframe Hp HX Hnew
  have hf : ∀ k v, X2.lookup k = some v → v = xvForever := fun k v hv => by
    rcases HX2v k v hv with h | h
    · rw [h0 k] at h; cases h
    · exact h
  ihave Hhs := xhists_mono (GF := GF) γt.xh H _
    (fun k => xTieAt (sint.Z s) ε (chan.nil ≠ chan.nil) ((T2.lookup k).getD 0) (X2.lookup k)) 1 ?_ $$ Hhs
  · intro k l hk; exact ⟨fun v hv => (by rw [hf k v hv]; exact xTie_forever _ _ _ _ l), hk.2⟩
  ihave Hes := epochEsMuW_mono (GF := GF) γt 1 ε _ (xWallOk X2)
    (fun _ => by
      unfold xWallOk xWallOn
      intro _ id v hv _ hne
      exact absurd (hf id v hv) hne) $$ Hes
  imodintro
  iframe Hnew
  iexists γt, ε, X2, H, s, T2
  iframe Hp Hep HX Hxh Hhs HT2 Hs Hpt Hfz Hes
  ipureintro
  refine ⟨fun id => ?_, fun k v hv hne => absurd (hf k v hv) hne, fun _ h => absurd rfl h,
    xTtlCap_nil M' T2, fun _ _ h => absurd rfl h⟩
  rw [HX2 id, h0 id]
  simp

/-- **`NewLessor`'s time share** (`lessorTimeMu_alloc` with the ties): the epoch `0`, not primary (`demotec` nil, the
epoch's primacy element persisted: `primTie`), no history, every recovered lease at `forever`, `startNano`'s value,
the freeze's half at `none`, no start. -/
theorem lessorTimeMuT_alloc (γl : GName) (γt : LessorTimeNames) (M' : GMap w64 Loc) (s : w64) :
    lessorPinT (GF := GF) γl γt ∗ monoNatAuthOwn γt.ep (1 : Qp).half 0 ∗
      ghostMapAuth γt.xe 1 (∅ : GMap w64 (w64 × w64)) ∗ ghostMapAuth γt.xh (1 : Qp).half (∅ : GMap w64 GName) ∗
      ghostMapAuth γt.es (1 : Qp).half (∅ : GMap Nat (Rat × Int × Int)) ∗
      ghostMapAuth γt.ee (1 : Qp).half ((∅ : GMap Nat Unit).insert 0 ()) ∗ (0 ↪[γt.ee]□ ()) ∗
      dghostVar γt.fz (DFrac.own (1 : Qp).half) (none : Option w64) ∗
      globalAddr _root_.Perennial.time.startNano ↦□ s ∗
      ([∗map] id ↦ l ∈ M', leaseMeta0 γl id l 1) ⊢
      |==> (lessorTimeMuT γl M' chan.nil 1 ∗ [∗map] id ↦ l ∈ M', leaseMeta γl id l 1) := by
  iintro ⟨#Hp, Hep, HX, Hxh, Hes, Hee, #Hee0, Hfz, #Hs, Hnew⟩
  imod (xe_record_allT γl γt M' ∅ (fun _ _ => rfl)) $$ [HX Hnew] with ⟨%X2, %T, HX, %HX2, %HXv, #HT, Hnew⟩
  · iframe Hp HX Hnew
  imodintro
  iframe Hnew
  iunfold lessorTimeMuT
  iunfold lessorTimeMuX
  iexists γt, 0, X2, ∅, s, T
  iframe Hp Hep HX Hxh HT Hs Hfz
  isplitr
  · ipureintro; intro id; rw [HX2 id]; simp
  isplitr
  · iapply (BigSepM.bigSepM_empty (PROP := IProp GF)).2; itrivial
  isplitr
  · ipureintro; intro id v hv hne
    rcases HXv id v hv with h | h
    · simp at h
    · exact absurd h hne
  isplitr
  · ipureintro; exact ⟨fun _ hdc => absurd rfl hdc, xTtlCap_nil M' T, fun _ _ hdc => absurd rfl hdc⟩
  isplitr
  · iapply primTie_nil_intro; iexact Hee0
  iunfold epochEsMuW
  iexists ∅
  iframe Hes
  isplitr
  · ipureintro; intro k S hk; simp at hk
  isplitr
  · ipureintro
    refine ⟨fun S hS => by simp at hS, fun _ _ id v hv _ hne => ?_⟩
    rcases HXv id v hv with h | h
    · simp at h
    · exact absurd h hne
  isplitl [Hee]
  · iunfold epochEeMu
    iexists (∅ : GMap Nat Unit).insert 0 ()
    iframe Hee
    ipureintro; intro k u hk
    by_cases h0 : (0 : Nat) = k
    · omega
    · rw [GMap.lookup_insert_ne _ _ h0] at hk; simp at hk
  iunfold epochStartedIf; ileft; ipureintro; intro h; exact h.2.2 rfl

end alloc

/-! ### `Renew`'s readers (#90 r36) -/

section renewReaders
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]

/-- (#90 r36) **Under S3, while primary, a live lease's record without a monotonic reading has its wall past Go's
window**: it is not `forever` (the primacy conjunct), the current epoch is started (`epochStartedIf`), and a started
epoch's records keep `xWallOk`. So `Renew`'s `refreshKeepLater` keeps it (`after_wall_false`). -/
theorem lessorTimeMuT_wall (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (id : w64) (v : w64 × w64)
    (hS : xS3) (hdc : dc ≠ chan.nil) (hv : ¬ xvMono v) :
    lessorTimeMuT (GF := GF) γl M dc 1 ∗ xexpFrag γl id 1 v ∗ lessorNx γl false ⊢
      lessorTimeMuT γl M dc 1 ∗ xexpFrag γl id 1 v ∗ ⌜xWall v⌝ := by
  unfold lessorTimeMuT lessorTimeMuX xexpFrag
  iintro ⟨⟨%γt, %ε, %X, %H, %s, %T, #Hp, Hep, HX, %HXM, Hxh, Hhs, %HXH, %HPF, HT, #Hs, Hpt, Hfz, Hes⟩, ⟨%γt', #Hp', Hx⟩, #Hnx⟩
  ihave %E := lessorPinT_agree γl γt γt' $$ [$Hp $Hp']
  subst E
  ihave %hnx := lessorNx_pinT γl γt false $$ [$Hp $Hnx]
  icombine HX Hx gives %Hl
  iunfold epochEsMuW at Hes
  icases Hes with ⟨%Es0, Hes, %HEs0, %HW0, HeeM, #Hst⟩
  ihave #Hst2 := Hst
  iunfold epochStartedIf at Hst2
  icases Hst2 with (%Hn | ⟨%S, #HS⟩)
  · exfalso; exact Hn ⟨hS, hnx, hdc⟩
  ihave %HSl := ghost_map_lookup $$ Hes HS
  have hW : xWall v := HW0.1 S HSl hS id v Hl trivial (HPF.1 hS hdc id v Hl (fun h => h)) hv
  ihave Hes : epochEsMuW (GF := GF) γt 1 ε (xWallOk X) (xS3 ∧ γt.nx = false ∧ dc ≠ chan.nil) $$ [Hes HeeM]
  · iunfold epochEsMuW; iexists Es0; iframe Hes HeeM Hst; ipureintro; exact ⟨HEs0, HW0⟩
  isplitl [Hep HX Hxh Hhs HT Hpt Hfz Hes]
  · iexists γt, ε, X, H, s, T
    iframe Hp Hep HX Hxh Hhs HT Hs Hpt Hfz Hes
    ipureintro; exact ⟨HXM, HXH, HPF⟩
  isplitl [Hx]
  · iexists γt; iframe Hp Hx
  ipureintro; exact hW

/-- (#90 r36) **The epoch `0` is reached** (`Renew`'s `epochLb γl 0` for `lessorTimeMuT_renew`'s `c`): the lower bound
`0` of any monotone counter. -/
theorem epochLb_zero (γl : GName) : lessorRdInv (GF := GF) γl ⊢ |==> epochLb γl 0 := by
  iintro #Hri
  iunfold lessorRdInv at Hri
  icases Hri with ⟨%γr, #HpR, -, -, -⟩
  imod (monoNatLbOwn_0 (GF := GF) (lrnTime γr).ep) with #H0
  imodintro
  iunfold epochLb
  iexists lrnTime γr
  iframe H0
  iunfold lessorPinT
  iexists γr; iframe HpR; ipureintro; rfl

/-- (#90 r46) **The epoch half's lower bounds**: with the apply thread's half at `ε`, the epoch has reached every
`k ≤ ε` (`leasePromote`'s tie of its stored claim, `k` the claim and `ε` the epoch `Promote` raised to). -/
theorem epochHalf_lb (γl : GName) (ε k : Nat) (h : k ≤ ε) :
    epochHalf (GF := GF) γl ε ⊢ epochHalf γl ε ∗ epochLb γl k := by
  iintro Heh
  iunfold epochHalf at Heh
  icases Heh with ⟨%γt, #Hp, Ha⟩
  ihave #Hlb := monoNatLbOwn_get (GF := GF) γt.ep (1 : Qp).half ε $$ Ha
  ihave #Hk := monoNatLbOwn_le (GF := GF) (γ := γt.ep) k h $$ Hlb
  isplitl [Ha]
  · iunfold epochHalf; iexists γt; iframe Hp Ha
  · iunfold epochLb; iexists γt; iframe Hp Hk

/-- (#90 r36) `xClockPast_lb` at the clock's semantics in scope (the one `HasExt` pins, `HasExt.sem_eq`): the bound
as `Lease.Remaining` takes it in a proof with the clock's instances (`Renew`'s re-check). -/
theorem xClockPast_lbAt [S : ExtSemantics clockExt] [ClockSemOk] [hXl : HasExt clockExt] (m : Int) :
    xClockPast (GF := GF) m ⊢ ∃ r : w64, machineClockLb r ∗ ⌜m ≤ sint.Z r⌝ := by
  unfold xClockPast
  iintro ⟨%S', %hok, %hX, %r, #H, %h⟩
  have e : S' = S := hX.sem_eq.symm.trans hXl.sem_eq
  subst e
  iexists r
  isplitl []
  · iexact H
  ipureintro; exact h

end renewReaders

/-! ### (#90 pg48, S8b) The caller's optional real-time bound against the refresh's reading -/

section realTimeX
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- (S7c, ruling #84 7602833783 (1)) **The first refresh's reading is at or after `X`**: real time has reached `X`
(`reachedBy`, its clock semantics pinned by `HasExt`, as `xAnchor_realTime`) or `X` is not positive. (#90 pg89: moved from `lessor__Promote.lean`, for `Grant`'s proof too.) -/
theorem reachedBy_readAU (X : Rat) (r : w64) :
    (reachedBy (GF := GF) X ∨ ⌜X ≤ 0⌝) ⊢ Clock.readAU (GF := GF) r (fun τ' _ => iprop(⌜X ≤ (τ' : Rat)⌝)) := by
  have hXl : HasExt clockExt := inferInstance
  iintro #HX
  unfold Clock.readAU
  iintro %sec %nsec %mono %τ' %prev %hist %Hr %Hp %HR %Hh %Hc #Hm Ho
  icases HX with (#HX | %h0)
  · unfold reachedBy
    icases HX with ⟨%S', %hok', %hX', %n, #Hn, %hn⟩
    have e : S' = _ := hX'.sem_eq.symm.trans hXl.sem_eq
    subst e
    ihave ⟨⟨Ho, -⟩, %hle⟩ := persistent_entails_left (realTimeLb_valid (G := hG.goose_globalGS) τ' n) $$ [Ho]
    · isplitl [Ho]
      · iexact Ho
      · iexact Hn
    imodintro
    iframe Ho
    ipureintro
    exact Rat.le_trans hn (by exact_mod_cast hle)
  · imodintro
    iframe Ho
    ipureintro
    exact Rat.le_trans h0 (by exact_mod_cast Nat.zero_le τ')

/-- (#90 pg48, S8b) **A reading is at or after the caller's bound** (`realTimeLbX`, `reachedBy`'s optional form, as
`reachedBy_readAU`): `Renew`'s refresh, read after its caller's send time `τ0`, is at or after it. -/
theorem realTimeLbX_readAU (oτ0 : Option Nat) (r : w64) :
    realTimeLbX (GF := GF) oτ0 ⊢ Clock.readAU (GF := GF) r
      (fun τ' _ => iprop(⌜∀ τ0 : Nat, oτ0 = some τ0 → ((τ0 : Nat) : Rat) ≤ (τ' : Rat)⌝)) := by
  have hXl : HasExt clockExt := inferInstance
  cases oτ0 with
  | none =>
    iintro -
    unfold Clock.readAU
    iintro %sec %nsec %mono %τ' %prev %hist %Hr %Hp %HR %Hh %Hc #Hm Ho
    imodintro
    iframe Ho
    ipureintro
    intro τ0 h
    cases h
  | some τ1 =>
    iintro #HX
    unfold Clock.readAU
    iintro %sec %nsec %mono %τ' %prev %hist %Hr %Hp %HR %Hh %Hc #Hm Ho
    unfold realTimeLbX reachedBy
    icases HX with ⟨%S', %hok', %hX', %n, #Hn, %hn⟩
    have e : S' = _ := hX'.sem_eq.symm.trans hXl.sem_eq
    subst e
    ihave ⟨⟨Ho, -⟩, %hle⟩ := persistent_entails_left (realTimeLb_valid (G := hG.goose_globalGS) τ' n) $$ [Ho]
    · isplitl [Ho]
      · iexact Ho
      · iexact Hn
    imodintro
    iframe Ho
    ipureintro
    intro τ0 h
    cases h
    exact Rat.le_trans hn (by exact_mod_cast hle)

end realTimeX

end lease
end EtcdGrove
end Perennial
