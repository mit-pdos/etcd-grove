/-
**The lessor's time ghost, its pure part** (lease timing stage B, #90; `notes/lease-stage-b.md` §1.2, §2.2, §4,
step 2 of its order of work). Lean-first (no Rocq counterpart). No users yet: the invariant that holds these
(`lessorTimeInv`) and the specs that hand them out come with step 3 and later.

- **Expiry histories.** A lease's finite expiry writes, each an `XEntry` tagged with the lessor's promotion
  epoch (`ep`), its kind (`Promote`'s, `Grant`'s, `Renew`'s), the expiry's monotonic value `m`, its real-time
  lower bound `E` (`realExpiry`), the anchor's real time `τa` and the TTL `t` (seconds). `Promote` records one
  entry per lease, its final expiry, when it releases the lock (the pile-up loop's intermediate values are seen
  by nobody), so within an epoch the entries only grow (`epochMono`).
- **The seal's algebra**: with `epochMono`, every entry of an epoch is at most its last one
  (`le_lastInEpoch`), so a seal at the last entry bounds every entry of the epoch.
- **L1, the floor** (`epochFloor`): after a promote entry of epoch `ε`, every entry of `ε` is at least the
  epoch's start `τs + (D + t)/(1+ρ)`; kept by appends (`epochFloor_snoc`).
- **The floor's arithmetic**: from the monotonic clock to real time (`reachBound_floor`, by the drift bound);
  `Promote`'s pile-up refresh never below `s` (`pile_floor_case1`, `pile_floor_case2`, with the near-order
  `e_b − e_p ≤ T1 − T0` of `sort.«Sort».wp_gapLess` and `delay` within `r` of its exact value, (B1));
  the handover (`late_le_floor`) and the acknowledgement's bound (`ack_promise_le`).
-/
module

public import GooseLang.Ext.Clock.RealTime

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace lease

open Iris Clock

/-- The kind of a finite expiry write: `Promote`'s (its final value for the lease), `Grant`'s `refresh(0)`
on a primary, `Renew`'s `refreshKeepLater`. -/
inductive XKind
  | promote
  | grant
  | renew
  deriving DecidableEq

/-- **One finite expiry write** of a lease: the lessor's epoch `ep` (a claim number), the kind, the expiry's
monotonic value `m` (nanoseconds, the expiry's `ext + s`), its real-time lower bound `E`, the anchor reading's
real time `τa`, the lease's TTL `t` (seconds). -/
structure XEntry where
  ep : Nat
  kind : XKind
  m : Int
  E : Rat
  τa : Nat
  t : Int
  deriving DecidableEq

/-- The ghost names of a lessor's time ghost (`notes/lease-stage-b.md` §1.2). -/
structure LessorTimeNames where
  ep : GName
  xh : GName
  sl : GName
  ee : GName
  es : GName
  wv : GName

/-! ### Histories -/

/-- The entries of epoch `ε`, in order. -/
def entriesIn (h : List XEntry) (ε : Nat) : List XEntry := h.filter (fun x => x.ep = ε)

/-- **Within an epoch the entries only grow.** -/
def epochMono (h : List XEntry) : Prop :=
  ∀ ε, (entriesIn h ε).Pairwise (fun x y => x.E ≤ y.E)

/-- The last entry of epoch `ε` (the current expiry while the epoch lasts). -/
def lastInEpoch (h : List XEntry) (ε : Nat) : Option XEntry := (entriesIn h ε).getLast?

/-- The first entry of epoch `ε` (`Promote`'s, or `Grant`'s for a lease granted in the epoch). -/
def firstInEpoch (h : List XEntry) (ε : Nat) : Option XEntry := (entriesIn h ε).head?

/-- The lease was in the map when epoch `ε` began: its first entry of `ε` is `Promote`'s. -/
def promotedIn (h : List XEntry) (ε : Nat) : Prop :=
  ∃ x, firstInEpoch h ε = some x ∧ x.kind = .promote

theorem entriesIn_snoc_eq (h : List XEntry) (x : XEntry) :
    entriesIn (h ++ [x]) x.ep = entriesIn h x.ep ++ [x] := by
  simp [entriesIn, List.filter_append]

theorem entriesIn_snoc_ne (h : List XEntry) (x : XEntry) (ε : Nat) (hne : x.ep ≠ ε) :
    entriesIn (h ++ [x]) ε = entriesIn h ε := by
  simp [entriesIn, List.filter_append, hne]

theorem lastInEpoch_snoc_eq (h : List XEntry) (x : XEntry) : lastInEpoch (h ++ [x]) x.ep = some x := by
  simp [lastInEpoch, entriesIn_snoc_eq]

theorem lastInEpoch_snoc_ne (h : List XEntry) (x : XEntry) (ε : Nat) (hne : x.ep ≠ ε) :
    lastInEpoch (h ++ [x]) ε = lastInEpoch h ε := by
  simp [lastInEpoch, entriesIn_snoc_ne h x ε hne]

theorem firstInEpoch_snoc_ne (h : List XEntry) (x : XEntry) (ε : Nat) (hne : x.ep ≠ ε) :
    firstInEpoch (h ++ [x]) ε = firstInEpoch h ε := by
  simp [firstInEpoch, entriesIn_snoc_ne h x ε hne]

/-- An append keeps the first entry of an epoch that had one. -/
theorem firstInEpoch_snoc_some (h : List XEntry) (x y : XEntry) (ε : Nat) (hy : firstInEpoch h ε = some y) :
    firstInEpoch (h ++ [x]) ε = some y := by
  by_cases hne : x.ep = ε
  · subst hne
    unfold firstInEpoch at hy ⊢
    rw [entriesIn_snoc_eq]
    cases hl : entriesIn h x.ep with
    | nil => rw [hl] at hy; simp at hy
    | cons a l => rw [hl] at hy; simpa using hy
  · rw [firstInEpoch_snoc_ne h x ε hne, hy]

theorem promotedIn_snoc (h : List XEntry) (x : XEntry) (ε : Nat) (hp : promotedIn h ε) :
    promotedIn (h ++ [x]) ε := by
  obtain ⟨y, hy, hk⟩ := hp
  exact ⟨y, firstInEpoch_snoc_some h x y ε hy, hk⟩

/-- In a list sorted by `E`, every element is at most the last. -/
theorem pw_le_last {l : List XEntry} (hp : l.Pairwise (fun x y => x.E ≤ y.E)) {a y : XEntry} (ha : a ∈ l)
    (hy : l.getLast? = some y) : a.E ≤ y.E := by
  induction l with
  | nil => cases ha
  | cons b l ih =>
    rw [List.pairwise_cons] at hp
    cases l with
    | nil =>
      simp at hy ha
      subst hy; subst ha; grind
    | cons c l' =>
      have hy' : (c :: l').getLast? = some y := by simpa [List.getLast?_cons] using hy
      rcases List.mem_cons.mp ha with rfl | ha'
      · exact hp.1 y (List.mem_of_getLast? hy')
      · exact ih hp.2 ha' hy'

/-- An append keeps `epochMono` when the new entry is at least its epoch's last one. -/
theorem epochMono_snoc (h : List XEntry) (x : XEntry) (hm : epochMono h)
    (hx : ∀ y, lastInEpoch h x.ep = some y → y.E ≤ x.E) : epochMono (h ++ [x]) := by
  intro ε
  by_cases hne : x.ep = ε
  · rw [← hne, entriesIn_snoc_eq, List.pairwise_append]
    refine ⟨hm x.ep, List.pairwise_singleton _ _, ?_⟩
    intro a ha b hb
    rw [List.mem_singleton] at hb
    rw [hb]
    cases hl : (entriesIn h x.ep).getLast? with
    | none =>
      have : entriesIn h x.ep = [] := List.getLast?_eq_none_iff.mp hl
      rw [this] at ha; cases ha
    | some y =>
      have hyx : y.E ≤ x.E := hx y (by simpa [lastInEpoch] using hl)
      have hay : a.E ≤ y.E := pw_le_last (hm x.ep) ha hl
      grind
  · rw [entriesIn_snoc_ne h x ε hne]; exact hm ε

/-- **Every entry of an epoch is at most its last one** (the seal's bound). -/
theorem le_lastInEpoch (h : List XEntry) (x y : XEntry) (hm : epochMono h) (hx : x ∈ h)
    (hy : lastInEpoch h x.ep = some y) : x.E ≤ y.E := by
  have hxe : x ∈ entriesIn h x.ep := by simp [entriesIn, hx]
  exact pw_le_last (hm x.ep) hxe hy

/-! ### L1, the floor -/

/-- An entry at least the epoch's floor: `τs + (D + t)/(1+ρ)` (`D` in nanoseconds, `t` in seconds). -/
def floorOk (τs : Rat) (D : Int) (x : XEntry) : Prop :=
  τs + ((D + x.t * 1000000000 : Int) : Rat) / (1 + rho) ≤ x.E

/-- **L1**: after a promote entry of epoch `ε`, every entry of `ε` is at least the floor. -/
def epochFloor (h : List XEntry) (ε : Nat) (τs : Rat) (D : Int) : Prop :=
  promotedIn h ε → ∀ x ∈ entriesIn h ε, floorOk τs D x

/-- An append keeps L1 when the new entry is of another epoch or at least the floor. -/
theorem epochFloor_snoc (h : List XEntry) (x : XEntry) (ε : Nat) (τs : Rat) (D : Int)
    (hf : epochFloor h ε τs D) (hx : x.ep = ε → promotedIn (h ++ [x]) ε → floorOk τs D x) :
    epochFloor (h ++ [x]) ε τs D := by
  intro hp y hy
  by_cases hne : x.ep = ε
  · subst hne
    rw [entriesIn_snoc_eq] at hy
    rcases List.mem_append.mp hy with hy | hy
    · -- the epoch was promoted before the append (it had a first entry)
      have hp' : promotedIn h x.ep := by
        obtain ⟨z, hz, hk⟩ := hp
        refine ⟨z, ?_, hk⟩
        unfold firstInEpoch at hz ⊢
        rw [entriesIn_snoc_eq] at hz
        cases hl : entriesIn h x.ep with
        | nil => rw [hl] at hy; cases hy
        | cons a l => rw [hl] at hz; simpa using hz
      exact hf hp' y hy
    · simp only [List.mem_singleton] at hy
      subst hy
      exact hx rfl hp
  · rw [entriesIn_snoc_ne h x ε hne] at hy
    have hp' : promotedIn h ε := by
      obtain ⟨z, hz, hk⟩ := hp
      exact ⟨z, by rwa [firstInEpoch_snoc_ne h x ε hne] at hz, hk⟩
    exact hf hp' y hy

/-! ### The floor's arithmetic -/

/-- **From the clock to real time**: an expiry `x` at least the epoch start's monotonic value `ms` plus
`D + T`, read from an anchor `(tm, τt)` within the drift bound of the start `(ms, τs)`, reaches real time at
least `τs + (D + T)/(1+ρ)`. -/
theorem reachBound_floor {s a : w64 × Nat} {D T x : Int} (hd : driftOk s a)
    (hx : sint.Z s.1 + D + T ≤ x) :
    (s.2 : Rat) + ((D + T : Int) : Rat) / (1 + rho) ≤ reachBound a x := by
  unfold reachBound
  unfold driftOk at hd
  obtain ⟨-, hr⟩ := hd
  have hx' : ((D + T : Int) : Rat) - ((sint.Z a.1 - sint.Z s.1 : Int) : Rat) ≤
      ((x - sint.Z a.1 : Int) : Rat) := by
    have : (D + T) - (sint.Z a.1 - sint.Z s.1) ≤ x - sint.Z a.1 := by omega
    exact_mod_cast this
  unfold rho at hr ⊢
  grind

/-- **The pile-up floor, case 1** (`notes/sort-gapless.md` §1): the window's `nextWindow` is the base's
remaining time plus one second `S`. `delay` is within `r` of its exact value `A − (rem − base)` (B1), and
`A ≥ S + r` (more than `target` leases in the window). Then the refresh at `t ≥ s` is not below `s`. -/
theorem pile_floor_case1 {s t delay A rem base S r : Int} (hts : s ≤ t)
    (hd : A - (rem - base) - r ≤ delay) (hw : rem ≤ base + S) (hA : S + r ≤ A) : s ≤ t + delay := by
  omega

/-- **The pile-up floor, case 2**: `nextWindow = base + delay_p`, set by the previous lease `p` of the window.
With `delay_l`, `delay_p` within `r` of their exact values (`A_l`, `A_p` the rate terms, `2r ≤ A_l − A_p`),
the readings `rem_x = e_x − τ_x`, `p` read before `l` is refreshed (`τ_p ≤ t`), the base read after the sort
(`T1 ≤ τ_b`), the sort after `s` (`s ≤ T0`), and the sort's near-order (`b` before `p`: `e_b ≤ e_p + (T1 −
T0)`), the refresh of `l` at `t` is not below `s`. -/
theorem pile_floor_case2 {s t T0 T1 τb τp eb ep delayL delayP AL AP remL : Int} {r : Int}
    (hdl : AL - (remL - (eb - τb)) - r ≤ delayL) (hdp : delayP ≤ AP - ((ep - τp) - (eb - τb)) + r)
    (hw : remL ≤ (eb - τb) + delayP) (hA : 2 * r ≤ AL - AP)
    (hpt : τp ≤ t) (hT1 : T1 ≤ τb) (hT0 : s ≤ T0) (hnear : eb ≤ ep + (T1 - T0)) : s ≤ t + delayL := by
  omega

/-! ### The handover and the acknowledgement -/

/-- **(iii)'s last step**: a promise below a registered time's floor (`X ≤ τ + (D + t)/(1+ρ)`), the
registered time before the epoch's start (`τ ≤ τs`), an entry at least the epoch's floor at the same TTL. -/
theorem late_le_floor {X τ τs : Rat} {D : Int} {x : XEntry}
    (hX : X ≤ τ + ((D + x.t * 1000000000 : Int) : Rat) / (1 + rho)) (hτ : τ ≤ τs) (hf : floorOk τs D x) :
    X ≤ x.E := by
  unfold floorOk at hf
  grind

/-- **The acknowledgement's bound**: a client's send time `τ0` before the acknowledgement's reading
`(ma, τa)`, which is within `δ` of the confirmation's reading `(mc, τc)` on one boot's clock, with
`δ·(1+ρ) ≤ D·(1−ρ)` (`bootCfgOk`'s handover slack): the promise `τ0 + T/(1+ρ)` is below the registered
time's floor `τc + (D + T)/(1+ρ)`. -/
theorem ack_promise_le {c a : w64 × Nat} {τ0 : Rat} {δ D T : Int} (h0 : τ0 ≤ (a.2 : Rat))
    (hd : driftOk c a) (hδ : sint.Z a.1 - sint.Z c.1 ≤ δ)
    (hslack : (δ : Rat) * (1 + rho) ≤ (D : Rat) * (1 - rho)) :
    τ0 + (T : Rat) / (1 + rho) ≤ (c.2 : Rat) + ((D + T : Int) : Rat) / (1 + rho) := by
  unfold driftOk at hd
  obtain ⟨hl, -⟩ := hd
  have hδ' : ((sint.Z a.1 - sint.Z c.1 : Int) : Rat) ≤ (δ : Rat) := by exact_mod_cast hδ
  have hDT : ((D + T : Int) : Rat) = (D : Rat) + (T : Rat) := by push_cast; rfl
  rw [hDT]
  unfold rho at hl hslack ⊢
  grind

end lease
end EtcdGrove
end Perennial
