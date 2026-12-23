/- Project the MVCC log onto one queue prefix. Gaps in revisions are
allowed, including writes by other clients under unrelated prefixes. -/
module

public import Proof.go_etcd_io.etcd.client.v3.experimental.recipes.QueueCalls
public import Proof.go_etcd_io.etcd.client.v3.EtcdModelKV

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.recipes

open mvcc txn

/-- Number of events in a prefix through revision n, including every event
within a transaction. Revision zero is the empty state. -/
def prefixWrites (L : Log) (kp : GoString) : Nat → Nat
  | 0 => 0
  | n + 1 => prefixWrites L kp n + (revEvs L kp (n + 1)).length

theorem queue_events_length (kp : GoString) (r : w64) (s : List EtcdKv) (cs : List Change) :
    (evsUnder kp r s cs).length = (cs.filter fun c => decide (kp <+: c.key)).length := by
  induction cs generalizing s with
  | nil => rfl
  | cons c cs ih =>
    by_cases h : kp <+: c.key <;> simp [evsUnder, h, ih]

/-- The count is exactly the number of changes with matching keys in the
raw log. In particular, arbitrary changes on other keys do not count. -/
theorem prefixWrites_filter (L : Log) (kp : GoString) (n : Nat) (h0 : L[0]? = some []) :
    prefixWrites L kp n =
      ((L.take (n + 1)).flatten.filter fun c => decide (kp <+: c.key)).length := by
  induction n with
  | zero =>
    rw [List.take_add_one, h0]
    rfl
  | succ n ih =>
    rw [prefixWrites, ih, List.take_add_one (i := n + 1), List.flatten_append,
      List.filter_append, List.length_append, revEvs, queue_events_length]
    cases L[n + 1]? <;> simp

/-- Appending to the store cannot change an earlier count. -/
theorem prefixWrites_prefix {L L' : Log} (hp : L <+: L') (kp : GoString)
    (n : Nat) (hn : n < L.length) : prefixWrites L' kp n = prefixWrites L kp n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prefixWrites, prefixWrites, revEvs_prefix hp hn, ih (by omega)]

theorem prefixWrites_mono (L : Log) (kp : GoString) {a b : Nat} (h : a ≤ b) :
    prefixWrites L kp a ≤ prefixWrites L kp b := by
  induction h with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [prefixWrites]; omega

theorem prefixWrites_quiet (L : Log) (kp : GoString) {a b : Nat}
    (h : a ≤ b) (hb : b < L.length) (hq : prefixWrites L kp b ≤ prefixWrites L kp a) :
    stateAtPfx L b kp = stateAtPfx L a kp := by
  apply underPfx_quiet L kp a b h hb
  rintro (_ | x) hx hx'
  · omega
  have h1 := prefixWrites_mono L kp (show a ≤ x by omega)
  have h2 := prefixWrites_mono L kp hx'
  rw [prefixWrites] at h2
  exact List.length_eq_zero_iff.mp (by omega)

theorem prefixWrites_step (L : Log) (kp : GoString) {n : Nat}
    (hn : 0 < n) (hb : n < L.length)
    (hne : stateAtPfx L n kp ≠ stateAtPfx L (n - 1) kp) :
    prefixWrites L kp (n - 1) < prefixWrites L kp n :=
  Nat.lt_of_not_le fun h => hne (prefixWrites_quiet L kp (by omega) hb h)

theorem prefixWrites_one (L : Log) (kp : GoString) {n : Nat}
    (hb : n < L.length) (hc : prefixWrites L kp n = prefixWrites L kp (n - 1) + 1) :
    ∃ e, stateAtPfx L n kp = applyEvState (stateAtPfx L (n - 1) kp) e := by
  cases n with
  | zero => simp at hc
  | succ n =>
    rw [prefixWrites, Nat.succ_sub_one] at hc
    obtain ⟨e, he⟩ := List.length_eq_one_iff.mp (show (revEvs L kp (n + 1)).length = 1 by omega)
    refine ⟨e, ?_⟩
    have hs := underPfx_stateAt_succ L kp n hb
    rw [he] at hs
    exact hs

/-- Inserting a record leaves every record with a different key intact. -/
theorem queue_insert_other (x y : EtcdKv) (s : List EtcdKv)
    (hx : x ∈ s) (hne : x.key ≠ y.key) : x ∈ btInsert etcdKvLess y s := by
  induction s with
  | nil => cases hx
  | cons w ws ih =>
    unfold btInsert
    split
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact List.mem_cons_self
      exact List.mem_cons_of_mem _ (ih hx)
    split
    · exact List.mem_cons_of_mem _ hx
    rename_i h1 h2
    rcases List.mem_cons.mp hx with rfl | hx
    · exact absurd (etcdKv_key_eq_of_incomp h1 h2) hne
    exact List.mem_cons_of_mem _ hx

def queueCreated (L : Log) (kp : GoString) (a : Nat) (x : EtcdKv) : Prop :=
  x ∈ stateAtPfx L a kp ∧ ∀ w ∈ stateAtPfx L (a - 1) kp, w.key ≠ x.key

def queueClaimed (L : Log) (kp : GoString) (d : Nat) (x : EtcdKv) : Prop :=
  x ∈ stateAtPfx L (d - 1) kp ∧ ∀ w ∈ stateAtPfx L d kp, w.key ≠ x.key

theorem queueCreated.step {L : Log} {kp : GoString} {a : Nat} {x : EtcdKv}
    (h : queueCreated L kp a x) (ha : 0 < a) (hb : a < L.length) :
    prefixWrites L kp (a - 1) < prefixWrites L kp a := by
  apply prefixWrites_step L kp ha hb
  intro he
  exact h.2 x (he ▸ h.1) rfl

theorem queueClaimed.step {L : Log} {kp : GoString} {d : Nat} {x : EtcdKv}
    (h : queueClaimed L kp d x) (hd : 0 < d) (hb : d < L.length) :
    prefixWrites L kp (d - 1) < prefixWrites L kp d := by
  apply prefixWrites_step L kp hd hb
  intro he
  exact h.2 x (he.symm ▸ h.1) rfl

theorem queueCreated.members {L : Log} {kp : GoString} {a : Nat} {x : EtcdKv}
    (h : queueCreated L kp a x) (hb : a < L.length)
    (hc : prefixWrites L kp a = prefixWrites L kp (a - 1) + 1) (w : EtcdKv) :
    w ∈ stateAtPfx L a kp ↔ w = x ∨ w ∈ stateAtPfx L (a - 1) kp := by
  obtain ⟨e, he⟩ := prefixWrites_one L kp hb hc
  have hn : x ∉ stateAtPfx L (a - 1) kp := fun hx => h.2 x hx rfl
  have hx := h.1
  rw [he] at hx ⊢
  unfold applyEvState at hx ⊢
  split at hx
  · exact absurd (btDelete_mem hx) hn
  split at hx
  · rename_i h1 h2
    rw [ite_eq_right h1, ite_eq_left h2, ← (btInsert_mem hx).resolve_right hn]
    refine ⟨btInsert_mem, ?_⟩
    rintro (rfl | hw)
    · rw [← (btInsert_mem hx).resolve_right hn] at hx; exact hx
    exact queue_insert_other _ _ _ hw (h.2 _ hw)
  exact absurd hx hn

theorem queueClaimed.members {L : Log} {kp : GoString} {d : Nat} {x : EtcdKv}
    (h : queueClaimed L kp d x) (hb : d < L.length)
    (hc : prefixWrites L kp d = prefixWrites L kp (d - 1) + 1) (w : EtcdKv)
    (hw : w ∈ stateAtPfx L d kp) : w ∈ stateAtPfx L (d - 1) kp := by
  obtain ⟨e, he⟩ := prefixWrites_one L kp hb hc
  have hn := h.2
  rw [he] at hw hn
  unfold applyEvState at hw hn
  split at hw
  · exact btDelete_mem hw
  split at hw
  · rename_i h1 h2
    rw [ite_eq_right h1, ite_eq_left h2] at hn
    rcases btInsert_mem hw with hw' | hw'
    · subst w
      exact absurd (queue_insert_other _ _ _ h.1 (Ne.symm (hn _ hw))) (fun hm => hn _ hm rfl)
    exact hw'
  exact hw

/-- Two successful creations and at most two changes under this prefix
force the prefix to contain exactly their records, in either key order. -/
theorem queueCreated.pair {L : Log} {kp : GoString} {a b : Nat} {x y : EtcdKv}
    (hx : queueCreated L kp a x) (hy : queueCreated L kp b y) (h0 : L[0]? = some [])
    (ha : 0 < a) (hab : a < b) (hb : b < L.length) (hc : prefixWrites L kp b ≤ 2) :
    prefixWrites L kp b = 2 ∧ ∀ w, w ∈ stateAtPfx L b kp ↔ w = x ∨ w = y := by
  have h1 := hx.step ha (by omega)
  have h2 := hy.step (by omega) hb
  have h3 := prefixWrites_mono L kp (show a ≤ b - 1 by omega)
  refine ⟨by omega, fun w => ?_⟩
  have hempty := prefixWrites_quiet L kp (Nat.zero_le (a - 1)) (by omega) (by omega)
  unfold stateAtPfx at hempty
  rw [stateAt_zero_nil L h0] at hempty
  rw [hy.members hb (by omega), prefixWrites_quiet L kp (show a ≤ b - 1 by omega)
      (by omega) (by omega), hx.members (by omega) (by omega)]
  unfold stateAtPfx
  rw [hempty]
  simp [or_comm]

/-- The observable selection facts that choose the first item. -/
def queuePicked (L : Log) (kp : GoString) (b d : Nat) (it : EtcdKv) : Prop :=
  ∃ R : Nat, b ≤ R ∧ R < d ∧
    ((it ∈ stateAtPfx L R kp ∧ ∀ w ∈ stateAtPfx L R kp, kp <+: w.key → modRevLe it w) ∨
     (∀ x ∈ stateAtPfx L R kp, kp <+: x.key → ∀ y ∈ stateAtPfx L R kp, kp <+: y.key → x = y))

/-- The first successful claim is an item of minimum modification revision.
The channel case cannot occur since the final Get would have seen two keys. -/
theorem queue_first {L : Log} {kp : GoString} {a b d : Nat} {x y it : EtcdKv}
    (hx : queueCreated L kp a x) (hy : queueCreated L kp b y)
    (hd : queueClaimed L kp d it) (hp : queuePicked L kp b d it)
    (h0 : L[0]? = some []) (ha : 0 < a) (hab : a < b) (hlt : sint.Z x.modRev < sint.Z y.modRev)
    (hbound : d < L.length) (hc : prefixWrites L kp d ≤ 3) :
    it = x ∧ prefixWrites L kp d = 3 ∧
      ∀ v ∈ stateAtPfx L d kp, v = y := by
  obtain ⟨R, hR, hRd, hget⟩ := hp
  have hs := hd.step (by omega) hbound
  have hm := prefixWrites_mono L kp hR
  have hn := prefixWrites_mono L kp (show R ≤ d - 1 by omega)
  obtain ⟨hcount, hpair⟩ := hx.pair hy h0 ha hab (by omega) (by omega)
  rw [prefixWrites_quiet L kp hR (by omega) (by omega)] at hget
  have hx' := (hpair x).mpr (Or.inl rfl)
  have hy' := (hpair y).mpr (Or.inr rfl)
  have hxk := (mem_stateAtPfx.mp hx').2
  have hyk := (mem_stateAtPfx.mp hy').2
  have hfirst : it = x := by
    rcases hget with ⟨hi, hmin⟩ | hsingle
    · rcases (hpair it).mp hi with h | h
      · exact h
      have := hmin x hx' hxk
      rw [h] at this
      exact absurd this (Int.not_le_of_gt hlt)
    have he := hsingle x hx' hxk y hy' hyk
    rw [he] at hlt
    omega
  refine ⟨hfirst, by omega, ?_⟩
  intro v hv
  have hv' := hd.members hbound (by omega) v hv
  rw [prefixWrites_quiet L kp (show b ≤ d - 1 by omega) (by omega) (by omega)] at hv'
  exact ((hpair v).mp hv').resolve_left (fun he => hd.2 _ hv (by rw [he, hfirst]))

/-- The second successful claim cannot remove the same item again. -/
theorem queue_both {L : Log} {kp : GoString} {a b d e : Nat} {x y it it' : EtcdKv}
    (hx : queueCreated L kp a x) (hy : queueCreated L kp b y)
    (hd : queueClaimed L kp d it) (hp : queuePicked L kp b d it)
    (he : queueClaimed L kp e it') (hde : d < e) (h0 : L[0]? = some [])
    (ha : 0 < a) (hab : a < b) (hlt : sint.Z x.modRev < sint.Z y.modRev)
    (hbound : e < L.length) (hc : prefixWrites L kp e ≤ 4) :
    it = x ∧ it' = y := by
  have hs := he.step (by omega) hbound
  have hm := prefixWrites_mono L kp (show d ≤ e - 1 by omega)
  obtain ⟨hfirst, hcount, hrest⟩ := queue_first hx hy hd hp h0 ha hab hlt (by omega) (by omega)
  have hi := he.1
  rw [prefixWrites_quiet L kp (show d ≤ e - 1 by omega) (by omega) (by omega)] at hi
  exact ⟨hfirst, hrest it' hi⟩

end Perennial.EtcdGrove.recipes
end
