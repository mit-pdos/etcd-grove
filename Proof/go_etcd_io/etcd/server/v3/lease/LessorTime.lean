/-
**The lessor's time ghost, its pure part** (lease timing stage B, #90; `notes/lease-stage-b.md` §1.2, §2.2, §4,
step 2 of its order of work). Lean-first (no Rocq counterpart). No users yet: the invariant that holds these
(`lessorTimeInv`) and the specs that hand them out come with step 3 and later.

- **Expiry histories.** A lease's finite expiry writes, each an `XEntry` tagged with the lessor's promotion
  epoch (`ep`), its kind (`Promote`'s, `Grant`'s, `Renew`'s), the expiry's monotonic value `m`, its real-time
  lower bound `E`, the anchor reading `a` (a reading of the boot) with `E = reachBound a m` (review 7511526405,
  H1: in `Renew`'s keep case the anchor is whichever of the old and the new reading gives the larger bound of the
  same deadline, `keepAnchor`, so `E` is the max of both: a lower bound valid against every later reading of the
  boot, by `reachBound_le`), and the TTL `t` (seconds). `Promote` records one
  entry per lease, its final expiry, when it releases the lock (the pile-up loop's intermediate values are seen
  by nobody), so within an epoch the entries only grow (`epochMono`), per segment (from the lease's last grant within
  the epoch: a re-grant of a revoked id in the same epoch may start lower; ruling 2 of #90 7522595641).
- **The seal's algebra**: with `epochMono`, every entry of an epoch's current segment is at most its last one
  (`le_lastInEpoch`), so a seal at the last entry bounds every entry of the segment.
- **L1, the floor** (`epochFloor`), per segment (ruling 2, #90 7522595641): when the current segment of epoch `ε`
  (from the lease's last grant within `ε`, `segIn`) starts with a promote entry, every entry of it is at least the
  epoch's start `τs + (D + t)/(1+ρ)`; kept by appends (`epochFloor_snoc`); the seal's entry is in it
  (`epochFloor_last`).
- **The floor's arithmetic**: from the monotonic clock to real time (`reachBound_floor`, by the drift bound);
  `Promote`'s pile-up refresh never below `s` (`pile_floor_case1`, `pile_floor_case2`, with the near-order
  `e_b − e_p ≤ T1 − T0` of `sort.«Sort».wp_gapLess` and B1's two-sided bound on `delay` as hypotheses, `lo`
  below and `hi` above, `lo = 0`, `hi = 1` under (c), the integer form: `promoteDelayZ_bounds`, `rate_split`, `rate_ge`, `rate_step`);
  an entry's bound, its anchor's (`entryOk`, `keepAnchor`, `promise_le_reach`, `reachBound_later_ge`);
  the handover (`late_le_floor`) and the acknowledgement's bound (`ack_promise_le`).
-/
module

public import GooseLang.Ext.Clock.RealTime
public import Perennial.Std.Countable
public import Proof.go_etcd_io.etcd.server.v3.lease.SatArith

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace lease

open Iris Clock

/-- **No lease of any lessor the program creates expires while the program runs** (a named premise
about the program's deployment, as `leasePeersOk`; the lease-grant plan's S2 (a), the user's choice
of 2026-11-02, restated by the review's S3, `notes/lease-grant-plan.md`, and after the axiom review
of 2026-11-02, `notes/axiom-review/lease-grant-lessor.md`, which refuted the earlier "no lease the
cluster grants": `NewLessor`'s payload reads the premise for every lessor, and a program with a
standalone lessor and a 1 s lease met that wording yet saw an expiry): no lease of any lessor the
program creates (in a cluster or none; granted there, or reloaded by `Recover`) expires, by the clock
the lessor's expiry loop reads, while the program runs. So no lessor's loop (`runLoop`,
`revokeExpiredLeases`, `lessor.go:620-660` at the etcd pin) finds an expired lease
(`findExpiredLeases` returns only leases whose `expiry` is past) and none sends on `expiredC`.

What the theorem reads it over: the program's run ends when `Main` returns (Go exits), but the
adequacy theorem's executions also continue the other goroutines after that (steps Go never takes),
and the premise is read over them too: as used (the payload of `expiredC` refutes it, below), it
says no slice is ever sent on `expiredC`, in any of the theorem's executions.

True of `examples/etcd/leasegrant`: its only lease is granted with TTL 600 s, and the read that must list
it runs within two `RequestTimeout`s of the grant's apply (the expiry is set to at least the grant's
apply plus the TTL, and `Promote`, `Demote`, `Renew`, checkpoints and `minLeaseTTL` only move it
later, `lessor.go:301-303, 480-553`). True of every run of `examples/etcd/authlease` and
`examples/etcd/leasecatchup` (alone, or in `examples/etcd/all`), however long: they grant every lease
with etcd's `MaxLeaseTTL` (946080000 s, 30 years since lease-fix12; `lessor.Grant` refuses only a longer TTL,
`lessor.go:286`). What a theorem taking it says nothing of: runs longer than a granted lease's TTL, runs
whose clock jumps, and a lessor promoted with leases whose expiry has already passed. The
trust-boundary `NewLessor` states it in the payload of `expiredC` (`lessorExpiredC`): a slice sent
refutes it. `NewServer` and `NewServerR` take it through their boot slot `lease.bootCfg`: in the
monotone lease mode (which `run` keeps, `lease.runCfg`), and (auth-lease S3c, 2026-11-15) with auth on in either granting
mode, which the lessor's grant guard `srvGrantGuard` carries to every lease `expiredC` can deliver, so
that `run`'s expiry arm revokes with auth off only (`revokeExpiredLeases`). (Until 2026-11-04 gated on
the cluster granting leases, `KVNames.lg = true`, review S1.) -/
opaque leasesNoExpiry : Prop

/-- The kind of a finite expiry write: `Promote`'s (its final value for the lease), `Grant`'s `refresh(0)`
on a primary, `Renew`'s `refreshKeepLater`. -/
inductive XKind
  | promote
  | grant
  | renew
  deriving DecidableEq

/-- **One finite expiry write** of a lease: the lessor's epoch `ep` (a claim number), the kind, the expiry's
monotonic value `m` (nanoseconds, the expiry's `ext + s`), its real-time lower bound `E` (the invariant keeps
`E = reachBound a m`, `entryOk`), the anchor reading `a` (a reading of the boot), the lease's TTL `t`
(seconds). -/
structure XEntry where
  ep : Nat
  kind : XKind
  m : Int
  E : Rat
  a : w64 × Nat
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
  /-- (milestone 2d) the recorded expiries: lease id to its expiry's `(wall, ext)` words, the authority in `le.mu`'s
  share (`lessorTimeMu`), the element in the lease's `leaseMeta` (`xexpFrag`). -/
  xe : GName
  /-- (2026-12-08, the seal freeze) the frozen lease, if any (`Option w64`, a ghost variable halved between `le.mu`'s
  share, `none` at every reader's, and the time invariant): while the write lock freezes `id` (`Renew`, between its
  re-check and its append), no seal of `id`'s current segment can be minted (`fzOk`), and a minter, holding a reader's
  share at `none`, refutes the freeze. -/
  fz : GName
  /-- (#90 pg53, S8c) the TTL pin: a saved predicate over `(γl, id, t)` (`ttlRec`). -/
  wt : GName
  /-- (#90 pg86, W4; coordinator-E #84 7616100597) the epochs' start pin: a saved predicate over `(γl, ε)`
  (`lessorWs`), recorded per started epoch. -/
  ws : GName
  /-- (#90 keepAliveOnce LT, coordinator-E #84 7644658959) the lease-map tie's anchors (`monoList LtAnc`, `lessorLtMu`,
  `ltOwn`). -/
  an : GName
  /-- (LT) the anchors' certificate: the creator's saved predicate over `(a, D)` (`ltCert`). -/
  ψ : GName
  /-- (nx, D1, coordinator-E #84 7637478512) **The lessor's no-expiry bit**, static: `true` only for a lessor whose
  deployment premise is that no lease expires (the monotone mode, and the revocable mode with auth on). Where the
  lessor's ghost held `¬ leasesNoExpiry` (the seals, `epochEsMuW`, `lessorTimeMuX`'s start class), it holds
  `nx = false`; the opaque `leasesNoExpiry` is reached only at `Remaining`'s spec premise `nx = true →
  leasesNoExpiry`. -/
  nx : Bool
  /-- (#90 lease-timing, D1a P3a2a) **The lessor's cap bit**, static: `true` only for a lessor of a cluster whose TTLs
  are capped (`noExpiryCond`'s right disjunct, the `cap` of `lessorTtlPin`'s law). Under it, S3 and primacy, every
  record not `forever` has a monotonic reading or its wall past Go's window (`xMonoCap`), which narrows `xTie`'s
  second arm to a wall past 2157 (gap G1). -/
  cap : Bool

/-! ### Histories -/

/-- The entries of epoch `ε`, in order. -/
def entriesIn (h : List XEntry) (ε : Nat) : List XEntry := h.filter (fun x => x.ep = ε)

/-- The last entry of epoch `ε` (the current expiry while the epoch lasts). -/
def lastInEpoch (h : List XEntry) (ε : Nat) : Option XEntry := (entriesIn h ε).getLast?

/-- The first entry of epoch `ε` (`Promote`'s, or `Grant`'s for a lease granted in the epoch). -/
def firstInEpoch (h : List XEntry) (ε : Nat) : Option XEntry := (entriesIn h ε).head?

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

/-- One step of `lastSeg`: a grant starts a new segment. -/
def segStep (s : List XEntry) (x : XEntry) : List XEntry := if x.kind = .grant then [x] else s ++ [x]

/-- **The last segment** of a list of entries (ruling 2 of #90 7522595641: the floor per segment): the entries
from its last `.grant` on (all of them if it has none). A re-grant of a revoked id in the same epoch (a client may
grant with an explicit ID, `v3_server.go:435-439`) starts a new segment. -/
def lastSeg (l : List XEntry) : List XEntry := l.foldl segStep []

theorem lastSeg_nil : lastSeg [] = [] := rfl

theorem lastSeg_snoc (l : List XEntry) (x : XEntry) :
    lastSeg (l ++ [x]) = if x.kind = .grant then [x] else lastSeg l ++ [x] := by
  simp [lastSeg, segStep, List.foldl_append]

/-- The last entry of a list is in its last segment. -/
theorem getLast_mem_lastSeg {l : List XEntry} {y : XEntry} (hy : l.getLast? = some y) : y ∈ lastSeg l := by
  suffices ∀ s, y ∈ l.foldl segStep s from this []
  induction l with
  | nil => simp at hy
  | cons a t ih =>
    intro s
    rw [List.foldl_cons]
    cases t with
    | nil =>
      simp only [List.getLast?_singleton, Option.some.injEq] at hy
      subst hy
      simp only [List.foldl_nil, segStep]; split <;> simp
    | cons b t' =>
      exact ih (by simpa [List.getLast?_cons] using hy) _

/-- The current segment of epoch `ε` in the history `h`: the entries of `ε` from the lease's last grant within
`ε` (`lastSeg`). -/
def segIn (h : List XEntry) (ε : Nat) : List XEntry := lastSeg (entriesIn h ε)

/-- The first entry of the current segment of epoch `ε` (`Promote`'s, or the segment's grant). -/
def segFirst (h : List XEntry) (ε : Nat) : Option XEntry := (segIn h ε).head?

/-- The lease was in the map when epoch `ε` began, and has not been granted again since in `ε`: the first entry
of `ε`'s current segment is `Promote`'s. -/
def promotedIn (h : List XEntry) (ε : Nat) : Prop :=
  ∃ x, segFirst h ε = some x ∧ x.kind = .promote

/-- **Within a segment of an epoch the entries only grow** (per segment, as L1, ruling 2 of #90 7522595641: a
re-grant of a revoked id in the epoch may start below the old segment's entries). -/
def epochMono (h : List XEntry) : Prop :=
  ∀ ε, (segIn h ε).Pairwise (fun x y => x.E ≤ y.E)

theorem lastSeg_getLast (l : List XEntry) : (lastSeg l).getLast? = l.getLast? := by
  suffices ∀ s, (l.foldl segStep s).getLast? = (s ++ l).getLast? by simpa [lastSeg] using this []
  induction l with
  | nil => intro s; simp
  | cons a t ih =>
    intro s
    rw [List.foldl_cons, ih]
    cases t with
    | nil => simp [segStep]; split <;> simp
    | cons b t' =>
      simp only [List.getLast?_append]
      cases hz : (b :: t').getLast? with
      | none => simp at hz
      | some z => simp only [List.getLast?_cons_cons, hz, Option.some_or]

/-- The epoch's last entry is its current segment's. -/
theorem segIn_getLast (h : List XEntry) (ε : Nat) : (segIn h ε).getLast? = lastInEpoch h ε := by
  simp [segIn, lastInEpoch, lastSeg_getLast]

theorem segIn_snoc_ne (h : List XEntry) (x : XEntry) (ε : Nat) (hne : x.ep ≠ ε) :
    segIn (h ++ [x]) ε = segIn h ε := by
  simp [segIn, entriesIn_snoc_ne h x ε hne]

/-- **The epoch's last entry is in its current segment** (the seal's entry: L1 bounds it). -/
theorem lastInEpoch_mem_segIn {h : List XEntry} {ε : Nat} {y : XEntry} (hy : lastInEpoch h ε = some y) :
    y ∈ segIn h ε :=
  getLast_mem_lastSeg hy

/-- An append of an entry of `ε` that is not a grant keeps the segment's first entry. -/
theorem segFirst_snoc_some (h : List XEntry) (x y : XEntry) (hk : x.kind ≠ .grant) (hy : segFirst h x.ep = some y) :
    segFirst (h ++ [x]) x.ep = some y := by
  unfold segFirst segIn at hy ⊢
  rw [entriesIn_snoc_eq, lastSeg_snoc]; simp only [hk, ↓reduceIte]
  cases hl : lastSeg (entriesIn h x.ep) with
  | nil => rw [hl] at hy; simp at hy
  | cons a l => rw [hl] at hy; simpa using hy

/-- **The segment's index** in epoch `ε`: the number of grants of the lease within `ε` so far. A seal is keyed by
it (`sealOk`), so that a re-grant of a revoked id in the epoch, which starts a new segment, is not stopped by the old
segment's seal. -/
def segIdx (h : List XEntry) (ε : Nat) : Nat := (entriesIn h ε).countP (fun x => x.kind = .grant)

theorem segIdx_snoc_eq (h : List XEntry) (x : XEntry) :
    segIdx (h ++ [x]) x.ep = segIdx h x.ep + (if x.kind = .grant then 1 else 0) := by
  simp [segIdx, entriesIn_snoc_eq, List.countP_append]

theorem segIdx_snoc_ne (h : List XEntry) (x : XEntry) (ε : Nat) (hne : x.ep ≠ ε) :
    segIdx (h ++ [x]) ε = segIdx h ε := by
  simp [segIdx, entriesIn_snoc_ne h x ε hne]

/-- (#90 r29) The entries of `l` in segment `n`, `k` grants before `l`: those with `n` grants up to and including
them. -/
def segOfAux : List XEntry → Nat → Nat → List XEntry
  | [], _, _ => []
  | x :: l, k, n =>
    (if k + (if x.kind = .grant then 1 else 0) = n then [x] else []) ++
      segOfAux l (k + (if x.kind = .grant then 1 else 0)) n

/-- (#90 r29) **Segment `n` of epoch `ε`** in the history `h`: the entries of `ε` with `n` grants of `ε` up to them
(segment `0` before the epoch's first grant; segment `n ≥ 1` from its `n`-th grant on). The current one is `segIn`
(`segAt_cur`); an older one, which a re-grant has left, keeps its entries (`segAt_mem_prefix`). -/
def segAt (h : List XEntry) (ε n : Nat) : List XEntry := segOfAux (entriesIn h ε) 0 n

theorem segOfAux_append (l m : List XEntry) (k n : Nat) :
    segOfAux (l ++ m) k n = segOfAux l k n ++ segOfAux m (k + l.countP (fun x => x.kind = .grant)) n := by
  induction l generalizing k with
  | nil => simp [segOfAux]
  | cons a l ih =>
    simp only [List.cons_append, segOfAux, ih, List.append_assoc, List.countP_cons]
    by_cases ha : a.kind = .grant
    · simp only [ha, ↓reduceIte, decide_true]
      rw [show k + 1 + List.countP (fun x => decide (x.kind = XKind.grant)) l =
        k + (List.countP (fun x => decide (x.kind = XKind.grant)) l + 1) by omega]
    · simp [ha]

theorem segOfAux_gt (l : List XEntry) (k n : Nat) (h : k + l.countP (fun x => x.kind = .grant) < n) :
    segOfAux l k n = [] := by
  induction l generalizing k with
  | nil => rfl
  | cons a l ih =>
    simp only [List.countP_cons] at h
    simp only [segOfAux]
    rw [ih _ (by split <;> simp_all <;> omega)]
    split <;> simp_all <;> omega

/-- (#90 r29) Induction on a list from its end. -/
theorem xsnoc_ind {P : List XEntry → Prop} (h0 : P []) (hs : ∀ l x, P l → P (l ++ [x])) (l : List XEntry) : P l := by
  rw [← List.reverse_reverse l]
  induction l.reverse with
  | nil => exact h0
  | cons x t ih => rw [List.reverse_cons]; exact hs _ _ ih

theorem segOfAux_cur (l : List XEntry) :
    segOfAux l 0 (l.countP (fun x => x.kind = .grant)) = lastSeg l := by
  refine xsnoc_ind (P := fun l => segOfAux l 0 (l.countP (fun x => x.kind = .grant)) = lastSeg l) rfl
    (fun l x ih => ?_) l
  · rw [segOfAux_append, lastSeg_snoc, List.countP_append]
    by_cases hk : x.kind = .grant
    · rw [segOfAux_gt l 0 _ (by simp [hk])]
      simp [segOfAux, hk]
    · simp [segOfAux, hk, ih]

/-- The current segment is `segIn`. -/
theorem segAt_cur (h : List XEntry) (ε : Nat) : segAt h ε (segIdx h ε) = segIn h ε :=
  segOfAux_cur _

theorem segAt_snoc_ne (h : List XEntry) (x : XEntry) (ε n : Nat) (hne : x.ep ≠ ε) :
    segAt (h ++ [x]) ε n = segAt h ε n := by
  simp only [segAt, entriesIn_snoc_ne h x ε hne]

theorem segAt_snoc_eq (h : List XEntry) (x : XEntry) (n : Nat) :
    segAt (h ++ [x]) x.ep n = segAt h x.ep n ++ (if segIdx (h ++ [x]) x.ep = n then [x] else []) := by
  simp only [segAt, entriesIn_snoc_eq, segOfAux_append, segIdx_snoc_eq, segIdx]
  simp [segOfAux]

/-- (#90 r29) An appended entry is in its epoch's current segment. -/
theorem mem_segAt_snoc_self (h : List XEntry) (x : XEntry) : x ∈ segAt (h ++ [x]) x.ep (segIdx (h ++ [x]) x.ep) := by
  rw [segAt_snoc_eq]; simp

/-- An entry of a segment stays in it as the history grows. -/
theorem segAt_mem_prefix {h h' : List XEntry} (hp : h <+: h') {ε n : Nat} {x : XEntry} (hx : x ∈ segAt h ε n) :
    x ∈ segAt h' ε n := by
  obtain ⟨d, rfl⟩ := hp
  simp only [segAt, entriesIn, List.filter_append] at hx ⊢
  rw [segOfAux_append]
  exact List.mem_append_left _ hx

/-- (#90 r29) The head of a list's last segment is a grant, or the list's head. -/
theorem lastSeg_head (l : List XEntry) {y : XEntry} (hy : (lastSeg l).head? = some y) :
    y.kind = .grant ∨ l.head? = some y := by
  revert y
  refine xsnoc_ind (P := fun l => ∀ {y : XEntry}, (lastSeg l).head? = some y → y.kind = .grant ∨ l.head? = some y)
    (fun hy => by simp [lastSeg_nil] at hy) (fun l x ih => ?_) l
  intro y hy
  · rw [lastSeg_snoc] at hy
    by_cases hk : x.kind = .grant
    · simp only [hk, ↓reduceIte, List.head?_cons, Option.some.injEq] at hy
      subst hy; exact Or.inl hk
    · simp only [hk, ↓reduceIte] at hy
      cases hl : lastSeg l with
      | nil =>
        rw [hl] at hy
        simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hy
        subst hy
        have : l = [] := by
          cases l with
          | nil => rfl
          | cons a t =>
            have := lastSeg_getLast (a :: t)
            rw [hl] at this
            simp only [List.getLast?_nil] at this
            exact absurd this.symm (by simp)
        subst this; right; rfl
      | cons b t =>
        rw [hl] at hy ih
        simp only [List.cons_append, List.head?_cons] at hy ih
        rcases ih hy with h1 | h1
        · exact Or.inl h1
        · right
          cases l with
          | nil => simp at h1
          | cons a t' => simpa using h1

/-- (#90 r29) An entry of a list's last segment is the list's. -/
theorem mem_of_mem_lastSeg {l : List XEntry} {y : XEntry} (hy : y ∈ lastSeg l) : y ∈ l := by
  revert y
  refine xsnoc_ind (P := fun l => ∀ {y : XEntry}, y ∈ lastSeg l → y ∈ l)
    (fun hy => by simp [lastSeg_nil] at hy) (fun l x ih => ?_) l
  intro y hy
  rw [lastSeg_snoc] at hy
  split at hy
  · simp only [List.mem_singleton] at hy; subst hy; simp
  · rcases List.mem_append.1 hy with h | h
    · exact List.mem_append_left _ (ih h)
    · simp only [List.mem_singleton] at h; subst h; simp

/-- (#90 r29) **No epoch of `h` starts with a `.renew`** (a renewal follows an entry of its epoch). -/
def epochFirstOk (h : List XEntry) : Prop :=
  ∀ ε x, firstInEpoch h ε = some x → x.kind ≠ .renew

/-- (#90 r29) The first entry of a segment is a `.grant`, or the epoch's first entry. -/
theorem segFirst_kind {h : List XEntry} {ε : Nat} {y : XEntry} (hok : epochFirstOk h) (hy : segFirst h ε = some y) :
    y.kind = .grant ∨ (y.kind = .promote ∧ firstInEpoch h ε = some y) := by
  rcases lastSeg_head (entriesIn h ε) hy with hk | hk
  · exact Or.inl hk
  · cases hyk : y.kind with
    | promote => exact Or.inr ⟨rfl, hk⟩
    | grant => exact Or.inl rfl
    | renew => exact absurd hyk (hok ε y hk)

theorem epochFirstOk_snoc {h : List XEntry} {x : XEntry} (hok : epochFirstOk h)
    (hx : x.kind = .renew → ∃ y ∈ h, y.ep = x.ep) : epochFirstOk (h ++ [x]) := by
  intro ε y hy
  by_cases hε : x.ep = ε
  · subst hε
    unfold firstInEpoch at hy
    rw [entriesIn_snoc_eq] at hy
    cases he : entriesIn h x.ep with
    | nil =>
      rw [he] at hy
      simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hy
      subst hy
      intro hk
      obtain ⟨z, hz, hze⟩ := hx hk
      have : z ∈ entriesIn h x.ep := List.mem_filter.2 ⟨hz, by simp [hze]⟩
      rw [he] at this; cases this
    | cons a t =>
      rw [he] at hy
      simp only [List.cons_append, List.head?_cons] at hy
      exact hok x.ep y (by unfold firstInEpoch; rw [he]; exact hy)
  · rw [firstInEpoch_snoc_ne h x ε hε] at hy; exact hok ε y hy

/-- (#90 pg104) A history whose entries are all `.renew`s is empty (`epochFirstOk`: its first entry would begin an
epoch). -/
theorem epochFirstOk_allRenew_nil {h : List XEntry} (hok : epochFirstOk h) (hr : ∀ y ∈ h, y.kind = .renew) :
    h = [] := by
  cases h with
  | nil => rfl
  | cons y t =>
    exfalso
    exact hok y.ep y (by simp [firstInEpoch, entriesIn]) (hr y (by simp))

/-- (#90 pg104, ledger pg102 T-pg102b) **No `.grant` in an epoch begun with a `.promote`** (per lease: a promoted id
was in `Promote`'s map, and `Grant` grants only an id no snapshot has). -/
def promoNoGrant (h : List XEntry) : Prop :=
  ∀ ε p, firstInEpoch h ε = some p → p.kind = .promote → ∀ g ∈ entriesIn h ε, g.kind ≠ .grant

theorem promoNoGrant_nil : promoNoGrant [] := by
  intro ε p hp; simp [firstInEpoch, entriesIn] at hp

theorem promoNoGrant_snoc {h : List XEntry} {x : XEntry} (hok : promoNoGrant h)
    (hx : x.kind = .grant → entriesIn h x.ep = []) : promoNoGrant (h ++ [x]) := by
  intro ε p hp hpk g hg
  by_cases hε : x.ep = ε
  · subst hε
    unfold firstInEpoch at hp
    rw [entriesIn_snoc_eq] at hp hg
    cases he : entriesIn h x.ep with
    | nil =>
      rw [he] at hp hg
      simp only [List.nil_append, List.head?_cons, Option.some.injEq] at hp
      subst hp
      simp only [List.nil_append, List.mem_singleton] at hg
      subst hg
      intro hk; rw [hk] at hpk; cases hpk
    | cons a t =>
      rw [he] at hp hg
      simp only [List.cons_append, List.head?_cons, Option.some.injEq] at hp
      rcases List.mem_append.1 hg with hg | hg
      · exact hok x.ep p (by unfold firstInEpoch; rw [he]; simp [hp]) hpk g (by rw [he]; exact hg)
      · simp only [List.mem_singleton] at hg
        subst hg
        intro hk; have := hx hk; rw [he] at this; cases this
  · rw [firstInEpoch_snoc_ne h x ε hε] at hp
    rw [entriesIn_snoc_ne h x ε hε] at hg
    exact hok ε p hp hpk g hg

/-- **The seals of a lease's history** `h` (`sl ε n`: the seal of its segment `n` of epoch `ε`, if any): every seal
is of a segment that exists, and the current segment's seal is the epoch's last entry (no entry follows it). (#90 r29)
And a seal bounds every entry of its segment (`segAt`), an old one's too: what the server's close reads of a refresh
token of the segment (`renewTok_le_seal`). -/
def sealOk (sl : Nat → Nat → Option XEntry) (h : List XEntry) : Prop :=
  ∀ ε n x, sl ε n = some x → n ≤ segIdx h ε ∧ (segIdx h ε = n → lastInEpoch h ε = some x) ∧
    ∀ z ∈ segAt h ε n, z.E ≤ x.E

theorem sealOk_nil (sl : Nat → Nat → Option XEntry) (hn : ∀ ε n, sl ε n = none) : sealOk sl [] := by
  intro ε n x hx; rw [hn] at hx; cases hx

/-- An append keeps the seals: a grant starts a new segment (no seal of it yet); any other entry needs its
segment unsealed. -/
theorem sealOk_snoc (sl : Nat → Nat → Option XEntry) (h : List XEntry) (x : XEntry) (hs : sealOk sl h)
    (hns : x.kind ≠ .grant → sl x.ep (segIdx h x.ep) = none) : sealOk sl (h ++ [x]) := by
  intro ε n y hy
  obtain ⟨hn, hl, hb⟩ := hs ε n y hy
  by_cases hε : x.ep = ε
  · subst hε
    have hsa := segAt_snoc_eq h x n
    rw [segIdx_snoc_eq] at hsa ⊢
    by_cases hk : x.kind = .grant
    · simp only [hk, ↓reduceIte] at hsa ⊢
      rw [if_neg (by omega), List.append_nil] at hsa
      rw [hsa]
      exact ⟨by omega, fun h' => by omega, hb⟩
    · simp only [hk, ↓reduceIte, Nat.add_zero] at hsa ⊢
      have hne : segIdx h x.ep ≠ n := by
        intro h'; subst h'; rw [hns hk] at hy; cases hy
      rw [if_neg hne, List.append_nil] at hsa
      rw [hsa]
      exact ⟨hn, fun h' => absurd h' hne, hb⟩
  · rw [segIdx_snoc_ne h x ε hε, lastInEpoch_snoc_ne h x ε hε, segAt_snoc_ne h x ε n hε]
    exact ⟨hn, hl, hb⟩

/-- **The seal freeze at a lease's history** (`sl` its seals, as `sealOk`'s): while `id` is frozen (`f = some id`), the
segment of its last entry has no seal. The time invariant keeps it per history, so that no seal of it is minted while
the write lock holds the freeze (`Renew`'s re-check to its append): a minter must refute the freeze, which its reader
share (at `none`) does. -/
def fzOk (f : Option w64) (id : w64) (h : List XEntry) (sl : Nat → Nat → Option XEntry) : Prop :=
  f = some id → ∀ y, h.getLast? = some y → sl y.ep (segIdx h y.ep) = none

theorem fzOk_none (id : w64) (h : List XEntry) (sl : Nat → Nat → Option XEntry) : fzOk none id h sl := by
  intro hf; cases hf

theorem fzOk_other {f : Option w64} {id : w64} (h : List XEntry) (sl : Nat → Nat → Option XEntry)
    (hne : f ≠ some id) : fzOk f id h sl := fun hf => absurd hf hne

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

/-- An append keeps `epochMono` when the new entry is a grant (a new segment) or at least its epoch's last one. -/
theorem epochMono_snoc (h : List XEntry) (x : XEntry) (hm : epochMono h)
    (hx : x.kind ≠ .grant → ∀ y, lastInEpoch h x.ep = some y → y.E ≤ x.E) : epochMono (h ++ [x]) := by
  intro ε
  by_cases hne : x.ep = ε
  · subst hne
    have hseg : segIn (h ++ [x]) x.ep = if x.kind = .grant then [x] else segIn h x.ep ++ [x] := by
      simp only [segIn]; rw [entriesIn_snoc_eq, lastSeg_snoc]
    rw [hseg]
    split
    · exact List.pairwise_singleton _ _
    · rename_i hk
      rw [List.pairwise_append]
      refine ⟨hm x.ep, List.pairwise_singleton _ _, ?_⟩
      intro a ha b hb
      rw [List.mem_singleton] at hb
      rw [hb]
      cases hl : (segIn h x.ep).getLast? with
      | none =>
        have : segIn h x.ep = [] := List.getLast?_eq_none_iff.mp hl
        rw [this] at ha; cases ha
      | some y =>
        have hyx : y.E ≤ x.E := hx hk y (by rw [← segIn_getLast]; exact hl)
        have hay : a.E ≤ y.E := pw_le_last (hm x.ep) ha hl
        grind
  · rw [segIn_snoc_ne h x ε hne]; exact hm ε

/-- **Every entry of an epoch's current segment is at most the epoch's last one** (the seal's bound). -/
theorem le_lastInEpoch (h : List XEntry) (x y : XEntry) (hm : epochMono h) (hx : x ∈ segIn h x.ep)
    (hy : lastInEpoch h x.ep = some y) : x.E ≤ y.E :=
  pw_le_last (hm x.ep) hx (by rw [segIn_getLast]; exact hy)

/-! ### L1, the floor -/

/-- An entry at least the epoch's floor: `τs + (D + t)/(1+ρ)` (`D` in nanoseconds, `t` in seconds). -/
def floorOk (τs : Rat) (D : Int) (x : XEntry) : Prop :=
  τs + ((D + x.t * 1000000000 : Int) : Rat) / (1 + rho) ≤ x.E

/-- **L1, per segment** (ruling 2 of #90 7522595641): when the current segment of epoch `ε` starts with a promote
entry (the lease was in the map when `ε` began and has not been granted again in `ε`), every entry of the segment is
at least the floor. A segment started by a grant (a re-grant of a revoked id in `ε`) is not bound by it. -/
def epochFloor (h : List XEntry) (ε : Nat) (τs : Rat) (D : Int) : Prop :=
  promotedIn h ε → ∀ x ∈ segIn h ε, floorOk τs D x

/-- **L1 at the seal**: the epoch's last entry of a promoted segment is at least the floor. -/
theorem epochFloor_last {h : List XEntry} {ε : Nat} {τs : Rat} {D : Int} {y : XEntry} (hf : epochFloor h ε τs D)
    (hp : promotedIn h ε) (hy : lastInEpoch h ε = some y) : floorOk τs D y :=
  hf hp y (lastInEpoch_mem_segIn hy)

/-- An append keeps L1 when the new entry is of another epoch or at least the floor (vacuous for a grant, which
starts a new segment). -/
theorem epochFloor_snoc (h : List XEntry) (x : XEntry) (ε : Nat) (τs : Rat) (D : Int)
    (hf : epochFloor h ε τs D) (hx : x.ep = ε → promotedIn (h ++ [x]) ε → floorOk τs D x) :
    epochFloor (h ++ [x]) ε τs D := by
  intro hp y hy
  by_cases hne : x.ep = ε
  · subst hne
    have hseg : segIn (h ++ [x]) x.ep = if x.kind = .grant then [x] else segIn h x.ep ++ [x] := by
      simp only [segIn]; rw [entriesIn_snoc_eq, lastSeg_snoc]
    rw [hseg] at hy
    split at hy
    · simp only [List.mem_singleton] at hy; subst hy; exact hx rfl hp
    · rename_i hk
      rcases List.mem_append.mp hy with hy | hy
      · -- the segment was promoted before the append (it had a first entry)
        have hp' : promotedIn h x.ep := by
          obtain ⟨z, hz, hzk⟩ := hp
          refine ⟨z, ?_, hzk⟩
          unfold segFirst at hz ⊢
          rw [hseg] at hz; simp only [hk, ↓reduceIte] at hz
          cases hl : segIn h x.ep with
          | nil => rw [hl] at hy; cases hy
          | cons a l => rw [hl] at hz; simpa using hz
        exact hf hp' y hy
      · simp only [List.mem_singleton] at hy; subst hy; exact hx rfl hp
  · rw [segIn_snoc_ne h x ε hne] at hy
    have hp' : promotedIn h ε := by
      obtain ⟨z, hz, hk⟩ := hp
      exact ⟨z, by rwa [segFirst, segIn_snoc_ne h x ε hne] at hz, hk⟩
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
remaining time plus one second `S`. `delay` is at least its value `A − (rem − base)` less `lo` (B1's lower
half, a hypothesis: under (c), the integer form, `A` is the floored rate term and `lo = 0`, `promoteDelayZ_bounds`),
and `A ≥ S + lo` (at least `target` leases in the window: `rate_ge`). Then the refresh at `t ≥ s` is not below
`s`. -/
theorem pile_floor_case1 {s t delay A rem base S lo : Int} (hts : s ≤ t)
    (hd : A - (rem - base) - lo ≤ delay) (hw : rem ≤ base + S) (hA : S + lo ≤ A) : s ≤ t + delay := by
  omega

/-- **The pile-up floor, case 2**: `nextWindow = base + delay_p` (`ls:567`), set by the previous lease `p` of
the window, so the bound is two-sided (review 7511526405, H3): `delay_l` at least its value less `lo`, `delay_p`
at most its value plus `hi` (hypotheses; under (c) `lo = 0`, `hi = 1`, `promoteDelayZ_bounds`), with `A_l`, `A_p` the rate terms and
`lo + hi ≤ A_l − A_p` (`rate_step` under (c)); the readings `rem_x = e_x − τ_x`, `p` read before `l` is
refreshed (`τ_p ≤ t`), the base read after the sort (`T1 ≤ τ_b`), the sort after `s` (`s ≤ T0`), and the
sort's near-order (`b` before `p`: `e_b ≤ e_p + (T1 − T0)`). Then the refresh of `l` at `t` is not below
`s`. -/
theorem pile_floor_case2 {s t T0 T1 τb τp eb ep delayL delayP AL AP remL : Int} {lo hi : Int}
    (hdl : AL - (remL - (eb - τb)) - lo ≤ delayL) (hdp : delayP ≤ AP - ((ep - τp) - (eb - τb)) + hi)
    (hw : remL ≤ (eb - τb) + delayP) (hA : lo + hi ≤ AL - AP)
    (hpt : τp ≤ t) (hT1 : T1 ≤ τb) (hT0 : s ≤ T0) (hnear : eb ≤ ep + (T1 - T0)) : s ≤ t + delayL := by
  omega

/-! ### An entry's bound (H1) -/

/-- **An entry's bound is its anchor's**: `E` is the real time at which the anchor reading says the clock
reaches `m`. With the anchor a reading of the boot, `E ≤ τ_y` for every later reading `y` with `v_y ≥ m`
(`reachBound_le`, under the drift bound). -/
def entryOk (x : XEntry) : Prop := x.E = reachBound x.a x.m

/-- (#90 r45, H1) **An anchor's bound against another reading of the boot, whichever came first**: for a reading
`y` within the drift bound of the anchor `a` (`clockPairOk`, either order) with `m ≤ v_y`, the moment `a` says the
clock reaches `m` is at most the later of the two readings' real times. If `a` came first, `reachBound_le`; if `y`
did, the clock had not gone back (`v_y ≤ v_a`, the lower drift bound), so `m ≤ v_a` and the bound is at most `τ_a`.
(No order of the readings is needed: the seal's reading and an entry's anchor are two persistent facts.) -/
theorem reachBound_le_max {a y : w64 × Nat} {m : Int} (hp : clockPairOk a y) (hm : m ≤ sint.Z y.1) :
    reachBound a m ≤ ((max a.2 y.2 : Nat) : Rat) := by
  rcases hp with ⟨hτ, hd⟩ | ⟨hτ, hd⟩
  · have h1 := reachBound_le hd hm
    have h2 : (y.2 : Rat) ≤ ((max a.2 y.2 : Nat) : Rat) := by exact_mod_cast Nat.le_max_right _ _
    exact Rat.le_trans h1 h2
  · unfold driftOk at hd
    obtain ⟨h1, -⟩ := hd
    have hq : (0 : Rat) ≤ (a.2 : Rat) - (y.2 : Rat) := by
      have : (y.2 : Rat) ≤ (a.2 : Rat) := by exact_mod_cast hτ
      grind
    have hge : (0 : Rat) ≤ ((sint.Z a.1 - sint.Z y.1 : Int) : Rat) := by
      unfold rho at h1; grind
    have hge' : 0 ≤ sint.Z a.1 - sint.Z y.1 := by exact_mod_cast hge
    have hma : ((m - sint.Z a.1 : Int) : Rat) ≤ 0 := by
      have : m - sint.Z a.1 ≤ 0 := by omega
      exact_mod_cast this
    have h2 : (a.2 : Rat) ≤ ((max a.2 y.2 : Nat) : Rat) := by exact_mod_cast Nat.le_max_left _ _
    unfold reachBound
    unfold rho
    grind

/-- (#90 r45, H1) **An entry's bound against a reading of the boot**: `x.E ≤ max τ_a τ_y` for a reading `y` past the
entry's deadline (`x.m ≤ v_y`), within the drift bound of its anchor (`reachBound_le_max`). -/
theorem entry_reach_le {x : XEntry} {y : w64 × Nat} (hx : entryOk x) (hp : clockPairOk x.a y)
    (hm : x.m ≤ sint.Z y.1) : x.E ≤ ((max x.a.2 y.2 : Nat) : Rat) := by
  rw [hx]; exact reachBound_le_max hp hm

/-- **The keep case's anchor** (`refreshKeepLater` keeps the old expiry `m`): the old anchor `o` or the new
reading `a`, whichever gives the larger bound of the same deadline `m`. -/
def keepAnchor (o a : w64 × Nat) (m : Int) : w64 × Nat :=
  if reachBound o m ≤ reachBound a m then a else o

theorem keepAnchor_ge_old (o a : w64 × Nat) (m : Int) :
    reachBound o m ≤ reachBound (keepAnchor o a m) m := by
  unfold keepAnchor; split <;> grind

theorem keepAnchor_ge_new (o a : w64 × Nat) (m : Int) :
    reachBound a m ≤ reachBound (keepAnchor o a m) m := by
  unfold keepAnchor; split <;> grind

/-- **A promise below a reading's bound**: the client's send time `τ0` before the reading `a`, and the
deadline `m` at least `a`'s monotonic value plus the TTL `T` (nanoseconds). `Renew`'s post in both cases (the
new expiry `m = v_a + T`, or the kept one `m ≥ v_a + T`, with `keepAnchor_ge_new`). -/
theorem promise_le_reach {a : w64 × Nat} {τ0 : Rat} {T m : Int} (h0 : τ0 ≤ (a.2 : Rat))
    (hm : sint.Z a.1 + T ≤ m) : τ0 + (T : Rat) / (1 + rho) ≤ reachBound a m := by
  unfold reachBound
  have hT : (T : Rat) ≤ ((m - sint.Z a.1 : Int) : Rat) := by
    have : T ≤ m - sint.Z a.1 := by omega
    exact_mod_cast this
  unfold rho
  grind

/-- **The new-value case keeps the epoch's entries growing**: a later reading `a` (within the drift bound of
the old anchor `o`) of a later deadline gives a bound at least the old one (the upper drift bound). -/
theorem reachBound_later_ge {o a : w64 × Nat} {m m' : Int} (hd : driftOk o a) (hm : m ≤ m') :
    reachBound o m ≤ reachBound a m' := by
  unfold reachBound
  unfold driftOk at hd
  obtain ⟨-, hr⟩ := hd
  have h1 : ((m - sint.Z o.1 : Int) : Rat) ≤
      ((m' - sint.Z a.1 : Int) : Rat) + ((sint.Z a.1 - sint.Z o.1 : Int) : Rat) := by
    have : m - sint.Z o.1 ≤ (m' - sint.Z a.1) + (sint.Z a.1 - sint.Z o.1) := by omega
    exact_mod_cast this
  unfold rho at hr ⊢
  grind

/-- **`Renew`'s new expiry does not wrap** (`notes/lease-stage-b.md` §2.1, O1's `m ≥ v_a + ttl·10^9`):
`refreshKeepLater`'s new expiry, at the combined pin (lease-fix10-11-12), `ext = mono − s + W64 (ttlDurationZ ttl)`
(64-bit words: the reading `mono`, `startNano` `s`, the TTL in seconds, its duration saturated at the `int64` bounds),
is, as an integer, the reading plus the TTL less `s`, so its monotonic value `ext + s` is `mono + ttl·10^9`. Its
hypotheses are facts of the run: the TTL at most fix12's `MaxLeaseTTL` (946080000 s, about 30 years: `Grant`
refuses a longer one), and the reading below `2^62` (`ReadingCond`: `readingCond_mono`, `read_mono_pos`;
`GooseLang/Ext/Clock/ReadingDrift.lean`). (Until the pin: the sum's bound `mono + ttl·10^9 < 2^63` was a hypothesis.) -/
theorem renewNoWrap {ext mono s ttl : w64} (heq : ext = mono - s + W64 (ttlDurationZ (sint.Z ttl)))
    (hs : 0 ≤ sint.Z s) (hsm : sint.Z s ≤ sint.Z mono) (ht : 0 ≤ sint.Z ttl)
    (hcap : sint.Z ttl ≤ 946080000) (hmono : sint.Z mono < 2 ^ 62) :
    sint.Z ext + sint.Z s = sint.Z mono + sint.Z ttl * 1000000000 := by
  have hd : ttlDurationZ (sint.Z ttl) = sint.Z ttl * 1000000000 := by
    unfold ttlDurationZ clampI64 maxI64 minI64; omega
  have hw : (W64 (ttlDurationZ (sint.Z ttl)) : w64) = ttl * W64 1000000000 := by
    rw [hd]
    apply BitVec.eq_of_toInt_eq
    have h1 := sint_W64_ttlDurationZ (sint.Z ttl)
    rw [hd] at h1
    have h1' : (W64 (sint.Z ttl * 1000000000) : w64).toInt = sint.Z ttl * 1000000000 := h1
    rw [h1']
    have : sint.Z (ttl * W64 1000000000) = sint.Z ttl * 1000000000 := by word
    exact this.symm
  subst heq
  rw [hw]
  word

/-! ### `Promote`'s entries meet the floor (#90 r7 (P1), `notes/lease-stage-b.md` §2.2) -/

/-- **`addDurationSat`'s three outcomes**: saturated at `MaxInt64`, exact, or clamped at `MinInt64`. -/
theorem addDurationSatZ_cases (a b : Int) :
    (addDurationSatZ a b = maxI64 ∧ (a = maxI64 ∨ b = maxI64 ∨ maxI64 ≤ a + b)) ∨
    (addDurationSatZ a b = a + b ∧ minI64 ≤ a + b ∧ a + b ≤ maxI64) ∨
    (addDurationSatZ a b = minI64 ∧ a + b < minI64) := by
  unfold addDurationSatZ clampI64
  by_cases h : a = maxI64 ∨ b = maxI64
  · rw [if_pos h]; exact .inl ⟨rfl, by omega⟩
  · rw [if_neg h]; simp only [maxI64, minI64] at *; omega

/-- `MaxInt64` absorbs in `addDurationSat` (a saturated duration stays saturated). -/
theorem addDurationSatZ_absorb_left (b : Int) : addDurationSatZ maxI64 b = maxI64 := by
  unfold addDurationSatZ; rw [if_pos (.inl rfl)]

theorem addDurationSatZ_absorb_right (a : Int) : addDurationSatZ a maxI64 = maxI64 := by
  unfold addDurationSatZ; rw [if_pos (.inr rfl)]

/-- **The unsaturated refresh is not below the floor** (lease-fix10, `notes/lease-fix10-int-delay.md`; #90 option
(b)): a lease refreshed at the reading `t` by `addDurationSat(delay, D)` (`Promote`'s pile-up, `ls:589`), the refresh
adding the TTL's `TT` saturated (`addDurationSatZ`, `Lease.refresh.spec`), with `delay` either saturated
(`promoteDelay`'s `math.MaxInt64`) or at least `s − t` (`pile_floor`: the window's floor), reaches at least `s + D +
TT`, as integers, when the sum is not saturated (`< MaxInt64`: `Lease.refresh.spec` gives it, under S3, of an expiry
with a monotonic reading). An unsaturated sum is at least the exact one (a clamp at `MinInt64` only raises it), and a
saturated `delay` saturates the sum. -/
theorem promote_sat_ge {s t delay D TT : Int}
    (hns : addDurationSatZ (addDurationSatZ delay D) TT < maxI64)
    (hd : delay = maxI64 ∨ s ≤ t + delay) :
    s + D + TT ≤ t + addDurationSatZ (addDurationSatZ delay D) TT := by
  have hx : addDurationSatZ delay D ≠ maxI64 := by
    intro h; rw [h, addDurationSatZ_absorb_left] at hns; exact Int.lt_irrefl _ hns
  have hd' : s ≤ t + delay := by
    rcases hd with hd | hd
    · exact absurd (show addDurationSatZ delay D = maxI64 by rw [hd]; exact addDurationSatZ_absorb_left D) hx
    · exact hd
  have h1 := addDurationSatZ_cases delay D
  generalize addDurationSatZ delay D = x at h1 hns hx ⊢
  have h2 := addDurationSatZ_cases x TT
  generalize addDurationSatZ x TT = y at h2 hns ⊢
  simp only [maxI64, minI64] at *
  omega

/-- `Promote`'s first loop (`refresh(extend)`, `ls:552`) is the pile-up's form at `delay = 0`. -/
theorem addDurationSatZ_zero_left {D : Int} (hD : 0 ≤ D) (hDm : D ≤ maxI64) :
    addDurationSatZ (addDurationSatZ 0 D) = addDurationSatZ D := by
  have : addDurationSatZ 0 D = D := by
    have h1 := addDurationSatZ_cases 0 D
    simp only [maxI64, minI64] at *
    omega
  rw [this]

/-- **A `.promote` entry meets L1's floor** (`floorOk`, `notes/lease-stage-b.md` §2.2; the real-time form by
`reachBound_floor`): its anchor `x.a` (the refresh's reading) within the drift bound of the epoch's start `s`
(`epochStart`'s `(ms, τs)`), its bound its anchor's (`entryOk`), its monotonic value the anchor's plus the refresh's
sum (`Lease.refresh.spec`: `ext' + s = mono + addDurationSatZ d (ttlDuration ttl)`, with `d = addDurationSat(delay,
D)`; the first loop: `addDurationSatZ_zero_left`), that sum not saturated (#90 option (b): `Lease.refresh.spec` gives
it, under S3, of every expiry with a monotonic reading, the only ones that need the floor; a saturated sum leaves the
expiry in the tie's no-monotonic arm), and `delay` saturated or at least `s − t` (the window's floor, `pile_floor`).
No bound on `D`, the TTL or the readings: an unsaturated sum is at least the exact one, and the TTL's duration is not
saturated either (`MaxInt64` absorbs), so it is `ttl·10⁹` or a clamp above it. -/
theorem promote_entry_floor {s : w64 × Nat} {D delay : Int} {x : XEntry}
    (hd : driftOk s x.a) (hok : entryOk x)
    (hm : x.m = sint.Z x.a.1 + addDurationSatZ (addDurationSatZ delay D) (ttlDurationZ x.t))
    (hns : addDurationSatZ (addDurationSatZ delay D) (ttlDurationZ x.t) < maxI64)
    (hdel : delay = maxI64 ∨ sint.Z s.1 ≤ sint.Z x.a.1 + delay) :
    floorOk (s.2 : Rat) D x := by
  have hge := promote_sat_ge (s := sint.Z s.1) (t := sint.Z x.a.1) (D := D) hns hdel
  have hTT : x.t * 1000000000 ≤ ttlDurationZ x.t := by
    apply Classical.byContradiction; intro hc
    have hT : ttlDurationZ x.t = maxI64 := by
      simp only [ttlDurationZ, clampI64, maxI64, minI64] at *
      omega
    rw [hT, addDurationSatZ_absorb_right] at hns
    exact Int.lt_irrefl _ hns
  unfold floorOk
  rw [hok]
  exact reachBound_floor (D := D) (T := x.t * 1000000000) (x := x.m) hd (by rw [hm]; omega)

/-! ### `Promote`'s pile-up window (the loop invariant's arithmetic; #90 r7 (P1), §2.2) -/

/-- Truncated division by a positive divisor is the floor or one above it. -/
theorem tdiv_bounds_pos (N t : Int) (ht : 0 < t) : N / t ≤ N.tdiv t ∧ N.tdiv t ≤ N / t + 1 := by
  rw [Int.tdiv_eq_ediv, Int.sign_eq_one_of_pos ht]
  split <;> omega

theorem sub_mul_ediv_pos (a g t : Int) (ht : 0 < t) : (a - g * t) / t = a / t - g := by
  rw [Int.sub_eq_add_neg, ← Int.neg_mul, Int.add_mul_ediv_right _ _ (by omega)]; omega

/-- **`promoteDelay`'s two-sided bound** (B1 = (c), `notes/lease-fix10-int-delay.md`; `lo = 0`, `hi = 1` of
`pile_floor_case1`/`_case2`): saturated by the rate (`e / t` past `MaxInt64 / 10^9`, 6.9·10^12 leases at the default
rate), or at most `A − g + 1` (`A = ⌊10^9·e/t⌋`) and either clamped at `MaxInt64` or at least `A − g`. -/
theorem promoteDelayZ_bounds (e t g : Int) (ht : 1 ≤ t) :
    (maxI64 / 1000000000 < e / t ∧ promoteDelayZ e t g = maxI64) ∨
    (e / t ≤ maxI64 / 1000000000 ∧ promoteDelayZ e t g ≤ 1000000000 * e / t - g + 1 ∧
      (promoteDelayZ e t g = maxI64 ∨ 1000000000 * e / t - g ≤ promoteDelayZ e t g)) := by
  unfold promoteDelayZ
  by_cases h : e / t > maxI64 / 1000000000
  · rw [if_pos h]; exact .inl ⟨h, rfl⟩
  · rw [if_neg h]
    refine .inr ⟨by omega, ?_⟩
    have hb := tdiv_bounds_pos (1000000000 * e - g * t) t (by omega)
    rw [sub_mul_ediv_pos _ _ _ (by omega)] at hb
    omega

/-- `rate_ge` over `Int`: a window past its target has a rate term of at least a second. -/
theorem rate_ge_Z {k t : Int} (ht : 1 ≤ t) (hk : t ≤ k) : 1000000000 ≤ 1000000000 * k / t :=
  Int.le_ediv_of_mul_le (by omega) (Int.mul_le_mul_of_nonneg_left hk (by omega))

/-- `rate_step` over `Int`: one more lease adds at least a nanosecond (`t ≤ 10^9`). -/
theorem rate_step_Z {k t : Int} (ht : 1 ≤ t) (hts : t ≤ 1000000000) :
    1000000000 * k / t + 1 ≤ 1000000000 * (k + 1) / t := by
  have h1 : 1000000000 * k / t + 1 = (1000000000 * k + 1 * t) / t := by
    rw [Int.add_mul_ediv_right _ _ (by omega)]
  rw [h1]
  exact Int.ediv_le_ediv (by omega) (by omega)

theorem rate_mono_Z {k k' t : Int} (ht : 1 ≤ t) (hk : k ≤ k') :
    1000000000 * k / t ≤ 1000000000 * k' / t :=
  Int.ediv_le_ediv (by omega) (by omega)

/-- **The pile-up window's invariant** (`Promote`'s second loop, `ls:573-593`; `notes/sort-gapless.md` §1), at the
epoch start's reading `s` and a clock reading `τ` already taken: the window `[bw, nw]` is a fresh one (`nw ≤ bw + 1s`),
or set by the previous piled lease `p` (`nw = bw + delay_p`, at most `A(ex) + 1 − (s − τ)`, `p`'s gap at least `s −
τ`, `pile_gap`), or the count is past saturation (every later delay of the window is `MaxInt64`). -/
def pileWin (s τ bw nw ex tgt : Int) : Prop :=
  nw ≤ bw + 1000000000 ∨ nw - bw ≤ 1000000000 * ex / tgt + 1 - (s - τ) ∨ maxI64 / 1000000000 < ex / tgt

/-- **A piled lease's delay meets the floor** (the window's case 1 and case 2 at once, `pile_floor_case1`/`_case2`):
a lease of the window (`rem ≤ nw`) past its target (`tgt ≤ ex + 1`), refreshed at `t` after the window's reading
`τ`, gets a delay that is saturated or at least `s − t`: `promote_entry_floor`'s `hdel`. -/
theorem pile_floor {s τ t bw nw ex tgt rem : Int}
    (htg : 1 ≤ tgt) (htgS : tgt ≤ 1000000000) (hpile : tgt ≤ ex + 1)
    (hw : pileWin s τ bw nw ex tgt) (hrem : rem ≤ nw) (hτt : τ ≤ t) (hst : s ≤ t) :
    promoteDelayZ (ex + 1) tgt (rem - bw) = maxI64 ∨ s ≤ t + promoteDelayZ (ex + 1) tgt (rem - bw) := by
  have hge := rate_ge_Z htg hpile
  have hst' := rate_step_Z (k := ex) htg htgS
  have hm : ex / tgt ≤ (ex + 1) / tgt := Int.ediv_le_ediv (by omega) (by omega)
  rcases promoteDelayZ_bounds (ex + 1) tgt (rem - bw) htg with ⟨-, h⟩ | ⟨hn, -, h | h⟩
  · exact .inl h
  · exact .inl h
  · right
    unfold pileWin at hw
    omega

/-- After a piled lease `l` (its gap at least `s − τ_l`, `pile_gap`), the window is `l`'s (`nextWindow = baseWindow +
delay`, `ls:588`), at `l`'s reading. -/
theorem pile_next {s τl bw ex tgt rem : Int} (htg : 1 ≤ tgt)
    (hgap : s - τl ≤ rem - bw) :
    pileWin s τl bw (bw + promoteDelayZ (ex + 1) tgt (rem - bw)) (ex + 1) tgt := by
  rcases promoteDelayZ_bounds (ex + 1) tgt (rem - bw) htg with ⟨h, -⟩ | ⟨-, h, -⟩
  · exact .inr (.inr h)
  · exact .inr (.inl (by omega))

/-- A lease within the window's target keeps the invariant (at a later reading). -/
theorem pileWin_count {s τ τ' bw nw ex tgt : Int} (htg : 1 ≤ tgt) (hτ : τ ≤ τ')
    (hw : pileWin s τ bw nw ex tgt) : pileWin s τ' bw nw (ex + 1) tgt := by
  have hm := rate_mono_Z (k := ex) (k' := ex + 1) htg (by omega)
  have hm' : ex / tgt ≤ (ex + 1) / tgt := Int.ediv_le_ediv (by omega) (by omega)
  unfold pileWin at *
  omega

/-- **A lease's gap to the base** (`remaining − baseWindow`, the base `b` before `l` in the sort's order): with
`Remaining`'s values `rem_x = e_x − τ_x`, the sort's near-order (`e_b ≤ e_l + (T1 − T0)`, `wp_gapLess`), the base
read after the sort (`T1 ≤ τ_b`) and the sort after the epoch start (`s ≤ T0`), at least `s − τ_l`. -/
theorem pile_gap {s T0 T1 τb τl eb el : Int} (hnear : eb ≤ el + (T1 - T0)) (hT1 : T1 ≤ τb) (hs : s ≤ T0) :
    s - τl ≤ (el - τl) - (eb - τb) := by omega

/-! ### `Promote`'s pile-up rate term (B1 = (c), the integer form) -/

/-- **The split form of the rate term** (review 7511526405, Q4: `Duration(k/target)*Second +
Second*Duration(k%target)/Duration(target)`, which does not overflow where `Second*k` would) is the floor of
`S·k/target`. -/
theorem rate_split (S k t : Nat) (ht : 0 < t) : k / t * S + S * (k % t) / t = S * k / t := by
  have hk : S * k = S * (k % t) + t * (S * (k / t)) := by
    have h := Nat.div_add_mod k t
    calc S * k = S * (t * (k / t) + k % t) := by rw [h]
      _ = S * (k % t) + t * (S * (k / t)) := by
        rw [Nat.mul_add, Nat.add_comm, Nat.mul_left_comm]
  rw [hk, Nat.add_mul_div_left _ _ ht, Nat.mul_comm (k / t) S, Nat.add_comm]

/-- More leases in the window, a larger rate term (case 2's `A_l − A_p ≥ 0`, with an exact `delay`: `r = 0`). -/
theorem rate_mono (S k k' t : Nat) (hk : k ≤ k') : S * k / t ≤ S * k' / t :=
  Nat.div_le_div_right (Nat.mul_le_mul_left S hk)

/-- Past the window's target, the rate term is at least one second (case 1's `A ≥ S`, with `r = 0`). -/
theorem rate_ge (S k t : Nat) (ht : 0 < t) (hk : t ≤ k) : S ≤ S * k / t := by
  rw [Nat.le_div_iff_mul_le ht]
  exact Nat.mul_le_mul_left S hk

/-- One more lease in the window raises the rate term by at least one when the target is at most a second
(case 2's `lo + hi ≤ A_l − A_p` under (c), `lo = 0`, `hi = 1`; `target = 750`, `lessorCfg`'s rate 1000). The lemmas stay general in `t`:
fixing it does not simplify them. -/
theorem rate_step (S k t : Nat) (ht : 0 < t) (hts : t ≤ S) : S * k / t + 1 ≤ S * (k + 1) / t := by
  have h1 : S * k / t + 1 = (S * k + t) / t := (Nat.add_div_right _ ht).symm
  rw [h1]
  apply Nat.div_le_div_right
  rw [Nat.mul_add, Nat.mul_one]
  omega

/-! ### r9 (ii)'s check (#90, coordinator-E #84 7533559945; `notes/lease-stage-b.md` r11)

**An in-class lease keeps its monotonic reading.** `Promote`'s first-loop refresh is `Now().Add(d)` with `d =
addDurationSat(D, ttlDuration(ttl))`. Go's `Add` keeps the reading when its `addSec` keeps the packed wall seconds in
33 bits (`0 ≤ wallSec + dsec ≤ 2^33 − 1`, `dsec` the seconds of `d` plus a carry of at most one) and `ext + d` does
not wrap. Under S3 the reading's wall clock is before 2125 (`Clock.wallLimitSec`, `4891363200`, so its packed seconds
since 1885 are below `4891363200 + 2682288000`) and `0 ≤ ext < 2^62` (`leaseAnchor_mono_lt`); with the TTL at most
`946080000` s (fix12's cap) and `0 ≤ D ≤ promoteDMax`, all three hold. -/

/-- The bound on `Promote`'s extension `D` under which an in-class lease keeps its monotonic reading: `7·10^16` ns
(about 810 days; the margin left by 2125 + 30 years below Go's window end, 2157-03-16, is `70203391` s). -/
def promoteDMax : Int := 70000000000000000

/-- **r9 (ii)'s check, its arithmetic**: an in-class lease's refresh (`0 ≤ ttl ≤ 946080000`, `0 ≤ D ≤ promoteDMax`)
from an S3 reading (packed wall seconds `wsec` in `[0, wallLimitSec + 2682288000)`, `0 ≤ ext < 2^62`) meets Go's
conditions for `Add` to keep the monotonic reading, with the nanoseconds' carry. -/
theorem inclass_keeps_mono {wsec ext D ttl : Int} (hw0 : 0 ≤ wsec) (hw : wsec < 4891363200 + 2682288000)
    (he0 : 0 ≤ ext) (he : ext < 2 ^ 62) (hD0 : 0 ≤ D) (hD : D ≤ promoteDMax) (ht0 : 0 ≤ ttl)
    (ht : ttl ≤ 946080000) :
    addDurationSatZ D (ttlDurationZ ttl) = D + ttl * 1000000000 ∧
    0 ≤ wsec + addDurationSatZ D (ttlDurationZ ttl) / 1000000000 ∧
    wsec + addDurationSatZ D (ttlDurationZ ttl) / 1000000000 + 1 ≤ 2 ^ 33 - 1 ∧
    ext + addDurationSatZ D (ttlDurationZ ttl) < 2 ^ 63 := by
  have hT : ttlDurationZ ttl = ttl * 1000000000 := by
    simp only [ttlDurationZ, clampI64, maxI64, minI64]; omega
  have hS : addDurationSatZ D (ttlDurationZ ttl) = D + ttl * 1000000000 := by
    rw [hT]
    have h1 := addDurationSatZ_cases D (ttl * 1000000000)
    simp only [promoteDMax, maxI64, minI64] at *
    omega
  rw [hS]
  simp only [promoteDMax] at hD
  omega

/-- **The locality lemma of r9 (ii) is false** (`notes/lease-stage-b.md` r11): a lease `p` without a monotonic
reading (its `Remaining()` the wall clock's: arbitrary in the model, and after a wall-clock step in Go), placed by the
sort after the window's base `b` but read 5 s below it, piled past the target (`750`, rate 1000), widens the window to
`bw + delay_p`; the next lease `l`, in-class, read 6 s above the base and so within the window, gets a delay of about
−5 s, below the floor's `s − t_l` (minus the time since the epoch's start). Values: `bw = 10 s`, `rem_p = 5 s`,
`rem_l = 16 s`, the window's count 750 before `p`. -/
theorem pile_locality_counterexample :
    (5000000000 : Int) < 10000000000 ∧
      (16000000000 : Int) ≤ 10000000000 + promoteDelayZ 751 750 (5000000000 - 10000000000) ∧
      promoteDelayZ 752 750 (16000000000 - 10000000000) < -4000000000 := by
  simp only [promoteDelayZ, maxI64]
  decide

-- `promoteDelay`'s value and its two-sided bound: `SatArith.lean` (`promoteDelayZ`, `pd_bounds`, at the combined pin;
-- until the merge a draft `promoteDelayZ q g rnz` here, over the floored rate term).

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

/-! ### Countable instances (the ghost state stores these values) -/

/-- `Rat`, by its numerator and denominator. -/
instance rat_countable : Pos.Countable Rat :=
  countableOfLeftInverse (fun r : Rat => (r.num, r.den)) (fun p => mkRat p.1 p.2)
    (fun r => Rat.mkRat_self r)

/-- `XKind`, by its index. -/
instance XKind.countable : Pos.Countable XKind :=
  countableOfLeftInverse
    (fun k : XKind => match k with | .promote => (0 : Nat) | .grant => 1 | .renew => 2)
    (fun n => match n with | 0 => .promote | 1 => .grant | _ => .renew)
    (fun k => by cases k <;> rfl)

instance XEntry.countable : Pos.Countable XEntry :=
  countableOfLeftInverse (fun x : XEntry => (x.ep, x.kind, x.m, x.E, x.a, x.t))
    (fun p => ⟨p.1, p.2.1, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩) (fun _ => rfl)

instance LessorTimeNames.countable : Pos.Countable LessorTimeNames :=
  countableOfLeftInverse
    (fun γ : LessorTimeNames =>
      ((γ.ep, γ.xh, γ.sl, γ.ee), (γ.es, γ.wv, γ.xe, γ.fz, γ.wt, γ.ws), (γ.an, γ.ψ, γ.nx, γ.cap)))
    (fun p => ⟨p.1.1, p.1.2.1, p.1.2.2.1, p.1.2.2.2, p.2.1.1, p.2.1.2.1, p.2.1.2.2.1, p.2.1.2.2.2.1,
      p.2.1.2.2.2.2.1, p.2.1.2.2.2.2.2, p.2.2.1, p.2.2.2.1, p.2.2.2.2.1, p.2.2.2.2.2⟩)
    (fun _ => rfl)

instance LessorTimeNames.decEq : DecidableEq LessorTimeNames := fun a b =>
  decidable_of_iff (a.ep = b.ep ∧ a.xh = b.xh ∧ a.sl = b.sl ∧ a.ee = b.ee ∧ a.es = b.es ∧
      a.wv = b.wv ∧ a.xe = b.xe ∧ a.fz = b.fz ∧ a.wt = b.wt ∧ a.ws = b.ws ∧
      a.an = b.an ∧ a.ψ = b.ψ ∧ a.nx = b.nx ∧ a.cap = b.cap)
    (by cases a; cases b; simp)

end lease
end EtcdGrove
end Perennial
