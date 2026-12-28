/-
The uber-applier and `apply.Apply` (`server/v3/etcdserver/apply`, `uber_applier.go`, `apply.go`):
the shared vocabulary of their specs. Lean-first (no Rocq counterpart); plan: `notes/decisions.md`,
"The server's apply" (unit 2).

**The uber-applier** (`*uberApplier` `p`): its fields `lg`, `alarmStore`, `warningApplyDuration`
and `applyV3base` are written once by `NewUberApplier` (`uberIs E Ch p opts`, persistent: the
options' contracts `backendOptsOk E Ch opts` and the base chain's applier `applierSpec E Ch baseChain`);
its `applyV3` is the apply thread's (`uberOwn E Ch p c`: the field and `applierSpec E Ch c`), which
`restoreAlarms` rewrites with the chain the alarms ask for (`alarmChain on ns cr`, for whatever the
alarm store answers). `applierFor ua E Ch` is the persistent part at the `UberApplier` interface
value `ua`; `applyKV E Ch ua x` the apply thread's part with its KV resources (`kvOwn E x.log`), at
`x : ApplyKV` (the committed log and the current chain).

**What `dispatch` does with a request** (`dispatchStep c rq v3 log o`, by `dispatchKind rq`): the
cluster requests and `DowngradeVersionTest` leave the KV as it is (whatever `v3`); without `v3`
nothing else runs (`nil` result); with it the KV requests and the lease revocation come to an
outcome of the chain (`chainStep backendStep c`), the others leave the log as it is. Its result
(`dispatchResult`): a fresh `Result` holding the method's answer (`dispatchAnswer`: unit 1's
outcome predicates at the response's pointer), or `nil` without `v3`.

**What `apply.Apply` does with an entry** (`applyStep rq v3 x x' out`, `out : ApplyOut`): skipped
(no waiter and no side effect: `nil`), rejected by the auth layer's admin check (`rejected`, the
state as it is), or dispatched (`dispatched o skip`: `dispatchStep` on `x`, the chain changed only
by an alarm request); its result `applyResultIs`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Chain
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.AdminReplyRo

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.apply go_etcd_io.etcd.api.v3


namespace apply

/-! ## The request kinds, purely -/

/-- The requests `dispatch` handles before it looks at `shouldApplyV3` (its first `switch`). -/
def preV3Kind : ReqKind → Bool
  | .clusterVersionSet | .clusterMemberAttrSet | .downgradeInfoSet | .downgradeVersionTest => true
  | _ => false

/-- The requests whose outcome is the chain's (`chainStep`): the KV requests, the lease
revocation (whose lessor deletes the lease's keys through the store) and (M2's apply side,
2026-10-31) the compaction (the corrupt applier rejects it). -/
def storeKind : ReqKind → Bool
  | .range | .put | .deleteRange | .txn | .leaseRevoke | .compaction => true
  | _ => false

/-- **The premise on the request's kind**: some field set (`dispatch` panics on a request with
none, its `default`: only a crafted WAL entry has none, unit 0's suspect 2), `AuthEnable` only
with auth on. A compaction is admitted (M2's apply side, the switch, 2026-10-31: item 1; until
then it was out of the model): its gate is the KV invariant's `plainLogM` by the cluster's mode and
its facts `cmpAdmit`. -/
def dispatchOk (on : Bool) (rq : IRRModel) : Prop :=
  dispatchKind rq ≠ .none ∧ (dispatchKind rq = .authEnable → on = true)

/-- **What `dispatch(rq, v3)` does to the KV** through the chain `c` at the log `log`. -/
def dispatchStep (c : Chain) (rq : IRRModel) (v3 : Bool) (log : mvcc.Log) (o : Outcome) : Prop :=
  if preV3Kind (dispatchKind rq) = true ∨ v3 = false then o = .applied log false
  else if storeKind (dispatchKind rq) = true ∨ dispatchKind rq = .leaseGrant then
    chainStep backendStep c rq log o
  else o.logAfter log = log

/-- (Lease timing S5 stage B, ledger 2026-12-07) **A revocation `dispatch` skips at the apply thread's claim
`cl`**: with `v3` (without it `dispatch` returns before its `switch`), a `LeaseRevoke` whose `LeaseRevokeClaim` is
neither `0` nor `cl` (`uber_applier.go`: `r.LeaseRevokeClaim != 0 && !a.leasePrimary.LeaseClaimCurrent(...)`,
`ar.Err = lease.ErrNotPrimary`, no response), checked ahead of the chain (a corrupt chain would reject it with
`.corrupt`). `cl` is the claim the lease-primary applier holds, the latest `LeasePrimary` entry's number
(`kvClaim` of the applied log). -/
def claimSkips (cl : w64) (rq : IRRModel) (v3 : Bool) : Prop :=
  v3 = true ∧ dispatchKind rq = .leaseRevoke ∧ rq.leaseRevokeClaim ≠ W64 0 ∧ rq.leaseRevokeClaim ≠ cl

noncomputable instance (cl : w64) (rq : IRRModel) (v3 : Bool) : Decidable (claimSkips cl rq v3) :=
  Classical.propDecidable _

/-- (Lease timing S5 stage B, the claim tie's ghost, ledger 2026-12-07) **The apply thread's lease-primary claim after
`rq`** dispatched at the claim `cl`: one more for a `LeasePrimary` request with `v3` (`ApplyLeasePrimary` numbers the
claim the previous one plus one), else `cl` (without `v3` `dispatch` returns before its `switch`). -/
def claimNext (cl : w64) (rq : IRRModel) (v3 : Bool) : w64 :=
  if v3 = true ∧ dispatchKind rq = .leasePrimary then cl + W64 1 else cl

theorem claimNext_other {cl : w64} {rq : IRRModel} {v3 : Bool} (h : dispatchKind rq ≠ .leasePrimary) :
    claimNext cl rq v3 = cl := by
  unfold claimNext; rw [if_neg (fun h' => h h'.2)]

theorem claimNext_false {cl : w64} {rq : IRRModel} : claimNext cl rq false = cl := by
  unfold claimNext; rw [if_neg (fun h' => by cases h'.1)]

theorem claimNext_primary {cl : w64} {rq : IRRModel} (h : dispatchKind rq = .leasePrimary) :
    claimNext cl rq true = cl + W64 1 := by
  unfold claimNext; rw [if_pos ⟨rfl, h⟩]

theorem not_claimSkips_kind {cl : w64} {rq : IRRModel} {v3 : Bool} (h : dispatchKind rq ≠ .leaseRevoke) :
    ¬ claimSkips cl rq v3 := fun h' => h h'.2.1

theorem not_claimSkips_claim0 {cl : w64} {rq : IRRModel} {v3 : Bool} (h : rq.leaseRevokeClaim = W64 0) :
    ¬ claimSkips cl rq v3 := fun h' => h'.2.2.1 h

/-- Without `v3` `dispatch` returns before its `switch`: nothing skipped. -/
theorem not_claimSkips_false {cl : w64} {rq : IRRModel} : ¬ claimSkips cl rq false := fun h => by
  cases h.1

/-- **The mode in which `dispatch` runs a request through the chain `c`'s triples** (#102 item 6): a KV request or a
revocation that reaches the chain (with `v3`, not skipped at the claim `cl`) only outside the mode `on` (`kvNotOn`); in
the mode `on` it goes through the triples at the latest state (`uberApplier.dispatch.kvSpecL`). -/
def dispatchModeOk (M : auth.AuthMode) (cl : w64) (rq : IRRModel) (v3 : Bool) : Prop :=
  v3 = true → ¬ claimSkips cl rq v3 → (isKVKind (dispatchKind rq) = true ∨ dispatchKind rq = .leaseRevoke) →
    kvNotOn M

theorem dispatchModeOk_false {M : auth.AuthMode} {cl : w64} {rq : IRRModel} :
    dispatchModeOk M cl rq false := fun h => by cases h

/-- A request that is neither a KV request nor a revocation: every mode. -/
theorem dispatchModeOk_nonKV {M : auth.AuthMode} {cl : w64} {rq : IRRModel} {v3 : Bool}
    (h1 : isKVKind (dispatchKind rq) = false) (h2 : dispatchKind rq ≠ .leaseRevoke) : dispatchModeOk M cl rq v3 :=
  fun _ _ h => by
    rcases h with h | h
    · rw [h1] at h; cases h
    · exact absurd h h2

/-- An admitted request (`rqOk`) needing the admin permission is no revocation (`revokeKindOk`). -/
theorem not_claimSkips_admin [GooseExts] {cl : w64} {rq : IRRModel} {v3 : Bool} {lm : lease.Mode}
    {log : mvcc.Log} (hok : rqOk lm log rq) (hna : needAdminPermission rq = true) :
    ¬ claimSkips cl rq v3 := fun h => by
  have h2 := ((rqOk_leaseRevoke lm log rq h.2.1).1 hok).2.1.2.1
  rw [hna] at h2; cases h2

/-- (Lease timing S5 stage B, ledger 2026-12-07) An admitted request (`rqOk`) needing the admin permission is no
`LeasePrimary` (`leasePrimaryKindOk`): the auth layer's admin rejection leaves the claim as it is. -/
theorem not_leasePrimary_admin [GooseExts] {rq : IRRModel} {lm : lease.Mode} {log : mvcc.Log}
    (hok : rqOk lm log rq) (hna : needAdminPermission rq = true) : dispatchKind rq ≠ .leasePrimary := fun hk => by
  simp only [rqOk, hk, leasePrimaryKindOk] at hok
  rw [hna] at hok; exact absurd hok.2.1 (by decide)

/-- (Lease timing S5 stage B, ledger 2026-12-07) An admitted request (`rqOk`) without side effect is no `LeasePrimary`
(`leasePrimaryKindOk`): `Apply`'s skip leaves the claim as it is. -/
theorem not_leasePrimary_noSide [GooseExts] {rq : IRRModel} {lm : lease.Mode} {log : mvcc.Log}
    (hok : rqOk lm log rq) (hns : noSideEffect rq = true) : dispatchKind rq ≠ .leasePrimary := fun hk => by
  simp only [rqOk, hk, leasePrimaryKindOk] at hok
  rw [hns] at hok; exact absurd hok.2.2 (by decide)

/-- An admitted request (`rqOk`) without side effect is no revocation (`revokeKindOk`). -/
theorem not_claimSkips_noSide [GooseExts] {cl : w64} {rq : IRRModel} {v3 : Bool} {lm : lease.Mode}
    {log : mvcc.Log} (hok : rqOk lm log rq) (hns : noSideEffect rq = true) :
    ¬ claimSkips cl rq v3 := fun h => by
  have h2 := ((rqOk_leaseRevoke lm log rq h.2.1).1 hok).2.1.2.2
  rw [hns] at h2; cases h2

/-- (Lease timing S5 stage B, ledger 2026-12-07) **What `dispatch(rq, v3)` does at the apply thread's claim
`cl`**: a revocation the claim skips (`claimSkips`) is `.rejected .notPrimary`, the state as it was; anything else
`dispatchStep`'s (the chain's). -/
def dispatchStepCl (cl : w64) (c : Chain) (rq : IRRModel) (v3 : Bool) (log : mvcc.Log) (o : Outcome) : Prop :=
  if claimSkips cl rq v3 then o = .rejected .notPrimary else dispatchStep c rq v3 log o

theorem dispatchStepCl_of {cl : w64} {c : Chain} {rq : IRRModel} {v3 : Bool} {log : mvcc.Log} {o : Outcome}
    (hs : ¬ claimSkips cl rq v3) (h : dispatchStep c rq v3 log o) : dispatchStepCl cl c rq v3 log o := by
  unfold dispatchStepCl; rw [if_neg hs]; exact h

theorem dispatchStep_of_Cl {cl : w64} {c : Chain} {rq : IRRModel} {v3 : Bool} {log : mvcc.Log} {o : Outcome}
    (hs : ¬ claimSkips cl rq v3) (h : dispatchStepCl cl c rq v3 log o) : dispatchStep c rq v3 log o := by
  unfold dispatchStepCl at h; rw [if_neg hs] at h; exact h

theorem dispatchStepCl_skip {cl : w64} {c : Chain} {rq : IRRModel} {v3 : Bool} {log : mvcc.Log} {o : Outcome}
    (hs : claimSkips cl rq v3) (h : dispatchStepCl cl c rq v3 log o) : o = .rejected .notPrimary := by
  unfold dispatchStepCl at h; rw [if_pos hs] at h; exact h

/-- The request kinds whose triples take a floor (the vertical slice's unit V2): the KV writes. -/
def isFloorKind : ReqKind → Bool
  | .put | .deleteRange | .txn => true
  | _ => false

/-- **The floor met by `dispatch(rq, v3)`** (unit V2): a KV write dispatched with `v3` whose
backend ran ran at a log extending the floor `F` (`floorOkO`). -/
def kvFloorOk (rq : IRRModel) (v3 : Bool) (F log : mvcc.Log) (o : Outcome) : Prop :=
  v3 = true → isFloorKind (dispatchKind rq) = true → floorOkO F log o

/-- The uber-applier's chain after `dispatch(rq, v3)`: the same, or after an alarm request
(`uberApplier.Alarm` calls `restoreAlarms` on an `ACTIVATE` or `DEACTIVATE`) the chain the alarm
store's answers ask for (#98 Alarm GET, 2026-12-19: not after a `GET`, which `uberApplier.Alarm` passes through). -/
def chainAfter (rq : IRRModel) (v3 : Bool) (c c' : Chain) : Prop :=
  c' = c ∨ (v3 = true ∧ dispatchKind rq = .alarm ∧ (∀ a, rq.alarm = some a → a.action ≠ alarmActGet) ∧
    ∃ ns cr, c' = alarmChain c.authOn ns cr)

/-- **The uber-applier's chain after `dispatch(rq, v3)` at the rest state `rs`, exactly** (#89 step 3 P2, a4/a7):
the same chain, except for an alarm request dispatched with `v3`, whose `ACTIVATE` or `DEACTIVATE` makes
`uberApplier.Alarm` call `restoreAlarms` (`uber_applier.go:227-235`), which re-selects the chain from the alarm
store's answers (`uber_applier.go:74-84`): `capped` iff a `NOSPACE` alarm, `corrupt` iff a `CORRUPT` one, of the
set after the request (`alarmReqApply S am`, `S` the set whose image `rs`'s alarm bucket holds). (Kept beside
`chainAfter`, which `applyStep` names and which this implies, `chainAfter_of_at`: `applyStep` has no rest state.) -/
def chainAfterAt (rq : IRRModel) (v3 : Bool) (rs : RestM) (c c' : Chain) : Prop :=
  if v3 = true ∧ dispatchKind rq = .alarm then
    ∃ am S, rq.alarm = some am ∧ rs.bk.lookup go!"alarm" = some (alarmBk S) ∧
      ((am.action ≠ alarmActActivate ∧ am.action ≠ alarmActDeactivate ∧ c' = c) ∨
        (am.action ≠ alarmActGet ∧ c' = alarmChain c.authOn (alarmHas (alarmReqApply S am) alarmTyNoSpace)
          (alarmHas (alarmReqApply S am) alarmTyCorrupt)))
  else c' = c

theorem chainAfter_of_at {rq : IRRModel} {v3 : Bool} {rs : RestM} {c c' : Chain}
    (h : chainAfterAt rq v3 rs c c') : chainAfter rq v3 c c' := by
  unfold chainAfterAt at h
  unfold chainAfter
  split at h
  · rename_i hv
    obtain ⟨am, S, ha, -, h | h⟩ := h
    · exact Or.inl h.2.2
    · refine Or.inr ⟨hv.1, hv.2, fun a h1 => ?_, _, _, h.2⟩
      rw [ha] at h1; cases h1; exact h.1
  · exact Or.inl h

theorem chainAfterAt_other {rq : IRRModel} {v3 : Bool} {rs : RestM} {c : Chain}
    (h : ¬ (v3 = true ∧ dispatchKind rq = .alarm)) : chainAfterAt rq v3 rs c c := by
  unfold chainAfterAt; rw [if_neg h]

/-- **The state `apply.Apply` changes**: the committed log of the KV, the uber-applier's
current chain, and the compaction revision `crev` the apply thread's compaction resources are at
(`cmpOwn`; M2's apply side, A1: `-1` at a store that does not compact). -/
structure ApplyKV where
  log : mvcc.Log
  chain : Chain
  crev : Int

/-- **What `dispatch(rq, v3)` through the chain `c` does to the compaction revision**: a compaction
dispatched with `v3` through a chain that reaches the backend raises it (`cmpRevAfter`); nothing
else changes it (without `v3` a compaction is not dispatched: `dispatch`'s
`if !shouldApplyV3 { return nil }`). -/
def dispatchCrev (c : Chain) (rq : IRRModel) (v3 : Bool) (crev : Int) : Int :=
  if v3 = true ∧ dispatchKind rq = .compaction ∧ chainCompacts c = true then
    match rq.compaction with
    | some r => cmpRevAfter crev r
    | none => crev
  else crev

theorem dispatchCrev_ge (c : Chain) (rq : IRRModel) (v3 : Bool) (crev : Int) :
    crev ≤ dispatchCrev c rq v3 crev := by
  unfold dispatchCrev
  split
  · split
    · exact cmpRevAfter_ge _ _
    · exact Int.le_refl _
  · exact Int.le_refl _

theorem dispatchCrev_nonCmp (c : Chain) (rq : IRRModel) (v3 : Bool) (crev : Int)
    (h : dispatchKind rq ≠ .compaction) : dispatchCrev c rq v3 crev = crev := by
  unfold dispatchCrev
  split
  · rename_i h'; exact absurd h'.2.1 h
  · rfl

theorem dispatchCrev_noV3 (c : Chain) (rq : IRRModel) (crev : Int) :
    dispatchCrev c rq false crev = crev := by
  unfold dispatchCrev; simp

/-- **`dispatch(rq, v3)` changed no model** (T10 step 2): at the log `log`, compaction revision `crev`,
the apply thread's live set `T` and rest state `rs`, the outcome `o` left the committed log, the
compaction revision, the live set and the rest state (for every record TTL `t`) as they were. What a
dispatch that took no batch lock returns (`cPost`'s `Pre` disjunct). -/
def dispatchNoEff [GooseExts] (c : Chain) (rq : IRRModel) (v3 : Bool) (log : mvcc.Log) (crev : Int)
    (T : List w64) (rs : RestM) (o : Outcome) : Prop :=
  o.logAfter log = log ∧ dispatchCrev c rq v3 crev = crev ∧
    revokeIds rq v3 o (grantIds rq v3 o T) = T ∧
    ∀ t : w64, revokeRest T rq v3 o (grantRest t rq v3 o (restAfter rq v3 rs)) = rs

/-- **What a compaction request needs at the log `log`**: `cmpAdmitRev` at its revision; nothing
for another kind. -/
def cmpAdmit (log : mvcc.Log) (rq : IRRModel) : Prop :=
  dispatchKind rq = .compaction → ∀ r, rq.compaction = some r → cmpAdmitRev log r

theorem cmpAdmit_nonCmp (log : mvcc.Log) (rq : IRRModel)
    (h : dispatchKind rq ≠ .compaction) : cmpAdmit log rq := fun h' => absurd h' h

/-- What became of an entry in `apply.Apply`. -/
inductive ApplyOut where
  /-- No waiter and no side effect (`noSideEffect`): not applied, `nil` result. -/
  | skipped
  /-- The auth layer's admin check failed (`needAdminPermission`): `&Result{Err: err}`. -/
  | rejected
  /-- Dispatched: the outcome `o`, the wrapper's `SkipRangeExecution` `skip`. -/
  | dispatched (o : Outcome) (skip : Bool)

/-- The outcome was **waived for want of a waiter** (`apply.Apply`'s `needResult` false: the
request not applied, `skipped`, or a transaction's ranges not run, `SkipRangeExecution`). -/
def ApplyOut.waived : ApplyOut → Bool
  | .skipped => true
  | .rejected => false
  | .dispatched _ skip => skip

/-- **What `apply.Apply` does to the rest buckets and the cluster's members** (D22, 2026-10-23):
a dispatched request's `restAfter`; a skipped or rejected one nothing. -/
def restOut [GooseExts] (rq : IRRModel) (v3 : Bool) : ApplyOut → RestM → RestM
  | .dispatched _ _, r => restAfter rq v3 r
  | _, r => r

/-- **What `apply.Apply` does with the request `rq`** (`v3`: `shouldApplyV3`) from the state `x`
to `x'`. -/
def applyStep (rq : IRRModel) (v3 : Bool) (x x' : ApplyKV) : ApplyOut → Prop
  | .skipped => noSideEffect rq = true ∧ x' = x
  | .rejected => needAdminPermission rq = true ∧ x' = x
  | .dispatched o skip => (skip = true → rq.txn.isSome = true) ∧
      dispatchStep x.chain rq v3 x.log o ∧ x'.log = o.logAfter x.log ∧
      chainAfter rq v3 x.chain x'.chain ∧ x'.crev = dispatchCrev x.chain rq v3 x.crev

/-- (Lease timing S5 stage B, ledger 2026-12-07) **What `apply.Apply` does at the apply thread's claim `cl`**:
a revocation the claim skips is dispatched (`Apply` checks no admin permission of it and it has a side effect)
to `.rejected .notPrimary`, nothing changed (the chain kept: no alarm request; the compaction revision: no
compaction); anything else `applyStep`'s. -/
def applyStepCl (cl : w64) (rq : IRRModel) (v3 : Bool) (x x' : ApplyKV) (out : ApplyOut) : Prop :=
  if claimSkips cl rq v3 then (∃ sk, out = .dispatched (.rejected .notPrimary) sk) ∧ x' = x
  else applyStep rq v3 x x' out

theorem applyStepCl_of {cl : w64} {rq : IRRModel} {v3 : Bool} {x x' : ApplyKV} {out : ApplyOut}
    (hs : ¬ claimSkips cl rq v3) (h : applyStep rq v3 x x' out) : applyStepCl cl rq v3 x x' out := by
  unfold applyStepCl; rw [if_neg hs]; exact h

theorem applyStep_of_Cl {cl : w64} {rq : IRRModel} {v3 : Bool} {x x' : ApplyKV} {out : ApplyOut}
    (hs : ¬ claimSkips cl rq v3) (h : applyStepCl cl rq v3 x x' out) : applyStep rq v3 x x' out := by
  unfold applyStepCl at h; rw [if_neg hs] at h; exact h

theorem applyStepCl_skip {cl : w64} {rq : IRRModel} {v3 : Bool} {x x' : ApplyKV} {out : ApplyOut}
    (hs : claimSkips cl rq v3) (h : applyStepCl cl rq v3 x x' out) :
    (∃ sk, out = .dispatched (.rejected .notPrimary) sk) ∧ x' = x := by
  unfold applyStepCl at h; rw [if_pos hs] at h; exact h

/-- `applyStep`, or a skip, which keeps the state. -/
theorem applyStepCl_or {cl : w64} {rq : IRRModel} {v3 : Bool} {x x' : ApplyKV} {out : ApplyOut}
    (h : applyStepCl cl rq v3 x x' out) : applyStep rq v3 x x' out ∨ x' = x := by
  by_cases hs : claimSkips cl rq v3
  · exact Or.inr (applyStepCl_skip hs h).2
  · exact Or.inl (applyStep_of_Cl hs h)

/-- A step that keeps the chain and the log as `applyStep`, kept by a skip too. -/
theorem applyStepCl_keep {cl : w64} {rq : IRRModel} {v3 : Bool} {x x' : ApplyKV} {out : ApplyOut}
    (f : applyStep rq v3 x x' out → x'.chain = x.chain ∧ x'.log = x.log)
    (h : applyStepCl cl rq v3 x x' out) : x'.chain = x.chain ∧ x'.log = x.log := by
  rcases applyStepCl_or h with h | h
  · exact f h
  · rw [h]; exact ⟨rfl, rfl⟩

/-- **A request the claim never skips steps as `applyStep`, at every claim** (ledger 2026-12-07, the claim in
`entryStep` and the waiter's result): `applyStepCl cl rq v3` is `applyStep rq v3` when no claim skips `rq`. -/
theorem applyStepCl_free {cl : w64} {rq : IRRModel} {v3 : Bool} (hf : ∀ c, ¬ claimSkips c rq v3) :
    applyStepCl cl rq v3 = applyStep rq v3 := by
  funext x x' out
  unfold applyStepCl; rw [if_neg (hf cl)]

/-- **A request whose `LeaseRevokeClaim` is `0` (every client's request) steps as `applyStep`, at every
claim** (ledger 2026-12-07): the claim changes the meaning of no existing consumer's request. -/
theorem applyStepCl_claim0 {cl : w64} {rq : IRRModel} {v3 : Bool} (h : rq.leaseRevokeClaim = W64 0) :
    applyStepCl cl rq v3 = applyStep rq v3 :=
  applyStepCl_free (fun _ => not_claimSkips_claim0 h)

/-- No revocation: `applyStep`, at every claim. -/
theorem applyStepCl_kind {cl : w64} {rq : IRRModel} {v3 : Bool} (h : dispatchKind rq ≠ .leaseRevoke) :
    applyStepCl cl rq v3 = applyStep rq v3 :=
  applyStepCl_free (fun _ => not_claimSkips_kind h)

/-- Without `v3` (a replayed entry): `applyStep`, at every claim. -/
theorem applyStepCl_v3false {cl : w64} {rq : IRRModel} : applyStepCl cl rq false = applyStep rq false :=
  applyStepCl_free (fun _ => not_claimSkips_false)

/-- (Ledger 2026-12-08, ruling (3)) **The step at a claim `cl`: `applyStep`, or a revocation `cl` skips**
(`.rejected .notPrimary`, the state kept). The waiter's predicates (`resultIsW`, `resultIsWOn`, `resPostM`,
`resultIsM`) state the step at the exact claim of the log prefix before the entry. -/
theorem applyStepCl_cases {cl : w64} {rq : IRRModel} {v3 : Bool} {x x' : ApplyKV} {out : ApplyOut}
    (h : applyStepCl cl rq v3 x x' out) :
    applyStep rq v3 x x' out ∨
      (claimSkips cl rq v3 ∧ (∃ sk, out = .dispatched (.rejected .notPrimary) sk) ∧ x' = x) := by
  by_cases hs : claimSkips cl rq v3
  · exact Or.inr ⟨hs, applyStepCl_skip hs h⟩
  · exact Or.inl (applyStep_of_Cl hs h)

/-- An outcome no skip has (anything but `.rejected .notPrimary`): the step is `applyStep`. -/
theorem applyStepCl_out {cl : w64} {rq : IRRModel} {v3 : Bool} {x x' : ApplyKV} {out : ApplyOut}
    (ho : ∀ sk, out ≠ .dispatched (.rejected .notPrimary) sk) (h : applyStepCl cl rq v3 x x' out) :
    applyStep rq v3 x x' out := by
  rcases applyStepCl_cases h with h | ⟨-, ⟨sk, hsk⟩, -⟩
  · exact h
  · exact absurd hsk (ho sk)

/-- `apply.Apply`'s step from `dispatch`'s at the claim `cl` (the chain kept): a skipped revocation leaves the
state (a rejection's log, no compaction). -/
theorem applyStepCl_of_dispatch {cl : w64} {rq : IRRModel} {v3 : Bool} {x : ApplyKV} {o : Outcome} {sk : Bool}
    (hsk : sk = true → rq.txn.isSome = true) (hd : dispatchStepCl cl x.chain rq v3 x.log o)
    (hc : chainAfter rq v3 x.chain x.chain) :
    applyStepCl cl rq v3 x ⟨o.logAfter x.log, x.chain, dispatchCrev x.chain rq v3 x.crev⟩
      (.dispatched o sk) := by
  by_cases hs : claimSkips cl rq v3
  · have ho := dispatchStepCl_skip hs hd
    subst ho
    unfold applyStepCl; rw [if_pos hs]
    refine ⟨⟨sk, rfl⟩, ?_⟩
    rw [dispatchCrev_nonCmp _ _ _ _ (by rw [hs.2.1]; decide)]
    rfl
  · exact applyStepCl_of hs ⟨hsk, dispatchStep_of_Cl hs hd, rfl, hc, rfl⟩

/-- Off an alarm request dispatched with `v3`, `chainAfterAt` keeps the chain. -/
theorem chainAfterAt_eq {rq : IRRModel} {v3 : Bool} {rs : RestM} {c c' : Chain}
    (h : ¬ (v3 = true ∧ dispatchKind rq = .alarm)) (hc : chainAfterAt rq v3 rs c c') : c' = c := by
  unfold chainAfterAt at hc; rw [if_neg h] at hc; exact hc

/-- `applyStepCl_of_dispatch` with the chain `dispatch` leaves (a7: an alarm request may change it). -/
theorem applyStepCl_of_dispatchAt {cl : w64} {rq : IRRModel} {v3 : Bool} {x : ApplyKV} {o : Outcome} {sk : Bool}
    {rs : RestM} {c' : Chain}
    (hsk : sk = true → rq.txn.isSome = true) (hd : dispatchStepCl cl x.chain rq v3 x.log o)
    (hc : chainAfterAt rq v3 rs x.chain c') :
    applyStepCl cl rq v3 x ⟨o.logAfter x.log, c', dispatchCrev x.chain rq v3 x.crev⟩
      (.dispatched o sk) := by
  by_cases hs : claimSkips cl rq v3
  · have hc' : c' = x.chain := chainAfterAt_eq (by rw [hs.2.1]; simp) hc
    subst hc'
    exact applyStepCl_of_dispatch hsk hd (Or.inl rfl)
  · exact applyStepCl_of hs ⟨hsk, dispatchStep_of_Cl hs hd, rfl, chainAfter_of_at hc, rfl⟩

/-- A request that is no compaction leaves the compaction revision. -/
theorem applyStep_crev_nonCmp (rq : IRRModel) (v3 : Bool) (x x' : ApplyKV) (out : ApplyOut)
    (h : dispatchKind rq ≠ .compaction) (hs : applyStep rq v3 x x' out) : x'.crev = x.crev := by
  cases out with
  | skipped => rw [hs.2]
  | rejected => rw [hs.2]
  | dispatched o sk => rw [hs.2.2.2.2]; exact dispatchCrev_nonCmp _ _ _ _ h

theorem applyStepCl_crev_nonCmp (cl : w64) (rq : IRRModel) (v3 : Bool) (x x' : ApplyKV) (out : ApplyOut)
    (h : dispatchKind rq ≠ .compaction) (hs : applyStepCl cl rq v3 x x' out) : x'.crev = x.crev := by
  by_cases hc : claimSkips cl rq v3
  · rw [(applyStepCl_skip hc hs).2]
  · exact applyStep_crev_nonCmp rq v3 x x' out h (applyStep_of_Cl hc hs)

/-- **The floor met by `Apply(rq, v3)`** (unit V2): its dispatched outcome meets the floor
(`kvFloorOk`); a skipped or rejected request ran nothing. -/
def applyFloorOk (rq : IRRModel) (v3 : Bool) (F log : mvcc.Log) : ApplyOut → Prop
  | .dispatched o _ => kvFloorOk rq v3 F log o
  | _ => True

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]
/-- **What `Apply`'s auth layer established of the request** (A3, 2026-10-23): dispatched with
`v3` (through the chain; without `v3` the KV requests are not run), the request's class through
the chain for its principal (`chainClass`: if the auth layer did not reject, the permissions the
request needs were granted to `principalOf rq`) and its admin check's pass (`adminPass`); rejected
by that check, or skipped, nothing. -/
def applyAuthRes (M : auth.AuthMode) (c : Chain) (rq : IRRModel) (v3 : Bool) :
    ApplyOut → IProp GF
  | .dispatched o _ =>
      iprop((∀ _ : v3 = true, chainClass M (principalOf rq) c rq o) ∗ adminPass M c rq)
  | _ => iprop(True)

instance applyAuthRes_persistent (M : auth.AuthMode) (c : Chain) (rq : IRRModel) (v3 : Bool)
    (out : ApplyOut) : Persistent (applyAuthRes (GF := GF) M c rq v3 out) := by
  unfold applyAuthRes; split <;> infer_instance


/-! ## The uber-applier in the heap -/

/-- **The applier `a` of the chain `c` at every window** (item 7b, 2026-11-17; persistent):
`applierSpec` at `E` with any lease window `w` in place of `E.win`. The uber-applier's facts
(`baseAuth`, `uberIs`, `uberOwn`) hold this, so that the server's apply thread can move its
applier state between windows (F4: one window per entry) without re-deriving them: they read
`E.win` nowhere else. `applierSpecW_at` gives `applierSpec E Ch c a` back. -/
def applierSpecW (E : AEnv GF) (Ch : apply.KChan GF) (c : Chain) (a : GoInterface) : IProp GF :=
  iprop(□ ∀ w : Option lease.LWin, applierSpec { E with win := w } Ch c a)

instance applierSpecW_persistent (E : AEnv GF) (Ch : apply.KChan GF) (c : Chain) (a : GoInterface) :
    Persistent (applierSpecW E Ch c a) := by
  unfold applierSpecW; infer_instance

theorem applierSpecW_at (E : AEnv GF) {Ch : apply.KChan GF} (c : Chain) (a : GoInterface) :
    applierSpecW E Ch c a ⊢ applierSpec E Ch c a := by
  iintro #H
  iunfold applierSpecW at H
  ihave H' := H $$ %E.win
  iexact H'

/-- `applierSpecW` does not read `E.win`. -/
theorem applierSpecW_win (E : AEnv GF) {Ch : apply.KChan GF} (w : Option lease.LWin) (c : Chain) (a : GoInterface) :
    applierSpecW { E with win := w } Ch c a ⊣⊢ applierSpecW E Ch c a := .rfl

/-- `applierSpec` at equal chains (to move between `E.authOn` and `{ E with win := w }.authOn`, which the proof
mode does not unify). -/
theorem applierSpec_congr {E : AEnv GF} {Ch : apply.KChan GF} {c c' : Chain} (a : GoInterface) (h : c = c') :
    applierSpec E Ch c a ⊢ applierSpec E Ch c' a := by
  subst h; exact .rfl

/-- `backendOptsOk` does not read `E.win`. -/
theorem backendOptsOk_win (E : AEnv GF) {Ch : apply.KChan GF} (w : Option lease.LWin) (opts : ApplierOptions) :
    backendOptsOk E Ch opts ⊢ backendOptsOk { E with win := w } Ch opts := .rfl

/-- **The base applier `a`'s auth layer** (the auth plan's E3k, 2026-10-27; persistent): an
`*authApplierV3` `pa` (`authIs`) over an applier of the quota-over-backend chain, its `as` and
`lessor` fields the options' auth store and lessor: what its KV triples at the latest state
(`applierKVL_auth`, E2y) are built from (`uberKVL_of_base`). -/
def baseAuth (E : AEnv GF) (Ch : apply.KChan GF) (opts : ApplierOptions) (a : GoInterface) : IProp GF :=
  iprop(∃ (pa : Loc) (inner : GoInterface),
    ⌜a = interface.mkOk (go.GoType.PointerType authApplierV3.ty) #pa⌝ ∗ authIs E pa inner ∗
    applierSpecW E Ch (.quota .backend) inner ∗
    structFieldRef authApplierV3 go!"as" pa ↦□ opts.AuthStore' ∗
    structFieldRef authApplierV3 go!"lessor" pa ↦□ opts.Lessor')

instance baseAuth_persistent (E : AEnv GF) (Ch : apply.KChan GF) (opts : ApplierOptions) (a : GoInterface) :
    Persistent (baseAuth E Ch opts a) := by
  unfold baseAuth; infer_instance

-- `claimFrac38`: `Chain.lean` (2026-12-14).

/-- **The parked `⅛` of the backend's claim-key ghost** `E.γck` at the claim `c` (lease timing stage B step 4,
#84 7519754546, ledger 2026-12-08): the five allocations' apply-thread `½` is split `⅜ + ⅛` where it becomes
`claimHalf`, and this `⅛` rides with the apply thread (a conjunct of `claimHalf`) until round 2's (B) product
`TLink` moves it into `srvLink`, where `ixLinkAt_claimBump` (etcd-grove-03) takes it; until then
`ApplyLeasePrimary`'s write updates `γck` with `⅜ + ⅛` and the batch lock's `½`. -/
def claimPark (E : AEnv GF) (c : w64) : IProp GF := dghostVar E.γck (DFrac.own (1 : Qp).half.half.half) c

/-- (Lease timing S5 stage B, the claim tie's ghost, ledger 2026-12-07) **The apply thread's half of the latest
applied lease-primary claim** `c` (`E.γcl`; the other half the server's claim invariant's); (claim tie step 4) the
apply thread's half of the backend's claim-key ghost (`E.γck`); (G1(a) part 2, ledger 2026-12-08) the client's half
of the backend's open-value keys' flag, at some value (`E.γok`, the backend's `okOwn`): what the claim key's put
takes and gives back raised. (Lease timing stage B step 4, #84 7519754546, ledger 2026-12-08) The `γck` share is
`⅜` (`claimFrac38`); (2026-12-14, coordinator-E #84 7703922381, ledger 2026-12-14 "the physical lease-primary claim at
the processed prefix") the parked `⅛` (`claimPark`) is no longer here: it is the writer link's claim slot's
(`claimHalf_of_half` splits it off the old `½`). (Lease stage B, #90 ruling 1, ledger 2026-12-08) And the environment's lessor-epoch resource `E.LE` (the
server's half of its lessor's epoch, `srvLessorEpoch`), which the promotion moves; (#90 r47, ledger 2026-12-09 r47) at the
claim `c` (the server's: the epoch at most `c`). (#90 S7b, pg34, coordinator-E #84 7600276006) Its share of `γcl` is `¼`: the
other `¼` is T3′'s floor's, in the applied index's invariant (`appliedFloor`). -/
def claimHalf (E : AEnv GF) (c : w64) : IProp GF :=
  iprop(dghostVar E.γcl (DFrac.own (1 : Qp).half.half) c ∗ dghostVar E.γck (DFrac.own claimFrac38) c ∗
    (∃ n : Nat, monoNatAuthOwn E.γok (1 : Qp).half n) ∗ E.LE c)

instance claimHalf_timeless (E : AEnv GF) (c : w64) [Timeless (E.LE c)] : Timeless (claimHalf E c) := by
  unfold claimHalf; infer_instance

/-- `⅜ + ⅛ = ½`. -/
theorem claimFrac_sum : claimFrac38 + (1 : Qp).half.half.half = (1 : Qp).half := by
  apply Subtype.ext
  show (3 / 8 : Rat) + ((1 : Rat) / 2 / 2 / 2) = 1 / 2
  grind

/-- **The `⅜` and the parked `⅛` are the apply thread's old `½` of `γck`** (`ApplyLeasePrimary`'s write joins
them with the batch lock's `½`). -/
theorem claimPark_join (E : AEnv GF) (c : w64) :
    dghostVar E.γck (DFrac.own claimFrac38) c ∗ claimPark E c ⊣⊢
      dghostVar (GF := GF) E.γck (DFrac.own (1 : Qp).half) c := by
  unfold claimPark
  constructor
  · iintro ⟨Hck, Hpk⟩
    icombine Hck Hpk as Hck
    rw [claimFrac_sum]
    iexact Hck
  · iintro Hck
    iapply dghostVar_split (GF := GF) E.γck c (DFrac.own claimFrac38) (DFrac.own (1 : Qp).half.half.half)
    rw [DFrac.op_own, claimFrac_sum]; iexact Hck

/-- (2026-12-14) **A `½` of a claim-key ghost is its `⅜` and its `⅛`**, at any name (the new backend's, whose `⅛` is the
writer link's claim slot). -/
theorem ckHalf_split (γ : GName) (c : w64) :
    dghostVar (GF := GF) γ (DFrac.own (1 : Qp).half) c ⊢
      dghostVar γ (DFrac.own claimFrac38) c ∗ dghostVar γ (DFrac.own (1 : Qp).half.half.half) c := by
  iintro Hck
  iapply dghostVar_split (GF := GF) γ c (DFrac.own claimFrac38) (DFrac.own (1 : Qp).half.half.half)
  rw [DFrac.op_own, claimFrac_sum]; iexact Hck

/-- (2026-12-14) **The `½`, `⅜` and `⅛` of a claim-key ghost at one value are the whole**. -/
theorem ck_whole (γ : GName) (c : w64) :
    dghostVar (GF := GF) γ (DFrac.own (1 : Qp).half) c ∗ dghostVar γ (DFrac.own claimFrac38) c ∗
      dghostVar γ (DFrac.own (1 : Qp).half.half.half) c ⊢ dghostVar γ (DFrac.own 1) c := by
  iintro ⟨H1, H2, H3⟩
  icombine H2 H3 as H2
  rw [claimFrac_sum]
  icombine H1 H2 as H1
  iexact H1

/-- (2026-12-14) **The whole of a claim-key ghost is its `½`, `⅜` and `⅛`**. -/
theorem ck_unwhole (γ : GName) (c : w64) :
    dghostVar (GF := GF) γ (DFrac.own 1) c ⊢ dghostVar γ (DFrac.own (1 : Qp).half) c ∗
      dghostVar γ (DFrac.own claimFrac38) c ∗ dghostVar γ (DFrac.own (1 : Qp).half.half.half) c := by
  iintro H
  ihave ⟨H1, H2⟩ := dghostVar_split (GF := GF) γ c (DFrac.own (1 : Qp).half) (DFrac.own (1 : Qp).half) $$ [H]
  · rw [DFrac.op_own, Qp.half_add_half]; iexact H
  iframe H1
  iapply ckHalf_split γ c $$ H2

/-- (2026-12-14) **The claim-key ghost moved to `c'`**, its three shares (`½`, `⅜`, `⅛`) joined. -/
theorem ck_bump (γ : GName) (c c' : w64) :
    dghostVar (GF := GF) γ (DFrac.own (1 : Qp).half) c ∗ dghostVar γ (DFrac.own claimFrac38) c ∗
      dghostVar γ (DFrac.own (1 : Qp).half.half.half) c ⊢
    |==> (dghostVar γ (DFrac.own (1 : Qp).half) c' ∗ dghostVar γ (DFrac.own claimFrac38) c' ∗
      dghostVar γ (DFrac.own (1 : Qp).half.half.half) c') := by
  refine (ck_whole (GF := GF) γ c).trans ?_
  refine (wand_entails (dghostVar_update (GF := GF) c' γ c)).trans ?_
  exact BIUpdate.mono (ck_unwhole (GF := GF) γ c')

/-- **`claimHalf`'s parts** (2026-12-14: the `⅜` alone; before, with the parked `⅛`, the old `½`). -/
theorem claimHalf_split (E : AEnv GF) (c : w64) :
    claimHalf E c ⊣⊢ dghostVar E.γcl (DFrac.own (1 : Qp).half.half) c ∗
      dghostVar E.γck (DFrac.own claimFrac38) c ∗ (∃ n : Nat, monoNatAuthOwn E.γok (1 : Qp).half n) ∗ E.LE c := by
  unfold claimHalf; exact .rfl

/-- (2026-12-14) **The old `½` of `γck` gives `claimHalf` and the parked `⅛`** (`claimPark`, the writer link's claim
slot's). -/
theorem claimHalf_of_half (E : AEnv GF) (c : w64) :
    dghostVar E.γcl (DFrac.own (1 : Qp).half.half) c ∗ dghostVar (GF := GF) E.γck (DFrac.own (1 : Qp).half) c ∗
      (∃ n : Nat, monoNatAuthOwn E.γok (1 : Qp).half n) ∗ E.LE c ⊢ claimHalf E c ∗ claimPark E c := by
  iintro ⟨Hcl, Hck, Hok, Hle⟩
  ihave ⟨Hck, Hpk⟩ := (claimPark_join E c).2 $$ Hck
  unfold claimHalf
  iframe Hcl Hck Hok Hle Hpk

/-- (the claim tie's ghost) **What the `LeasePrimaryApplier`'s methods borrow beside the claim**: the environment's
lease-primary resource `E.LR` at a backend the tie names (the server's: its reader slot of `s.bemu`, a thread token,
its share of the current backend's ghost variable and its lease-primary facts, `srvLR`). -/
def lrOwn (E : AEnv GF) : IProp GF := iprop(∃ B : mvcc.KBReal, E.BkTie B ∗ E.LR B)

/-- `claimHalf` and `lrOwn` do not read the window. -/
theorem claimHalf_win (E : AEnv GF) (w : Option lease.LWin) (c : w64) :
    claimHalf { E with win := w } c = claimHalf E c := rfl

theorem lrOwn_win (E : AEnv GF) (w : Option lease.LWin) : lrOwn { E with win := w } = lrOwn E := rfl

/-- (Lease timing S5 stage B, the claim tie's ghost, ledger 2026-12-07) **The options' `LeasePrimaryApplier` `lp`**
(the server, `server.go`'s `LeasePrimary: s`), persistently: `LeaseClaimCurrent(claim)`, with the apply thread's half at
`cl`, answers whether a claim other than `0` is `cl` (the latest applied claim); `ApplyLeasePrimary(member)`, with the
half at `cl`, the batch lock's critical-section contract at the tie's backend `B` (its hook, a write-back token and
its reader token, as `kvOwnPre` holds them), takes the lock (`Post`) and moves the claim to `cl + 1`. Both borrow
`lrOwn E` and give it back. (#90 r47, ledger 2026-12-09 r47) `ApplyLeasePrimary` at a claim whose successor does
not wrap (`lpWT`'s). (S5 step 5b of the promise ghost, #90, ledger 2026-12-10 pg16) `ApplyLeasePrimary` borrows a
share of the lessor owner's live set (`lease.leaseLiveList` at the store's lessor name, `leasesLive`'s), which the
promotion lends to the lessor's `Promote`. (S5c, ledger 2026-12-10 pg19) It takes the claim's evidence `E.LPEv` at
the image's live set `T`, which is the lent share's in a cluster that grants leases. -/
def lpOk (E : AEnv GF) (lp : GoInterface) : IProp GF :=
  iprop(∃ li : GoInterfaceOk, ⌜lp = GoInterface.ok li⌝ ∗
    □ (∀ (claim cl : w64),
      {{ claimHalf E cl ∗ lrOwn E }} (App (Val #(methods li.ty go!"LeaseClaimCurrent" li.v)) (Val #claim))
      {{ (b : Bool), RET #b; ⌜claim ≠ W64 0 → b = decide (claim = cl)⌝ ∗ claimHalf E cl ∗ lrOwn E }}) ∗
    □ (∀ (member cl : w64) (B : mvcc.KBReal) (Pre Q Post : IProp GF) (q : Qp) (L T : List w64),
      {{ ⌜uint.Z cl + 1 < 2 ^ 64⌝ ∗ claimHalf E cl ∗ lrOwn E ∗ E.BkTie B ∗ mvcc.api.hookIs B E.f ∗ bkWT B ∗ bkWT B ∗ bkRT B ∗
          -- (2026-12-14, #84 7703922381) the lease-primary write's contract: the claim put before the close
          cPreLP (E.Pk B) E.f Pre Q Post (backend.rtHeldBL B.γB B.P B.be) B E.γck cl ∗
          lease.leaseLiveList (mvcc.api.mvccLeases E.γ) q L ∗
          -- (S5c, pg19) the claim's evidence at the image's live set `T`, which is the lent share's in a cluster
          -- that grants leases
          E.LPEv member (cl + W64 1) T ∗ E.lpForce member (cl + W64 1) B Post ∗ ⌜E.lg = true → L = T⌝ }}
        (App (Val #(methods li.ty go!"ApplyLeasePrimary" li.v)) (Val #member))
      {{ RET #(); Post ∗ claimHalf E (cl + W64 1) ∗ lrOwn E ∗ E.BkTie B ∗ bkRT B ∗
          lease.leaseLiveList (mvcc.api.mvccLeases E.γ) q L }}))

instance lpOk_persistent (E : AEnv GF) (lp : GoInterface) : Persistent (lpOk E lp) := by
  unfold lpOk; infer_instance

/-- `lpOk` does not read the window. -/
theorem lpOk_win (E : AEnv GF) (w : Option lease.LWin) (lp : GoInterface) :
    lpOk { E with win := w } lp = lpOk E lp := rfl

/-- **The `*uberApplier` `p`, persistently**: the fields `NewUberApplier` wrote from the options
`opts` (whose contracts hold in `E`), the base chain's applier (`newApplierV3`'s); (lease timing S5 stage B, the claim
tie's ghost, ledger 2026-12-07) its `leasePrimary` field, the options' `LeasePrimaryApplier`, with its contract
(`lpOk`). -/
def uberIs (E : AEnv GF) (Ch : apply.KChan GF) (p : Loc) (opts : ApplierOptions) : IProp GF :=
  iprop(⌜p ≠ null⌝ ∗ backendOptsOk E Ch opts ∗
    structFieldRef uberApplier go!"lg" p ↦□ opts.Logger' ∗
    structFieldRef uberApplier go!"alarmStore" p ↦□ opts.AlarmStore' ∗
    structFieldRef uberApplier go!"warningApplyDuration" p ↦□ opts.WarningApplyDuration' ∗
    ∃ base : GoInterface, structFieldRef uberApplier go!"applyV3base" p ↦□ base ∗
      applierSpecW E Ch (baseChain E.authOn) base ∗
      -- (the auth plan's E2m) its shape, for its admin triples (`applierAdmin_baseX`)
      baseShape opts base ∗
      -- (the auth plan's E3k) its auth layer, for its KV triples at the latest state
      baseAuth E Ch opts base ∗
      -- (lease timing S5 stage B, the claim tie's ghost) its lease-primary applier
      structFieldRef uberApplier go!"leasePrimary" p ↦□ opts.LeasePrimary' ∗ lpOk E opts.LeasePrimary')

instance uberIs_persistent (E : AEnv GF) (Ch : apply.KChan GF) (p : Loc) (opts : ApplierOptions) :
    Persistent (uberIs E Ch p opts) := by
  unfold uberIs; infer_instance

/-- **The current applier's shape** (the auth plan's E2o, 2026-10-26; persistent): the chain
`c` is `restoreAlarms`' for some alarms (`alarmChain`), and the applier `a` is the base applier
(`applyV3base`) wrapped as those alarms ask (`alarmShape`), what `applierAdmin_curG`
(`AdminChain.lean`) needs to lift the base's admin triples to it. It is a fact of one
applier value: only `uberApplier.Alarm` changes the current applier (`restoreAlarms` at the new alarm set). -/
def uberShape (E : AEnv GF) (p : Loc) (c : Chain) (a : GoInterface) : IProp GF :=
  iprop(∃ (base : GoInterface) (ns cr : Bool), ⌜c = alarmChain E.authOn ns cr⌝ ∗
    structFieldRef uberApplier go!"applyV3base" p ↦□ base ∗ alarmShape ns cr base a)

instance uberShape_persistent (E : AEnv GF) (p : Loc) (c : Chain) (a : GoInterface) :
    Persistent (uberShape E p c a) := by
  unfold uberShape; infer_instance

/-- **The uber-applier `p`'s current applier**, the apply thread's: its `applyV3` field, an
applier of the chain `c`, with its shape (`uberShape`). -/
def uberOwn (E : AEnv GF) (Ch : apply.KChan GF) (p : Loc) (c : Chain) : IProp GF :=
  iprop(∃ a : GoInterface, structFieldRef uberApplier go!"applyV3" p ↦ a ∗ applierSpecW E Ch c a ∗
    ⌜c.authOn = E.authOn⌝ ∗ uberShape E p c a)

/-- **The `UberApplier` `ua`** (`apply.Apply`'s, the server's `uberApply`): an `*uberApplier`
in the environment `E` (persistent). The server's contract for its applier (`InvApplier.lean`),
whose batch lock's invariant and hook are `E.P` and `E.f`. -/
def applierFor (ua : GoInterface) (E : AEnv GF) (Ch : apply.KChan GF) : IProp GF :=
  iprop(∃ (p : Loc) (opts : ApplierOptions),
    ⌜ua = interface.mkOk (go.GoType.PointerType uberApplier.ty) #p⌝ ∗ uberIs E Ch p opts)

instance applierFor_persistent (ua : GoInterface) (E : AEnv GF) (Ch : apply.KChan GF) :
    Persistent (applierFor ua E Ch) := by
  unfold applierFor; infer_instance

/-- **The apply thread's applier state** at `x`: the `UberApplier` `ua`'s current chain
`x.chain`, the KV resources at the committed log `x.log`, and the compaction resources at
`x.crev` (`cmpOwn`; M2's apply side, A1). -/
def applyKV (E : AEnv GF) (Ch : apply.KChan GF) (ua : GoInterface) (x : ApplyKV) : IProp GF :=
  iprop(∃ p : Loc, ⌜ua = interface.mkOk (go.GoType.PointerType uberApplier.ty) #p⌝ ∗
    uberOwn E Ch p x.chain ∗ kvOwn E x.log ∗ cmpOwn E x.crev Ch.loan)

/-! ## The results -/

/-- `ar` is an `*apply.Result` whose `Err` can be read (nil: no result), an error `errors.Is`
can take (`applyErrIs`): what the server's apply thread reads of it (`applyEntryNormal`; its own
`resultOk`, the same definition, went in the apply package's unit 3). -/
def resultErrOk (ar : Loc) : IProp GF :=
  iprop(⌜ar = null⌝ ∨
    ∃ err : GoInterface, structFieldRef Result go!"Err" ar ↦□ err ∗ applyErrIs err)

instance resultErrOk_persistent (ar : Loc) : Persistent (resultErrOk (GF := GF) ar) := by
  unfold resultErrOk; infer_instance

/-- **The answer in `dispatch`'s result** to `rq` at `log` (`resp`, `err`: the `Result`'s `Resp`
and `Err`), for the outcome `o`: a KV request's or a revocation's, unit 1's outcome predicates
at the response's pointer; a request of the first `switch`, no response and no error; an
admin request the mode `on` admits (`adminKindOk`; E3w, 2026-10-27), a response of its type (what
its entry point asserts), frozen without an error (`adminRespRo`; #81 R-W D8/D9, 2026-12-05, ledger of that
date: all eleven, which `dispatch`'s deferred `proto.Size` sizes, F1); `AuthStatus`'s (admitted by `rqOk`) the same way
(D9 extended, 2026-12-05); the others, nothing here (a lease grant's answer is `grantRes`'s, `Authenticate`'s
`adminDone`'s `authnOut`; the rest no `dispatch` proof admits: `rqOk`, `adminKindOk`, `authKVKind`). A compaction's (M2's apply side, item 2): a `*pb.CompactionResponse`, owned without
an error (`cmpRespOk`), or with one, no response and no trace `tr`, the error mvcc's `ErrCompacted`
or, with the corrupt applier's rejection, `ErrCorrupt` (so the apply thread's NOSPACE check fails)
(`backend.go`: `EtcdServer.Compact`
reads `result.Trace` before `result.Err`). -/
def dispatchAnswer (rq : IRRModel) (log : mvcc.Log) (skip : Bool) (resp err : GoInterface)
    (tr : Loc) (o : Outcome) : IProp GF :=
  match dispatchKind rq with
  | .compaction => iprop(∃ rp : Loc,
      ⌜resp = interface.mkOk (go.GoType.PointerType etcdserverpb.CompactionResponse.ty) #rp⌝ ∗
      ((⌜err = GoInterface.nil⌝ ∗ cmpRespOk rp) ∨
        (⌜rp = null ∧ err ≠ GoInterface.nil ∧ tr = null⌝ ∗
          (txn.errVarIs go_etcd_io.etcd.server.v3.storage.mvcc.ErrCompacted err ∨
            (⌜o = .rejected .corrupt⌝ ∗
              txn.errVarIs go_etcd_io.etcd.server.v3.etcdserver.errors.ErrCorrupt err)))))
  | .put => iprop(∃ (op : OpFull) (r : Loc), ⌜rq.put = some op ∧
      resp = interface.mkOk (go.GoType.PointerType etcdserverpb.PutResponse.ty) #r⌝ ∗
      putAnswerIs log op r err o)
  | .deleteRange => iprop(∃ (op : OpFull) (r : Loc), ⌜rq.deleteRange = some op ∧
      resp = interface.mkOk (go.GoType.PointerType etcdserverpb.DeleteRangeResponse.ty) #r⌝ ∗
      deleteAnswerIs log op r err o)
  | .range => iprop(∃ (op : OpFull) (r : Loc), ⌜rq.range = some op ∧
      resp = interface.mkOk (go.GoType.PointerType etcdserverpb.RangeResponse.ty) #r⌝ ∗
      rangeOutcomeIs log op r err o)
  | .txn => iprop(∃ (t : TxnModel) (r : Loc), ⌜rq.txn = some t ∧
      resp = interface.mkOk (go.GoType.PointerType etcdserverpb.TxnResponse.ty) #r⌝ ∗
      txnAnswerIs log t skip r err o)
  | .leaseRevoke => iprop(
      -- (lease timing S5 stage B, ledger 2026-12-07) skipped by the claim check: no response, `ErrNotPrimary`
      (⌜o = .rejected .notPrimary ∧ resp = GoInterface.nil⌝ ∗
        txn.errVarIs go_etcd_io.etcd.server.v3.lease.ErrNotPrimary err) ∨
      ∃ r : Loc,
      ⌜resp = interface.mkOk (go.GoType.PointerType etcdserverpb.LeaseRevokeResponse.ty) #r⌝ ∗
      revokeOutcomeIs r err o)
  | .clusterVersionSet | .clusterMemberAttrSet | .downgradeInfoSet | .downgradeVersionTest
  | .leasePrimary =>
      iprop(⌜resp = GoInterface.nil ∧ err = GoInterface.nil⌝)
  | .authEnable => iprop(∃ r : Loc, ⌜resp =
      interface.mkOk (go.GoType.PointerType etcdserverpb.AuthEnableResponse.ty) #r ∧
        (err = GoInterface.nil → r ≠ null)⌝ ∗ adminRespRo (EtcdPb.pbAuthEnableRespC (GF := GF)) r err)
  | .authDisable => iprop(∃ r : Loc, ⌜resp =
      interface.mkOk (go.GoType.PointerType etcdserverpb.AuthDisableResponse.ty) #r ∧
        (err = GoInterface.nil → r ≠ null)⌝ ∗ adminRespRo (EtcdPb.pbAuthDisableRespC (GF := GF)) r err)
  | .authUserAdd => iprop(∃ r : Loc, ⌜resp =
      interface.mkOk (go.GoType.PointerType etcdserverpb.AuthUserAddResponse.ty) #r ∧
        (err = GoInterface.nil → r ≠ null)⌝ ∗ adminRespRo (EtcdPb.pbAuthUserAddRespC (GF := GF)) r err)
  | .authUserDelete => iprop(∃ r : Loc, ⌜resp =
      interface.mkOk (go.GoType.PointerType etcdserverpb.AuthUserDeleteResponse.ty) #r ∧
        (err = GoInterface.nil → r ≠ null)⌝ ∗ adminRespRo (EtcdPb.pbAuthUserDeleteRespC (GF := GF)) r err)
  | .authUserChangePassword => iprop(∃ r : Loc, ⌜resp =
      interface.mkOk (go.GoType.PointerType etcdserverpb.AuthUserChangePasswordResponse.ty) #r ∧
        (err = GoInterface.nil → r ≠ null)⌝ ∗ adminRespRo (EtcdPb.pbAuthUserChangePasswordRespC (GF := GF)) r err)
  | .authUserGrantRole => iprop(∃ r : Loc, ⌜resp =
      interface.mkOk (go.GoType.PointerType etcdserverpb.AuthUserGrantRoleResponse.ty) #r ∧
        (err = GoInterface.nil → r ≠ null)⌝ ∗ adminRespRo (EtcdPb.pbAuthUserGrantRoleRespC (GF := GF)) r err)
  | .authUserRevokeRole => iprop(∃ r : Loc, ⌜resp =
      interface.mkOk (go.GoType.PointerType etcdserverpb.AuthUserRevokeRoleResponse.ty) #r ∧
        (err = GoInterface.nil → r ≠ null)⌝ ∗ adminRespRo (EtcdPb.pbAuthUserRevokeRoleRespC (GF := GF)) r err)
  | .authRoleAdd => iprop(∃ r : Loc, ⌜resp =
      interface.mkOk (go.GoType.PointerType etcdserverpb.AuthRoleAddResponse.ty) #r ∧
        (err = GoInterface.nil → r ≠ null)⌝ ∗ adminRespRo (EtcdPb.pbAuthRoleAddRespC (GF := GF)) r err)
  | .authRoleGrantPermission => iprop(∃ r : Loc, ⌜resp =
      interface.mkOk (go.GoType.PointerType etcdserverpb.AuthRoleGrantPermissionResponse.ty) #r ∧
        (err = GoInterface.nil → r ≠ null)⌝ ∗ adminRespRo (EtcdPb.pbAuthRoleGrantPermissionRespC (GF := GF)) r err)
  | .authRoleRevokePermission => iprop(∃ r : Loc, ⌜resp =
      interface.mkOk (go.GoType.PointerType etcdserverpb.AuthRoleRevokePermissionResponse.ty) #r ∧
        (err = GoInterface.nil → r ≠ null)⌝ ∗ adminRespRo (EtcdPb.pbAuthRoleRevokePermissionRespC (GF := GF)) r err)
  | .authRoleDelete => iprop(∃ r : Loc, ⌜resp =
      interface.mkOk (go.GoType.PointerType etcdserverpb.AuthRoleDeleteResponse.ty) #r ∧
        (err = GoInterface.nil → r ≠ null)⌝ ∗ adminRespRo (EtcdPb.pbAuthRoleDeleteRespC (GF := GF)) r err)
  | .authStatus => iprop(∃ r : Loc, ⌜resp =
      interface.mkOk (go.GoType.PointerType etcdserverpb.AuthStatusResponse.ty) #r ∧
        (err = GoInterface.nil → r ≠ null)⌝ ∗ adminRespRo (EtcdPb.pbAuthStatusRespC (GF := GF)) r err)
  -- (#98 Alarm GET, 2026-12-19; #89 piece E) an admitted alarm request (`alarmActOk`) never errs; its reply, owned, is
  -- `opAnsR`'s, exact at the alarm set it met
  | .alarm => iprop(⌜(∃ r : Loc, resp =
      interface.mkOk (go.GoType.PointerType etcdserverpb.AlarmResponse.ty) #r) ∧ err = GoInterface.nil⌝)
  | _ => iprop(True)

/-- **Without an error the answer does not depend on the trace** (only a compaction's error arm
names it). -/
theorem dispatchAnswer_nil_tr (rq : IRRModel) (log : mvcc.Log) (skip : Bool) (resp : GoInterface)
    (tr tr' : Loc) (o : Outcome) :
    dispatchAnswer (GF := GF) rq log skip resp GoInterface.nil tr o ⊢
      dispatchAnswer rq log skip resp GoInterface.nil tr' o := by
  unfold dispatchAnswer
  cases dispatchKind rq <;> simp only [] <;> try (iintro H; iexact H)
  iintro ⟨%rp, %h, (⟨%he, Hr⟩ | ⟨%h', -⟩)⟩
  · iexists rp
    isplitr
    · ipureintro; exact h
    ileft; iframe Hr
  · exact absurd rfl h'.2.1

/-- (Lease timing S5 stage B, ledger 2026-12-07) **A revocation answered without an error was not skipped**: a
skipped one is answered `ErrNotPrimary` (so a waiter's `applyStepCl` with no error is `applyStep`). -/
theorem dispatchAnswer_nil_notSkip (rq : IRRModel) (log : mvcc.Log) (skip : Bool) (resp : GoInterface)
    (tr : Loc) (hk : dispatchKind rq = .leaseRevoke) {P : IProp GF} :
    dispatchAnswer (GF := GF) rq log skip resp GoInterface.nil tr (.rejected .notPrimary) ⊢ P := by
  unfold dispatchAnswer
  rw [hk]
  simp only [revokeOutcomeIs, rejErrIs]
  iintro (⟨-, He⟩ | ⟨%r, -, -, He⟩)
  · iunfold txn.errVarIs at He
    icases He with ⟨%e, -, %h⟩
    cases h
  · iunfold txn.errVarIs at He
    icases He with ⟨%e, -, %h⟩
    cases h

/-- **`dispatch`'s result** `ar`: without `v3`, `nil` (but for the first `switch`'s requests);
else a fresh `Result`, read-only from then on, holding the answer, whose error `errors.Is` can
take (`applyErrIs`). -/
def dispatchResult (rq : IRRModel) (v3 : Bool) (log : mvcc.Log) (skip : Bool) (ar : Loc)
    (o : Outcome) : IProp GF :=
  if preV3Kind (dispatchKind rq) = true ∨ v3 = true then
    iprop(⌜ar ≠ null⌝ ∗ ∃ v : Result, ar ↦□ v ∗ dispatchAnswer rq log skip v.Resp' v.Err' v.Trace' o ∗
      applyErrIs v.Err')
  else iprop(⌜ar = null⌝)

/-- **A dispatched grant's answer through `dispatch`'s result `ar`** (the lease-grant plan's 2.6,
2.10): `grantAnswer` of the result's `Resp` and `Err`, for a request dispatched as a grant; `True`
otherwise, and when `ar` is `nil` (`dispatch` without `v3` returns `nil`, `dispatchResult`). The
outcome `o` is the spec's argument (2.10's text); (amendment (E)) at `.rejected .backend` the
error is the lessor's (`grantSide`), and an outcome applied without `ErrNoSpace` has no error (the user's
decision superseding (E'), true at every chain: `grantPost`'s tie), and only such an outcome has none (#89 pieces E, F). -/
def grantRes (E : AEnv GF) (rq : IRRModel) (o : Outcome) (ar : Loc) : IProp GF :=
  if dispatchKind rq = .leaseGrant ∧ ar ≠ null then
    iprop(∃ v : Result, ar ↦□ v ∗ grantAnswer E rq v.Resp' v.Err' ∗
      -- the backend's rejection is the lessor's error, and an applied grant's request (`grantSide`)
      grantSide E rq o v.Err' ∗
      -- (the user's decision superseding (E'), 2026-11-03) an applied grant succeeded; (#89 piece E, 2026-12-24) and only
      -- one, `grantPost`'s: a grant refused for space has an error, so a grant that succeeded was not capped; (piece F)
      -- nor over the quota: that one is applied, with `ErrNoSpace`
      ⌜(∃ l, o = .applied l false) ↔ v.Err' = GoInterface.nil⌝)
  else iprop(True)

theorem grantRes_not_grant (E : AEnv GF) (rq : IRRModel) (o : Outcome) (ar : Loc)
    (h : dispatchKind rq ≠ .leaseGrant) : ⊢ grantRes (GF := GF) E rq o ar := by
  unfold grantRes; rw [if_neg (fun h' => h h'.1)]; iintro; itrivial

theorem grantRes_null (E : AEnv GF) (rq : IRRModel) (o : Outcome) :
    ⊢ grantRes (GF := GF) E rq o null := by
  unfold grantRes; rw [if_neg (fun h' => h'.2 rfl)]; iintro; itrivial

/-- **A dispatched request's answer through `dispatch`'s result `ar`, for the operations whose answer depends on
the state they met beside the KV's log** (until #89 piece E `revokeAnsR`): a revocation's (the lease-expiry plan's
X6, 2026-11-04, the user's (a): `grantRes` mirrored), `revokeAnswer` of the result's `Resp` and `Err` at the lease
ids `T`; an alarm request's (piece E), no error and the owned reply of the set `S` whose image the rest state
`rs`'s alarm bucket is (`alarmReplyIs`). `True` for the others, and when `ar` is `nil`. -/
def opAnsR (E : AEnv GF) (rq : IRRModel) (T : List w64) (rs : RestM) (ar : Loc) : IProp GF :=
  if dispatchKind rq = .leaseRevoke ∧ ar ≠ null then
    iprop(∃ v : Result, ar ↦□ v ∗ (revokeAnswer E rq T v.Resp' v.Err' ∨
      -- (lease timing S5 stage B, ledger 2026-12-07) a claimed revocation the claim check skipped: no
      -- response, `ErrNotPrimary` (only a claimed one: a client's carries claim `0`)
      (⌜rq.leaseRevokeClaim ≠ W64 0 ∧ v.Resp' = GoInterface.nil⌝ ∗
        txn.errVarIs go_etcd_io.etcd.server.v3.lease.ErrNotPrimary v.Err')))
  else if dispatchKind rq = .alarm ∧ ar ≠ null then
    iprop(∃ (v : Result) (am : AlarmModel) (S : AlarmSet) (r : Loc), ar ↦□ v ∗
      ⌜rq.alarm = some am ∧ S.Nodup ∧ rs.bk.lookup go!"alarm" = some (alarmBk S) ∧
        v.Resp' = interface.mkOk (go.GoType.PointerType etcdserverpb.AlarmResponse.ty) #r ∧ v.Err' = GoInterface.nil⌝ ∗
      alarmReplyIs am S r)
  else iprop(True)

theorem opAnsR_other (E : AEnv GF) (rq : IRRModel) (T : List w64) (rs : RestM) (ar : Loc)
    (h : dispatchKind rq ≠ .leaseRevoke) (h' : dispatchKind rq ≠ .alarm) : ⊢ opAnsR (GF := GF) E rq T rs ar := by
  unfold opAnsR; rw [if_neg (fun e => h e.1), if_neg (fun e => h' e.1)]; iintro; itrivial

theorem opAnsR_null (E : AEnv GF) (rq : IRRModel) (T : List w64) (rs : RestM) :
    ⊢ opAnsR (GF := GF) E rq T rs null := by
  unfold opAnsR; rw [if_neg (fun e => e.2 rfl), if_neg (fun e => e.2 rfl)]; iintro; itrivial

/-- **The trace of `dispatch`'s result** `ar` (unit P1b, 2026-10-14): owned (`traceRes`), unless
the result is `nil` or an error (`raftRequest` reads the trace only of a result without error).
The apply thread hands it, with the result, to the goroutine serving the request. -/
def resTrace (ar : Loc) : IProp GF :=
  iprop(⌜ar = null⌝ ∨ ∃ v : Result, ar ↦□ v ∗ (⌜v.Err' ≠ GoInterface.nil⌝ ∨ traceRes v.Trace'))

theorem resTrace_of (ar : Loc) (v : Result) :
    ar ↦□ v ⊢ traceRes (GF := GF) v.Trace' -∗ resTrace ar := by
  iintro #H Ht
  unfold resTrace
  iright
  iexists v
  iframe H
  iright; iexact Ht

theorem resTrace_err (ar : Loc) (v : Result) (h : v.Err' ≠ GoInterface.nil) :
    ar ↦□ v ⊢ resTrace (GF := GF) ar := by
  iintro #H
  unfold resTrace
  iright
  iexists v
  iframe H
  ileft; ipureintro; exact h

theorem resTrace_null : ⊢ resTrace (GF := GF) null := by
  unfold resTrace; iintro; ileft; ipureintro; rfl

/-- The result of the auth layer's admin rejection, read-only (`rejectResultIs`, persisted). -/
def rejectedResultIs (ar : Loc) : IProp GF :=
  iprop(⌜ar ≠ null⌝ ∗ ∃ v : Result, ar ↦□ v ∗
    ⌜v.Err' ≠ GoInterface.nil ∧ v.Resp' = GoInterface.nil⌝ ∗ applyErrIs v.Err')

instance rejectedResultIs_persistent (ar : Loc) : Persistent (rejectedResultIs (GF := GF) ar) := by
  unfold rejectedResultIs; infer_instance

/-- **`apply.Apply`'s result** `ar` for the request `rq` at `log`, by what became of it. -/
def applyResultIs (rq : IRRModel) (v3 : Bool) (log : mvcc.Log) (ar : Loc) : ApplyOut → IProp GF
  | .skipped => iprop(⌜ar = null⌝)
  | .rejected => rejectedResultIs ar
  | .dispatched o skip => dispatchResult rq v3 log skip ar o

/-- `grantRes` over `apply.Apply`'s outcome: a dispatched request's. -/
def grantResA (E : AEnv GF) (rq : IRRModel) (out : ApplyOut) (ar : Loc) : IProp GF :=
  match out with
  | .dispatched o _ => grantRes E rq o ar
  | _ => iprop(True)

theorem grantResA_not_grant (E : AEnv GF) (rq : IRRModel) (out : ApplyOut) (ar : Loc)
    (h : dispatchKind rq ≠ .leaseGrant) : ⊢ grantResA (GF := GF) E rq out ar := by
  unfold grantResA; split
  · exact grantRes_not_grant E rq _ ar h
  · iintro; itrivial

/-- `opAnsR` over `apply.Apply`'s outcome: a dispatched request's (X6). -/
def opAnsRA (E : AEnv GF) (rq : IRRModel) (T : List w64) (rs : RestM) (out : ApplyOut) (ar : Loc) : IProp GF :=
  match out with
  | .dispatched _ _ => opAnsR E rq T rs ar
  | _ => iprop(True)

theorem opAnsRA_other (E : AEnv GF) (rq : IRRModel) (T : List w64) (rs : RestM) (out : ApplyOut) (ar : Loc)
    (h : dispatchKind rq ≠ .leaseRevoke) (h' : dispatchKind rq ≠ .alarm) :
    ⊢ opAnsRA (GF := GF) E rq T rs out ar := by
  unfold opAnsRA; split
  · exact opAnsR_other E rq T rs ar h h'
  · iintro; itrivial

end defs

/-- **Without `v3`, nothing changes** (a replayed entry): the KV's log, the chain and the
compaction revision as they were. -/
theorem apply_no_v3_no_write (rq : IRRModel) (x x' : ApplyKV) (out : ApplyOut)
    (h : applyStep rq false x x' out) : x' = x := by
  cases out with
  | skipped => exact h.2
  | rejected => exact h.2
  | dispatched o sk =>
    obtain ⟨-, hd, hl, hch, hcr⟩ := h
    have ho : o = .applied x.log false := by
      unfold dispatchStep at hd; simpa using hd
    have hc : x'.chain = x.chain := by
      rcases hch with h | ⟨h, -⟩
      · exact h
      · cases h
    rw [dispatchCrev_noV3] at hcr
    cases x; cases x'
    simp_all [Outcome.logAfter]


end apply
end EtcdGrove
end Perennial
