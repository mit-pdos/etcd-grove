/-
**The apply thread's KV ghost state in the auth mode `on`** (the auth plan's E2t, 2026-10-26;
`notes/decisions.md`, "E2t of the auth plan"): `kv_applied_step`'s counterpart over E2q's mode-`on`
model (`KVAuthModel.lean`). The apply thread is at the committed raft log `A`, its auth state and KV
log the mode-`on` model of `A` (`kvAppliedOn`); the KV invariant `kvInv` keeps the committed log
a mode-`on` log, determinate (`detLogOn`), so the next entry `m` is admitted (`plainEntryOn`) and
determinate at the apply thread's state (`entryDetOn`), and the state after `m` is the model's
(`kvEntryOn`), whose log the apply thread certifies before applying `m` (`kv_cert_step_on`, at the
mode-`on` certificates' invariant `kvCertInv`).

What the apply thread does with `m` is the auth applier's (the auth plan's E2s): `outcomeOn` is the
relation its triples give (an admin entry: its step, the log kept; a KV entry the auth layer
refuses at the latest state: nothing; otherwise the entry's write), and at a determinate entry
every such outcome is the model's (`outcomeOn_eq`): the step's outcome is then the next state of
`kvAppliedOn` (`kv_applied_out_on`).

Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVAuthModel
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVNoDup
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplier

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Iris.Std go_etcd_io.etcd.server.v3.etcdserver

section pure
variable [GooseExts]

open Classical in
/-- **What the apply thread may make of entry `m` at the state `s`, in the mode `on`** (the
relation the auth applier's triples give, the auth plan's E2s): a normal entry with data that
decodes to `rq` is, if it needs the admin permission and its principal is not admin-permitted at
`s.1`, nothing (D1, 2026-11-27: `authApplierV3.Apply`'s refusal); above `c₀` and of a kind
`dispatch` applies as an admin step (`adminDispatchKind`), a successor of its admin step
(`adminStateR`), the log kept; a KV request the auth layer refuses at `s.1` (the latest state:
`auth.isOpPermitted.specL`, E2r), nothing; otherwise the entry's write at `s.1` (`kvEntry`). (Auth-lease
S3a: on the triple state, the guard `authKVKind` with the lease part, the write at the table.) -/
def outcomeOn (c₀ : w64) (ch : apply.Chain) (s : OnState) (m : EntryModel) (o : OnState) : Prop :=
  if m.typ = W32 0 ∧ m.data ≠ [] then
    match apply.irrDecode m.data with
    | some rq =>
      if apply.needAdminPermission rq = true ∧
          ¬ auth.adminOk s.1 (some (auth.authInfoM (apply.principalOf rq))) then o = s
      else if uint.Z c₀ < uint.Z m.index ∧ adminDispatchKind (apply.dispatchKind rq) = true then
        adminStateR rq s.1 o.1 ∧ o.2 = s.2
      else if apply.authKVKind (apply.dispatchKind rq) = true ∧
          ¬ kvGrantedL s.1 (mvcc.leaseItemsOf (mvcc.stateAfter s.2.1)) rq then o = s
      else o = (s.1, kvEntry c₀ ch s.2.2 s.2.1 m, kvTable c₀ ch s.2.2 m)
    | none => o = s
  else o = (s.1, kvEntry c₀ ch s.2.2 s.2.1 m, kvTable c₀ ch s.2.2 m)

/-- **At a determinate entry, every outcome the apply thread may reach is the model's**
(`kvEntryOn`): an admin entry's successor is the unique one (`adminNext_of_det`). -/
theorem outcomeOn_eq (c₀ : w64) (ch : apply.Chain) (s o : OnState)
    (m : EntryModel) (hd : entryDetOn c₀ s m) (ho : outcomeOn c₀ ch s m o) :
    o = kvEntryOn c₀ ch s m := by
  unfold outcomeOn at ho
  unfold kvEntryOn
  split
  · rename_i hm
    rw [if_pos hm] at ho
    split
    · rename_i rq hdec
      rw [hdec] at ho
      simp only at ho
      split
      · rename_i hrf
        rw [if_pos hrf] at ho; exact ho
      · rename_i hrf
        rw [if_neg hrf] at ho
        split
        · rename_i ha
          rw [if_pos ha] at ho
          have hdet := hd hm.1 hm.2 rq hdec ha.1
            (needAdminPermission_of_adminDispatchKind rq ha.2)
          obtain ⟨h1, h2⟩ := ho
          exact Prod.ext (adminNext_of_det rq s.1 o.1 hdet h1).symm h2
        · rename_i ha
          rw [if_neg ha] at ho
          split
          · rename_i hr; rw [if_pos hr] at ho; exact ho
          · rename_i hr; rw [if_neg hr] at ho; exact ho
    · rename_i hdec
      rw [hdec] at ho
      exact ho
  · rename_i hm
    rw [if_neg hm] at ho
    exact ho

/-- **The model's outcome is one the apply thread may reach** (`outcomeOn_eq`'s converse, at a
determinate entry): so `outcomeOn` at a determinate entry is exactly the model's step. -/
theorem outcomeOn_model (c₀ : w64) (ch : apply.Chain) (s : OnState)
    (m : EntryModel) (hd : entryDetOn c₀ s m) : outcomeOn c₀ ch s m (kvEntryOn c₀ ch s m) := by
  by_cases hm : m.typ = W32 0 ∧ m.data ≠ []
  · cases hdec : apply.irrDecode m.data with
    | none => simp only [outcomeOn, kvEntryOn, if_pos hm, hdec]
    | some rq =>
      by_cases hrf : apply.needAdminPermission rq = true ∧
          ¬ auth.adminOk s.1 (some (auth.authInfoM (apply.principalOf rq)))
      · simp only [outcomeOn, kvEntryOn, if_pos hm, hdec, if_pos hrf]
      by_cases ha : uint.Z c₀ < uint.Z m.index ∧ adminDispatchKind (apply.dispatchKind rq) = true
      · have hdet := hd hm.1 hm.2 rq hdec ha.1 (needAdminPermission_of_adminDispatchKind rq ha.2)
        simp only [outcomeOn, kvEntryOn, if_pos hm, hdec, if_neg hrf, if_pos ha]
        refine ⟨?_, trivial⟩
        simp only [adminNext, dif_pos hdet]
        exact (Classical.choose_spec hdet).1
      · by_cases hr : apply.authKVKind (apply.dispatchKind rq) = true ∧
            ¬ kvGrantedL s.1 (mvcc.leaseItemsOf (mvcc.stateAfter s.2.1)) rq
        · simp only [outcomeOn, kvEntryOn, if_pos hm, hdec, if_neg hrf, if_neg ha, if_pos hr]
        · simp only [outcomeOn, kvEntryOn, if_pos hm, hdec, if_neg hrf, if_neg ha, if_neg hr]
  · simp only [outcomeOn, kvEntryOn, if_neg hm]

open Classical in
/-- **`outcomeOn` of a request needing no admin permission**: the KV part (D1, 2026-11-27). -/
theorem outcomeOn_nonadmin (c₀ : w64) (ch : apply.Chain) (s : OnState) (m : EntryModel)
    (o : OnState) (rq : apply.IRRModel) (hm : m.typ = W32 0 ∧ m.data ≠ [])
    (hdec : apply.irrDecode m.data = some rq) (hna : apply.needAdminPermission rq = false) :
    Iff (outcomeOn c₀ ch s m o)
      (if apply.authKVKind (apply.dispatchKind rq) = true ∧
          ¬ kvGrantedL s.1 (mvcc.leaseItemsOf (mvcc.stateAfter s.2.1)) rq then o = s
      else o = (s.1, kvEntry c₀ ch s.2.2 s.2.1 m, kvTable c₀ ch s.2.2 m)) := by
  have hnk := adminDispatchKind_of_needAdmin_false rq hna
  unfold outcomeOn
  rw [if_pos hm, hdec]
  simp only [hna, hnk, Bool.false_eq_true, false_and, and_false, ↓reduceIte]

/-! ## The committer's side (the workload's and the proposers' obligation)

When raft's commit extends `kvInv`'s committed log `L` by `m`, the invariant asks `m` to be
admitted (`plainEntryOn`) and determinate at the model's state after `L` (`entryDetOn`):
`commitOkOn`, which the workload's entry claims and the proposers establish, as `plainEntry` today.
Then the log stays a mode-`on` log, determinate (`logOn_snoc`), and the client's update fires at
the model's new state: a granted write steps the KV state by its request (`kvModelOn_snoc_granted`),
an admin entry or a refused one keeps it (`kvModelOn_snoc_admin`, `kvModelOn_snoc_refused`). -/

/-- **What a newly committed entry `m` must be, after the committed log `L`, in the mode `on`**:
admitted and determinate at the model's state after `L`. (`plainEntryOn`'s mode argument is unused since the
`cmp` removal's Stage B, 2026-12-06: a compaction is admitted in either mode, proposed by `kv_prop_au_cmp_on`
and applied by `applyEntryNormal`'s compaction arm, 3a-ii's; until then the mode-`on` proposers proposed none.) -/
def commitOkOn (lm : lease.Mode) (c₀ : w64) (ch : apply.Chain) (s₀ : OnState)
    (L : List EntryModel) (m : EntryModel) : Prop :=
  plainEntryOn lm m ∧ entryDetOn c₀ (kvRaftOfOn c₀ ch s₀ L) m

/-- **The committed log stays a mode-`on` log, determinate**, extended by an entry meeting the
committer's obligation. -/
theorem logOn_snoc (lm : lease.Mode) (c₀ : w64) (ch : apply.Chain)
    (s₀ : OnState) (L : List EntryModel) (m : EntryModel)
    (hp : plainLogOn lm L) (hd : detLogOn c₀ ch s₀ L) (hc : commitOkOn lm c₀ ch s₀ L m) :
    plainLogOn lm (L ++ [m]) ∧ detLogOn c₀ ch s₀ (L ++ [m]) := by
  refine ⟨fun x hx => ?_, detLogOn_snoc c₀ ch s₀ L m hd hc.2⟩
  rcases List.mem_append.1 hx with h | h
  · exact hp x h
  · simp only [List.mem_singleton] at h; subst h; exact hc.1

section cmpSnoc
variable [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]

/-- **An entry of a request other than a compaction claims nothing** (N3 3a-ii: the committer's obligation
`commitOkOn` admits a compaction since the `cmp` removal's Stage B, so a commit's claim is the proposer's). -/
theorem cmpEntryOk_nonCmp (γk : KVNames) (L : List EntryModel) (m : EntryModel) (d : List w8)
    (rq : apply.IRRModel) (hed : m.data = d) (hdec : apply.irrDecode d = some rq)
    (hk : apply.dispatchKind rq ≠ .compaction) : cmpEntryOk γk L m :=
  fun _ _ rq' h hk' => by rw [hed, hdec] at h; cases h; exact absurd hk' hk

end cmpSnoc

/-- **A compaction of the mode-`on` log is in M2's scope** (N3 m3a-ii; any compaction mode `cmp`): the
other disjuncts of `plainEntryOn` compact nothing. -/
theorem plainEntryOn_cmpOk {lm : lease.Mode} {m : EntryModel} (h : plainEntryOn lm m)
    (ht : m.typ = W32 0) (hd : m.data ≠ []) (rq : apply.IRRModel) (hrq : apply.irrDecode m.data = some rq)
    (hk : apply.dispatchKind rq = .compaction) : compactPropOk rq := by
  rcases h ht hd rq hrq with ((hp | ⟨-, hg, -⟩ | ⟨-, hr, -⟩ | ⟨hl, -⟩ | ⟨hl, -⟩) | ⟨ha, -⟩) | hc
  · exact absurd hk (plainReqL_nonCmp _ rq hp)
  · rw [hg] at hk; cases hk
  · rw [hr] at hk; cases hk
  · rw [hl] at hk; cases hk
  · rw [hl] at hk; cases hk
  · exfalso
    unfold apply.adminKindOk at ha
    split at ha <;> simp_all
  · exact hc.resolve_right fun hq => (authQueryOk_other rq hq).2.1 hk

/-- **The apply thread's compaction revision after `apply.Apply` on an entry's request, in the mode
`on`** (N3 m3a-ii; `crevOf_batchStep`'s counterpart): `Apply` of the decoded request `rq` (with
`v3` the entry above the start's index), if a compaction one in M2's scope (`plainEntryOn_cmpOk`:
neither skipped nor rejected), moves the revision as the committed log's (`crevOf`). -/
theorem crevOf_applyStepOn (γk : KVNames) (A : List EntryModel) (m : EntryModel) (rq : apply.IRRModel)
    (v3 : Bool) (x x' : apply.ApplyKV) (out : apply.ApplyOut)
    (hok : apply.dispatchKind rq = .compaction → compactPropOk rq)
    (ht : m.typ = W32 0) (hd : m.data ≠ []) (hdec : apply.irrDecode m.data = some rq)
    (hv : decide (uint.Z γk.c0 < uint.Z m.index) = v3) (h : apply.applyStep rq v3 x x' out)
    (hch : x.chain = kvChainAt γk A) (hcr : x.crev = crevOf γk A) : x'.crev = crevOf γk (A ++ [m]) := by
  rw [crevOf_snoc, ← hcr, ← kvCrevEntry_chainAt γk A, ← hch]
  unfold kvCrevEntry
  rw [if_pos ht, if_neg hd, hdec, hv]
  cases out with
  | dispatched o skip => exact h.2.2.2.2
  | skipped =>
    by_cases hk : apply.dispatchKind rq = .compaction
    · have h1 := (hok hk).2.1; have h2 := h.1; rw [h1] at h2; cases h2
    · rw [h.2]; exact (apply.dispatchCrev_nonCmp _ _ _ _ hk).symm
  | rejected =>
    by_cases hk : apply.dispatchKind rq = .compaction
    · have h1 := (hok hk).2.2; have h2 := h.1; rw [h1] at h2; cases h2
    · rw [h.2]; exact (apply.dispatchCrev_nonCmp _ _ _ _ hk).symm

/-- (Lease timing S5 stage B, ledger 2026-12-07) **The compaction revision after a skipped claimed revocation**
(`crevOf_applyStepOn`'s skip case): `dispatch` changes nothing, and a revocation moves no compaction revision. -/
theorem crevOf_skipOn (γk : KVNames) (A : List EntryModel) (m : EntryModel) (rq : apply.IRRModel)
    (x : apply.ApplyKV) (ht : m.typ = W32 0) (hd : m.data ≠ []) (hdec : apply.irrDecode m.data = some rq)
    (hv : decide (uint.Z γk.c0 < uint.Z m.index) = true) (hk : apply.dispatchKind rq = .leaseRevoke)
    (hch : x.chain = kvChainAt γk A) (hcr : x.crev = crevOf γk A) : x.crev = crevOf γk (A ++ [m]) := by
  rw [crevOf_snoc, ← hcr, ← kvCrevEntry_chainAt γk A, ← hch]
  unfold kvCrevEntry
  rw [if_pos ht, if_neg hd, hdec, hv]
  exact (apply.dispatchCrev_nonCmp _ _ _ _ (by rw [hk]; decide)).symm

/-- `crevOf_applyStepOn` at `applyEntryNormal`'s step (`entryStep`), above the start's index. -/
theorem crevOf_entryStepOn (γk : KVNames) (A : List EntryModel) (m : EntryModel) (x x' : apply.ApplyKV)
    (out : apply.ApplyOut) {cl : w64}
    (hok : m.data ≠ [] → ∀ rq, apply.irrDecode m.data = some rq →
      apply.dispatchKind rq = .compaction → compactPropOk rq)
    (ht : m.typ = W32 0) (hv : uint.Z γk.c0 < uint.Z m.index) (h : entryStep cl m true x x' out)
    (hch : x.chain = kvChainAt γk A) (hcr : x.crev = crevOf γk A) : x'.crev = crevOf γk (A ++ [m]) := by
  unfold entryStep at h
  by_cases hd : m.data = []
  · rw [if_pos hd] at h
    rw [h.1, crevOf_snoc, ← hcr, ← kvCrevEntry_chainAt γk A, ← hch]
    unfold kvCrevEntry; rw [if_pos ht, if_pos hd]
  · rw [if_neg hd] at h
    obtain ⟨rq, -, hdec, -, hst⟩ := h
    -- (ledger 2026-12-07) a revocation the claim skips: no compaction, the state kept
    by_cases hsk : apply.claimSkips cl rq true
    · have hk : apply.dispatchKind rq ≠ .compaction := by rw [hsk.2.1]; decide
      rw [(apply.applyStepCl_skip hsk hst).2, crevOf_snoc, ← hcr, ← kvCrevEntry_chainAt γk A, ← hch]
      unfold kvCrevEntry
      rw [if_pos ht, if_neg hd, hdec, decide_eq_true hv]
      exact (apply.dispatchCrev_nonCmp _ _ _ _ hk).symm
    exact crevOf_applyStepOn γk A m rq true x x' out (hok hd rq hdec) ht hd hdec (decide_eq_true hv)
      (apply.applyStep_of_Cl hsk hst) hch hcr

/-- A raft entry that is not a normal one (a conf change) leaves the committed log's compaction
revision. -/
theorem crevOf_snoc_nonNormal (γk : KVNames) (A : List EntryModel) (m : EntryModel)
    (ht : m.typ ≠ W32 0) : crevOf γk (A ++ [m]) = crevOf γk A := by
  rw [crevOf_snoc]; unfold kvCrevEntry; rw [if_neg ht]

/-- A normal entry with no data leaves the committed log's compaction revision. -/
theorem crevOf_snoc_nodata (γk : KVNames) (A : List EntryModel) (m : EntryModel)
    (hd : m.data = []) : crevOf γk (A ++ [m]) = crevOf γk A := by
  rw [crevOf_snoc]; unfold kvCrevEntry; split <;> simp [hd]

/-- `crevOf_entryStepOn` for an entry of the mode-`on` log (`plainEntryOn`, any compaction mode). -/
theorem crevOf_entryStepOn_plain {lm : lease.Mode} (γk : KVNames) (A : List EntryModel)
    (m : EntryModel) (x x' : apply.ApplyKV) (out : apply.ApplyOut) {cl : w64} (hp : plainEntryOn lm m)
    (ht : m.typ = W32 0) (hv : uint.Z γk.c0 < uint.Z m.index) (h : entryStep cl m true x x' out)
    (hch : x.chain = kvChainAt γk A) (hcr : x.crev = crevOf γk A) : x'.crev = crevOf γk (A ++ [m]) :=
  crevOf_entryStepOn γk A m x x' out (fun hd rq hrq hk => plainEntryOn_cmpOk hp ht hd rq hrq hk) ht hv h hch hcr

/-- The auth layer does not change an entry's write (`chainLog`): the start's chain with auth on
writes as the one with auth off. -/
theorem kvEntry_alarmChain_on (c₀ : w64) (lt : LeaseTable) (log : mvcc.Log) (e : EntryModel) :
    kvEntry c₀ (apply.alarmChain true false false) lt log e =
      kvEntry c₀ (apply.alarmChain false false false) lt log e := by
  have hc : ∀ rq, chainLog (apply.alarmChain true false false) rq lt log =
      chainLog (apply.alarmChain false false false) rq lt log := by
    intro rq
    simp only [apply.alarmChain, apply.baseChain, Bool.false_eq_true, ↓reduceIte, chainLog]
  unfold kvEntry dispatchLog
  split
  · split
    · rfl
    · split
      · rename_i rq _; rw [hc rq]
      · rfl
  · rfl

/-! ### The capped chain is the base chain over the entries as the fold sees them (#89 step 3, 2d) -/

/-- **The bridge** (#89 step 3, 2d): the step of an entry through the chain the alarm set `al` gives
(`restoreAlarms`: capped while `NOSPACE` is raised) is the base chain's step of the entry as the fold sees it
(`capEntry`: a refused request without its data). -/
theorem kvEntryOn_alarmChain (c₀ : w64) (on : Bool) (al : AlarmSet) (s : OnState) (m : EntryModel) :
    kvEntryOn c₀ (apply.alarmChain on (alarmHas al alarmTyNoSpace) false) s m =
      kvEntryOn c₀ (apply.alarmChain on false false) s (capEntry c₀ al m) := by
  cases ha : alarmHas al alarmTyNoSpace
  · rw [capEntry_noAlarm _ _ _ ha]
  · have hch : apply.alarmChain on true false = .capped (apply.alarmChain on false false) := by
      simp [apply.alarmChain]
    rw [hch]
    unfold capEntry
    rw [ha]
    split
    · rename_i hc
      obtain ⟨-, ht, hd, -, rq, hdec, hr⟩ := hc
      rw [kvEntryOn_noData _ _ _ { m with data := [] } rfl]
      unfold kvEntryOn
      rw [if_pos ⟨ht, hd⟩]
      simp only [hdec]
      rw [kvEntry_capped_refused hdec hr, kvTable_capped_refused hdec hr]
      split
      · rfl
      · split
        · rename_i hadm
          exact absurd (apply.writeKind_of_cappedRefuses hr) (not_writeKind_of_admin hadm.2)
        · split <;> rfl
    · rename_i hc
      have h : ∀ rq, m.typ = W32 0 → m.data ≠ [] → apply.irrDecode m.data = some rq →
          uint.Z c₀ < uint.Z m.index → apply.cappedRefuses rq = false := by
        intro rq ht hd hdec hi
        cases hr : apply.cappedRefuses rq
        · rfl
        · exact absurd ⟨rfl, ht, hd, hi, rq, hdec, hr⟩ hc
      unfold kvEntryOn
      rw [kvEntry_capped_ok h, kvTable_capped_ok h]

/-- The auth layer does not change an entry's table either (`chainTable`). -/
theorem kvTable_alarmChain_on (c₀ : w64) (lt : LeaseTable) (e : EntryModel) :
    kvTable c₀ (apply.alarmChain true false false) lt e =
      kvTable c₀ (apply.alarmChain false false false) lt e := by
  have hc : ∀ rq, chainTable (apply.alarmChain true false false) rq lt =
      chainTable (apply.alarmChain false false false) rq lt := by
    intro rq
    simp only [apply.alarmChain, apply.baseChain, Bool.false_eq_true, ↓reduceIte, chainTable]
  unfold kvTable dispatchTable
  split
  · split
    · rfl
    · split
      · rename_i rq _; rw [hc rq]
      · rfl
  · rfl

/-- **An entry's step on the auth state reads only the auth state** (`kvEntryOn`'s admin branch reads
`s.1`; every other branch keeps it). -/
theorem kvEntryOn_fst_congr (c₀ : w64) (ch : apply.Chain) (s t : OnState) (m : EntryModel)
    (h : s.1 = t.1) : (kvEntryOn c₀ ch s m).1 = (kvEntryOn c₀ ch t m).1 := by
  by_cases ha : admEntry c₀ s.1 m
  · obtain ⟨ht, hd, rq, hdec, hi, hk, hok, -⟩ := ha
    have key : ∀ u : OnState, u.1 = s.1 → (kvEntryOn c₀ ch u m).1 = adminNext rq s.1 := by
      intro u hu
      unfold kvEntryOn
      rw [if_pos ⟨ht, hd⟩]
      split
      · rename_i rq' hdec'
        rw [hdec] at hdec'; cases hdec'
        rw [if_neg (fun hc => hc.2 (hu ▸ hok)), if_pos ⟨hi, hk⟩, hu]
      · rename_i hn; rw [hdec] at hn; cases hn
    rw [key s rfl, key t h.symm]
  · have ha' : ¬ admEntry c₀ t.1 m := h ▸ ha
    rw [kvEntryOn_fst_of_not_adm _ _ _ _ ha, kvEntryOn_fst_of_not_adm _ _ _ _ ha', h]

/-- **The masked log's auth state is the log's** (a skipped revocation is no admin step; lease timing
S5 stage B). -/
theorem kvRaftOfOn_claimMaskFrom_fst (c₀ : w64) (ch : apply.Chain) :
    ∀ (c : w64) (L : List EntryModel) (s t : OnState), s.1 = t.1 →
      (kvRaftOfOn c₀ ch s (claimMaskFrom c₀ c L)).1 = (kvRaftOfOn c₀ ch t L).1
  | _, [], _, _, h => h
  | c, m :: L, s, t, h => by
    show (kvRaftOfOn c₀ ch (kvEntryOn c₀ ch s (maskEntry c₀ c m))
        (claimMaskFrom c₀ (claimStep c₀ c m) L)).1 = (kvRaftOfOn c₀ ch (kvEntryOn c₀ ch t m) L).1
    apply kvRaftOfOn_claimMaskFrom_fst c₀ ch
    rw [kvEntryOn_maskEntry]
    split
    · rename_i hs
      obtain ⟨-, -, -, rq, hdec, hk, -⟩ := hs
      have hna : ¬ admEntry c₀ t.1 m := by
        rintro ⟨-, -, rq', hdec', -, hka, -⟩
        rw [hdec] at hdec'; cases hdec'; rw [hk] at hka; simp [adminDispatchKind] at hka
      rw [kvEntryOn_fst_of_not_adm _ _ _ _ hna, h]
    · exact kvEntryOn_fst_congr c₀ ch s t m h

/-- **The capped-masked log's auth state is the log's** (#89 step 3: a refused request is no admin step). -/
theorem kvRaftOfOn_capMaskFrom_fst (c₀ : w64) (ch : apply.Chain) :
    ∀ (al : AlarmSet) (L : List EntryModel) (s t : OnState), s.1 = t.1 →
      (kvRaftOfOn c₀ ch s (capMaskFrom c₀ al L)).1 = (kvRaftOfOn c₀ ch t L).1
  | _, [], _, _, h => h
  | al, m :: L, s, t, h => by
    classical
    show (kvRaftOfOn c₀ ch (kvEntryOn c₀ ch s (capEntry c₀ al m))
        (capMaskFrom c₀ (alarmEntryStep c₀ al m) L)).1 = (kvRaftOfOn c₀ ch (kvEntryOn c₀ ch t m) L).1
    apply kvRaftOfOn_capMaskFrom_fst c₀ ch
    unfold capEntry
    split
    · rename_i hc
      obtain ⟨-, -, -, -, rq, hdec, hr⟩ := hc
      have hna : ¬ admEntry c₀ t.1 m := by
        rintro ⟨-, -, rq', hdec', -, hka, -⟩
        rw [hdec] at hdec'; cases hdec'
        rcases apply.writeKind_of_cappedRefuses hr with k | k | k | k | k <;> rw [k] at hka <;>
          simp [adminDispatchKind] at hka
      rw [kvEntryOn_noData _ _ _ _ rfl, kvEntryOn_fst_of_not_adm _ _ _ _ hna, h]
    · exact kvEntryOn_fst_congr c₀ ch s t m h

/-- **The fold's auth state over the entries it sees is the log's** (both masks). -/
theorem kvRaftOfOn_kvMask_fst (c₀ : w64) (ch : apply.Chain) (L : List EntryModel) (s t : OnState)
    (h : s.1 = t.1) : (kvRaftOfOn c₀ ch s (kvMask c₀ L)).1 = (kvRaftOfOn c₀ ch t L).1 :=
  (kvRaftOfOn_capMaskFrom_fst c₀ ch [] _ s s rfl).trans (kvRaftOfOn_claimMaskFrom_fst c₀ ch _ L s t h)

/-- **The auth state after `L` is the unmasked fold's** (`kvRaftOfOn_kvMask_fst`). -/
theorem kvAuth_unmasked (γk : KVNames) (L : List EntryModel) :
    kvAuth γk L = (kvRaftOfOn γk.c0 γk.ch0 (srvAuthSt0, γk.log0, []) L).1 := by
  unfold kvAuth kvFold; exact kvRaftOfOn_kvMask_fst _ _ _ _ _ rfl

/-- `entryDetOn` reads only the auth state. -/
theorem entryDetOn_congr {c₀ : w64} {s t : OnState} {m : EntryModel} (h : s.1 = t.1) :
    entryDetOn c₀ s m ↔ entryDetOn c₀ t m := by
  unfold entryDetOn; rw [h]

/-- **The mode-`on` model of a log with short keys, from a start with none, has none**
(`kvRaftOf_keys`'s: an admin step and a refused request keep the log). -/
theorem kvRaftOfOn_keys (c₀ : w64) (ch : apply.Chain) :
    ∀ (s₀ : OnState) (A : List EntryModel), logPutsOk A →
      mvcc.LogPutsLe etcdKeyMax s₀.2.1 → mvcc.LogPutsLe etcdKeyMax (kvRaftOfOn c₀ ch s₀ A).2.1
  | s₀, [], _, hl => hl
  | s₀, m :: A, hA, hl => by
    have hk : kvRaftOfOn c₀ ch s₀ (m :: A) = kvRaftOfOn c₀ ch (kvEntryOn c₀ ch s₀ m) A := rfl
    rw [hk]
    apply kvRaftOfOn_keys c₀ ch _ A (fun m' h => hA m' (by simp [h]))
    have hm := hA m (by simp)
    unfold kvEntryOn
    split
    · split
      · split
        · exact hl
        · split
          · exact hl
          · split
            · exact hl
            · exact kvEntry_keys c₀ ch s₀.2.2 s₀.2.1 m hm hl
      · exact hl
    · exact kvEntry_keys c₀ ch s₀.2.2 s₀.2.1 m hm hl

end pure

section commit
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- (2026-11-05, H-rr1) **The mode-`on` KV model of a small log has room** (`kvRoom_model`'s). -/
theorem kvRoom_modelOn (γk : KVNames) (L : List EntryModel) {lt : LeaseTable}
    (h : kvLogSmall γk L) : kvRoom (kvStateOf (kvModel γk L) lt) := by
  apply kvRoom_stateOf
  have := kvRaftOfOn_length_le γk.c0 γk.ch0 (srvAuthSt0, γk.log0, []) (kvMask γk.c0 L)
  rw [kvMask_length] at this
  unfold kvModel kvFold; unfold kvLogSmall at h; simp only at this; omega

/-- The mode-`on` model after `L ++ [e]` is the step of `e` from the model after `L`. -/
theorem kvModelOn_snoc (γk : KVNames) (L : List EntryModel)
    (e : EntryModel) (hs : ¬ revokeSkipped γk.c0 (kvClaim γk L) e) (hc : capEntry γk.c0 (kvAlarms γk.c0 L) e = e) :
    kvModel γk (L ++ [e]) = (kvEntryOn γk.c0 γk.ch0 (kvFold γk L) e).2.1 := by
  unfold kvModel; rw [kvFold_snoc γk L e hs hc]

/-- The mode-`on` table after `L ++ [e]` is the step of `e` from the model after `L`. -/
theorem kvLeasesOn_snoc (γk : KVNames) (L : List EntryModel)
    (e : EntryModel) (hs : ¬ revokeSkipped γk.c0 (kvClaim γk L) e) (hc : capEntry γk.c0 (kvAlarms γk.c0 L) e = e) :
    kvLeases γk (L ++ [e]) = (kvEntryOn γk.c0 γk.ch0 (kvFold γk L) e).2.2 := by
  unfold kvLeases; rw [kvFold_snoc γk L e hs hc]

/-- **A granted entry steps the KV state by its request** (`kvModel_snoc_state`'s counterpart), at
the start's chain with auth on, above the consistent index: the auth state after `L` lets it through
(`kvGrantedL`, its lease part at the model's lease items, when the auth layer checks its kind).
(Auth-lease S3a: the state with the model's table, for every request kind.) -/
theorem kvModelOn_snoc_granted (γk : KVNames) (L : List EntryModel)
    (e : EntryModel) (rq : apply.IRRModel) (hch : γk.ch0 = apply.alarmChain true false false)
    (h0 : γk.log0 ≠ []) (ht : e.typ = W32 0) (hd : e.data ≠ [])
    (hdec : apply.irrDecode e.data = some rq) (hidx : uint.Z γk.c0 < uint.Z e.index)
    (hna : apply.needAdminPermission rq = false)
    (hg : apply.authKVKind (apply.dispatchKind rq) = true →
      kvGrantedL (kvFold γk L).1 (mvcc.leaseItemsOf (mvcc.stateAfter (kvModel γk L))) rq)
    (hs : ¬ revokeSkipped γk.c0 (kvClaim γk L) e) (hc : capEntry γk.c0 (kvAlarms γk.c0 L) e = e) :
    kvStateOf (kvModel γk (L ++ [e])) (kvLeases γk (L ++ [e])) =
      kvReqStep rq (kvStateOf (kvModel γk L) (kvLeases γk L)) := by
  rw [kvModelOn_snoc γk L e hs hc, kvLeasesOn_snoc γk L e hs hc, kvEntryOn_of_granted _ _ _ e rq hdec hna hg]
  have hm : (kvFold γk L).2.1 = kvModel γk L := rfl
  have hl : (kvFold γk L).2.2 = kvLeases γk L := rfl
  simp only
  rw [hm, hl, hch, kvEntry_alarmChain_on, kvTable_alarmChain_on,
    kvEntry_base γk.c0 _ _ e rq ht hd hdec hidx, kvTable_base γk.c0 _ e rq ht hd hdec hidx]
  rw [kvStateOf_backendLog _ rq _ ?_]
  intro he
  apply h0
  have hp := kvRaftOfOn_extends γk.c0 γk.ch0 (srvAuthSt0, γk.log0, []) (kvMask γk.c0 L)
  unfold kvModel kvFold at he
  rw [he] at hp
  exact List.prefix_nil.1 hp

/-- **An admin entry keeps the KV log** (the auth state steps, `kvEntryOn_admin`). -/
theorem kvModelOn_snoc_admin (γk : KVNames) (L : List EntryModel)
    (e : EntryModel) (rq : apply.IRRModel) (ht : e.typ = W32 0) (hd : e.data ≠ [])
    (hdec : apply.irrDecode e.data = some rq) (hidx : uint.Z γk.c0 < uint.Z e.index)
    (ha : adminDispatchKind (apply.dispatchKind rq) = true) :
    kvModel γk (L ++ [e]) = kvModel γk L := by
  rw [kvModelOn_snoc γk L e (not_revokeSkipped_of_dec hdec (fun h => by rw [h] at ha; cases ha))
      (capEntry_of_nonwrite _ _ hdec (not_writeKind_of_admin ha)),
    kvEntryOn_admin _ _ _ e rq ht hd hdec hidx ha]
  rfl

/-- **An admin entry keeps the table.** -/
theorem kvLeasesOn_snoc_admin (γk : KVNames) (L : List EntryModel)
    (e : EntryModel) (rq : apply.IRRModel) (ht : e.typ = W32 0) (hd : e.data ≠ [])
    (hdec : apply.irrDecode e.data = some rq) (hidx : uint.Z γk.c0 < uint.Z e.index)
    (ha : adminDispatchKind (apply.dispatchKind rq) = true) :
    kvLeases γk (L ++ [e]) = kvLeases γk L := by
  rw [kvLeasesOn_snoc γk L e (not_revokeSkipped_of_dec hdec (fun h => by rw [h] at ha; cases ha))
      (capEntry_of_nonwrite _ _ hdec (not_writeKind_of_admin ha)),
    kvEntryOn_admin _ _ _ e rq ht hd hdec hidx ha]
  rfl

/-- **A request the auth state after `L` refuses keeps the model's state.** -/
theorem kvRaftOfOn_snoc_refused (γk : KVNames) (L : List EntryModel)
    (e : EntryModel) (rq : apply.IRRModel) (ht : e.typ = W32 0) (hd : e.data ≠ [])
    (hdec : apply.irrDecode e.data = some rq) (hna : apply.needAdminPermission rq = false)
    (hk : apply.authKVKind (apply.dispatchKind rq) = true)
    (hr : ¬ kvGrantedL (kvFold γk L).1 (mvcc.leaseItemsOf (mvcc.stateAfter (kvModel γk L))) rq) :
    kvFold γk (L ++ [e]) = kvFold γk L := by
  rw [kvFold_snoc_mask]
  split
  · rfl
  · -- (#89 step 3) a capped request is seen without its data: no step either
    unfold capEntry; split
    · exact kvEntryOn_noData _ _ _ _ rfl
    · exact kvEntryOn_of_refused _ _ _ e rq ht hd hdec hna hk hr

/-- **A request the auth state after `L` refuses keeps the KV log.** -/
theorem kvModelOn_snoc_refused (γk : KVNames) (L : List EntryModel)
    (e : EntryModel) (rq : apply.IRRModel) (ht : e.typ = W32 0) (hd : e.data ≠ [])
    (hdec : apply.irrDecode e.data = some rq) (hna : apply.needAdminPermission rq = false)
    (hk : apply.authKVKind (apply.dispatchKind rq) = true)
    (hr : ¬ kvGrantedL (kvFold γk L).1 (mvcc.leaseItemsOf (mvcc.stateAfter (kvModel γk L))) rq) :
    kvModel γk (L ++ [e]) = kvModel γk L := by
  unfold kvModel; rw [kvRaftOfOn_snoc_refused γk L e rq ht hd hdec hna hk hr]

/-- **A request the auth state after `L` refuses keeps the table.** -/
theorem kvLeasesOn_snoc_refused (γk : KVNames) (L : List EntryModel)
    (e : EntryModel) (rq : apply.IRRModel) (ht : e.typ = W32 0) (hd : e.data ≠ [])
    (hdec : apply.irrDecode e.data = some rq) (hna : apply.needAdminPermission rq = false)
    (hk : apply.authKVKind (apply.dispatchKind rq) = true)
    (hr : ¬ kvGrantedL (kvFold γk L).1 (mvcc.leaseItemsOf (mvcc.stateAfter (kvModel γk L))) rq) :
    kvLeases γk (L ++ [e]) = kvLeases γk L := by
  unfold kvLeases; rw [kvRaftOfOn_snoc_refused γk L e rq ht hd hdec hna hk hr]

end commit

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- The certificates' map `C` in the mode `on` (`certMapOkOff`'s, with the mode-`on` model from the
start's auth state `st₀`). -/
def certMapOk (γk : KVNames) (C : GMap w64 mvcc.Log) (hi : Nat)
    (Lb : List EntryModel) : Prop :=
  ∀ n l, C.lookup n = some l → l.length ≤ hi ∧ n = W64 (l.length : Int) ∧ l.length < 2 ^ 63 ∧
    ∃ A, A <+: Lb ∧ kvModel γk A = l

/-- **The certificates' invariant in the mode `on`** (`kvCertInvOff`'s, over `certMapOk`). -/
def kvCertInv (γ : ServerRaftNames) (γk : KVNames) : IProp GF :=
  inv kvcN iprop(∃ (C : GMap w64 mvcc.Log) (hi : Nat) (Lb : List EntryModel),
    ghostMapAuth γk.cok 1 C ∗ ghostVar γk.hi (1 : Qp).half hi ∗ srvRLogLb γ Lb ∗
    ⌜certMapOk γk C hi Lb ∧ 2 ≤ γk.log0.length⌝)

instance kvCertInvOn_persistent (γ : ServerRaftNames) (γk : KVNames) :
    Persistent (kvCertInv (GF := GF) γ γk) := by
  unfold kvCertInv; infer_instance

/-- **The apply thread's KV ghost state in the mode `on`** at the applied raft log `A` and its auth
state and KV log `s`: `A` committed, `s` its mode-`on` model, the log certified, the longest
certified length (`kvAppliedL`'s). -/
def kvAppliedLOn (γ : ServerRaftNames) (γk : KVNames) (A : List EntryModel)
    (s : OnState) : IProp GF :=
  iprop(srvRLogLb γ A ∗ ghostVar γk.hi (1 : Qp).half s.2.1.length ∗ kvCert γk s.2.1 ∗
    ⌜s = kvFold γk A⌝)

/-- `kvAppliedLOn` of the apply thread's state `x`, its latest auth state `st` and the model's lease
table `lt` (auth-lease S3a), at the chain the log's alarms give (`kvApplied`'s, `kvChainAt`); (the no-mode plan's N3 m3a-ii,
2026-12-06) its compaction revision the committed log's (`crevOf`, as `kvApplied`'s): the snapshot's
image and the store's permit read it there, not from a cluster that never compacts. -/
def kvAppliedOn (γ : ServerRaftNames) (γk : KVNames) (A : List EntryModel)
    (x : apply.ApplyKV) (st : auth.AuthState) (lt : LeaseTable) : IProp GF :=
  iprop(kvAppliedLOn γ γk A (st, x.log, lt) ∗ ⌜x.chain = kvChainAt γk A ∧ x.crev = crevOf γk A⌝)

/-- The namespace of the server's tie of the auth store's history to the log (H5). -/
def authTieN : Namespace := nroot .@ "auth_tie"

/-- **The auth store's history tied to the log** (H5, 2026-10-29; persistent): in the mode
`on γa`, the store's invariant (`auth.authInv`, which keeps its history below the cap,
`auth.authOwn_capped`), and an invariant holding the cap's authority (`auth.capAuth`) at the
history some committed log `A` records (the boot state, then `admStates` from `st₀`): the store's
history is always a prefix of a history of the committed log, and the apply thread raises the cap
by the entry it applies (`authHistTie_raise`). `True` in the other modes. -/
def authHistTie (E : apply.AEnv GF) (γr : ReadNames) : IProp GF :=
  match E.authMode with
  | .on γa => iprop((∃ (stl : Loc) (R : IProp GF), auth.authInv stl R (.on γa)) ∗
      inv authTieN iprop(∃ A : List EntryModel, srvRLogLb γr.raft A ∗
        auth.capAuth γa (auth.bootState :: admStates γr.kv A)))
  | _ => iprop(True)

instance authHistTie_persistent (E : apply.AEnv GF) (γr : ReadNames) :
    Persistent (authHistTie (GF := GF) E γr) := by
  unfold authHistTie; split <;> infer_instance

/-- **The log `l` is the mode-`on` model, from `st₀`, of a committed raft log** (persistent; strict
M1, 2026-11-06: `kvNxOff`'s; `KVStoreApi.lean`'s `kvNx γr` at `st₀ = srvAuthSt0`, by `rfl`). (#92 watchdist
G1, 2026-12-10) With `kvNx`'s `NoDupKeysPerRev` clause. -/
def kvNxOn (γ : ServerRaftNames) (γk : KVNames) (l : mvcc.Log) : IProp GF :=
  iprop(∃ A : List EntryModel, srvRLogLb γ A ∗ ⌜kvModel γk A = l ∧ mvcc.LogPutsLe etcdKeyMax l ∧
    txn.NoDupKeysPerRev l⌝)

instance kvNxOn_persistent (γ : ServerRaftNames) (γk : KVNames)
    (l : mvcc.Log) : Persistent (kvNxOn (GF := GF) γ γk l) := by
  unfold kvNxOn; infer_instance

/-- **The apply thread's KV invariants in the mode `on`** (`srvKVInvsOff`'s); (H5) with the auth
store's history's tie to the log (`authHistTie`). (Strict M1, 2026-11-06, as
`srvKVInvsOff`: the tie `E.γ.cok = γr.kv.cok` and mvcc's permit invariant `crevPermIs` gone, the store
invariant `kvStoreInvG` at the chain's witness and permit, boxed, with `envWitOk`, in their place; the
witness tied to the mode's model, `kvNxOn`, as `srvKVInvsOff`' to `kvNxOff`. Merge of `lean`,
2026-11-06: #7-on's `E.cmp = false` dropped, the API's image covering a compacting store; restored
by R6, 2026-11-07, as `γr.kv.cmp = false`; dropped again by the `cmp` removal's Stage B, 2026-12-06:
auth composes with compaction, the on-mode image certificate at `crevOf γr.kv A`, the apply thread's
compaction revision tied to it, the no-mode plan's 3a-ii.) (Auth-lease S3a, Draft rev 5 §3: the model's lease mode the
environment's, `γr.kv.lm = E.lm`, and the raft prefix empty, `γr.raft.pre = []`, so the model's table and
`srvRest`'s agree, `appliedTableM_eq_model`. From the lease-grant merge, 2026-11-03, until S3a's §6 also
`γr.kv.lg = false`, a cluster that grants no lease: dropped once the apply thread's grant and revocation arms
were proved.) (Auth-lease S4 item 7b F4, last conjunct) The lessor-window tie, as `srvKVInvsOff`'. (The `cmp`
removal's Stage B, 2026-12-06, coordinator-E's OK #84 7453827298) The KV names' retention the environment's,
`γr.kv.cret = E.cret`, as `srvKVInvsOff`': what the compactor with auth on moves its permit by (`CompactEnv`). (D11 (β′), ledger amendment 2, 2026-12-12)
The legacy admin gate requires the KV names to permit admin entries (I-L). -/
def srvKVInvs (E : apply.AEnv GF) (γr : ReadNames) : IProp GF :=
  iprop(kvInv γr.raft γr.kv ∗ kvCertInv γr.raft γr.kv ∗ srvRaftLogInv γr.raft ∗
    authHistTie E γr ∗ □ srvApi.kvStoreInvG E.kv E.γ E.Nx E.Cp E.γs ∗
    ⌜envWitOk E ∧ E.Cp = kvCpAt γr⌝ ∗
    ⌜E.Nx = kvNxOn γr.raft γr.kv⌝ ∗
    ⌜γr.kv.lm = E.lm ∧ γr.raft.pre = [] ∧ γr.kv.cret = E.cret⌝ ∗
    srvApi.winTieRes E (clusterNoSnap γr.raft.raft.cl → E.lg = false) ∗
    ⌜E.adminGate → γr.kv.au = true⌝)

instance srvKVInvsOn_persistent (E : apply.AEnv GF) (γr : ReadNames) :
    Persistent (srvKVInvs (GF := GF) E γr) := by
  unfold srvKVInvs; infer_instance

end defs

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **The apply thread certifies the mode-`on` model's log after the next committed entry**
(`kv_cert_step`'s counterpart). -/
theorem kv_cert_step_on (γ : ServerRaftNames) (γk : KVNames) (E : CoPset)
    (hE : ↑kvcN ⊆ E) (A : List EntryModel) (m : EntryModel) (s s' : OnState)
    (hs' : s' = kvFold γk (A ++ [m]))
    (hg : s'.2.1 = s.2.1 ∨ ∃ cs, s'.2.1 = s.2.1 ++ [cs]) (hlen : s'.2.1.length < 2 ^ 63) :
    ⊢ kvCertInv (GF := GF) γ γk -∗ kvAppliedLOn γ γk A s -∗ srvRLogLb γ (A ++ [m]) ={E}=∗
      kvAppliedLOn γ γk (A ++ [m]) s' := by
  iintro #Hinv Ha #Hlb
  iunfold kvAppliedLOn at Ha
  icases Ha with ⟨#HA, Hhi, #Hc, %Hl⟩
  have hm' : kvModel γk (A ++ [m]) = s'.2.1 := by unfold kvModel; rw [hs']
  rcases hg with hg | ⟨cs, hg⟩
  · imodintro
    iunfold kvAppliedLOn
    rw [hg]
    iframe Hlb Hhi Hc
    ipureintro; exact hs'
  · iunfold kvCertInv at Hinv
    iinv Hinv with >Hi Hclose
    icases Hi with ⟨%C, %hi, %Lb, HC, Hhi', #HLb, %Hok⟩
    ihave %Hhe := ghostVar_agree γk.hi _ _ _ _ $$ Hhi Hhi'
    rw [hg] at hlen hm'
    have hfresh : C.lookup (W64 ((s.2.1 ++ [cs]).length : Int)) = none := by
      cases h : C.lookup (W64 ((s.2.1 ++ [cs]).length : Int)) with
      | none => rfl
      | some l'' =>
        obtain ⟨h1, h2, h3, -⟩ := Hok.1 _ _ h
        have := w64_len_inj _ _ hlen h3 h2
        simp only [List.length_append, List.length_singleton] at this
        omega
    imod ghost_map_insert_persist _ (s.2.1 ++ [cs]) hfresh $$ HC with ⟨HC, #He⟩
    imod ghostVar_update_halves (s.2.1 ++ [cs]).length γk.hi _ _ $$ Hhi Hhi' with ⟨Hhi, Hhi'⟩
    ihave %Hcmp := srvRLogLb_prefix γ (A ++ [m]) Lb $$ [Hlb HLb]
    · iframe Hlb HLb
    have hold : ∀ n l2, C.lookup n = some l2 → l2.length ≤ (s.2.1 ++ [cs]).length := by
      intro n l2 hn
      have := (Hok.1 n l2 hn).1
      simp only [List.length_append, List.length_singleton]
      omega
    imod Hclose $$ [HC Hhi'] with -
    · inext
      rcases Hcmp with h | h
      · iexists C.insert (W64 ((s.2.1 ++ [cs]).length : Int)) (s.2.1 ++ [cs]), (s.2.1 ++ [cs]).length, Lb
        iframe HC Hhi' HLb
        ipureintro
        refine ⟨?_, Hok.2⟩
        intro n l2 hn
        rw [GMap.lookup_insert_Some] at hn
        rcases hn with ⟨rfl, rfl⟩ | ⟨-, hn⟩
        · exact ⟨Nat.le_refl _, rfl, hlen, A ++ [m], h, hm'⟩
        · obtain ⟨-, h2, h3, A', h4, h5⟩ := Hok.1 n l2 hn
          exact ⟨hold n l2 hn, h2, h3, A', h4, h5⟩
      · iexists C.insert (W64 ((s.2.1 ++ [cs]).length : Int)) (s.2.1 ++ [cs]), (s.2.1 ++ [cs]).length,
          A ++ [m]
        iframe HC Hhi' Hlb
        ipureintro
        refine ⟨?_, Hok.2⟩
        intro n l2 hn
        rw [GMap.lookup_insert_Some] at hn
        rcases hn with ⟨rfl, rfl⟩ | ⟨-, hn⟩
        · exact ⟨Nat.le_refl _, rfl, hlen, A ++ [m], List.prefix_refl _, hm'⟩
        · obtain ⟨-, h2, h3, A', h4, h5⟩ := Hok.1 n l2 hn
          exact ⟨hold n l2 hn, h2, h3, A', h4.trans h, h5⟩
    imodintro
    iunfold kvAppliedLOn
    rw [hg]
    iframe Hlb Hhi
    isplitr
    · iunfold kvCert; iright; iexact He
    ipureintro; exact hs'

/-- **The apply thread's step on the next committed entry `m`, in the mode `on`**
(`kv_applied_step`'s counterpart): `m` admitted (`plainEntryOn`) and determinate at the apply
thread's state (`entryDetOn`), the chain the start's (auth on), and the state after `m` the
model's (`kvEntryOn`), certified. -/
theorem kv_applied_step_on (E : apply.AEnv GF) (γr : ReadNames)
    (A : List EntryModel) (m : EntryModel) (x : apply.ApplyKV) (st : auth.AuthState)
    (lt : LeaseTable)
    (hlen : (kvEntryOn γr.kv.c0 x.chain (st, x.log, lt) m).2.1.length < 2 ^ 63) :
    ⊢ srvKVInvs (GF := GF) E γr -∗ kvAppliedOn γr.raft γr.kv A x st lt -∗
      srvRLogLb γr.raft (A ++ [m]) ={⊤}=∗
      ⌜plainEntryOn γr.kv.lm m ∧ entryDetOn γr.kv.c0 (st, x.log, lt) m ∧ x.chain = kvChainAt γr.kv A ∧
        γr.kv.ch0 = apply.alarmChain true false false ∧ x.crev = crevOf γr.kv A⌝ ∗
      kvAppliedLOn γr.raft γr.kv (A ++ [m])
        (kvEntryOn γr.kv.c0 x.chain (st, x.log, lt) (maskEntry γr.kv.c0 (kvClaim γr.kv A) m)) := by
  iintro #Hinvs Ha #Hlb
  iunfold srvKVInvs at Hinvs
  icases Hinvs with ⟨#HkI, #HcI, #HrI, -⟩
  iunfold kvAppliedOn at Ha
  icases Ha with ⟨Ha, %Hchc⟩
  obtain ⟨Hch, Hcr⟩ := Hchc
  imod kv_log_plain_on γr.raft γr.kv (A ++ [m]) $$ HkI HrI Hlb with %Hpc
  obtain ⟨Hpl, Hdet, Hch0⟩ := Hpc
  ihave %Hl : iprop(⌜(st, x.log, lt) = kvFold γr.kv A⌝) $$ [Ha]
  · iunfold kvAppliedLOn at Ha; icases Ha with ⟨-, -, -, %h⟩; ipureintro; exact h
  -- (lease timing S5 stage B, ledger 2026-12-07) the fold's step: the entry masked at the applied log's claim
  have hs' : kvEntryOn γr.kv.c0 x.chain (st, x.log, lt) (maskEntry γr.kv.c0 (kvClaim γr.kv A) m) = kvFold γr.kv (A ++ [m]) := by
    -- (#89 step 3 P3) the chain after `A` is the start chain over the entry as the fold sees it
    rw [Hch, kvChainAt_alarmChain _ _ Hch0, kvEntryOn_maskEntry, kvEntryOn_alarmChain, kvFold_snoc_mask γr.kv A m,
      ← Hl, ← Hch0]
  have hlenM : (kvEntryOn γr.kv.c0 x.chain (st, x.log, lt) (maskEntry γr.kv.c0 (kvClaim γr.kv A) m)).2.1.length < 2 ^ 63 := by
    rw [kvEntryOn_maskEntry]
    split
    · have h2 : (st, x.log, lt).2.1.length ≤ (kvEntryOn γr.kv.c0 x.chain (st, x.log, lt) m).2.1.length := by
        rcases kvEntryOn_grow γr.kv.c0 x.chain (st, x.log, lt) m with h | ⟨cs, h⟩ <;> rw [h] <;> simp
      omega
    · exact hlen
  have hd : entryDetOn γr.kv.c0 (st, x.log, lt) m := by
    have h := Hdet A.length m (by simp)
    rw [List.take_left' rfl] at h
    refine (entryDetOn_congr ?_).2 h
    rw [Hl]; unfold kvFold; exact kvRaftOfOn_kvMask_fst _ _ _ _ _ rfl
  imod kv_cert_step_on γr.raft γr.kv ⊤ (fun _ _ => CoPset.mem_full) A m (st, x.log, lt) _ hs'
    (kvEntryOn_grow γr.kv.c0 x.chain (st, x.log, lt) _) hlenM $$ HcI Ha Hlb with Ha
  imodintro
  iframe Ha
  ipureintro
  exact ⟨Hpl m (by simp), hd, Hch, Hch0, Hcr⟩

/-- `kv_applied_step_on` at an entry the fold does not mask (no claimed revocation a later claim superseded:
a conf change, a request of another kind, a revocation the latest claim admits): the entry's own step. -/
theorem kv_applied_step_on_ns (E : apply.AEnv GF) (γr : ReadNames)
    (A : List EntryModel) (m : EntryModel) (x : apply.ApplyKV) (st : auth.AuthState)
    (lt : LeaseTable)
    (hlen : (kvEntryOn γr.kv.c0 x.chain (st, x.log, lt) m).2.1.length < 2 ^ 63)
    (hns : ¬ revokeSkipped γr.kv.c0 (kvClaim γr.kv A) m) :
    ⊢ srvKVInvs (GF := GF) E γr -∗ kvAppliedOn γr.raft γr.kv A x st lt -∗
      srvRLogLb γr.raft (A ++ [m]) ={⊤}=∗
      ⌜plainEntryOn γr.kv.lm m ∧ entryDetOn γr.kv.c0 (st, x.log, lt) m ∧ x.chain = kvChainAt γr.kv A ∧
        γr.kv.ch0 = apply.alarmChain true false false ∧ x.crev = crevOf γr.kv A⌝ ∗
      kvAppliedLOn γr.raft γr.kv (A ++ [m]) (kvEntryOn γr.kv.c0 x.chain (st, x.log, lt) m) := by
  iintro #Hinvs Ha #Hlb
  imod kv_applied_step_on E γr A m x st lt hlen $$ Hinvs Ha Hlb with ⟨%Hp, Ha⟩
  irevert Ha
  rw [maskEntry_of_not hns]
  iintro Ha
  imodintro
  iframe Ha
  ipureintro; exact Hp

/-- **The apply thread's outcome is the model's** (`kv_applied_step_on` with the auth applier's
outcome, E2s): any outcome `o` the apply thread reaches on `m` (`outcomeOn`) is the next state of
`kvAppliedLOn`. -/
theorem kv_applied_out_on (E : apply.AEnv GF) (γr : ReadNames)
    (A : List EntryModel) (m : EntryModel) (x : apply.ApplyKV) (st : auth.AuthState)
    (lt : LeaseTable) (o : OnState)
    (hlen : (kvEntryOn γr.kv.c0 x.chain (st, x.log, lt) m).2.1.length < 2 ^ 63)
    (hout : entryDetOn γr.kv.c0 (st, x.log, lt) m →
      outcomeOn γr.kv.c0 x.chain (st, x.log, lt) m o)
    (hns : ¬ revokeSkipped γr.kv.c0 (kvClaim γr.kv A) m) :
    ⊢ srvKVInvs (GF := GF) E γr -∗ kvAppliedOn γr.raft γr.kv A x st lt -∗
      srvRLogLb γr.raft (A ++ [m]) ={⊤}=∗
      ⌜plainEntryOn γr.kv.lm m ∧ x.chain = kvChainAt γr.kv A⌝ ∗
      kvAppliedLOn γr.raft γr.kv (A ++ [m]) o := by
  iintro #Hinvs Ha #Hlb
  imod kv_applied_step_on_ns E γr A m x st lt hlen hns $$ Hinvs Ha Hlb with ⟨%Hp, Ha⟩
  obtain ⟨Hpl, hd, hch, -, -⟩ := Hp
  have ho := hout hd
  rw [outcomeOn_eq γr.kv.c0 x.chain (st, x.log, lt) o m hd ho]
  imodintro
  iframe Ha
  ipureintro
  exact ⟨Hpl, hch⟩

/-- **A committed raft prefix's model has short keys** (R8, 2026-11-07: what the store's witness's
producers prove its key bound with): the KV invariant keeps its work log's entries short
(`kvWorkOff`'s `logPutsOk`, from the start log's). -/
theorem kvInv_keysA (γr : ReadNames) (A : List EntryModel) :
    ⊢ kvInvOff (GF := GF) γr.raft γr.kv -∗ srvRaftLogInv γr.raft -∗ srvRLogLb γr.raft A ={⊤}=∗
      ⌜mvcc.LogPutsLe etcdKeyMax (kvModel γr.kv A)⌝ := by
  iintro #HkI #HrI #HA
  iunfold kvInvOff at HkI
  icases HkI with ⟨#HkI, #HkISh, -⟩
  have HkvM := kvMainN_sub
  iinv HkI with >Hi Hclose
  icases Hi with ⟨%Lf, HLf, Hσ', %Hok', #Hw, HG⟩
  ihave #Hw2 := Hw
  iunfold kvWorkOff at Hw2
  icases Hw2 with ⟨%Hws, -⟩
  imod srvRLog_lb γr.raft (⊤ \ ↑kvMainN) srvRaftN_kvMainN
    Lf A $$ HrI HLf HA with ⟨HLf, %Hp⟩
  ihave %HAi := srvRLogLb_idx γr.raft A $$ HA
  imod Hclose $$ [HLf Hσ' HG] with -
  · inext; iexists Lf; iframe HLf Hσ' Hw HG; ipureintro; exact Hok'
  imodintro
  ipureintro
  obtain ⟨A', hA'L, hA'⟩ := srv_eqv_prefix γr.raft A Lf HAi Hp.1 Hp.2.1 Hp.2.2
  rw [(kvModel_eqv γr.raft γr.kv A A' hA' Hok'.2.2.1).1]
  rw [kvModel_offM _ A' (fun m hm => Hok'.1 m (hA'L.subset hm))]
  exact kvRaftOf_keys _ _ _ _ (kvMask_forall (fun m hm => Hws.2.2.1 m (hA'L.subset hm))
    (fun _ _ _ hd => absurd rfl hd)) Hws.2.2.2.1

/-- `kvInv_keysA` in the mode `on`, at the start's auth state `st₀`. -/
theorem kvInvOn_keysA (γr : ReadNames) (A : List EntryModel) :
    ⊢ kvInv (GF := GF) γr.raft γr.kv -∗ srvRaftLogInv γr.raft -∗ srvRLogLb γr.raft A ={⊤}=∗
      ⌜mvcc.LogPutsLe etcdKeyMax (kvModel γr.kv A) ∧
        txn.NoDupKeysPerRev (kvModel γr.kv A)⌝ := by
  iintro #HkI #HrI #HA
  iunfold kvInv at HkI
  icases HkI with ⟨#HkI, -⟩
  have HkvM := kvMainN_sub
  iinv HkI with >Hi Hclose
  icases Hi with ⟨%Lf, HLf, Hσ', Hh, %Hok', #Hw, HG⟩
  ihave #Hw2 := Hw
  iunfold kvWork at Hw2
  icases Hw2 with ⟨%Hws, -⟩
  imod srvRLog_lb γr.raft (⊤ \ ↑kvMainN) srvRaftN_kvMainN
    Lf A $$ HrI HLf HA with ⟨HLf, %Hp⟩
  ihave %HAi := srvRLogLb_idx γr.raft A $$ HA
  imod Hclose $$ [HLf Hσ' Hh HG] with -
  · inext; iexists Lf; iframe HLf Hσ' Hh Hw HG; ipureintro; exact Hok'
  imodintro
  ipureintro
  obtain ⟨A', hA'L, hA'⟩ := srv_eqv_prefix γr.raft A Lf HAi Hp.1 Hp.2.1 Hp.2.2
  rw [(kvModel_eqv γr.raft γr.kv A A' hA' Hok'.2.2.2.1).1]
  unfold kvModel kvFold
  exact ⟨kvRaftOfOn_keys _ _ _ _ (kvMask_forall (fun m hm => Hws.2.2.1 m (hA'L.subset hm))
      (fun _ _ _ hd => absurd rfl hd)) Hws.2.2.2.1.1,
    kvRaftOfOn_noDup _ _ _ _ (kvMask_forall
      (fun m hm => entryTxnNodup_of γr.kv.lm m (Hws.1 m (hA'L.subset hm)) (Hws.2.2.1 m (hA'L.subset hm)))
      (fun _ _ _ hd => absurd rfl hd)) Hws.2.2.2.1.2⟩

end lemmas

end EtcdGrove
end Perennial
