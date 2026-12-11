/- Lean-first (no Rocq counterpart).

**B1 over the real image: K1's key-value state and apply** (obligation row B1, milestone 2; kveq, 2026-12-11,
`notes/crash-dev/kveq.md` option (A), approved by the coordinator). K1's `KV` is **log-derived and compaction-free**:
the part of the server's KV fold (`kvFold`, `InvRequest.lean`: `kvRaftOfOn` over the claim-masked log) that the apply
of the next entry reads and changes, which is also what a backend's buckets determine once compaction is forgotten:

- the auth state (`kvAuth`; I-B's auth buckets);
- the **current** key-value state and revision of the mvcc log (`stateAfter`, the log's length), not its history:
  the fold's step on the log reads only these (`backendLog`: `stateAfter log`, `log.length`, the table's lease ids),
  which a compacted Key bucket keeps (`kvstore_compaction.go:56-90` deletes only revisions superseded at the
  compaction revision);
- the **live lease ids** (the lease bucket's keys), not the table's order nor its TTLs: the step reads only membership
  (`leaseMissingIn`, `PathsLeaseOk`, `backendTable`); the TTLs a backend stores are `max (ttl, minLeaseTTL)`
  (`lessor.go:301-302`), a member's configuration, so they are not part of `KV` (E's ruling on `minLeaseTTL`, #92,
  pending: see `PendingE.minLeaseTTL`);
- the **compaction revision** (`crevOf`; the meta bucket's scheduled/finished revisions), which apply reads
  (`notes/crash-dev/kveq.md`, counterexample 1);
- the lease-primary claim (`kvClaim`; the meta bucket's claim key).

≈ is the equality of `KVImg` (`Skel.Model.Params.ofProj`, rows B2, B3, B5, B6; K1's datum `KVD` also carries the pre-`Create` flag, B8); B4 is `kvImg_sessions_zero`. The step on `KVImg` is the
fold's step on any state projecting to it, which is well defined by `kvOpOn_proj` (the fold's step factors through the
projection); `img_kvImg` says K1's image of a log is the projection of the fold's.

**Inherited assumptions of the fold** (not new; the existing server proof's): the chain `ch` is fixed (no alarm
changes it), and the fold's txn step does not model a `Range` at an explicit revision (the verified proposers send
plain requests). With those, the fold is the server's apply (`dbImageOn`'s certificate).

Defs tier: definitions and pure lemmas. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVLemmas
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Model.EqKV

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

/-! ## E's pending rulings, tracked (not laws; nothing here assumes them) -/

/-- **E's pending rulings (#92) that bear on B1's realization**, named so that the K2 lemma that needs one takes it
as a hypothesis and the trust report shows it. Neither is assumed by the definitions or lemmas of this module. -/
structure PendingE where
  /-- **Compact(0)** (`issues/etcd-restore-scheduled-compact-zero.md`): either the fork takes `fix.patch` or the
  cluster's committed log has no `Compaction` at revision 0. Needed by the restart's realization (a restarted backend
  abstracts to the `crev` the fold has); not by `KVImg`'s definitions. -/
  compactZero : Prop
  /-- **`minLeaseTTL`** (`lessor.go:301-302`): uniform across members and generations, or the lease rows of the
  realization read lease ids only (as `KVImg` does). Needed only if a realization reads the stored TTLs. -/
  minLeaseTTL : Prop

/-! ## The state and its projection -/

/-- **K1's key-value state** (I-B, I-L; design §2 "Img" (a) with ≈ the equality): see the module docstring. -/
structure KVImg where
  au : auth.AuthState
  st : List EtcdKv
  rev : Nat
  live : w64 → Prop
  crev : Int
  claim : w64

/-- **The part of the fold's state the step reads** (the auth state, the mvcc log's current state and length, the
lease table's ids as a set). -/
structure OnProj where
  au : auth.AuthState
  st : List EtcdKv
  rev : Nat
  live : w64 → Prop

/-- The projection of a fold state. -/
def onProj (s : OnState) : OnProj := ⟨s.1, mvcc.stateAfter s.2.1, s.2.1.length, fun i => i ∈ s.2.2.ids⟩

/-- `KVImg`'s fold part. -/
def KVImg.on (kv : KVImg) : OnProj := ⟨kv.au, kv.st, kv.rev, kv.live⟩

/-- **The image of a fold state** with its compaction revision and claim. -/
def kvImgOf (s : OnState) (crev : Int) (claim : w64) : KVImg :=
  ⟨s.1, mvcc.stateAfter s.2.1, s.2.1.length, fun i => i ∈ s.2.2.ids, crev, claim⟩

theorem kvImgOf_on (s : OnState) (crev : Int) (claim : w64) : (kvImgOf s crev claim).on = onProj s := rfl

/-! ## The fold's step factors through the projection -/

section factor
variable [GooseExts]

section pathLease
variable (s0 : List EtcdKv) {L L' : List w64} (h : ∀ x, x ∈ L ↔ x ∈ L')
include h

mutual
theorem pathLeaseOk_congr : ∀ op : TxnOp, txn.PathLeaseOk s0 L op ↔ txn.PathLeaseOk s0 L' op
  | .put _ _ l => by simp only [txn.PathLeaseOk, h]
  | .putIgnVal _ (some l) => by simp only [txn.PathLeaseOk, h]
  | .putIgnVal _ none => by simp only [txn.PathLeaseOk]
  | .putKeep _ _ => by simp only [txn.PathLeaseOk]
  | .txn cs ts es => by
    simp only [txn.PathLeaseOk]
    split
    · exact pathsLeaseOk_congr ts
    · exact pathsLeaseOk_congr es
  | .get _ => by simp only [txn.PathLeaseOk]
  | .delete _ => by simp only [txn.PathLeaseOk]

theorem pathsLeaseOk_congr : ∀ ops : List TxnOp, txn.PathsLeaseOk s0 L ops ↔ txn.PathsLeaseOk s0 L' ops
  | [] => by simp only [txn.PathsLeaseOk]
  | op :: ops => by
    simp only [txn.PathsLeaseOk]
    exact and_congr (pathLeaseOk_congr op) (pathsLeaseOk_congr ops)
end

end pathLease

/-- Two mvcc logs with the same current state and length. -/
def logEqv (L L' : mvcc.Log) : Prop := mvcc.stateAfter L = mvcc.stateAfter L' ∧ L.length = L'.length

/-- Two lease tables with the same ids. -/
def ltEqv (lt lt' : LeaseTable) : Prop := ∀ i, i ∈ lt.ids ↔ i ∈ lt'.ids

theorem logEqv_snoc {L L' : mvcc.Log} (h : logEqv L L') (cs : List mvcc.Change) :
    logEqv (L ++ [cs]) (L' ++ [cs]) := by
  refine ⟨?_, by simp [h.2]⟩
  rw [mvcc.stateAfter_append, mvcc.stateAfter_append, h.1, h.2]

theorem logEqv_commitLog {L L' : mvcc.Log} (h : logEqv L L') (cs : List mvcc.Change) :
    logEqv (mvcc.commitLog L cs) (mvcc.commitLog L' cs) := by
  unfold mvcc.commitLog
  split
  · exact h
  · exact logEqv_snoc h cs

theorem backendLog_eqv {lt lt' : LeaseTable} (hl : ltEqv lt lt') (rq : apply.IRRModel) {L L' : mvcc.Log}
    (h : logEqv L L') : logEqv (backendLog lt rq L) (backendLog lt' rq L') := by
  obtain ⟨hs, hn⟩ := h
  have hm : ∀ l, leaseMissingIn lt l ↔ leaseMissingIn lt' l := fun l => by
    unfold leaseMissingIn; rw [hl l]
  unfold backendLog
  split
  · -- put
    split
    · rename_i op _
      by_cases h1 : leaseMissingIn lt op.leaseID
      · rw [ite_eq_left h1, ite_eq_left ((hm _).1 h1)]; exact ⟨hs, hn⟩
      · rw [ite_eq_right h1, ite_eq_right (fun h => h1 ((hm _).2 h)), hs]
        split
        · exact ⟨hs, hn⟩
        · exact logEqv_snoc ⟨hs, hn⟩ _
    · exact ⟨hs, hn⟩
  · -- deleteRange
    split
    · rw [hs]; exact logEqv_commitLog ⟨hs, hn⟩ _
    · exact ⟨hs, hn⟩
  · -- txn
    split
    · rename_i t _
      have hc : (txn.PathsIgnOk (mvcc.stateAfter L) (t.branch (txn.txnOk (mvcc.stateAfter L) t)) ∧
            txn.PathsLeaseOk (mvcc.stateAfter L) lt.ids (t.branch (txn.txnOk (mvcc.stateAfter L) t))) ↔
          (txn.PathsIgnOk (mvcc.stateAfter L') (t.branch (txn.txnOk (mvcc.stateAfter L') t)) ∧
            txn.PathsLeaseOk (mvcc.stateAfter L') lt'.ids (t.branch (txn.txnOk (mvcc.stateAfter L') t))) := by
        rw [hs]; exact and_congr Iff.rfl (pathsLeaseOk_congr _ hl _)
      by_cases h1 : txn.PathsIgnOk (mvcc.stateAfter L) (t.branch (txn.txnOk (mvcc.stateAfter L) t)) ∧
            txn.PathsLeaseOk (mvcc.stateAfter L) lt.ids (t.branch (txn.txnOk (mvcc.stateAfter L) t))
      · rw [ite_eq_left h1, ite_eq_left (hc.1 h1), hs, hn]; exact logEqv_commitLog ⟨hs, hn⟩ _
      · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (hc.2 h))]; exact ⟨hs, hn⟩
    · exact ⟨hs, hn⟩
  · -- leaseRevoke
    split
    · rename_i id _
      by_cases h1 : id ∈ lt.ids
      · rw [ite_eq_left h1, ite_eq_left ((hl id).1 h1), hs]; exact logEqv_commitLog ⟨hs, hn⟩ _
      · rw [ite_eq_right h1, ite_eq_right (fun h => h1 ((hl id).2 h))]; exact ⟨hs, hn⟩
    · exact ⟨hs, hn⟩
  · exact ⟨hs, hn⟩

theorem backendTable_eqv {lt lt' : LeaseTable} (hl : ltEqv lt lt') (rq : apply.IRRModel) :
    ltEqv (backendTable rq lt) (backendTable rq lt') := by
  unfold backendTable
  split
  · split
    · rename_i g _
      have hc : leaseGrantOk lt g.id g.ttl ↔ leaseGrantOk lt' g.id g.ttl := by
        unfold leaseGrantOk; rw [hl g.id]
      by_cases h1 : leaseGrantOk lt g.id g.ttl
      · rw [ite_eq_left h1, ite_eq_left (hc.1 h1)]
        intro i; simp only [LeaseTable.ids, List.map_append, List.mem_append] at hl ⊢
        exact or_congr (hl i) Iff.rfl
      · rw [ite_eq_right h1, ite_eq_right (fun h => h1 (hc.2 h))]; exact hl
    · exact hl
  · split
    · rename_i id _
      by_cases h1 : id ∈ lt.ids
      · rw [ite_eq_left h1, ite_eq_left ((hl id).1 h1)]
        intro i
        have := hl i
        simp only [LeaseTable.ids, List.mem_map, List.mem_filter] at this ⊢
        constructor
        · rintro ⟨p, ⟨hp, hne⟩, rfl⟩
          obtain ⟨q, hq, hqe⟩ := this.1 ⟨p, hp, rfl⟩
          exact ⟨q, ⟨hq, by rw [hqe]; exact hne⟩, hqe⟩
        · rintro ⟨p, ⟨hp, hne⟩, rfl⟩
          obtain ⟨q, hq, hqe⟩ := this.2 ⟨p, hp, rfl⟩
          exact ⟨q, ⟨hq, by rw [hqe]; exact hne⟩, hqe⟩
      · rw [ite_eq_right h1, ite_eq_right (fun h => h1 ((hl id).2 h))]; exact hl
    · exact hl
  · exact hl

theorem chainLog_eqv : ∀ (c : apply.Chain) (rq : apply.IRRModel) {lt lt' : LeaseTable} (_ : ltEqv lt lt')
    {L L' : mvcc.Log} (_ : logEqv L L'), logEqv (chainLog c rq lt L) (chainLog c rq lt' L')
  | .backend, rq, _, _, hl, _, _, h => backendLog_eqv hl rq h
  | .corrupt c, rq, _, _, hl, _, _, h => by
    unfold chainLog; split
    · exact h
    · exact chainLog_eqv c rq hl h
  | .capped c, rq, _, _, hl, _, _, h => by
    unfold chainLog; split
    · exact h
    · exact chainLog_eqv c rq hl h
  | .auth _ c, rq, _, _, hl, _, _, h => chainLog_eqv c rq hl h
  | .quota c, rq, _, _, hl, _, _, h => chainLog_eqv c rq hl h

theorem chainTable_eqv : ∀ (c : apply.Chain) (rq : apply.IRRModel) {lt lt' : LeaseTable} (_ : ltEqv lt lt'),
    ltEqv (chainTable c rq lt) (chainTable c rq lt')
  | .backend, rq, _, _, hl => backendTable_eqv hl rq
  | .corrupt c, rq, _, _, hl => by
    unfold chainTable; split
    · exact hl
    · exact chainTable_eqv c rq hl
  | .capped c, rq, _, _, hl => by
    unfold chainTable; split
    · exact hl
    · exact chainTable_eqv c rq hl
  | .auth _ c, rq, _, _, hl => chainTable_eqv c rq hl
  | .quota c, rq, _, _, hl => chainTable_eqv c rq hl

theorem kvEntry_eqv (c₀ : w64) (ch : apply.Chain) {lt lt' : LeaseTable} (hl : ltEqv lt lt') {L L' : mvcc.Log}
    (h : logEqv L L') (m : EntryModel) : logEqv (kvEntry c₀ ch lt L m) (kvEntry c₀ ch lt' L' m) := by
  unfold kvEntry dispatchLog
  split
  · split
    · exact h
    · split
      · split
        · exact h
        · split
          · exact chainLog_eqv _ _ hl h
          · exact h
      · exact h
  · exact h

theorem kvTable_eqv (c₀ : w64) (ch : apply.Chain) {lt lt' : LeaseTable} (hl : ltEqv lt lt') (m : EntryModel) :
    ltEqv (kvTable c₀ ch lt m) (kvTable c₀ ch lt' m) := by
  unfold kvTable dispatchTable
  split
  · split
    · exact hl
    · split
      · split
        · exact hl
        · exact chainTable_eqv _ _ hl
      · exact hl
  · exact hl

theorem onProj_eq_iff {s s' : OnState} :
    onProj s = onProj s' ↔ s.1 = s'.1 ∧ logEqv s.2.1 s'.2.1 ∧ ltEqv s.2.2 s'.2.2 := by
  constructor
  · intro h
    simp only [onProj, OnProj.mk.injEq] at h
    obtain ⟨h1, h2, h3, h4⟩ := h
    exact ⟨h1, ⟨h2, h3⟩, fun i => by rw [congrFun h4 i]⟩
  · rintro ⟨h1, ⟨h2, h3⟩, h4⟩
    simp only [onProj, OnProj.mk.injEq]
    exact ⟨h1, h2, h3, funext fun i => propext (h4 i)⟩

/-- **The fold's step factors through the projection** (B1's content; the apply reads the current state, the
revision, the lease ids and auth, not the history: `backendLog`, `kvEntryOn`). -/
theorem kvEntryOn_proj (c₀ : w64) (ch : apply.Chain) {s s' : OnState} (h : onProj s = onProj s')
    (m : EntryModel) : onProj (kvEntryOn c₀ ch s m) = onProj (kvEntryOn c₀ ch s' m) := by
  obtain ⟨ha, hL, hT⟩ := onProj_eq_iff.1 h
  have hst : mvcc.stateAfter s.2.1 = mvcc.stateAfter s'.2.1 := hL.1
  have hlast : onProj ((s.1, kvEntry c₀ ch s.2.2 s.2.1 m, kvTable c₀ ch s.2.2 m) : OnState) =
      onProj ((s'.1, kvEntry c₀ ch s'.2.2 s'.2.1 m, kvTable c₀ ch s'.2.2 m) : OnState) :=
    onProj_eq_iff.2 ⟨ha, kvEntry_eqv c₀ ch hT hL m, kvTable_eqv c₀ ch hT m⟩
  unfold kvEntryOn
  split
  · split
    · rename_i rq _
      rw [ha, hst]
      split
      · exact h
      · split
        · exact onProj_eq_iff.2 ⟨rfl, hL, hT⟩
        · split
          · exact h
          · exact onProj_eq_iff.2 ⟨rfl, kvEntry_eqv c₀ ch hT hL m, kvTable_eqv c₀ ch hT m⟩
    · exact h
  · exact hlast

/-- The step on a raft entry (`kvOpOn`: above the start) factors through the projection. -/
theorem kvOpOn_proj (ch : apply.Chain) {s s' : OnState} (h : onProj s = onProj s') (x : LogEntry) :
    onProj (kvOpOn ch s x) = onProj (kvOpOn ch s' x) :=
  kvEntryOn_proj _ ch h _

end factor

/-! ## K1's apply and image -/

section model
variable [GooseExts]

/-- **The entry the fold sees at the claim `c`** (`maskEntry` above the start: a revocation the latest claim skips
loses its data, `uber_applier.go`'s `LeaseClaimCurrent`). -/
def maskLE (c : w64) (x : LogEntry) : LogEntry :=
  open Classical in if revokeSkippedLE c x then { x with data := [] } else x

/-- **The step on the projection**: the fold's step at any fold state projecting to it (`kvOpOn_proj`: well
defined); the identity off the projection's range (never reached: `img_kvImg`). -/
def onStep (ch : apply.Chain) (p : OnProj) (x : LogEntry) : OnProj :=
  open Classical in
  if h : ∃ s : OnState, onProj s = p then onProj (kvOpOn ch (Classical.choose h) x) else p

theorem onStep_onProj (ch : apply.Chain) (s : OnState) (x : LogEntry) :
    onStep ch (onProj s) x = onProj (kvOpOn ch s x) := by
  have h : ∃ s' : OnState, onProj s' = onProj s := ⟨s, rfl⟩
  unfold onStep
  rw [dite_eq_left h]
  exact kvOpOn_proj ch (Classical.choose_spec h) x

/-- The compaction revision's step on a raft entry (`kvCrevEntry` above the start). -/
def crevStepLE (ch : apply.Chain) (crev : Int) (x : LogEntry) : Int :=
  kvCrevEntry (W64 0) ch crev ⟨x.term, W64 1, x.type, x.data⟩

/-- **K1's apply** (`server.go:1935-1991` → `apply.Apply`, as the server's fold models it): the fold's step on the
masked entry, the compaction revision's and the claim's steps. -/
def applyKV (ch : apply.Chain) (kv : KVImg) (x : LogEntry) : KVImg :=
  let p := onStep ch kv.on (maskLE kv.claim x)
  ⟨p.au, p.st, p.rev, p.live, crevStepLE ch kv.crev x, claimStepLE kv.claim x⟩

/-- **The fold over raft entries** (`kvFold`'s, read on the requested entries: the start state, then each entry
masked at the claim before it), with the compaction revision and the claim. -/
def foldLE (ch : apply.Chain) : OnState × Int × w64 → List LogEntry → OnState × Int × w64
  | acc, [] => acc
  | (s, cr, c), x :: l => foldLE ch (kvOpOn ch s (maskLE c x), crevStepLE ch cr x, claimStepLE c x) l

theorem applyKV_kvImgOf (ch : apply.Chain) (s : OnState) (cr : Int) (c : w64) (x : LogEntry) :
    applyKV ch (kvImgOf s cr c) x = kvImgOf (kvOpOn ch s (maskLE c x)) (crevStepLE ch cr x) (claimStepLE c x) := by
  unfold applyKV
  rw [kvImgOf_on, onStep_onProj]
  rfl

/-- An entry that takes no batch-lock session (`sessionsLE`: no data, or not a normal entry: raft's empty entry at a
leader's election, `server.go:1985-1991`, and conf changes, `:2054-2057`, whose membership is not `KV`'s) changes
nothing. -/
def noKVWrite (x : LogEntry) : Prop := x.data = [] ∨ x.type ≠ W32 0

open Classical in
/-- **The batch-lock sessions applying `x` takes, as far as `KV` is concerned** (I-L, `batch_tx.go:111-121`): 0 for
an entry that writes nothing to `KV` (`noKVWrite`), 1 otherwise. (The `LeaseCheckpoint` premise, at most one
checkpoint per entry, is `Node.applyNew`'s `hLC`; the fold models no checkpoint write: the lease rows are ids.) -/
def sessionsLE (x : LogEntry) : Nat := if noKVWrite x then 0 else 1

theorem kvOpOn_noKVWrite (ch : apply.Chain) (s : OnState) {x : LogEntry} (h : noKVWrite x) : kvOpOn ch s x = s := by
  unfold kvOpOn kvEntryOn kvEntry kvTable
  rcases h with h | h
  · simp [h]
  · have h' : ¬ (x.type = (0#32 : w32)) := h
    simp [h']

theorem maskLE_noKVWrite (c : w64) {x : LogEntry} (h : noKVWrite x) : maskLE c x = x := by
  unfold maskLE
  rw [ite_eq_right]
  rintro ⟨ht, hd, -⟩
  rcases h with h | h
  · exact hd h
  · exact h ht

theorem crevStepLE_noKVWrite (ch : apply.Chain) (cr : Int) {x : LogEntry} (h : noKVWrite x) :
    crevStepLE ch cr x = cr := by
  unfold crevStepLE kvCrevEntry
  rcases h with h | h
  · simp [h]
  · have h' : ¬ (x.type = (0#32 : w32)) := h
    simp [h']

theorem claimStepLE_noKVWrite (c : w64) {x : LogEntry} (h : noKVWrite x) : claimStepLE c x = c := by
  unfold claimStepLE
  exact (claimStep_of_noop (m := ⟨x.term, W64 1, x.type, x.data⟩) (by simpa [noKVWrite, or_comm] using h)).1

/-- **B4: an entry taking no session leaves `KV` as it was** (I-L; `server.go:1985-1991`). -/
theorem kvImg_sessions_zero (ch : apply.Chain) (kv : KVImg) (x : LogEntry) (h0 : sessionsLE x = 0) :
    applyKV ch kv x = kv := by
  have h : noKVWrite x := by
    unfold sessionsLE at h0; split at h0
    · assumption
    · cases h0
  unfold applyKV
  rw [maskLE_noKVWrite _ h, crevStepLE_noKVWrite _ _ h, claimStepLE_noKVWrite _ h]
  unfold onStep
  split
  · rename_i hs
    rw [kvOpOn_noKVWrite _ _ h, Classical.choose_spec hs]
    cases kv; rfl
  · cases kv; rfl

/-- **K1's key-value datum**: the log-derived state (`KVImg`, what ≈ compares) and whether the backend is a
pre-`Create` image (I-F, D3-13: `bkPreImageU`, `bootstrap.go:322-345`), a fact of the bytes no entry reads, which K1's
I-F carries to `bootstrapBackend`'s spec (B8: `dataOfR`). -/
abbrev KVD := KVImg × Prop

/-- K1's apply on the datum: the log-derived state's (`applyKV`); the pre-`Create` flag is not read. -/
def applyKVD (ch : apply.Chain) (kv : KVD) (x : LogEntry) : KVD := (applyKV ch kv.1 x, kv.2)

/-- **K1's parameters over the real image** (B1, milestone 2; B8's `KV`): entries are raft's committed-log entries;
`KV` is `KVD` from the start state `s0` (the server's: `(srvAuthSt0, γk.log0, [])`, compaction revision `-1`, claim
`0`; pre-`Create`) at the chain `ch`; ≈ the equality of the log-derived state (B2, B3, B5, B6:
`Skel.Model.Params.ofProj` with `Prod.fst`); B4 `kvImg_sessions_zero`; pre-`Create` data: the flag, and the initial
state. ConfStates and `confAt` (I-M) and the WAL's metadata are parameters (rows outside B1's KV part). -/
def skelPR (ch : apply.Chain) (s0 : OnState) (Conf Md : Type) (confAt : List LogEntry → Conf) : Skel.Model.Params :=
  Skel.Model.Params.ofProj LogEntry KVD KVImg Conf Md Prod.fst (kvImgOf s0 (-1) (W64 0), True) (applyKVD ch)
    (fun _ _ e h => by simp only [applyKVD]; rw [h]) confAt sessionsLE
    (fun kv e h0 => kvImg_sessions_zero ch kv.1 e h0)
    (fun kv => kv.2 ∧ kv.1 = kvImgOf s0 (-1) (W64 0)) (fun _ h => h.2)

/-- **K1's image of a log is the projection of the fold** (I-B: the image certificate's state, `kvFold`, read through
`kvImgOf`). -/
theorem img_kvImg (ch : apply.Chain) (s0 : OnState) (Conf Md : Type) (confAt : List LogEntry → Conf)
    (A : List LogEntry) :
    (Skel.Model.img (skelPR ch s0 Conf Md confAt) A).1 =
      let r := foldLE ch (s0, -1, W64 0) A; kvImgOf r.1 r.2.1 r.2.2 := by
  suffices h : ∀ (A : List LogEntry) (s : OnState) (cr : Int) (c : w64) (p : Prop),
      (A.foldl (applyKVD ch) (kvImgOf s cr c, p)).1 =
        (let r := foldLE ch (s, cr, c) A; kvImgOf r.1 r.2.1 r.2.2) from h A s0 (-1) (W64 0) True
  intro A
  induction A with
  | nil => intro s cr c p; rfl
  | cons x A ih =>
    intro s cr c p
    rw [List.foldl_cons]
    show (A.foldl (applyKVD ch) (applyKV ch (kvImgOf s cr c) x, p)).1 = _
    rw [applyKV_kvImgOf, ih]
    rfl

/-! ## The bridge to the server's fold (`kvFold γk A`, `crevOf`, `kvClaim`), for K2 -/

theorem kvCrevEntry_above (c₀ : w64) (ch : apply.Chain) (cr : Int) (m : EntryModel)
    (h : uint.Z c₀ < uint.Z m.index) : kvCrevEntry c₀ ch cr m = crevStepLE ch cr m.toLE := by
  have h1 : uint.Z (W64 0) < uint.Z (W64 1) := by decide
  unfold crevStepLE kvCrevEntry EntryModel.toLE
  simp only [h, h1, decide_true]

theorem maskEntry_toLE (c₀ c : w64) (m : EntryModel) (h : uint.Z c₀ < uint.Z m.index) :
    (maskEntry c₀ c m).toLE = maskLE c m.toLE := by
  classical
  unfold maskEntry maskLE
  by_cases hs : revokeSkipped c₀ c m
  · rw [ite_eq_left hs, ite_eq_left ((revokeSkipped_above c₀ c m h).1 hs)]; rfl
  · rw [ite_eq_right hs, ite_eq_right (fun h' => hs ((revokeSkipped_above c₀ c m h).2 h'))]

theorem kvEntryOn_mask (c₀ c : w64) (ch : apply.Chain) (s : OnState) (m : EntryModel)
    (h : uint.Z c₀ < uint.Z m.index) :
    kvEntryOn c₀ ch s (maskEntry c₀ c m) = kvOpOn ch s (maskLE c m.toLE) := by
  have hi : (maskEntry c₀ c m).index = m.index := by
    classical
    unfold maskEntry; split <;> rfl
  rw [kvEntryOn_above c₀ ch s _ (by rw [hi]; exact h), maskEntry_toLE c₀ c m h]

/-- **`foldLE` is the server's fold** above the start (`kvRaftOfOn` over the claim-masked log, `kvCrevOf`,
`claimAfter`), from any state. -/
theorem foldLE_map_toLE (c₀ : w64) (ch : apply.Chain) :
    ∀ (A : List EntryModel) (s : OnState) (cr : Int) (c : w64), (∀ m ∈ A, uint.Z c₀ < uint.Z m.index) →
      foldLE ch (s, cr, c) (A.map EntryModel.toLE) =
        (kvRaftOfOn c₀ ch s (claimMaskFrom c₀ c A), kvCrevOf c₀ ch cr A, claimAfter c₀ c A)
  | [], _, _, _, _ => rfl
  | m :: A, s, cr, c, h => by
    have hm := h m (List.mem_cons_self ..)
    have hA : ∀ m' ∈ A, uint.Z c₀ < uint.Z m'.index := fun m' hm' => h m' (List.mem_cons_of_mem _ hm')
    rw [List.map_cons, foldLE, ← kvEntryOn_mask c₀ c ch s m hm, ← kvCrevEntry_above c₀ ch cr m hm,
      ← claimStep_above c₀ c m hm, foldLE_map_toLE c₀ ch A _ _ _ hA]
    rfl

/-- **K1's image of the server's log is the projection of `kvFold`** (I-B; K2's bridge to `dbImageOn`): at a start
with consistent index 0 (every `KVNames` the image certificate is built with: `srvImageOn`'s `γk.c0 = W64 0`) and
entries at positive indices. -/
theorem img_kvFold (γk : KVNames) (hc0 : γk.c0 = W64 0) (Conf Md : Type) (confAt : List LogEntry → Conf)
    (A : List EntryModel) (hA : ∀ m ∈ A, 0 < uint.Z m.index) :
    (Skel.Model.img (skelPR γk.ch0 (srvAuthSt0, γk.log0, []) Conf Md confAt) (A.map EntryModel.toLE)).1 =
      kvImgOf (kvFold γk A) (crevOf γk A) (kvClaim γk A) := by
  have hA' : ∀ m ∈ A, uint.Z γk.c0 < uint.Z m.index := fun m hm => by
    rw [hc0]; simpa using hA m hm
  refine (img_kvImg γk.ch0 _ Conf Md confAt (A.map EntryModel.toLE)).trans ?_
  simp only [foldLE_map_toLE γk.c0 γk.ch0 A _ _ _ hA']
  rfl

end model

end Skel
end etcd_dist
end EtcdGrove
end Perennial
