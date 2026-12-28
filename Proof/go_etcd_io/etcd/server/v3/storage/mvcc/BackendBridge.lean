/-
**The backend meets mvcc** (unit 4, part 2): mvcc's contract of its backend's `Key` bucket
(`isKeyBackendG`, `InvStore.lean`) from the backend's own proved contract (`isBackend`,
`backend/InvBackend.lean`, and the public specs `Spec/.../storage/backend/*.lean`), for a
backend whose parameters `P` have schema's buckets and whose hook's buckets are all but `Key`
(`bridgeParams`). Lean-first; `notes/decisions.md`, "The backend meets mvcc (unit 4)".

**The instance.**
- The view: `bkView γ q m` (`InvStore.lean`), the backend's clients' view (`bView γ q vd`) whose
  `Key` bucket is `m` (`keyView`: off the hook's buckets, the view is the `Key` bucket).
- The reader's token: `bkRTx γ P b`, a reader's slot of the backend (`rdTok`) and a share of the
  backend open (`bOpen`); the session's token: a write-back's budget (`wbTok`).
- The puts' condition (`keyPutOk`, `InvStore.lean`): at most `2^56` per session, a key of
  `1..MaxKeySize` bytes above every key of the bucket and of the session's puts (the safe-range
  discipline the backend now requires of `Key`'s `UnsafeSeqPut`); no bound on the value (an
  oversized one is fatal in the backend: `nonissues/etcd-backend-put-value-too-large-fatal.md`).
- The lock's tokens: `bkLocked γ P b l`, the batch lock held in a session whose write buffer's
  `Key` bucket is the puts `l` (no delete pending), with a write-back's budget for its `Unlock`;
  `bkLockedO γ P b n`, `NewStore`'s session after `n` bucket creations (nothing the readers see
  changed).
- The range read of the `Key` bucket (`keyRangeReadSpec`, the watchable store's
  `rangeEvents`): the backend's `UnsafeRange` returns bbolt's range then the read buffer's
  (`rtRange`), which is the bucket's range only if the read buffer's keys are above bbolt's
  (`keySafe`: the "safe range bucket" discipline, keys never overwritten, put in increasing
  order). The order is the backend's invariant (`safeRv`, `rtHeld_safe`: unit 5); the size (the
  range's limit is `2^63 - 1` entries) is `keySized`, proved since premise fixes 5 (`keySized_all`). A `ConcurrentReadTx` promises
  no range (its cached read buffer can repeat a committed key:
  `nonissues/etcd-backend-read-buffer-cache-stale-after-commit.md`).
- Unit 5: `storeBackend_of_backend` gives the contract `NewStore` takes for every store of a
  real instance (`KBReal`), with the late-bound lock resource `lateW`.
- The compaction's clauses (2026-10-13, the merge with mvcc's unit 5a): the snapshots are exact
  (`snapThin` with nothing missing), the batch transaction's point read finds its key (the
  `Del` disjunct unused); the job's `LockOutsideApply` gives the lock's resource with the
  deposit witness `True` (the lock holds the late-bound `W` from the backend's creation:
  `bt_lockOutJ`); `Size`/`SizeInUse` are the backend's (`bk_size`, `bk_sizeInUse`). The rest,
  `UnsafeDelete` of the `Key` bucket, the limited range under the lock, the `Meta` keys' put and
  read, the safe-range-delete lock, are the contract's only where the backend supports the
  compaction (`Cmp`), which it does not: its model forbids deleting from a safe-range bucket
  (`batchTxBuffered.UnsafeDelete`'s premise `P.SB bi.name = false`, the invariant's `safeSt`), an
  `Unlock` that changes what readers see needs the clients' whole view, which the compaction job
  (under the batch lock alone) does not hold, and the `Meta` bucket is the hook's, of which reads
  promise nothing (`notes/decisions.md`, "The compaction over the real backend").
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.UnlockBare
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RdPool
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.InvStore
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.ContractLaws
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.ReadLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.CommitLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.BatchLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBatch
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.DelKeys
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.ClientLaws
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__ConcurrentReadTx
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__ReadTx
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.readTx__UnsafeForEach
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__BatchTx
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__LockForSafeRangeDelete
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__UnlockForSafeRangeDelete
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__ForceCommit
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__Size
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__SizeInUse
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.readTx__RLock
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.readTx__RUnlock
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.readTx__UnsafeRange
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.concurrentReadTx__RLock
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.concurrentReadTx__RUnlock
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.concurrentReadTx__UnsafeRange
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__LockInsideApply
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__LockOutsideApply
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__UnsafeSeqPut
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__UnsafePut
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__Unlock
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__UnsafeRange
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__UnsafeCreateBucket
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__UnsafeDelete
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.bucket__ID
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.bucket__Name
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.bucket__IsSafeRangeBucket

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace mvcc

open Iris Iris.BI Iris.ProofMode backend

/-! ## The parameters -/

/-- schema's `Key` bucket, as the backend names it (`bucket{id: 1, name: "key",
safeRangeBucket: true}`). -/
def keyBI : BucketInfo := ⟨W64 1, go_etcd_io.etcd.server.v3.storage.schema.keyName, true⟩

/-- schema's `Meta` bucket. -/
def metaBI : BucketInfo := ⟨W64 2, go_etcd_io.etcd.server.v3.storage.schema.metaName, false⟩

/-- The backend's parameters for mvcc: its table has schema's `Key` and `Meta` buckets, and the
hook's buckets (those whose contents the readers' view `vData` leaves out) are all but `Key`
(the lessor, auth, membership and the consistent index write the others: their reads promise
nothing here); neither `Key` nor `Meta` is a tracked bucket (`RB`, D22, 2026-10-23: the store
writes them without the tracked buckets' half). -/
def bridgeParams (P : BParams) : Prop :=
  P.has keyBI ∧ P.has metaBI ∧
    (∀ n, P.HB n = decide (n ≠ go_etcd_io.etcd.server.v3.storage.schema.keyName)) ∧
    (∀ n, P.SB n = decide (n = go_etcd_io.etcd.server.v3.storage.schema.keyName)) ∧
    P.RB go_etcd_io.etcd.server.v3.storage.schema.keyName = false ∧
    P.RB go_etcd_io.etcd.server.v3.storage.schema.metaName = false ∧
    (∀ k, P.KV k ↔ mvcc.bucketKeyOk k)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- A reader's token at the share `qo`: a reader's slot of the backend, and the share `qo` of
the backend open (given back at its `RUnlock`). -/
def bkRT (γ : BNames) (P : BParams) (b : Loc) (qo : Qp) : IProp GF :=
  iprop(rdTok γ P b ∗ bOpen γ qo)

/-- A reader's token (the contract's: the reader's share `rdOpen` of the backend open; `kbRT` of a
real instance). (D22 receiver epochs, S8d, W7, 2026-10-25: a fixed share, until then some share, so
that every reader's token and the constructors' half reassemble the whole open token for the old
backend's `Close`, `bOpen_one_shares`.) -/
def bkRTx (γ : BNames) (P : BParams) (b : Loc) : IProp GF :=
  iprop(rdTok γ P b ∗ bOpen γ rdOpen)

theorem bkRT_x (γ : BNames) (P : BParams) (b : Loc) :
    bkRT (GF := GF) γ P b rdOpen ⊢ bkRTx γ P b := by
  unfold bkRT bkRTx
  iintro ⟨H1, H2⟩
  iframe H1 H2

/-- **The batch lock held after a delete from a hook's bucket** in a session holding the puts `l`
(the lessor's from `Lease`, `bt_leaseDel`; leases T3, 2026-10-25), with a write-back's budget:
what only `Unlock` takes (`bt_unlockD`). -/
def bkLockedD (γ : BNames) (P : BParams) (b : Loc) (l : Puts)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop(∃ (st0 : BSess) (bi : BucketInfo) (k : GoString), batchLocked γ P b (st0.del bi k) ∗
    wbTok γ ∗ ⌜sessPuts P st0 l ∧ sessWf P st0 ∧ P.HB bi.name = true⌝ ∗
    -- The ordinary caller defers its one-shot update. A revoke can also
    -- supply the updated view directly after the MVCC commit step.
    (|={⊤}=> Pr (rbData P (st0.del bi k).S)))

/-- (D11 (b) step (ii), ledger R-bk 52690ef39e) **The caller's update of `Pr` for the lessor's delete of `k` from
`Lease`**, its part of `Lease` being `r`: from any tracked view agreeing with `r` on `Lease`, to that view with the
key deleted (`rbDel`). One-shot: the lessor's session consumes it at its `Unlock`. `True` at the default `Pr`
(`rbUpd_true`). -/
def rbUpd (Pr : GMap GoString BktData → IProp GF) (r : GMap GoString BktData) (k : GoString) : IProp GF :=
  iprop(∀ v0 : GMap GoString BktData, ⌜v0.lookup leaseName = r.lookup leaseName⌝ -∗ Pr v0 ={⊤}=∗
    Pr (rbDel v0 leaseName k))

/-- (I-L; D67 lead 15, G1, codex-1's #92 7679660916) **The lessor's every delete keeps `Pr`**: `rbUpd Pr r k` for all
`r`, `k`, persistently. What a backend at an installed `Pr` gives the store whose contract fixes the per-delete
resource at `True` (`isKeyBackendG_of_backendCI`); at the server's `srvPr` it holds while no lease is ever granted
(the lease bucket stays empty or absent). `rbUpdAll_true` at the default `Pr`. -/
def rbUpdAll (Pr : GMap GoString BktData → IProp GF) : IProp GF :=
  iprop(□ ∀ (r : GMap GoString BktData) (k : GoString), rbUpd Pr r k)

instance rbUpdAll_persistent (Pr : GMap GoString BktData → IProp GF) : Persistent (rbUpdAll (GF := GF) Pr) := by
  unfold rbUpdAll; infer_instance

/-- A store can use the ordinary lease-delete law if arbitrary deletes
preserve the installed predicate, or if the ordinary raw client part
cannot be supplied while this batch is held. In the latter case the
writer uses the guarded operation and closes the exact predicate. -/
def rbUpdAllFor (γ : BNames) (Pr : Data → IProp GF) : IProp GF :=
  iprop(rbUpdAll Pr ∨ rbProtected γ leaseName)

instance rbUpdAllFor_persistent (γ : BNames) (Pr : Data → IProp GF) :
    Persistent (rbUpdAllFor γ Pr) := by
  unfold rbUpdAllFor; infer_instance

theorem rbUpdAll_for (γ : BNames) (Pr : Data → IProp GF) :
    rbUpdAll Pr ⊢ rbUpdAllFor γ Pr := by
  iintro H
  iunfold rbUpdAllFor; ileft; iexact H

theorem rbProtected_for (γ : BNames) (Pr : Data → IProp GF) :
    rbProtected γ leaseName ⊢ rbUpdAllFor γ Pr := by
  iintro H
  iunfold rbUpdAllFor; iright; iexact H

theorem rbUpdAllFor_open (γ : BNames) (Pr : Data → IProp GF) :
    rbUpdAllFor γ Pr ⊢ □ (∀ r k, True -∗ rbUpd Pr r k ∨ rbProtected γ leaseName) := by
  iintro #H !> %r %k -
  iunfold rbUpdAllFor at H
  icases H with (H | H)
  · ileft; iunfold rbUpdAll at H; iapply H
  iright; iexact H

theorem rbUpdAll_true : ⊢ rbUpdAll (GF := GF) (fun _ => iprop(True)) := by
  iunfold rbUpdAll
  iintro !> %r %k
  iunfold rbUpd
  iintro %v0 %_ -
  imodintro; itrivial

theorem rbUpd_true (r : GMap GoString BktData) (k : GoString) :
    (iprop(True) : IProp GF) ⊢ rbUpd (fun _ => iprop(True)) r k := by
  iintro -
  iunfold rbUpd
  iintro %v0 %_ -
  imodintro; itrivial

/-- `NewStore`'s session after `n` bucket creations: no delete pending, `n` more operations
than at the free lock (at most two), nothing the readers see changed, out of the hook's window,
a write-back's budget. -/
def bkLockedO (γ : BNames) (P : BParams) (b : Loc) (n : Nat)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop(∃ st : BSess, batchLocked γ P b st ∗ wbTok γ ∗
    ⌜st.ndel = W64 0 ∧ sint.Z st.pend < sint.Z P.limit + n ∧ viewSame P st ∧ n ≤ 2 ∧
      st.cnt.hw = false⌝ ∗ Pr (rbData P st.S))

end defs

/-! ## Pure lemmas -/

/-- The puts applied to a bucket, looked up: the last put of the key, else the bucket's. -/
theorem foldl_insert_lookup (l : Puts) (m : Bucket) (k : GoString) :
    (l.foldl (fun m p => GMap.insert p.1 p.2 m) m).lookup k = (lastVal l k).or (m.lookup k) := by
  induction l generalizing m with
  | nil => rfl
  | cons e l ih =>
    rw [List.foldl_cons, ih, lastVal_cons, GMap.lookup_insert_eq_iff]
    cases lastVal l k <;> by_cases h : e.1 = k <;> simp [h]

/-- With the bridge's parameters, the `Key` bucket is not the hook's. -/
theorem key_not_HB {P : BParams} (hP : bridgeParams P) :
    P.HB go_etcd_io.etcd.server.v3.storage.schema.keyName = false := by
  rw [hP.2.2.1]; simp

/-- With the bridge's parameters, a bucket of the table off the hook's is `Key`. -/
theorem nonHB_key {P : BParams} (hP : bridgeParams P) {n : GoString} {i : w64}
    (hn : P.BT.lookup n = some i) (hb : P.HB n = false) : i = W64 1 := by
  rw [hP.2.2.1] at hb
  simp only [decide_eq_false_iff_not, Decidable.not_not] at hb
  subst hb
  have := hP.1
  unfold BParams.has keyBI at this
  rw [this] at hn
  exact (Option.some.inj hn).symm

/-- The readers' view of `rv` is `m` off the hook's buckets: the `Key` bucket's entries are
`m`'s. -/
theorem vOf_key {P : BParams} (hP : bridgeParams P) {rv : RView} {m : Bucket}
    (h : keyView (vData P rv) m) (k : GoString) :
    vOf P rv go_etcd_io.etcd.server.v3.storage.schema.keyName k = m.lookup k := by
  have := h go_etcd_io.etcd.server.v3.storage.schema.keyName k
  simp only [↓reduceIte] at this
  rw [← this]
  show vOf P rv _ k = (if P.HB _ then none else vOf P rv _ k)
  rw [key_not_HB hP]; rfl

/-- The writer's contents off the hook's buckets, of a session holding the puts `l` over a
view `m`: `m` with the puts applied. -/
theorem sData_puts {P : BParams} (hP : bridgeParams P) {st : BSess} {l : Puts} {m : Bucket}
    (hst : sessWf P st) (hs : sessPuts P st l) (hv : keyView (vData P (st.C, st.R)) m) :
    keyView (sData P st.S) (l.foldl (fun m p => GMap.insert p.1 p.2 m) m) := by
  intro n k
  have hag := hst.2.2.2.2.2.2.2.2.2.1 hs.1
  show (if P.HB (n, k).1 then none else vOf P (st.S, ⟨∅, W64 0⟩) (n, k).1 (n, k).2) = _
  rw [vOf_emptyR]
  by_cases hn : n = go_etcd_io.etcd.server.v3.storage.schema.keyName
  · subst hn
    simp only [key_not_HB hP, Bool.false_eq_true, ↓reduceIte]
    rw [hag _ (key_not_HB hP) k, foldl_insert_lookup, ← vOf_key hP hv k]
    unfold ovB
    have hk := hP.1
    unfold BParams.has keyBI at hk
    simp only at hk
    rw [hk, Option.bind_some, hs.2.2.1]
    rfl
  · simp only [hn, ↓reduceIte, hP.2.2.1]
    simp [hn]

/-- **The physical `Key` bucket under a logical one** (question 2, 2026-10-29): over a physical
view included in the logical view `vd` whose `Key` bucket is `m`, the physical view's `Key` bucket
is `m`'s entries the physical view has. -/
theorem keyView_sub {P : BParams} {rv : RView} {vd : backend.VData} {m : Bucket} (hv : keyView vd m)
    (hsub : ∀ nk v, (vData P rv).lookup nk = some v → vd.lookup nk = some v) :
    keyView (vData P rv) (GMap.filter (fun k _ => ((vData P rv).lookup (keyName, k)).isSome) m) := by
  intro n k
  by_cases hn : n = keyName
  · subst hn
    simp only [if_true]
    show _ = (m.lookup k).filter _
    cases hl : (vData P rv).lookup (keyName, k) with
    | none =>
      cases hm : m.lookup k with
      | none => rfl
      | some v => simp [Option.filter, hl]
    | some v =>
      have h1 := hsub _ _ hl
      rw [hv] at h1
      simp only [if_true] at h1
      rw [h1]; simp [Option.filter, hl]
  · simp only [hn, if_false]
    cases hl : (vData P rv).lookup (n, k) with
    | none => rfl
    | some v =>
      have h1 := hsub _ _ hl
      rw [hv] at h1
      simp [hn] at h1

/-- **A put session's view after `Unlock`** (the glue `relog` exists for: review round 11, R11-4):
over a logical view `vd` whose `Key` bucket is `m`, the physical view included in it, the session's
puts `l` give `relog P vd st` the `Key` bucket `m` with the puts applied. -/
theorem keyView_relog {P : BParams} (hP : bridgeParams P) {st : BSess} {l : Puts}
    {vd : backend.VData} {m : Bucket} (hst : sessWf P st) (hs : sessPuts P st l) (hv : keyView vd m)
    (hsub : ∀ nk v, (vData P (st.C, st.R)).lookup nk = some v → vd.lookup nk = some v) :
    keyView (relog P vd st) (l.foldl (fun m p => GMap.insert p.1 p.2 m) m) := by
  have hph := keyView_sub (P := P) (rv := (st.C, st.R)) hv hsub
  have hS := sData_puts hP hst hs hph
  intro n k
  rw [relog_lookup, hS n k, hph n k, hv n k]
  by_cases hn : n = keyName
  · subst hn
    simp only [if_true]
    rw [foldl_insert_lookup, foldl_insert_lookup]
    have hpk := hph keyName k
    simp only [if_true] at hpk
    cases hl : (vData P (st.C, st.R)).lookup (keyName, k) with
    | none =>
      rw [hl] at hpk
      rw [← hpk]
      cases lastVal l k <;> simp
    | some v =>
      rw [hl] at hpk
      have h1 := hsub _ _ hl
      rw [hv] at h1
      simp only [if_true] at h1
      rw [← hpk, h1]
      cases lastVal l k <;> simp
  · simp [hn]

/-- A session with no puts in the `Key` bucket changed nothing the readers see. -/
theorem viewSame_noPuts {P : BParams} (hP : bridgeParams P) {st : BSess} (hst : sessWf P st)
    (hs : sessPuts P st []) : viewSame P st := by
  have hW : ∀ n i, P.BT.lookup n = some i → P.HB n = false → bkOf st.W.bks i = [] := by
    intro n i hn hb
    rw [nonHB_key hP hn hb]
    exact hs.2.2.1
  exact ⟨vData_free P st hst hs.1 hW, hW⟩

/-- A free state holds no puts. -/
theorem sessPuts_free {P : BParams} (hP : bridgeParams P) {st : BSess} (h : freeOk P st) :
    sessPuts P st [] := by
  refine ⟨h.2.2.1, by simpa using h.2.1, ?_, by simp, h.2.2.2.2.1⟩
  have hk := hP.1
  unfold BParams.has keyBI at hk
  exact h.2.2.2.1 _ _ hk (key_not_HB hP)

/-- A session with puts leaves room for a commit's hook. -/
theorem sessPuts_room {P : BParams} (hPw : P.Wf) {st : BSess} {l : Puts} (hs : sessPuts P st l) :
    sint.Z st.pend + P.hookMax < 2 ^ 58 := by
  obtain ⟨-, hp, -, hl, -⟩ := hs
  have h1 := hPw.2.2.1
  have h2 := hPw.2.2.2.1
  omega

/-- The `Key` bucket has no hook's own key. -/
theorem key_not_hk {P : BParams} (hP : bridgeParams P) (k : GoString) : P.hk keyBI.name k = false := by
  unfold BParams.hk
  rw [show keyBI.name = go_etcd_io.etcd.server.v3.storage.schema.keyName from rfl, key_not_HB hP]

/-- The `Key` bucket has no value-checked key (`BParams.hvk`: it is not a hook's bucket). -/
theorem key_not_hvk {P : BParams} (hP : bridgeParams P) (k : GoString) : P.hvk keyBI.name k = false := by
  unfold BParams.hvk
  rw [show keyBI.name = go_etcd_io.etcd.server.v3.storage.schema.keyName from rfl, key_not_HB hP, Bool.false_and]

/-- A put of the `Key` bucket. -/
theorem sessPuts_put {P : BParams} (hPw : P.Wf) {st : BSess} {l : Puts}
    {k v : GoString} (hs : sessPuts P st l) (hl : l.length < 2 ^ 56) :
    sessPuts P (st.put keyBI k v true) (l ++ [(k, v)]) ∧ sint.Z st.pend + 1 < 2 ^ 58 := by
  obtain ⟨hd, hp, hw, -, hhw⟩ := hs
  have hlim := hPw.2.2.1
  have hb : sint.Z st.pend + 1 < 2 ^ 58 := by omega
  refine ⟨⟨hd, ?_, ?_, by simp only [List.length_append, List.length_singleton]; omega, hhw⟩, hb⟩
  · show sint.Z (st.pend + W64 1) < _
    simp only [List.length_append, List.length_singleton]
    have : sint.Z (st.pend + W64 1) = sint.Z st.pend + 1 := by word
    push_cast
    omega
  · show bkOf (wbAdd st.W.bks (W64 1) (k, v)) (W64 1) = _
    unfold wbAdd
    unfold bkOf at hw ⊢
    simp only [GMap.lookup_insert_eq_iff, ↓reduceIte, Option.getD_some]
    rw [hw]

/-- A session with puts leaves room for one more operation and a commit's hook. -/
theorem sessPuts_del_room {P : BParams} (hPw : P.Wf) {st : BSess} {l : Puts}
    (hs : sessPuts P st l) (hwf : sessWf P st) :
    sint.Z st.pend + 1 < 2 ^ 58 ∧ sint.Z (st.pend + W64 1) + P.hookMax < 2 ^ 58 := by
  obtain ⟨-, hp, -, hl, -⟩ := hs
  have h1 := hPw.2.2.1
  have h2 := hPw.2.2.2.1
  have h0 : 0 ≤ sint.Z st.pend := hwf.2.2.2.2.1
  have h3 : sint.Z st.pend < 2 ^ 58 := hwf.2.2.2.2.2.1
  have : sint.Z (st.pend + W64 1) = sint.Z st.pend + 1 := by word
  omega

/-- A delete from a hook's bucket leaves the writer's contents off the hook's buckets. -/
theorem sData_del_HB {P : BParams} {S : Data} {n k : GoString} (h : P.HB n = true) :
    sData P (S.insert n ((bktOf S n).delete k)) = sData P S := by
  unfold sData
  apply vData_eq_of_agree
  rw [vOf_emptyR, vOf_emptyR]
  intro n' hn' k'
  have : n ≠ n' := fun e => by subst e; rw [h] at hn'; cases hn'
  unfold dget
  rw [GMap.lookup_insert_ne _ _ this]

/-- At writeback a put session has already published every non-hook
write, even if Unlock will also commit. No free-lock premise is needed. -/
theorem sessPuts.writeback_eq {P : BParams} {st : BSess} {l : Puts}
    (hs : sessPuts P st l) (hwf : sessWf P st) :
    vData P (st.C, writebackR st.W st.R) = sData P st.S := by
  unfold sData
  apply vData_eq_of_agree
  rw [vOf_writeback, vOf_emptyR]
  exact agreeOff_symm (hwf.2.2.2.2.2.2.2.2.2.1 hs.1)

/-- A lessor deletion can force a commit but leaves the Key data at
writeback unchanged. Only the session before the deletion has ndel = 0. -/
theorem sessPuts.writeback_del_eq {P : BParams} {st : BSess} {l : Puts}
    (hs : sessPuts P st l) (hwf : sessWf P st) {bi : BucketInfo} (k : GoString)
    (hb : P.HB bi.name = true) :
    let t := st.del bi k
    vData P (t.C, writebackR t.W t.R) = sData P t.S := by
  change vData P (st.C, writebackR st.W st.R) =
    sData P (st.S.insert bi.name ((bktOf st.S bi.name).delete k))
  rw [sData_del_HB hb, hs.writeback_eq hwf]

/-- A delete from a hook's bucket changes nothing the readers see. -/
theorem viewSame_del {P : BParams} {st : BSess} {bi : BucketInfo} {k : GoString} {cl : Bool}
    (hb : P.HB bi.name = true) (h : viewSame P st) : viewSame P (st.del bi k cl) := by
  refine ⟨?_, h.2⟩
  show vData P (st.C, st.R) = sData P (st.S.insert bi.name ((bktOf st.S bi.name).delete k))
  rw [sData_del_HB hb]
  exact h.1

/-- A change of a hook's bucket leaves the writer's contents off the hook's buckets. -/
theorem sData_insert_HB {P : BParams} {S : Data} {n : GoString} (x : BktData) (h : P.HB n = true) :
    sData P (S.insert n x) = sData P S := by
  unfold sData
  apply vData_eq_of_agree
  rw [vOf_emptyR, vOf_emptyR]
  intro n' hn' k'
  have : n ≠ n' := fun e => by subst e; rw [h] at hn'; cases hn'
  unfold dget
  rw [GMap.lookup_insert_ne _ _ this]

/-- A put into a hook's bucket (of the table) changes nothing the readers see: the writer's contents
off the hook's buckets are the same, and the write buffer's entry is at the hook bucket's id, which
no other bucket of the table has (`BParams.Wf`). -/
theorem viewSame_putHB {P : BParams} (hWf : P.Wf) {st : BSess} {bi : BucketInfo} {k v : GoString}
    {cl : Bool} (hb : P.HB bi.name = true) (hhas : P.has bi) (h : viewSame P st) :
    viewSame P (st.put bi k v false cl) := by
  refine ⟨?_, ?_⟩
  · show vData P (st.C, st.R) = sData P (st.S.insert bi.name ((bktOf st.S bi.name).insert k v))
    rw [sData_insert_HB _ hb]
    exact h.1
  · intro n i hn hnb
    show bkOf (wbAdd st.W.bks bi.id (k, v)) i = []
    rw [bkOf_wbAdd]
    split
    · rename_i hid
      subst hid
      have := hWf.1 n bi.name bi.id hn hhas
      subst this
      rw [hb] at hnb; cases hnb
    · exact h.2 n i hn hnb

/-- A change of a tracked bucket is the tracked buckets' (`rbData`). -/
theorem rbData_insert_tracked {P : BParams} {S : Data} {n : GoString} (b : BktData)
    (h : P.RB n = true) : rbData P (S.insert n b) = (rbData P S).insert n b := by
  apply GMap.ext
  intro n'
  rw [rbData_lookup]
  by_cases hn : n = n'
  · subst hn
    simp only [h, ↓reduceIte, GMap.lookup_insert_eq_iff]
  · rw [GMap.lookup_insert_ne _ _ hn, GMap.lookup_insert_ne _ _ hn, rbData_lookup]

/-- A delete from a tracked bucket, on the tracked buckets (`rbDel`). -/
theorem rbData_del {P : BParams} {S : Data} {n k : GoString} (h : P.RB n = true) :
    rbData P (S.insert n ((bktOf S n).delete k)) = rbDel (rbData P S) n k := by
  rw [rbData_insert_tracked _ h]
  unfold rbDel bktOf
  rw [rbData_lookup]
  simp only [h, ↓reduceIte]

/-! ## The buckets -/

section buckets
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [schema_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

/-- A bucket value of `bucket.go` is a `Bucket` (`bucket`'s methods). -/
theorem bucketIs_isBucket (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (b : GoInterface) (id : w64) (name : GoString) (safe : Bool) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      go_etcd_io.etcd.server.v3.storage.schema.bucketIs b id name safe ⊢
      isBucket b ⟨id, name, safe⟩ := by
  iintro ⟨#Hpkg, #Hb⟩
  iunfold go_etcd_io.etcd.server.v3.storage.schema.bucketIs at Hb
  icases Hb with ⟨%s, %Hb, #Hs⟩
  subst Hb
  iunfold isBucket
  iexists ⟨go_etcd_io.etcd.server.v3.storage.schema.bucket.ty,
    #({ id' := id, name' := s, safeRangeBucket' := safe } :
      go_etcd_io.etcd.server.v3.storage.schema.bucket)⟩
  isplitr
  · ipureintro; rfl
  isplitr
  · iintro !> %Φ !> - HΦ
    wp_apply (hID _)
    iapply HΦ; itrivial
  isplitr
  · iintro !> %Φ !> - HΦ
    wp_apply (hName _)
    iapply HΦ; iexact Hs
  · iintro !> %Φ !> - HΦ
    wp_apply (hSafe _)
    iapply HΦ; itrivial

/-- schema's `Key` bucket is the `Bucket` `keyBI`. -/
theorem key_isBucket (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG)) (b : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      globalAddr go_etcd_io.etcd.server.v3.storage.schema.Key ↦□ b ⊢ isBucket b keyBI := by
  unfold keyBI
  iintro ⟨#Hpkg, #Hk⟩
  ihave Hsi : (go_etcd_io.etcd.server.v3.storage.schema.schemaInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hsi with ⟨-, -, -, ⟨%b0, #Hk0, #Hb0⟩, -⟩
  icombine Hk Hk0 gives %Heq
  subst Heq
  iapply bucketIs_isBucket hID hName hSafe $$ [$Hpkg $Hb0]

/-- schema's `Meta` bucket is the `Bucket` `metaBI`. -/
theorem meta_isBucket (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG)) (b : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      globalAddr go_etcd_io.etcd.server.v3.storage.schema.Meta ↦□ b ⊢ isBucket b metaBI := by
  unfold metaBI
  iintro ⟨#Hpkg, #Hk⟩
  ihave Hsi : (go_etcd_io.etcd.server.v3.storage.schema.schemaInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hsi with ⟨⟨%b0, #Hk0, #Hb0⟩, -, -, -⟩
  icombine Hk Hk0 gives %Heq
  subst Heq
  iapply bucketIs_isBucket hID hName hSafe $$ [$Hpkg $Hb0]

/-- schema's `Lease` bucket is the `Bucket` `leaseBI` (leases T3, 2026-10-25). -/
theorem lease_isBucket (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG)) (b : GoInterface) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      globalAddr go_etcd_io.etcd.server.v3.storage.schema.Lease ↦□ b ⊢ isBucket b leaseBI := by
  unfold leaseBI
  iintro ⟨#Hpkg, #Hk⟩
  ihave Hsi : (go_etcd_io.etcd.server.v3.storage.schema.schemaInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hsi with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%b0, #Hk0, #Hb0⟩, -⟩
  icombine Hk Hk0 gives %Heq
  subst Heq
  iapply bucketIs_isBucket hID hName hSafe $$ [$Hpkg $Hb0]

end buckets

/-! ## The slices a read returns -/

section slices
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- A single key's read, its slices made read-only: mvcc's `keyVals`. -/
theorem kvsOutRd_keyVals (γd : DBNames) (rtx : Loc) (keys vals : GoSlice) (m : Bucket) (k : GoString) :
    kvsOutRd (GF := GF) γd rtx keys vals (match m.lookup k with | some v => [(k, v)] | none => []) ⊢
      |==> keyVals (rdB γd rtx) keys vals m k := by
  unfold keyVals
  cases hm : m.lookup k with
  | none =>
    dsimp only
    iintro H
    iunfold kvsOutRd at H
    icases H with ⟨%ks, %vs, Hk, -, Hv, -, #Hrk, #Hrv⟩
    ihave %Hlk := rdSlices_length γd rtx ks _ $$ Hrk
    ihave %Hlv := rdSlices_length γd rtx vs _ $$ Hrv
    simp only [List.map_nil, List.length_nil, List.length_eq_zero_iff] at Hlk Hlv
    subst Hlk Hlv
    imod ownSlice_persist $$ Hk with #Hk
    imod ownSlice_persist $$ Hv with #Hv
    imodintro
    iframe Hk Hv
  | some v =>
    dsimp only
    iintro H
    iunfold kvsOutRd at H
    icases H with ⟨%ks, %vs, Hk, -, Hv, -, #Hrk, #Hrv⟩
    ihave %Hlk := rdSlices_length γd rtx ks _ $$ Hrk
    ihave %Hlv := rdSlices_length γd rtx vs _ $$ Hrv
    simp only [List.map_cons, List.map_nil, List.length_cons, List.length_nil] at Hlk Hlv
    obtain ⟨ksl, rfl⟩ := List.length_eq_one_iff.1 Hlk
    obtain ⟨vsl, rfl⟩ := List.length_eq_one_iff.1 Hlv
    iunfold rdSlices at Hrk Hrv
    icases Hrk with ⟨-, #Hrk⟩
    icases Hrv with ⟨-, #Hrv⟩
    irevert Hrk Hrv
    simp only [List.map_cons, List.map_nil, List.zip_cons_cons, List.zip_nil_left]
    iintro #Hrk #Hrv
    ihave #Hrk1 := BigSepL.bigSepL_singleton.1 $$ Hrk
    ihave #Hrv1 := BigSepL.bigSepL_singleton.1 $$ Hrv
    imod ownSlice_persist $$ Hk with #Hk
    imod ownSlice_persist $$ Hv with #Hv
    imodintro
    iexists ksl, vsl
    iframe Hk Hv Hrk1 Hrv1

end slices

/-! ## The readers -/

/-- The "safe range bucket" discipline on a readers' state, for the `Key` bucket: the read
buffer's keys are above bbolt's (no key both in bbolt's data and in the read buffer, which the
backend's range would return twice), and the bucket is not enormous (the range's limit is
`2^63 - 1`). What a range of the `Key` bucket needs (`rtRange_safe`). -/
def keySafe (rv : RView) : Prop :=
  (∀ (kc vc : GoString) (e : Ent),
    (bktOf rv.1 go_etcd_io.etcd.server.v3.storage.schema.keyName).lookup kc = some vc →
    e ∈ bkOf rv.2.bks (W64 1) → strLt kc e.1) ∧
  (bktOf rv.1 go_etcd_io.etcd.server.v3.storage.schema.keyName).size +
    (bkOf rv.2.bks (W64 1)).length < 2 ^ 62

/-- The safe-range state of the `Key` bucket, from the backend's invariant (`safeRv`) and the
size. -/
theorem keySafe_of {P : BParams} (hP : bridgeParams P) {rv : RView} (h : safeRv P rv)
    (hsz : (bktOf rv.1 go_etcd_io.etcd.server.v3.storage.schema.keyName).size +
      (bkOf rv.2.bks (W64 1)).length < 2 ^ 62) : keySafe rv := by
  refine ⟨fun kc vc e hc he => ?_, hsz⟩
  have hk := hP.1
  unfold BParams.has keyBI at hk
  exact h _ _ hk (by rw [hP.2.2.2.1]; simp) kc vc e hc he

section readers
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [schema_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

/-- **The premise of the range read**: the shared read transaction's states hold fewer than
`2^62` entries of the `Key` bucket (bbolt's and the read buffer's). The range read's limit is
`2^63 - 1` entries. The order half of the safe-range discipline is the backend's invariant now
(`rtHeld_safe`: the read buffer's `Key` entries above bbolt's, 2026-10-13, unit 5); this premise is
only the size (2026-10-13; it replaces the unit-4 premise `rangeSafe`, which also assumed the
order). Since premise fixes 5 (2026-11-10) it is proved (`keySized_all`): bbolt's snapshot holds
fewer than `2^61` entries per bucket (`txLive_size`, bbolt's `boltTx_size`: its address-space bound) and the read
buffer fewer than `2^61` (`bbOk`); until then it was assumed, by the closed theorems among others. -/
def keySized (γ : BNames) (P : BParams) (b : Loc) : IProp GF :=
  iprop(□ ∀ (rtx : Loc) (rv : RView), rtHeld γ P b rtx rv -∗ rtHeld γ P b rtx rv ∗
    ⌜(bktOf rv.1 go_etcd_io.etcd.server.v3.storage.schema.keyName).size +
      (bkOf rv.2.bks (W64 1)).length < 2 ^ 62⌝)

instance keySized_persistent (γ : BNames) (P : BParams) (b : Loc) :
    Persistent (keySized (GF := GF) γ P b) := by
  unfold keySized; infer_instance

/-- **Every backend's read states are sized** (premise fixes 5, 2026-11-10): `keySized` holds of
every backend, from bbolt's bound (`txLive_size`) and the read buffer's (`bbOk`), as
`rtHeld_sizes` gives them. -/
theorem keySized_all : ⊢ (□ ∀ (γ : BNames) (P : BParams) (b : Loc), keySized (GF := GF) γ P b) := by
  iintro !> %γ %P %b
  unfold keySized
  iintro !> %rtx %rv Hh
  ihave ⟨Hh, %Hs⟩ := rtHeld_sizes γ P b rtx rv go_etcd_io.etcd.server.v3.storage.schema.keyName
    (W64 1) $$ Hh
  iframe Hh
  ipureintro
  omega

/-- `keySized`'s bound at a held read at its names (#92 landing 1), from bbolt's and the read buffer's bounds
(`rtHeldN_sizes`). -/
theorem keySizedN (γ : BNames) (P : BParams) (b rtx : Loc) {nm : DBNames} (rv : RView) :
    rtHeldN (GF := GF) γ P b rtx nm rv ⊢ rtHeldN γ P b rtx nm rv ∗
      ⌜(bktOf rv.1 go_etcd_io.etcd.server.v3.storage.schema.keyName).size + (bkOf rv.2.bks (W64 1)).length < 2 ^ 62⌝ := by
  iintro Hh
  ihave ⟨Hh, %Hs⟩ := rtHeldN_sizes γ P b rtx rv go_etcd_io.etcd.server.v3.storage.schema.keyName
    (W64 1) $$ Hh
  iframe Hh
  ipureintro
  omega

/-- `keySized_all` at the parameters `P` (the form the server's and mvccrand's premises had). -/
theorem keySized_at (P : BParams) :
    ⊢ (□ ∀ (γ : BNames) (b : Loc), keySized (GF := GF) γ P b) := by
  iintro !> %γ %b
  iapply keySized_all

/-- A concurrent read transaction's token: its state, the way back to the reader's slot, and
the backend open. -/
def crtTok (γ : BNames) (P : BParams) (b crt rtx : Loc) (nm : DBNames) (rv : RView) (qo : Qp) : IProp GF :=
  iprop(crtSnap γ P b crt rtx nm rv ∗ (crTok γ b -∗ rdTok γ P b) ∗ bOpen γ qo)

/-- The shared read transaction's token: held, and the backend open. -/
def rtTok (γ : BNames) (P : BParams) (b rtx : Loc) (nm : DBNames) (rv : RView) (qo : Qp) : IProp GF :=
  iprop(rtHeldN γ P b rtx nm rv ∗ bOpen γ qo)

/-- A concurrent read transaction's state is well formed. -/
theorem crtSnap_wf (γ : BNames) (P : BParams) (b crt rtx : Loc) {nm : DBNames} (rv : RView) :
    crtSnap (GF := GF) γ P b crt rtx nm rv ⊢ crtSnap γ P b crt rtx nm rv ∗ ⌜rv.2.Wf⌝ := by
  iintro Hc
  iunfold crtSnap at Hc
  icases Hc with ⟨%m, %Pb, %cm, %tm, %wg, %γw, %γo, %γt, %k, %q, %rt, #Hrt, #Htm, Hrb, #Hrtx,
    #Hcm, #Htm', #Hwg, Hown, #Hg, Hsh, #Hintv, #Hwgi, %Hwf⟩
  isplitl
  · iunfold crtSnap
    iexists m, Pb, cm, tm, wg, γw, γo, γt, k, q, rt
    iframe; iframe #
    ipureintro; exact Hwf
  · ipureintro; exact Hwf.1

/-- A concurrent read transaction's single-key read of the `Key` bucket (mvcc's
`keyRangeSpec`). -/
theorem crt_keyRange (hUR : backend.concurrentReadTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    {P : BParams} (hP : bridgeParams P) (γ : BNames) (W Pk : IProp GF) (b crt rtx : Loc) {nm : DBNames}
    (rv : RView) (qo : Qp) (m : Bucket) (hv : keyView (vData P rv) m) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ⊢
      keyRangeSpec ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.concurrentReadTx.ty, #crt⟩
        m (rdB nm rtx) (crtTok γ P b crt rtx nm rv qo) := by
  iintro ⟨#Hpkg, #Hsch⟩
  iunfold keyRangeSpec
  iintro %bk %key %k %dq !> %Φ ⟨#HK, Ht, Hkey⟩ HΦ
  iunfold crtTok at Ht
  icases Ht with ⟨Hsnap, Hback, Ho⟩
  ihave #Hbk := key_isBucket hID hName hSafe bk $$ [$Hsch $HK]
  icases crtSnap_wf γ P b crt rtx rv $$ Hsnap with ⟨Hsnap, %Hwf⟩
  ihave #Hnil : (slice.nil ↦*□ ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  iapply wp_fupd
  wp_apply (hUR γ P W Pk b crt rtx rv bk keyBI key slice.nil k [] dq DFrac.discard (W64 0)
      (by simp) (Or.inr rfl) hP.1) $$ [$Hsnap $Hbk $Hkey $Hnil] as %ks %vs ⟨Hsnap, Hkey, -, Hout⟩
  irevert Hout
  rw [rtRange_single P rv keyBI k (W64 0) hP.1 Hwf, show keyBI.name =
    go_etcd_io.etcd.server.v3.storage.schema.keyName from rfl, vOf_key hP hv]
  iintro Hout
  imod kvsOutRd_keyVals nm rtx ks vs m k $$ Hout with #Hkv
  imodintro
  iapply HΦ
  iframe Hkey Hkv
  iunfold crtTok
  iframe

/-- `readTx.UnsafeRange` at `rtHeld` (its share of bbolt's transaction, `rtHeldN_eq`). -/
theorem rtUR_held (hUR : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (γ : BNames) (P : BParams) (W Pk : IProp GF) (b rt rtx : Loc) {nm : DBNames} (rv : RView) (qo : Qp)
    (bk : GoInterface) (bi : BucketInfo) (key endKey : GoSlice) (kb eb : GoString)
    (dk de : DFrac) (limit : w64) (h1 : endKey = slice.nil ↔ eb = [])
    (h2 : sint.Z (rangeLimit eb limit) ≤ 1 ∨ bi.safe = true) (h3 : P.has bi)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
        isBackend γ P W Pk b Pr ∗ bF go!"readTx" b ↦□ rt ∗ rtHeldN γ P b rtx nm rv ∗ bOpen γ qo ∗
        isBucket bk bi ∗ key ↦*{dk} kb ∗ endKey ↦*{de} eb }}
      (App (App (App (App (Val (rt @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.readTx.ty @!! go!"UnsafeRange"))
        (Val #bk)) (Val #key)) (Val #endKey)) (Val #limit))
    {{ (keys vals : GoSlice), RET (PairV #keys #vals); rtHeldN γ P b rtx nm rv ∗ bOpen γ qo ∗
        key ↦*{dk} kb ∗ endKey ↦*{de} eb ∗ kvsOutRd nm rtx keys vals (rtRange rv bi kb eb limit) }} := by
  have h := hUR γ P W Pk Pr b rt rtx (nm := nm) rv sync.rfrac.half bk bi key endKey kb eb dk de limit h1 h2 h3
  rw [← rtHeldN_eq] at h
  iintro %Φ ⟨#Hpkg, #Hb, #Hrt, Hh, Ho, #Hbk, Hk, He⟩ HΦ
  iapply h $$ %Φ [Hh Hk He]
  · iframe Hh Hk He; iframe #
  inext
  iintro %keys %vals ⟨Hh, Hk, He, Hout⟩
  iapply HΦ
  iframe Hh Ho Hk He Hout

/-- The held shared read transaction's single-key read of the `Key` bucket. -/
theorem rt_keyRange (hUR : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    {P : BParams} (hP : bridgeParams P) (γ : BNames) (W Pk : IProp GF) (b rt rtx : Loc) {nm : DBNames}
    (rv : RView) (qo : Qp) (m : Bucket) (hv : keyView (vData P rv) m)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackend γ P W Pk b Pr ∗ bF go!"readTx" b ↦□ rt ⊢
      keyRangeSpec ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.readTx.ty, #rt⟩
        m (rdB nm rtx) (rtTok γ P b rtx nm rv qo) := by
  iintro ⟨#Hpkg, #Hsch, #Hb, #Hrt⟩
  iunfold keyRangeSpec
  iintro %bk %key %k %dq !> %Φ ⟨#HK, Ht, Hkey⟩ HΦ
  iunfold rtTok at Ht
  icases Ht with ⟨Hh, Ho⟩
  ihave #Hbk := key_isBucket hID hName hSafe bk $$ [$Hsch $HK]
  icases rtHeldN_wf γ P b rtx rv $$ Hh with ⟨Hh, %Hwf⟩
  ihave #Hnil : (slice.nil ↦*□ ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  iapply wp_fupd
  wp_apply (rtUR_held (Pr := Pr) hUR γ P W Pk b rt rtx rv qo bk keyBI key slice.nil k [] dq DFrac.discard (W64 0)
      (by simp) (Or.inr rfl) hP.1) $$ [$Hb $Hrt $Hh $Ho $Hbk $Hkey $Hnil]
      as %ks %vs ⟨Hh, Ho, Hkey, -, Hout⟩
  irevert Hout
  rw [rtRange_single P rv keyBI k (W64 0) hP.1 Hwf, show keyBI.name =
    go_etcd_io.etcd.server.v3.storage.schema.keyName from rfl, vOf_key hP hv]
  iintro Hout
  imod kvsOutRd_keyVals nm rtx ks vs m k $$ Hout with #Hkv
  imodintro
  iapply HΦ
  iframe Hkey Hkv
  iunfold rtTok
  iframe

/-- No key of the `Key` bucket is a compaction key. -/
theorem key_not_fk (k : GoString) : ¬ fkKey keyBI.name k := by
  intro h
  rw [fkKey_iff] at h
  exact absurd h.1 (by decide)

/-- No key of the `Lease` bucket is a compaction key. -/
theorem lease_not_fk (k : GoString) : ¬ fkKey leaseBI.name k := by
  intro h
  rw [fkKey_iff] at h
  exact absurd h.1 (by decide)

/-- A compaction key of the `Meta` bucket is one the backend tracks. -/
theorem fkKey_meta {kn : GoString} (h : metaCompactKey kn) : fkKey metaBI.name kn := by
  unfold metaCompactKey schedKeyBytes finKeyBytes at h
  rw [fkKey_iff]
  exact ⟨rfl, h⟩

/-- **The held shared read transaction's reads of the `Meta` bucket's compaction keys**, with
the client's half of the backend's compaction-key flag at `0` (`bkNoCmpF`) and the reader's
witness of it (`fkRd`): nothing (the backend-compaction stage, 2026-10-29: in place of the axiom
`kbNoCmp_metaNone`). -/
theorem rt_metaNone (hUR : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    {P : BParams} (hP : bridgeParams P) (γ : BNames) (W Pk : IProp GF) (b rt rtx : Loc) {nm : DBNames}
    (rv : RView) (qo : Qp)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackend γ P W Pk b Pr ∗ bF go!"readTx" b ↦□ rt ∗ fkRd γ P rv ∗ bkNoCmpF γ ⊢
      bkNoCmpF γ ∗
        metaReadSpec ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.readTx.ty, #rt⟩
          true (rdB nm rtx) (rtTok γ P b rtx nm rv qo) := by
  unfold bkNoCmpF
  iintro ⟨#Hpkg, #Hsch, #Hb, #Hrt, #Hfk, Hnc⟩
  icases fkRd_absF γ P rv $$ [$Hnc $Hfk] with ⟨Hnc, %Habs⟩
  iframe Hnc
  iunfold metaReadSpec
  iintro %bk %key %kn %dq %Hkn !> %Φ ⟨#HM, Ht, Hkey⟩ HΦ
  iunfold rtTok at Ht
  icases Ht with ⟨Hh, Ho⟩
  ihave #Hbk := meta_isBucket hID hName hSafe bk $$ [$Hsch $HM]
  ihave #Hnil : (slice.nil ↦*□ ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  iapply wp_fupd
  wp_apply (rtUR_held (Pr := Pr) hUR γ P W Pk b rt rtx rv qo bk metaBI key slice.nil kn [] dq DFrac.discard (W64 0)
      (by simp) (Or.inl (by simp [rangeLimit])) hP.2.1) $$ [$Hb $Hrt $Hh $Ho $Hbk $Hkey $Hnil]
      as %ks %vs ⟨Hh, Ho, Hkey, -, Hout⟩
  irevert Hout
  rw [rtRange_fkAbs (W64 0) Habs hP.2.1 (fkKey_meta Hkn)]
  iintro Hout
  imod kvsOutRd_nil _ nm rtx ks vs $$ Hout with ⟨#Hk, #Hv⟩
  imodintro
  iapply HΦ
  iframe Hkey
  isplitl [Hh Ho]
  · iunfold rtTok; iframe
  ileft
  iframe Hk Hv

/-- **The held shared read transaction's reads of the `Meta` bucket's compaction keys**, with the
backend's bit of their values at `true` (`fkV`: question 4, 2026-10-29) and the reader's witness
(`fkRd`): nothing, or the key with a value the store writes there (`metaRevVal`, the backend's
well-formed values: `hFV`), its slices readable under the reader's token. -/
theorem rt_metaWf (hUR : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    {P : BParams} (hP : bridgeParams P) (hFV : ∀ v, P.FV v → metaRevVal v)
    (γ : BNames) (W Pk : IProp GF) (b rt rtx : Loc) {nm : DBNames} (rv : RView) (qo : Qp)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackend γ P W Pk b Pr ∗ bF go!"readTx" b ↦□ rt ∗ fkRd γ P rv ∗ fkV γ true ⊢
      metaReadSpec ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.readTx.ty, #rt⟩
        false (rdB nm rtx) (rtTok γ P b rtx nm rv qo) := by
  iintro ⟨#Hpkg, #Hsch, #Hb, #Hrt, #Hfk, #Hfv⟩
  ihave %Hwfv := fkRd_wf γ P rv $$ [$Hfv $Hfk]
  iunfold metaReadSpec
  iintro %bk %key %kn %dq %Hkn !> %Φ ⟨#HM, Ht, Hkey⟩ HΦ
  iunfold rtTok at Ht
  icases Ht with ⟨Hh, Ho⟩
  ihave #Hbk := meta_isBucket hID hName hSafe bk $$ [$Hsch $HM]
  ihave #Hnil : (slice.nil ↦*□ ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  iapply wp_fupd
  wp_apply (rtUR_held hUR γ P W Pk b rt rtx rv qo bk metaBI key slice.nil kn [] dq DFrac.discard (W64 0)
      (by simp) (Or.inl (by simp [rangeLimit])) hP.2.1 (Pr := Pr)) $$ [$Hb $Hrt $Hh $Ho $Hbk $Hkey $Hnil]
      as %ks %vs ⟨Hh, Ho, Hkey, -, Hout⟩
  icases rtHeldN_wf γ P b rtx rv $$ Hh with ⟨Hh, %HrW⟩
  irevert Hout
  rw [rtRange_single P rv metaBI kn (W64 0) hP.2.1 HrW]
  cases hvo : vOf P rv metaBI.name kn with
  | none =>
    dsimp only
    iintro Hout
    imod kvsOutRd_nil _ nm rtx ks vs $$ Hout with ⟨#Hk, #Hv⟩
    imodintro
    iapply HΦ
    iframe Hkey
    isplitl [Hh Ho]
    · iunfold rtTok; iframe
    ileft
    iframe Hk Hv
  | some v =>
    have hv : metaRevVal v := hFV v (fkWfRv_vOf Hwfv hP.2.1 (fkKey_meta Hkn) hvo)
    dsimp only
    iintro Hout
    imod kvsOutRd_single _ nm rtx ks vs kn v $$ Hout with ⟨%ksl, %vsl, #Hk, #Hrk1, #Hv, #Hrv1⟩
    imodintro
    iapply HΦ
    iframe Hkey
    isplitl [Hh Ho]
    · iunfold rtTok; iframe
    iright
    iexists ksl, vsl, v
    iframe Hk Hv Hrk1 Hrv1
    ipureintro; exact ⟨rfl, hv⟩

end readers

/-! ## The range of a safe bucket -/

section range
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [schema_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

/-- **The held shared read transaction's walk of the `Key` bucket** (the backend-model predicate
stage, 2026-12-05; `store.hashByRev`): under the held transaction alone (`rtHeld`, no open share: the
late-reader stage, 2026-12-05, a late reader having given its share back), `UnsafeForEach(schema.Key,
fn)` visits the walk's entries (`rtForEach`), each key and value lent from the transaction (half its
share each, `rdB_acc`), and with the bit `fkV` every key is a revision key (`P.KV`, `bucketKeyOk`). -/
theorem rt_keyWalk (hFE : backend.readTx.UnsafeForEach.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    {P : BParams} (hP : bridgeParams P) (γ : BNames) (W Pk : IProp GF) (b rt rtx : Loc)
    (rv : RView)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackend γ P W Pk b Pr ∗ bF go!"readTx" b ↦□ rt ∗ fkRd γ P rv ∗ fkV γ true ⊢
      ⌜∀ e ∈ rtForEach rv keyBI, mvcc.bucketKeyOk e.1⌝ ∗
        mvcc.keyForEach (GoInterface.ok
          ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.readTx.ty, #rt⟩)
          (rtHeld γ P b rtx rv) (rtForEach rv keyBI) := by
  iintro ⟨#Hpkg, #Hsch, #Hb, #Hrt, #Hfk, #Hfv⟩
  ihave %Hwfv := fkRd_wf γ P rv $$ [$Hfv $Hfk]
  isplitr
  · ipureintro
    intro e he
    have hsb : P.SB keyBI.name = true := by rw [hP.2.2.2.1]; decide
    exact (hP.2.2.2.2.2.2 e.1).1 ((entWfRv_rtForEach Hwfv hP.1 e he).2 hsb)
  iunfold mvcc.keyForEach
  iexists _
  isplitr
  · ipureintro; rfl
  iintro !> %bk %I %E %fn !> %Φ ⟨#HK, Hh, HI, #Hvis⟩ HΦ
  ihave #Hbk := key_isBucket hID hName hSafe bk $$ [$Hsch $HK]
  rw [rtHeld_eq] at *
  iunfold rtHeldF at Hh
  icases Hh with ⟨%nm, Hh⟩
  wp_apply (hFE γ P W Pk Pr b rt rtx rv sync.rfrac.half bk keyBI fn I E) $$ [$Hpkg $Hb $Hrt $Hh $Hbk $HI]
    as %err ⟨Hh, Hr⟩
  · iintro !> %i %e %k %v %Hi
    iintro %Φ' !> ⟨HI, Hlive, Hk, Hv⟩ HΦ'
    have hf := (txLive_fractional (GF := GF) rtx nm (bbolt.TxView.ro rv.1)).fractional
      sync.rfrac.half.half sync.rfrac.half.half
    rw [Qp.half_add_half] at hf
    icases hf.1 $$ Hlive with ⟨Hl1, Hl2⟩
    icases rdB_acc nm rtx k e.1 _ _ $$ [$Hk $Hl1] with ⟨%dq1, Hs1, Hc1⟩
    icases rdB_acc nm rtx v e.2 _ _ $$ [$Hv $Hl2] with ⟨%dq2, Hs2, Hc2⟩
    ihave Hvi := Hvis $$ %i %e.1 %e.2 %k %v %dq1 %dq2 %Hi
    wp_apply Hvi $$ [$HI $Hs1 $Hs2] as %err' ⟨Hs1, Hs2, Hr⟩
    ispecialize Hc1 $$ Hs1
    ispecialize Hc2 $$ Hs2
    ihave Hlive := hf.2 $$ [$Hc1 $Hc2]
    iapply HΦ'
    iframe
  iapply HΦ
  iframe
  iunfold rtHeldF
  iexists nm
  iexact Hh

/-- The entries of a key-sorted list with a key in `[klo, khi)`, as `Range` and the cursor
loop take them (the first not below `klo`, while below `khi`). -/
def window (es : List Ent) (klo khi : GoString) : List Ent :=
  (es.dropWhile (fun e => decide (strLt e.1 klo))).takeWhile (fun e => decide (strLt e.1 khi))

theorem window_sublist (es : List Ent) (klo khi : GoString) : (window es klo khi).Sublist es :=
  (List.takeWhile_sublist _).trans (List.dropWhile_sublist _)

theorem not_strLt_iff_le (a b : GoString) : ¬ strLt a b ↔ go.GoStringLe b a := by
  constructor
  · intro h
    rcases strLt_total h with h | h
    · exact Or.inl h.symm
    · exact Or.inr h
  · intro h h'
    rcases h with h | h
    · subst h; exact go.goStringLt_irrefl _ h'
    · exact go.goStringLt_asymm h h'

theorem mem_takeWhile_sorted {es : List Ent} (hs : entsSorted es) (khi : GoString) (e : Ent) :
    e ∈ es.takeWhile (fun e => decide (strLt e.1 khi)) ↔ e ∈ es ∧ strLt e.1 khi := by
  induction es with
  | nil => simp
  | cons a t ih =>
    have ht : entsSorted t := (List.pairwise_cons.1 hs).2
    have hall : ∀ y ∈ t, strLt a.1 y.1 := (List.pairwise_cons.1 hs).1
    rw [List.takeWhile_cons]
    by_cases hq : strLt a.1 khi
    · simp only [decide_eq_true hq, ↓reduceIte, List.mem_cons, ih ht]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Or.inl rfl, hq⟩
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, h2⟩
    · simp only [decide_eq_false hq, Bool.false_eq_true, ↓reduceIte, List.not_mem_nil, false_iff,
        not_and, List.mem_cons]
      rintro (rfl | h1) h2
      · exact hq h2
      · have := hall e h1
        rcases strLt_total hq with h3 | h3
        · rw [h3] at this; exact go.goStringLt_asymm this h2
        · exact go.goStringLt_asymm (go.goStringLt_trans h3 this) h2

theorem mem_dropWhile_sorted {es : List Ent} (hs : entsSorted es) (klo : GoString) (e : Ent) :
    e ∈ es.dropWhile (fun e => decide (strLt e.1 klo)) ↔ e ∈ es ∧ ¬ strLt e.1 klo := by
  induction es with
  | nil => simp
  | cons a t ih =>
    have ht : entsSorted t := (List.pairwise_cons.1 hs).2
    have hall : ∀ y ∈ t, strLt a.1 y.1 := (List.pairwise_cons.1 hs).1
    rw [List.dropWhile_cons]
    by_cases hp : strLt a.1 klo
    · simp only [decide_eq_true hp, ↓reduceIte, ih ht, List.mem_cons]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact absurd hp h2
        · exact ⟨h1, h2⟩
    · simp only [decide_eq_false hp, Bool.false_eq_true, ↓reduceIte, List.mem_cons]
      constructor
      · rintro (rfl | h1)
        · exact ⟨Or.inl rfl, hp⟩
        · refine ⟨Or.inr h1, fun h2 => ?_⟩
          have := hall e h1
          rcases strLt_total hp with h3 | h3
          · rw [← h3] at h2; exact go.goStringLt_asymm this h2
          · exact go.goStringLt_asymm (go.goStringLt_trans h3 this) h2
      · rintro ⟨h1, -⟩; exact h1

/-- The window of a sorted list: its entries with a key in `[klo, khi)`. -/
theorem mem_window {es : List Ent} (hs : entsSorted es) (klo khi : GoString) (e : Ent) :
    e ∈ window es klo khi ↔ e ∈ es ∧ go.GoStringLe klo e.1 ∧ strLt e.1 khi := by
  unfold window
  rw [mem_takeWhile_sorted (hs.sublist (List.dropWhile_sublist _)), mem_dropWhile_sorted hs,
    not_strLt_iff_le, and_assoc]

/-- `bbRange` of a range (an end key) is the window, at most `limit`. -/
theorem bbRange_window (es : List Ent) (klo khi : GoString) (lim : w64) (hne : khi ≠ []) :
    bbRange es klo khi lim = (window es klo khi).take (sint.Z lim).toNat := by
  unfold bbRange window
  split
  · rename_i h; rw [h]; simp
  · rename_i e rest h
    rw [h, if_neg hne]

/-- The cursor's range (an end key) is the window, at most `limit` (all if `limit ≤ 0`). -/
theorem cursorRange_window (es : List Ent) (klo khi : GoString) (lim : w64) (hne : khi ≠ []) :
    cursorRange es klo khi lim = (window es klo khi).take
      (if sint.Z lim ≤ 0 then 2 ^ 63 - 1 else (sint.Z lim).toNat) := by
  unfold cursorRange window seekIdx
  simp only [hne, ↓reduceIte]
  have hd : ∀ l : List Ent, l.drop (l.takeWhile (fun e => decide (strLt e.1 klo))).length =
      l.dropWhile (fun e => decide (strLt e.1 klo)) := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.takeWhile_cons, List.dropWhile_cons]
      split <;> simp [ih]
  rw [hd es]

/-- In a sorted list, the newest value of a key is its value. -/
theorem lastVal_sorted {es : List Ent} (hs : entsSorted es) (k v : GoString) :
    lastVal es k = some v ↔ (k, v) ∈ es := by
  induction es with
  | nil => simp [lastVal]
  | cons a t ih =>
    have ht : entsSorted t := (List.pairwise_cons.1 hs).2
    have hall : ∀ y ∈ t, strLt a.1 y.1 := (List.pairwise_cons.1 hs).1
    rw [lastVal_cons, List.mem_cons]
    by_cases ha : a.1 = k
    · have hnone : lastVal t k = none := by
        apply lastVal_eq_none
        intro e he hek
        have := hall e he
        rw [hek, ha] at this
        exact go.goStringLt_irrefl _ this
      rw [hnone, Option.none_or, if_pos ha]
      constructor
      · intro h; left; obtain ⟨a1, a2⟩ := a; simp only at ha; subst ha; cases h; rfl
      · rintro (h | h)
        · rw [← h]
        · have := hall _ h
          simp only at this; rw [ha] at this; exact absurd this (go.goStringLt_irrefl _)
    · rw [if_neg ha, Option.or_none, ih ht]
      constructor
      · intro h; exact Or.inr h
      · rintro (h | h)
        · rw [← h] at ha; exact absurd rfl ha
        · exact h

theorem mem_bktEnts (m : BktData) (e : Ent) : e ∈ bktEnts m ↔ m.lookup e.1 = some e.2 := by
  unfold bktEnts
  rw [(List.mergeSort_perm m.toList entLe).mem_iff]
  exact GMap.mem_toList m e.1 e.2

theorem bktEnts_length (m : BktData) : (bktEnts m).length = m.size := by
  unfold bktEnts GMap.size
  exact List.length_mergeSort _

theorem dget_bktOf (D : Data) (n k : GoString) : dget D n k = (bktOf D n).lookup k := by
  unfold dget bktOf
  cases D.lookup n <;> rfl

/-- The Key bucket is append-only between compactions. All read-buffer
keys are strictly above the committed keys, so UnsafeForEach skips no
committed entry and its two passes form a single ordered walk. -/
theorem rtForEach_key {P : BParams} (hP : bridgeParams P) {rv : RView}
    (hR : rv.2.Wf) (hs : safeRv P rv) {m : Bucket} (hv : keyView (vData P rv) m) :
    entsSorted (rtForEach rv keyBI) ∧
    ∀ k v, (k, v) ∈ rtForEach rv keyBI ↔ m.lookup k = some v := by
  let C := bktOf rv.1 go_etcd_io.etcd.server.v3.storage.schema.keyName
  let R := bkOf rv.2.bks (W64 1)
  have hk := hP.1
  unfold BParams.has keyBI at hk
  simp only at hk
  have hsafe : ∀ k v, C.lookup k = some v → ∀ e ∈ R, strLt k e.1 := by
    intro k v hc e he
    exact hs _ _ hk (by rw [hP.2.2.2.1]; simp) k v e hc he
  have hRsort : entsSorted R := by
    unfold R bkOf
    cases h : rv.2.bks.lookup (W64 1) with
    | none => exact entsSorted_nil
    | some es => exact hR _ es h
  have hmiss : ∀ k v, C.lookup k = some v → k ∉ R.map Prod.fst := by
    intro k v hc hm
    obtain ⟨e, he, rfl⟩ := List.mem_map.mp hm
    exact go.goStringLt_irrefl _ (hsafe _ _ hc e he)
  have heq : rtForEach rv keyBI = bktEnts C ++ R := by
    change (bktEnts C).filter (fun e => decide (e.1 ∉ R.map Prod.fst)) ++ R = _
    congr 1
    apply List.filter_eq_self.mpr
    intro e he
    exact decide_eq_true (hmiss _ _ ((mem_bktEnts C e).mp he))
  rw [heq]
  constructor
  · apply List.pairwise_append.mpr
    exact ⟨bktEnts_sorted _, hRsort, fun a ha b hb =>
      hsafe _ _ ((mem_bktEnts C a).mp ha) b hb⟩
  · intro k v
    have hm : m.lookup k = (lastVal R k).or (C.lookup k) := by
      rw [← vOf_key hP hv k]
      unfold vOf ovB
      rw [hk, Option.bind_some, dget_bktOf]
    rw [List.mem_append, mem_bktEnts, hm, ← lastVal_sorted hRsort]
    simp only
    cases hr : lastVal R k with
    | none => simp
    | some w =>
      have hn : C.lookup k ≠ some v := fun hc =>
        hmiss k v hc (List.mem_map.mpr ⟨(k, w), (lastVal_sorted hRsort k w).mp hr, rfl⟩)
      simp [hn]

/-- Two sorted windows, the first's keys below the second's, of a bucket whose entries are the
second list's over the first's: the bucket's range. -/
theorem windows_range (Cs Rs : List Ent) (C : BktData) (m : Bucket) (klo khi : GoString)
    (hCs : ∀ e, e ∈ Cs ↔ C.lookup e.1 = some e.2) (hCsort : entsSorted Cs)
    (hRsort : entsSorted Rs) (hm : ∀ k, m.lookup k = (lastVal Rs k).or (C.lookup k))
    (hsafe : ∀ (kc vc : GoString) (e : Ent), C.lookup kc = some vc → e ∈ Rs → strLt kc e.1) :
    window Cs klo khi ++ window Rs klo khi = bucketRange m klo khi := by
  symm
  apply (bucketRange_eq_iff m klo khi _).2
  have hcross : ∀ a ∈ window Cs klo khi, ∀ b ∈ window Rs klo khi, strLt a.1 b.1 := by
    intro a ha b hb
    have ha' := (hCs a).1 ((window_sublist _ _ _).subset ha)
    exact hsafe a.1 a.2 b ha' ((window_sublist _ _ _).subset hb)
  constructor
  · rw [List.map_append, List.pairwise_append]
    refine ⟨?_, ?_, ?_⟩
    · exact List.pairwise_map.2 (hCsort.sublist (window_sublist _ _ _))
    · exact List.pairwise_map.2 (hRsort.sublist (window_sublist _ _ _))
    · intro a ha b hb
      obtain ⟨a', ha', rfl⟩ := List.mem_map.1 ha
      obtain ⟨b', hb', rfl⟩ := List.mem_map.1 hb
      exact hcross a' ha' b' hb'
  · intro k v
    rw [List.mem_append, mem_window hCsort, mem_window hRsort, hm, hCs]
    simp only
    constructor
    · rintro (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩)
      · refine ⟨?_, h2, h3⟩
        have : lastVal Rs k = none := by
          apply lastVal_eq_none
          intro e he hek
          have := hsafe k v e h1 he
          rw [hek] at this
          exact go.goStringLt_irrefl _ this
        rw [this, Option.none_or, h1]
      · refine ⟨?_, h2, h3⟩
        rw [(lastVal_sorted hRsort k v).2 h1, Option.some_or]
    · rintro ⟨h1, h2, h3⟩
      cases hl : lastVal Rs k with
      | some v' =>
        rw [hl, Option.some_or] at h1
        cases h1
        exact Or.inr ⟨(lastVal_sorted hRsort k _).1 hl, h2, h3⟩
      | none =>
        rw [hl, Option.none_or] at h1
        exact Or.inl ⟨h1, h2, h3⟩

/-- **A limited range of a safe `Key` bucket** in a readers' state is a sublist of the bucket's
range: a prefix of bbolt's window, then a prefix of the read buffer's (the restore plan's R4b). -/
theorem rtRange_sublist {P : BParams} (hP : bridgeParams P) {rv : RView} (hR : rv.2.Wf)
    (hs : keySafe rv) {m : Bucket} (hv : keyView (vData P rv) m) (klo khi : GoString)
    (hne : khi ≠ []) (lim : w64) :
    (rtRange rv keyBI klo khi lim).Sublist (bucketRange m klo khi) := by
  have hk := hP.1
  unfold BParams.has keyBI at hk
  simp only at hk
  have hRsort : entsSorted (bkOf rv.2.bks (W64 1)) := by
    unfold bkOf
    cases h : rv.2.bks.lookup (W64 1) with
    | none => exact entsSorted_nil
    | some es => exact hR _ es h
  have hm : ∀ k, m.lookup k = (lastVal (bkOf rv.2.bks (W64 1)) k).or
      ((bktOf rv.1 go_etcd_io.etcd.server.v3.storage.schema.keyName).lookup k) := by
    intro k
    rw [← vOf_key hP hv k]
    unfold vOf ovB
    rw [hk, Option.bind_some, dget_bktOf]
  have hwin := windows_range (bktEnts (bktOf rv.1 go_etcd_io.etcd.server.v3.storage.schema.keyName))
    (bkOf rv.2.bks (W64 1)) (bktOf rv.1 go_etcd_io.etcd.server.v3.storage.schema.keyName) m klo khi
    (mem_bktEnts _) (bktEnts_sorted _) hRsort hm hs.1
  rw [← hwin]
  unfold rtRange
  simp only [show keyBI.id = W64 1 from rfl,
    show keyBI.name = go_etcd_io.etcd.server.v3.storage.schema.keyName from rfl]
  rw [bbRange_window _ _ _ _ hne]
  split
  · exact (List.take_sublist _ _).trans (List.sublist_append_right _ _)
  · rw [cursorRange_window _ _ _ _ hne]
    exact (List.take_sublist _ _).append (List.take_sublist _ _)

/-- **A limited range of a `Key` bucket over a clean read buffer** (nothing off the hook's
buckets, `rbClean`) is the range's first `limit` entries: bbolt's window alone (the restore
plan's R5a; with entries in the buffer it is not, `nonissues/etcd-unsafe-range-limit-buffer.md`). -/
theorem rtRange_clean {P : BParams} (hP : bridgeParams P) {rv : RView} (hR : rv.2.Wf)
    (hs : keySafe rv) {m : Bucket} (hv : keyView (vData P rv) m) (hcl : rbClean P rv.2)
    (klo khi : GoString) (hne : khi ≠ []) (lim : w64) (hlim : 0 < sint.Z lim) :
    rtRange rv keyBI klo khi lim = (bucketRange m klo khi).take (sint.Z lim).toNat := by
  have hk := hP.1
  unfold BParams.has keyBI at hk
  simp only at hk
  have hb0 : bkOf rv.2.bks (W64 1) = [] := hcl _ _ hk (key_not_HB hP)
  have hm : ∀ k, m.lookup k = (lastVal (bkOf rv.2.bks (W64 1)) k).or
      ((bktOf rv.1 go_etcd_io.etcd.server.v3.storage.schema.keyName).lookup k) := by
    intro k
    rw [← vOf_key hP hv k]
    unfold vOf ovB
    rw [hk, Option.bind_some, dget_bktOf]
  have hwin := windows_range (bktEnts (bktOf rv.1 go_etcd_io.etcd.server.v3.storage.schema.keyName))
    (bkOf rv.2.bks (W64 1)) (bktOf rv.1 go_etcd_io.etcd.server.v3.storage.schema.keyName) m klo khi
    (mem_bktEnts _) (bktEnts_sorted _) (by rw [hb0]; exact entsSorted_nil) hm hs.1
  rw [hb0] at hwin
  have hw0 : window ([] : List Ent) klo khi = [] := by unfold window; rfl
  rw [hw0, List.append_nil] at hwin
  rw [← hwin]
  unfold rtRange rangeLimit
  simp only [show keyBI.id = W64 1 from rfl,
    show keyBI.name = go_etcd_io.etcd.server.v3.storage.schema.keyName from rfl, hne,
    ↓reduceIte, show ¬ sint.Z lim ≤ 0 from by omega, hb0]
  have hbb : bbRange ([] : List Ent) klo khi lim = [] := by unfold bbRange; rfl
  rw [hbb]
  simp only [List.length_nil, List.append_nil]
  rw [if_neg (by omega), cursorRange_window _ _ _ _ hne]
  have hl0 : lim - W64 (0 : Nat) = lim := by word
  rw [hl0, if_neg (by omega)]

/-- **A range of a safe `Key` bucket** in a readers' state is the bucket's range: bbolt's
window then the read buffer's, the latter's keys above the former's. -/
theorem rtRange_safe {P : BParams} (hP : bridgeParams P) {rv : RView} (hR : rv.2.Wf)
    (hs : keySafe rv) {m : Bucket} (hv : keyView (vData P rv) m) (klo khi : GoString)
    (hne : khi ≠ []) :
    rtRange rv keyBI klo khi (W64 0) = bucketRange m klo khi := by
  have hk := hP.1
  unfold BParams.has keyBI at hk
  simp only at hk
  have hRsort : entsSorted (bkOf rv.2.bks (W64 1)) := by
    unfold bkOf
    cases h : rv.2.bks.lookup (W64 1) with
    | none => exact entsSorted_nil
    | some es => exact hR _ es h
  have hm : ∀ k, m.lookup k = (lastVal (bkOf rv.2.bks (W64 1)) k).or
      ((bktOf rv.1 go_etcd_io.etcd.server.v3.storage.schema.keyName).lookup k) := by
    intro k
    rw [← vOf_key hP hv k]
    unfold vOf ovB
    rw [hk, Option.bind_some, dget_bktOf]
  have hwin := windows_range (bktEnts (bktOf rv.1 go_etcd_io.etcd.server.v3.storage.schema.keyName))
    (bkOf rv.2.bks (W64 1)) (bktOf rv.1 go_etcd_io.etcd.server.v3.storage.schema.keyName) m klo khi
    (mem_bktEnts _) (bktEnts_sorted _) hRsort hm hs.1
  have hlen := hs.2
  rw [← bktEnts_length] at hlen
  have hwR := (window_sublist (bkOf rv.2.bks (W64 1)) klo khi).length_le
  have hwC := (window_sublist (bktEnts (bktOf rv.1
    go_etcd_io.etcd.server.v3.storage.schema.keyName)) klo khi).length_le
  have hlim : rangeLimit khi (W64 0) = W64 (2 ^ 63 - 1) := by
    unfold rangeLimit; simp [hne]
  have hlimZ : sint.Z (W64 (2 ^ 63 - 1)) = 2 ^ 63 - 1 := by rfl
  unfold rtRange
  simp only [hlim, show keyBI.id = W64 1 from rfl,
    show keyBI.name = go_etcd_io.etcd.server.v3.storage.schema.keyName from rfl]
  rw [bbRange_window _ _ _ _ hne, hlimZ]
  rw [List.take_of_length_le (by
    have : ((2 : Int) ^ 63 - 1).toNat = 2 ^ 63 - 1 := rfl
    rw [this]; omega)]
  rw [if_neg (by omega), cursorRange_window _ _ _ _ hne]
  have hz : sint.Z (W64 (2 ^ 63 - 1) - W64 ((window (bkOf rv.2.bks (W64 1)) klo khi).length)) =
      2 ^ 63 - 1 - (window (bkOf rv.2.bks (W64 1)) klo khi).length := by
    have : ((window (bkOf rv.2.bks (W64 1)) klo khi).length : Int) < 2 ^ 62 := by omega
    word
  rw [hz, if_neg (by omega), List.take_of_length_le (by omega)]
  exact hwin

end range

/-! ## The slices of a range read -/

section rangeSlices
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- The zipped read slices of the keys and the values, by index. -/
theorem zip_pairs (γd : DBNames) (rtx : Loc) : ∀ (l : List Ent) (ks vs : List GoSlice),
    ks.length = l.length → vs.length = l.length →
    ([∗list] x ∈ ks.zip (l.map Prod.fst), rdB (GF := GF) γd rtx x.1 x.2) ∗
      ([∗list] x ∈ vs.zip (l.map Prod.snd), rdB γd rtx x.1 x.2) ⊢
      [∗list] i ↦ p ∈ l, ∃ ksl vsl : GoSlice, ⌜ks[i]? = some ksl ∧ vs[i]? = some vsl⌝ ∗
        □ rdB γd rtx ksl p.1 ∗ □ rdB γd rtx vsl p.2 := by
  intro l
  induction l with
  | nil =>
    intro ks vs _ _
    iintro -
    iapply BigSepL.bigSepL_nil.2
    iempintro
  | cons p l ih =>
    intro ks vs hk hv
    cases ks with
    | nil => simp at hk
    | cons k0 ks =>
      cases vs with
      | nil => simp at hv
      | cons v0 vs =>
        simp only [List.length_cons, Nat.add_right_cancel_iff] at hk hv
        simp only [List.map_cons, List.zip_cons_cons]
        iintro ⟨#Hk, #Hv⟩
        icases BigSepL.bigSepL_cons.1 $$ Hk with ⟨#Hk0, #Hk⟩
        icases BigSepL.bigSepL_cons.1 $$ Hv with ⟨#Hv0, #Hv⟩
        iapply BigSepL.bigSepL_cons.2
        isplitl []
        · iexists k0, v0
          isplitl []
          · ipureintro; exact ⟨rfl, rfl⟩
          iframe Hk0 Hv0
        ihave #Hrest := (ih ks vs hk hv) $$ [$Hk $Hv]
        have hmono := BigSepL.bigSepL_mono (PROP := IProp GF) (l := l)
          (Φ := fun i (p : Ent) => iprop(∃ ksl vsl : GoSlice, ⌜ks[i]? = some ksl ∧ vs[i]? = some vsl⌝ ∗
            □ rdB γd rtx ksl p.1 ∗ □ rdB γd rtx vsl p.2))
          (Ψ := fun i (p : Ent) => iprop(∃ ksl vsl : GoSlice,
            ⌜(k0 :: ks)[i + 1]? = some ksl ∧ (v0 :: vs)[i + 1]? = some vsl⌝ ∗
            □ rdB γd rtx ksl p.1 ∗ □ rdB γd rtx vsl p.2))
          (fun {i x} _ => by
            iintro ⟨%ksl, %vsl, %Hi, #H1, #H2⟩
            iexists ksl, vsl
            iframe H1 H2
            ipureintro; exact Hi)
        iapply hmono $$ Hrest

/-- A range read, its slices made read-only: mvcc's `pairVals`. -/
theorem kvsOutRd_pairVals (γd : DBNames) (rtx : Loc) (keys vals : GoSlice) (res : List Ent) :
    kvsOutRd (GF := GF) γd rtx keys vals res ⊢ |==> pairVals (rdB γd rtx) keys vals res := by
  iintro H
  iunfold kvsOutRd at H
  icases H with ⟨%ks, %vs, Hk, -, Hv, -, #Hrk, #Hrv⟩
  ihave %Hlk := rdSlices_length γd rtx ks _ $$ Hrk
  ihave %Hlv := rdSlices_length γd rtx vs _ $$ Hrv
  simp only [List.length_map] at Hlk Hlv
  iunfold rdSlices at Hrk Hrv
  icases Hrk with ⟨-, #Hrk⟩
  icases Hrv with ⟨-, #Hrv⟩
  imod ownSlice_persist $$ Hk with #Hk
  imod ownSlice_persist $$ Hv with #Hv
  imodintro
  iunfold pairVals
  iexists ks, vs
  iframe Hk Hv
  isplitl []
  · ipureintro; exact ⟨Hlk, Hlv⟩
  iapply zip_pairs γd rtx res ks vs Hlk Hlv $$ [$Hrk $Hrv]

end rangeSlices

/-! ## The read transactions as mvcc's snapshots -/

section snaps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [schema_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

/-- A non-empty end key is not the nil slice. -/
theorem endKey_nil_iff (hi : GoSlice) (khi : GoString) (dq : DFrac) (hne : khi ≠ []) :
    (hi ↦*{dq} khi : IProp GF) ⊢ ⌜hi = slice.nil ↔ khi = []⌝ := by
  iintro Hhi
  ihave %Hlen := ownSlice_len _ _ _ $$ Hhi
  ipureintro
  constructor
  · intro h
    subst h
    have : khi.length = 0 := by rw [Hlen.1]; rfl
    exact absurd (List.length_eq_zero_iff.1 this) hne
  · intro h; exact absurd h hne

/-- The held shared read transaction's range read of a safe `Key` bucket. -/
theorem rt_rangeRead (hUR : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    {P : BParams} (hP : bridgeParams P) (γ : BNames) (W Pk : IProp GF) (b rt rtx : Loc) {nm : DBNames}
    (rv : RView) (qo : Qp) (m : Bucket) (hv : keyView (vData P rv) m)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackend γ P W Pk b Pr ∗ bF go!"readTx" b ↦□ rt ∗ keySized γ P b ⊢
      keyRangeReadSpec ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.readTx.ty, #rt⟩
        m (rdB nm rtx) (rtTok γ P b rtx nm rv qo) := by
  iintro ⟨#Hpkg, #Hsch, #Hb, #Hrt, #Hsafe⟩
  iunfold keyRangeReadSpec
  iintro %bk %lo %hi %klo %khi %dqlo %dqhi !> %Φ ⟨#HK, Ht, Hlo, Hhi, %Hne⟩ HΦ
  iunfold rtTok at Ht
  icases Ht with ⟨Hh, Ho⟩
  ihave #Hbk := key_isBucket hID hName hSafe bk $$ [$Hsch $HK]
  icases rtHeldN_wf γ P b rtx rv $$ Hh with ⟨Hh, %Hwf⟩
  icases rtHeldN_safe γ P b rtx rv $$ Hh with ⟨Hh, %Hsf⟩
  iunfold keySized at Hsafe
  icases keySizedN γ P b rtx rv $$ Hh with ⟨Hh, %Hsz⟩
  have Hks := keySafe_of hP Hsf Hsz
  ihave %Hiff := endKey_nil_iff hi khi dqhi Hne $$ Hhi
  iapply wp_fupd
  wp_apply (rtUR_held (Pr := Pr) hUR γ P W Pk b rt rtx rv qo bk keyBI lo hi klo khi dqlo dqhi (W64 0) Hiff
      (Or.inr rfl) hP.1) $$ [$Hb $Hrt $Hh $Ho $Hbk $Hlo $Hhi] as %ks %vs ⟨Hh, Ho, Hlo, Hhi, Hout⟩
  irevert Hout
  rw [rtRange_safe hP Hwf Hks hv klo khi Hne]
  iintro Hout
  imod kvsOutRd_pairVals nm rtx ks vs _ $$ Hout with #Hkv
  imodintro
  iapply HΦ
  iframe Hlo Hhi
  iunfold rangeVals
  iframe Hkv
  iunfold rtTok
  iframe

/-- The held shared read transaction's limited range read of a safe `Key` bucket (R4b). -/
theorem rt_rangeLim (hUR : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    {P : BParams} (hP : bridgeParams P) (γ : BNames) (W Pk : IProp GF) (b rt rtx : Loc) {nm : DBNames}
    (rv : RView) (qo : Qp) (m : Bucket) (hv : keyView (vData P rv) m) (cl : Bool)
    (hcl : cl = true → rbClean P rv.2)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackend γ P W Pk b Pr ∗ bF go!"readTx" b ↦□ rt ∗ keySized γ P b ⊢
      keyRangeLimSpec ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.readTx.ty, #rt⟩
        m (rdB nm rtx) (rtTok γ P b rtx nm rv qo) cl := by
  iintro ⟨#Hpkg, #Hsch, #Hb, #Hrt, #Hsafe⟩
  iunfold keyRangeLimSpec
  iintro %bk %lo %hi %klo %khi %dqlo %dqhi %lim !> %Φ ⟨#HK, Ht, Hlo, Hhi, %Hne⟩ HΦ
  iunfold rtTok at Ht
  icases Ht with ⟨Hh, Ho⟩
  ihave #Hbk := key_isBucket hID hName hSafe bk $$ [$Hsch $HK]
  icases rtHeldN_wf γ P b rtx rv $$ Hh with ⟨Hh, %Hwf⟩
  icases rtHeldN_safe γ P b rtx rv $$ Hh with ⟨Hh, %Hsf⟩
  iunfold keySized at Hsafe
  icases keySizedN γ P b rtx rv $$ Hh with ⟨Hh, %Hsz⟩
  have Hks := keySafe_of hP Hsf Hsz
  ihave %Hiff := endKey_nil_iff hi khi dqhi Hne $$ Hhi
  iapply wp_fupd
  wp_apply (rtUR_held (Pr := Pr) hUR γ P W Pk b rt rtx rv qo bk keyBI lo hi klo khi dqlo dqhi lim Hiff
      (Or.inr rfl) hP.1) $$ [$Hb $Hrt $Hh $Ho $Hbk $Hlo $Hhi] as %ks %vs ⟨Hh, Ho, Hlo, Hhi, Hout⟩
  imod kvsOutRd_pairVals nm rtx ks vs _ $$ Hout with #Hkv
  imodintro
  iapply HΦ
  iframe Hlo Hhi
  iunfold rtTok
  iframe Hh Ho
  iexists _
  iframe Hkv
  ipureintro
  exact ⟨rtRange_sublist hP Hwf Hks hv klo khi Hne lim,
    fun hc hl => rtRange_clean hP Hwf Hks hv (hcl hc) klo khi Hne lim hl⟩


/-- `rtHeldFN_lend` at a quarter of `readTx.mu`'s reader share. -/
theorem rtHeld_lendQ (γ : BNames) (P : BParams) (b rtx : Loc) {nm : DBNames} (rv : RView) (qo : Qp) :
    rtHeldN (GF := GF) γ P b rtx nm rv ∗ bOpen γ qo ⊢
      rtHeldFN γ P b rtx nm rv sync.rfrac.half.half ∗ bOpen γ qo ∗ txLive rtx nm sync.rfrac.half.half (bbolt.TxView.ro rv.1) := by
  have h := rtHeldFN_lend (GF := GF) γ P b rtx (nm := nm) rv qo sync.rfrac.half.half sync.rfrac.half.half
  rw [Qp.half_add_half] at h
  exact h

/-- `rtHeldFN_return` at a quarter. -/
theorem rtHeld_returnQ (γ : BNames) (P : BParams) (b rtx : Loc) {nm : DBNames} (rv : RView) :
    rtHeldFN (GF := GF) γ P b rtx nm rv sync.rfrac.half.half ∗ txLive rtx nm sync.rfrac.half.half (bbolt.TxView.ro rv.1) ⊢
      rtHeldN γ P b rtx nm rv := by
  have h := rtHeldFN_return (GF := GF) γ P b rtx (nm := nm) rv sync.rfrac.half.half sync.rfrac.half.half
  rw [Qp.half_add_half] at h
  exact h

/-- The held shared read transaction's limited range read with a share `p` of bbolt's
transaction (the restore plan's R5b: what the part that ranges keeps when the other is lent),
the readers' state's facts known (at the lend). -/
theorem rt_rangeLimF (hUR : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    {P : BParams} (hP : bridgeParams P) (γ : BNames) (W Pk : IProp GF) (b rt rtx : Loc) {nm : DBNames}
    (rv : RView) (p qo : Qp) (m : Bucket) (hv : keyView (vData P rv) m) (cl : Bool)
    (hcl : cl = true → rbClean P rv.2) (Hwf : rv.2.Wf) (Hks : keySafe rv)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackend γ P W Pk b Pr ∗ bF go!"readTx" b ↦□ rt ⊢
      keyRangeLimSpec ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.readTx.ty, #rt⟩
        m (rdB nm rtx) iprop(rtHeldFN γ P b rtx nm rv p ∗ bOpen γ qo) cl := by
  iintro ⟨#Hpkg, #Hsch, #Hb, #Hrt⟩
  iunfold keyRangeLimSpec
  iintro %bk %lo %hi %klo %khi %dqlo %dqhi %lim !> %Φ ⟨#HK, ⟨Hh, Ho⟩, Hlo, Hhi, %Hne⟩ HΦ
  ihave #Hbk := key_isBucket hID hName hSafe bk $$ [$Hsch $HK]
  ihave %Hiff := endKey_nil_iff hi khi dqhi Hne $$ Hhi
  iapply wp_fupd
  wp_apply (hUR γ P W Pk Pr b rt rtx rv p bk keyBI lo hi klo khi dqlo dqhi lim Hiff
      (Or.inr rfl) hP.1) $$ [$Hb $Hrt $Hh $Hbk $Hlo $Hhi] as %ks %vs ⟨Hh, Hlo, Hhi, Hout⟩
  imod kvsOutRd_pairVals nm rtx ks vs _ $$ Hout with #Hkv
  imodintro
  iapply HΦ
  iframe Hlo Hhi Hh Ho
  iexists _
  iframe Hkv
  ipureintro
  exact ⟨rtRange_sublist hP Hwf Hks hv klo khi Hne lim,
    fun hc hl => rtRange_clean hP Hwf Hks hv (hcl hc) klo khi Hne lim hl⟩

end snaps

/-! ## The read transactions -/

section readTxs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [schema_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

/-- A concurrent read transaction, locked (it always is), over the `Key` bucket `m`. -/
theorem crt_locked (hRU : backend.concurrentReadTx.RUnlock.spec (GF := GF) (hG := hG))
    (hUR : backend.concurrentReadTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    {P : BParams} (hP : bridgeParams P) (γ : BNames) (W Pk : IProp GF) (b crt rtx : Loc) {nm : DBNames}
    (rv : RView) (m : Bucket) (hv : keyView (vData P rv) m) (NC : IProp GF) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ⊢
      keyReadLocked (bkRTx γ P b) NC false
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.concurrentReadTx.ty, #crt⟩
        m (rdB nm rtx) (crtTok γ P b crt rtx nm rv rdOpen) := by
  iintro ⟨#Hpkg, #Hsch⟩
  iunfold keyReadLocked
  simp only [Bool.false_eq_true, ↓reduceIte]
  isplitr
  · iintro !> %Φ !> Ht HΦ
    iunfold crtTok at Ht
    icases Ht with ⟨Hsnap, Hback, Ho⟩
    wp_apply (hRU γ P W Pk b crt rtx rv) $$ [$Hsnap] as Hcr
    iapply HΦ
    iapply bkRT_x γ P b
    iunfold bkRT
    ihave Hrd := Hback $$ Hcr
    iframe Hrd Ho
  isplitr
  · iintro !>
    iapply crt_keyRange hUR hID hName hSafe hP γ W Pk b crt rtx rv rdOpen m hv $$ [$Hpkg $Hsch]
  isplitr
  · itrivial
  iunfold rdCap
  iintro !> %s %v #HRd Ht
  iunfold crtTok at Ht
  icases Ht with ⟨Hsnap, Hback, Ho⟩
  icases crtSnap_read γ P b crt rtx rv s v $$ [$Hsnap $HRd] with ⟨%dq, Hs, Hcl⟩
  iexists dq
  iframe Hs
  iintro Hs
  ihave Hsnap := Hcl $$ Hs
  iunfold crtTok
  iframe

/-- The held shared read transaction, over the `Key` bucket `m`, its state `rv` with the reader's
witness of the compaction keys' flag (`fkRd`): with `bkNoCmpF`, its `Meta` reads find no compaction
key (`rt_metaNone`). -/
theorem rt_locked (hRU : backend.readTx.RUnlock.spec (GF := GF) (hG := hG))
    (hUR : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    {P : BParams} (hP : bridgeParams P) (γ : BNames) (W Pk : IProp GF) (b rt rtx : Loc) {nm : DBNames}
    (rv : RView) (m : Bucket) (hv : keyView (vData P rv) m) (cl : Bool := false)
    (hcl : cl = true → rbClean P rv.2 := by simp)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackend γ P W Pk b Pr ∗ bF go!"readTx" b ↦□ rt ∗ keySized γ P b ∗ fkRd γ P rv ⊢
      keyReadLocked (bkRTx γ P b) (bkNoCmpF γ) true
        ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.readTx.ty, #rt⟩
        m (rdB nm rtx) (rtTok γ P b rtx nm rv rdOpen) cl := by
  iintro ⟨#Hpkg, #Hsch, #Hb, #Hrt, #Hsafe, #Hfk⟩
  ihave #HNC : □ (bkNoCmpF γ -∗ bkNoCmpF γ ∗ □ metaReadSpec
      ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.readTx.ty, #rt⟩ true (rdB nm rtx)
      (rtTok γ P b rtx nm rv rdOpen)) $$ []
  · iintro !> Hnc
    icases rt_metaNone (Pr := Pr) hUR hID hName hSafe hP γ W Pk b rt rtx rv rdOpen
      $$ [$Hpkg $Hsch $Hb $Hrt $Hfk $Hnc] with ⟨Hnc, #Hm⟩
    iframe Hnc
    iintro !>
    iexact Hm
  iunfold keyReadLocked
  simp only [↓reduceIte]
  isplitr
  · iintro !> %Φ !> Ht HΦ
    iunfold rtTok at Ht
    icases Ht with ⟨Hh, Ho⟩
    ihave Hh := rtHeld_intro γ P b rtx rv $$ Hh
    wp_apply (hRU γ P W Pk Pr b rt rtx rv) $$ [$Hb $Hrt $Hh] as Hrd
    iapply HΦ
    iapply bkRT_x γ P b
    iunfold bkRT
    iframe Hrd Ho
  isplitr
  · iintro !>
    iapply rt_keyRange (Pr := Pr) hUR hID hName hSafe hP γ W Pk b rt rtx rv rdOpen m hv $$ [$Hpkg $Hsch $Hb $Hrt]
  isplitr
  · isplitr
    · iintro !>
      iapply rt_rangeRead (Pr := Pr) hUR hID hName hSafe hP γ W Pk b rt rtx rv rdOpen m hv
        $$ [$Hpkg $Hsch $Hb $Hrt $Hsafe]
    isplitr
    · iintro !>
      iapply rt_rangeLim (Pr := Pr) hUR hID hName hSafe hP γ W Pk b rt rtx rv rdOpen m hv cl hcl
        $$ [$Hpkg $Hsch $Hb $Hrt $Hsafe]
    iframe HNC
    iintro !>
    iunfold rdSplit
    iintro Ht
    iunfold rtTok at Ht
    icases Ht with ⟨Hh, Ho⟩
    icases rtHeldN_wf γ P b rtx rv $$ Hh with ⟨Hh, %Hwf⟩
    icases rtHeldN_safe γ P b rtx rv $$ Hh with ⟨Hh, %Hsf⟩
    iunfold keySized at Hsafe
    icases keySizedN γ P b rtx rv $$ Hh with ⟨Hh, %Hsz⟩
    have Hks := keySafe_of hP Hsf Hsz
    icases rtHeld_lendQ γ P b rtx rv rdOpen $$ [$Hh $Ho] with ⟨Hh, Ho, Hl⟩
    iexists iprop(rtHeldFN γ P b rtx nm rv sync.rfrac.half.half ∗ bOpen γ rdOpen),
      iprop(txLive rtx nm sync.rfrac.half.half (bbolt.TxView.ro rv.1))
    iframe Hh Ho Hl
    isplitr
    · iunfold rdCap
      iintro !> %s %v #HRd ⟨Hh, Ho⟩
      icases rtHeldFN_read γ P b rtx rv _ rdOpen s v $$ [$Hh $Ho $HRd] with ⟨%dq, Hs, Hcl⟩
      iexists dq
      iframe Hs
      iintro Hs
      iapply Hcl $$ Hs
    isplitr
    · iunfold rdCap
      iintro !> %s %v #HRd Hl
      iunfold rdB at HRd
      icases HRd with (#Hs | #Hs)
      · iexists DFrac.discard
        iframe #
        iintro _
        iexact Hl
      icases txBytes_acc rtx nm s v _ (bbolt.TxView.ro rv.1) $$ [$Hs $Hl] with ⟨%dq, Hsl, Hback⟩
      iexists dq
      iframe Hsl
      iexact Hback
    isplitr
    · iintro !>
      iapply rt_rangeLimF (Pr := Pr) hUR hID hName hSafe hP γ W Pk b rt rtx rv _ rdOpen m hv cl hcl Hwf Hks
        $$ [$Hpkg $Hsch $Hb $Hrt]
    iintro ⟨Hh, Ho⟩ Hl
    iunfold rtTok
    iframe Ho
    iapply rtHeld_returnQ γ P b rtx rv $$ [$Hh $Hl]
  iunfold rdCap
  iintro !> %s %v #HRd Ht
  iunfold rtTok at Ht
  icases Ht with ⟨Hh, Ho⟩
  icases rtHeldN_read γ P b rtx rv rdOpen s v $$ [$Hh $Ho $HRd] with ⟨%dq, Hs, Hcl⟩
  iexists dq
  iframe Hs
  iintro Hs
  ihave Hh := Hcl $$ Hs
  iunfold rtTok
  iframe

/-- **`ConcurrentReadTx()`** as mvcc's contract states it. -/
theorem bridge_crt (hCRT : backend.backend.ConcurrentReadTx.spec (GF := GF) (hG := hG))
    (hRL : backend.concurrentReadTx.RLock.spec (GF := GF) (hG := hG))
    (hRU : backend.concurrentReadTx.RUnlock.spec (GF := GF) (hG := hG))
    (hUR : backend.concurrentReadTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    {P : BParams} (hP : bridgeParams P) (γ : BNames) (W Pk : IProp GF) (b : Loc)
    (Del : GoString → IProp GF)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackend γ P W Pk b Pr ∗ backend.dlNoDel γ ⊢
      □ (∀ (q : Qp) (m : Bucket),
        {{ bkView γ q m ∗ bkRTx γ P b }}
          (App (Val #(methods (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty)
            go!"ConcurrentReadTx" #b)) (Val #()))
        {{ (rt : GoInterfaceOk), RET #(GoInterface.ok rt); bkView γ q m ∗
            ∃ L : IProp GF, L ∗ keyReadSnap (bkView γ) (bkRTx γ P b) (bkNoCmpF γ) Del false rt m L }}) := by
  iintro ⟨#Hpkg, #Hsch, #Hb, #Hnd⟩ !> %q %m %Φ !> ⟨Hv, Hrt⟩ HΦ
  iunfold bkView at Hv
  icases Hv with ⟨%vd, Hv, %Hvd⟩
  iunfold bkRTx at Hrt
  icases Hrt with ⟨Hrd, Ho⟩
  wp_apply (hCRT γ P W Pk Pr b q rdOpen vd) $$ [$Hb $Hrd $Hv $Ho]
    as %crt %rtx %nm %rv ⟨Hsnap, #Hth, Hback, Hv, Ho⟩
  -- a backend whose creator registered nothing as deletable (`dlNoDel`): the thin view is exact, with no
  -- later (O1's fallback, a discrete flag)
  ihave %Hrv := backend.thinV_exact γ (vData P rv) vd $$ [$Hnd $Hth]
  subst Hrv
  iapply HΦ
  isplitl [Hv]
  · iunfold bkView
    iexists (vData P rv)
    iframe Hv
    ipureintro; exact Hvd
  iexists (crtTok γ P b crt rtx nm rv rdOpen)
  isplitl [Hsnap Hback Ho]
  · iunfold crtTok; iframe
  iunfold keyReadSnap
  iintro !> %q' %Φ' !> ⟨HL, Hv'⟩ HΦ'
  wp_apply (hRL crt)
  iapply HΦ'
  iframe Hv'
  iexists m, (rdB nm rtx), (crtTok γ P b crt rtx nm rv rdOpen)
  iframe HL
  isplitr
  · iapply crt_locked hRU hUR hID hName hSafe hP γ W Pk b crt rtx rv m Hvd _ $$ [$Hpkg $Hsch]
  iapply snapThin_refl

/-- **`ReadTx()`** as mvcc's contract states it: the shared read transaction, whose `RLock`
finds the readers' state of the caller's view then (`rtHeld_view`). -/
theorem bridge_rt (hRT : backend.backend.ReadTx.spec (GF := GF) (hG := hG))
    (hRL : backend.readTx.RLock.spec (GF := GF) (hG := hG))
    (hRU : backend.readTx.RUnlock.spec (GF := GF) (hG := hG))
    (hUR : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    {P : BParams} (hP : bridgeParams P) (γ : BNames) (W Pk : IProp GF) (b : Loc)
    (Del : GoString → IProp GF)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackend γ P W Pk b Pr ∗ keySized γ P b ∗ backend.dlNoDel γ ⊢
      □ (∀ (q : Qp) (m : Bucket),
        {{ bkView γ q m ∗ bkRTx γ P b }}
          (App (Val #(methods (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty)
            go!"ReadTx" #b)) (Val #()))
        {{ (rt : GoInterfaceOk), RET #(GoInterface.ok rt); bkView γ q m ∗
            ∃ L : IProp GF, L ∗ keyReadSnap (bkView γ) (bkRTx γ P b) (bkNoCmpF γ) Del true rt m L }}) := by
  iintro ⟨#Hpkg, #Hsch, #Hb, #Hsafe, #Hnd⟩ !> %q %m %Φ !> ⟨Hv, Hrt⟩ HΦ
  wp_apply (hRT γ P W Pk Pr b) $$ [$Hb] as %rt #Hrtf
  iapply HΦ
  iframe Hv
  iexists (bkRTx γ P b)
  iframe Hrt
  iunfold keyReadSnap
  iintro !> %q' %Φ' !> ⟨HL, Hv'⟩ HΦ'
  iunfold bkRTx at HL
  icases HL with ⟨Hrd, Ho⟩
  wp_apply (hRL γ P W Pk Pr b rt rdOpen) $$ [$Hb $Hrtf $Hrd $Ho] as ⟨%rtx, %rv, Hh, Ho⟩
  iunfold bkView at Hv'
  icases Hv' with ⟨%vd, Hv', %Hvd⟩
  icases rtHeld_view γ P b rtx rv q' vd $$ [$Hh $Hv'] with ⟨Hh, Hv', #Hth⟩
  icases rtHeld_fkRd γ P b rtx rv $$ Hh with ⟨Hh, #Hfk⟩
  -- a backend whose creator registered nothing as deletable (`dlNoDel`): the thin view is exact, with no
  -- later (O1's fallback, a discrete flag)
  ihave %Hrv := backend.thinV_exact γ (vData P rv) vd $$ [$Hnd $Hth]
  subst Hrv
  iapply HΦ'
  isplitl [Hv']
  · iunfold bkView
    iexists (vData P rv)
    iframe Hv'
    ipureintro; exact Hvd
  iunfold rtHeld at Hh
  icases Hh with ⟨%nm, Hh⟩
  iexists m, (rdB nm rtx), (rtTok γ P b rtx nm rv rdOpen)
  isplitl [Hh Ho]
  · iunfold rtTok; iframe
  isplitr
  · iapply rt_locked (Pr := Pr) hRU hUR hID hName hSafe hP γ W Pk b rt rtx rv m Hvd
      $$ [$Hpkg $Hsch $Hb $Hrtf $Hsafe $Hfk]
  iapply snapThin_refl

/-- **`ReadTx()` over a clean view** (the restore plan's R5a): from a share of the clients' view
with the read buffer known clean, the read transaction's snapshot is the bucket itself, with the
limited range's prefix clause (`rtHeld_clean`, `rtRange_clean`). -/
theorem bridge_rt_clean (hRT : backend.backend.ReadTx.spec (GF := GF) (hG := hG))
    (hRL : backend.readTx.RLock.spec (GF := GF) (hG := hG))
    (hRU : backend.readTx.RUnlock.spec (GF := GF) (hG := hG))
    (hUR : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    {P : BParams} (hP : bridgeParams P) (γ : BNames) (W Pk : IProp GF) (b : Loc)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackend γ P W Pk b Pr ∗ keySized γ P b ∗ backend.dlNoDel γ ⊢
      □ (∀ (q : Qp) (m : Bucket),
        {{ bkViewC γ q m ∗ bkRTx γ P b }}
          (App (Val #(methods (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty)
            go!"ReadTx" #b)) (Val #()))
        {{ (rt : GoInterfaceOk), RET #(GoInterface.ok rt); bkViewC γ q m ∗
            ∃ L : IProp GF, L ∗ keyReadSnapC (bkViewC γ) (bkRTx γ P b) (bkNoCmpF γ) rt m L }}) := by
  iintro ⟨#Hpkg, #Hsch, #Hb, #Hsafe, #Hnd⟩ !> %q %m %Φ !> ⟨Hv, Hrt⟩ HΦ
  wp_apply (hRT γ P W Pk Pr b) $$ [$Hb] as %rt #Hrtf
  iapply HΦ
  iframe Hv
  iexists (bkRTx γ P b)
  iframe Hrt
  iunfold keyReadSnapC
  iintro !> %q' %Φ' !> ⟨HL, Hv'⟩ HΦ'
  iunfold bkRTx at HL
  icases HL with ⟨Hrd, Ho⟩
  wp_apply (hRL γ P W Pk Pr b rt rdOpen) $$ [$Hb $Hrtf $Hrd $Ho] as ⟨%rtx, %rv, Hh, Ho⟩
  iunfold bkViewC at Hv'
  icases Hv' with ⟨%vd, Hv', %Hvd⟩
  icases rtHeld_clean γ P b rtx rv q' vd $$ [$Hh $Hv'] with ⟨Hh, Hv', %Hcl, #Hth⟩
  icases rtHeld_fkRd γ P b rtx rv $$ Hh with ⟨Hh, #Hfk⟩
  -- a backend whose creator registered nothing as deletable (`dlNoDel`): the thin view is exact, with no
  -- later (O1's fallback, a discrete flag)
  ihave %Hrv := backend.thinV_exact γ (vData P rv) vd $$ [$Hnd $Hth]
  subst Hrv
  iapply HΦ'
  isplitl [Hv']
  · iunfold bkViewC
    iexists (vData P rv)
    iframe Hv'
    ipureintro; exact Hvd
  iunfold rtHeld at Hh
  icases Hh with ⟨%nm, Hh⟩
  iexists (rdB nm rtx), (rtTok γ P b rtx nm rv rdOpen)
  isplitl [Hh Ho]
  · iunfold rtTok; iframe
  iapply rt_locked (Pr := Pr) hRU hUR hID hName hSafe hP γ W Pk b rt rtx rv m Hvd true (fun _ => Hcl)
    $$ [$Hpkg $Hsch $Hb $Hrtf $Hsafe $Hfk]

end readTxs

/-! ## The batch transaction -/

section batch
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [schema_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

/-- The writer's contents' `Key` bucket, from its view. -/
theorem bktOf_of_sData {P : BParams} (hP : bridgeParams P) {S : Data} {m : Bucket}
    (h : keyView (sData P S) m) (k : GoString) :
    (bktOf S go_etcd_io.etcd.server.v3.storage.schema.keyName).lookup k = m.lookup k := by
  have := h go_etcd_io.etcd.server.v3.storage.schema.keyName k
  simp only [↓reduceIte] at this
  rw [← this]
  show _ = (if P.HB _ then none else vOf P (S, ⟨∅, W64 0⟩) _ k)
  rw [key_not_HB hP, vOf_emptyR, dget_bktOf]
  rfl

/-- A bucket's creation changes nothing the readers see. -/
theorem viewSame_create {P : BParams} {st : BSess} (bi : BucketInfo) (h : viewSame P st) :
    viewSame P (st.create bi) := by
  refine ⟨?_, h.2⟩
  show vData P (st.C, st.R) = sData P (if st.S.lookup bi.name = none then st.S.insert bi.name ∅ else st.S)
  rw [h.1]
  unfold sData
  apply vData_eq_of_agree
  rw [vOf_emptyR, vOf_emptyR, dget_create]
  intro _ _ _; rfl

/-- The batch lock's state is well formed. -/
theorem batchLocked_wf (γ : BNames) (P : BParams) (b : Loc) (st : BSess) :
    batchLocked (GF := GF) γ P b st ⊢ batchLocked γ P b st ∗ ⌜sessWf P st⌝ := by
  unfold batchLocked batchLockedAt
  iintro ⟨%t, %db, #Ht, Hmu, Hph, Hg, %Hwf⟩
  isplitl
  · iexists t, db
    iframe; iframe #
    ipureintro; exact Hwf
  ipureintro; exact Hwf

/-- The batch transaction's `LockInsideApply()`, as mvcc's contract states it. -/
theorem bt_lockIn (hLI : backend.batchTxBuffered.LockInsideApply.spec (GF := GF) (hG := hG))
    {P : BParams} (hP : bridgeParams P) (γ : BNames) (W Pk : IProp GF) (b t : Loc)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isBackend γ P W Pk b Pr ∗ bF go!"batchTx" b ↦□ t ⊢
      □ (∀ (Pre Q : IProp GF) (fv : val),
        {{ Pre ∗ bkRTx γ P b ∗ wbTok γ ∗ bkHookIs γ fv ∗
            □ (∀ (rtx : Loc) (rv : backend.RView), {{ Pk ∗ Pre ∗ backend.rtHeldBL γ P b rtx rv }}
              (App (Val fv) (Val #())) {{ RET #(); Q ∗ backend.rtHeldBL γ P b rtx rv }}) }}
          (App (Val #(methods (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty) go!"LockInsideApply" #t))
            (Val #()))
        {{ RET #(); bkLocked γ P b [] Pr ∗ W ∗ Q ∗ bkRTx γ P b }}) := by
  iintro ⟨#Hpkg, #Hb, #Ht⟩ !> %Pre %Q %fv %Φ !> ⟨Hpre, Hrt, Hwb, #Hhf, #Htr⟩ HΦ
  iunfold bkHookIs at Hhf
  icases Hhf with ⟨%f, ⟨%Hfv, %hf⟩, #Hhk⟩
  subst Hfv
  iunfold bkRTx at Hrt
  icases Hrt with ⟨Hrd, Ho⟩
  wp_apply (hLI γ P W Pk Pr b t rdOpen DFrac.discard f Pre Q) $$ [$Hb $Ht $Ho $Hhk $Hpre]
    as ⟨%st, Hl, %Hfree, HW, HQ, HPr, Ho, -⟩
  · iright
    isplitr
    · ipureintro; exact hf
    iexact Htr
  iapply HΦ
  iframe HW HQ
  isplitl [Hl Hwb HPr]
  · iunfold bkLocked
    iexists st
    iunfold bkLockedAt
    iframe
    ipureintro; exact sessPuts_free hP Hfree
  iunfold bkRTx
  iframe Hrd
  iexact Ho

/-- **`LockInsideApply()` with no hook set** (M2, the storage side, item 31; moved from the restore
Draft, 2026-10-30): `batchTxSpecG`'s nil-hook clause (`lockNilSpec`), from the backend spec's nil arm
as `bt_lockIn` from its hook arm, with a share `dq` of the hook at `nil` lent (§4.8, 2026-11-06: any
share, the client's half or the hook frozen at `nil`, `DFrac.discard`). -/
theorem bt_lockInNil (hLI : backend.batchTxBuffered.LockInsideApply.spec (GF := GF) (hG := hG))
    {P : BParams} (hP : bridgeParams P) (γ : BNames) (W Pk : IProp GF) (b t : Loc) (dq : DFrac)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isBackend γ P W Pk b Pr ∗ bF go!"batchTx" b ↦□ t ⊢
      lockNilSpec ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty, #t⟩
        (bkRTx γ P b) (wbTok γ) W Pk (plHookAt γ dq func.nil) (fun l => bkLocked γ P b l Pr) := by
  iintro ⟨#Hpkg, #Hb, #Ht⟩
  iunfold lockNilSpec
  iintro !> %Pre %Φ !> ⟨Hpre, Hrt, Hwb, Hhk⟩ HΦ
  iunfold bkRTx at Hrt
  icases Hrt with ⟨Hrd, Ho⟩
  wp_apply (hLI γ P W Pk Pr b t rdOpen dq func.nil Pre iprop(Pk ∗ Pre))
      $$ [$Hb $Ht $Ho $Hhk $Hpre]
    as ⟨%st, Hl, %Hfree, HW, HQ, HPr, Ho, Hhk⟩
  · ileft
    isplitr
    · ipureintro; rfl
    iintro H; iexact H
  iapply HΦ
  icases HQ with ⟨HPk, Hpre⟩
  iframe HW HPk Hpre Hhk
  isplitl [Hl Hwb HPr]
  · iunfold bkLocked
    iexists st
    iunfold bkLockedAt
    iframe
    ipureintro; exact sessPuts_free hP Hfree
  iunfold bkRTx
  iframe Hrd
  iexact Ho

/-- The batch transaction's `UnsafeSeqPut(schema.Key, k, v)`, as mvcc's contract states it. -/
theorem bt_seqPut (hSP : backend.batchTxBuffered.UnsafeSeqPut.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    {P : BParams} (hP : bridgeParams P) (γ : BNames) (W Pk : IProp GF) (b t : Loc)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackend γ P W Pk b Pr ∗ bF go!"batchTx" b ↦□ t ⊢
      □ (∀ (l : Puts) (q : Qp) (m : Bucket) (bk : GoInterface) (key val : GoSlice) (k v : GoString),
        {{ globalAddr go_etcd_io.etcd.server.v3.storage.schema.Key ↦□ bk ∗ bkLocked γ P b l Pr ∗
            bkView γ q m ∗ key ↦*□ k ∗ val ↦*□ v ∗ ⌜keyPutOk m l k v⌝ }}
          (App (App (App (Val #(methods (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty) go!"UnsafeSeqPut" #t))
            (Val #bk)) (Val #key)) (Val #val))
        {{ RET #(); bkLocked γ P b (l ++ [(k, v)]) Pr ∗ bkView γ q m }}) := by
  iintro ⟨#Hpkg, #Hsch, #Hb, #Ht⟩ !> %l %q %m %bk %key %val %k %v %Φ !>
    ⟨#HK, Hl, Hvw, #Hk, #Hv, %Hok⟩ HΦ
  icases isBackend_b γ P W Pk b (Pr := Pr) $$ Hb with ⟨%t', %rt, %db, %lg, -, -, -, -, -, -, -, -, -, -, -,
    %HPw⟩
  iunfold bkLocked at Hl
  icases Hl with ⟨%st, Hl⟩
  iunfold bkLockedAt at Hl
  icases Hl with ⟨Hl, Hwb, %Hs, HPr⟩
  ihave #Hbk := key_isBucket hID hName hSafe bk $$ [$Hsch $HK]
  icases batchLocked_wf γ P b st $$ Hl with ⟨Hl, %Hwf⟩
  iunfold bkView at Hvw
  icases Hvw with ⟨%vd, Hvw, %Hvd⟩
  icases batchLocked_thin γ P b st q vd $$ [$Hl $Hvw] with ⟨Hl, Hvw, #Hth⟩
  icases batchLocked_dl γ P b st q vd $$ [$Hl $Hvw] with ⟨Hl, Hvw, %Hdlv⟩
  ihave %Hsub := thinV_sub γ _ _ $$ Hth
  obtain ⟨hl, hk0, hk1, hbm, hord, hkv, hkok⟩ := Hok
  obtain ⟨hs', hpend⟩ := sessPuts_put HPw Hs hl
  have hW : ∀ e ∈ bkOf st.W.bks keyBI.id, strLt e.1 k := by
    rw [show keyBI.id = W64 1 from rfl, Hs.2.2.1]; exact hord
  have hS := sData_puts hP Hwf Hs (keyView_sub (rv := (st.C, st.R)) Hvd Hsub)
  -- (the backend-compaction stage's thin-view round) the premise names the committed keys: with no
  -- pending delete (`sessPuts`), a committed key of `Key` (off the hook's buckets) is in the
  -- writer's contents (`sessWf_C_in_S`), above which the puts are (the physical `Key` bucket is
  -- the logical one's entries the readers see: `keyView_sub`; question 2, 2026-10-29)
  have hSB : P.SB keyBI.name = true → (∀ kc vc,
      (bktOf st.C keyBI.name).lookup kc = some vc → strLt kc k) ∧
      st.dl.lookup (keyBI.name, k) = none ∧ P.KV k := by
    intro hsb
    refine ⟨fun kc vc0 hc0 => ?_, ?_, (hP.2.2.2.2.2.2 k).2 hkok⟩
    rotate_left
    · -- (2026-11-04, probe M2) not a deleted entry: those are the clients' view's, below `k`
      apply dl_not_of_above (Hdlv Hs.2.2.2.2) hsb (key_not_HB hP)
      intro k' v' h'
      rw [Hvd keyBI.name k'] at h'
      simp only [show keyBI.name = keyName from rfl, ↓reduceIte] at h'
      exact hbm k' v' h'
    obtain ⟨vc, hc⟩ := sessWf_C_in_S Hwf Hs.1 (key_not_HB hP) hc0
    rw [bktOf_of_sData hP hS, foldl_insert_lookup] at hc
    cases hlv : lastVal l kc with
    | some v' =>
      obtain ⟨e, he, hek⟩ := lastVal_isSome_mem (l := l) (k := kc) (by rw [hlv]; rfl)
      rw [← hek]; exact hord e he
    | none =>
      rw [hlv, Option.none_or] at hc
      have hc' : (m.lookup kc).filter _ = some vc := hc
      cases hm : m.lookup kc with
      | none => rw [hm] at hc'; simp [Option.filter] at hc'
      | some w => exact hbm kc w hm
  wp_apply (hSP γ P W Pk Pr b t st bk keyBI key val k v hP.1 hk0 hk1 hW hpend (key_not_hvk hP k)
    hP.2.2.2.2.1 (key_not_fk k) hSB)
    $$ [$Hb $Ht $Hl $Hbk $Hk $Hv] as Hl
  iapply HΦ
  isplitr [Hvw]
  · iunfold bkLocked
    iexists (st.put keyBI k v true)
    iunfold bkLockedAt
    rw [rbData_put_other st keyBI k v true hP.2.2.2.2.1]
    iframe
    ipureintro; exact hs'
  iunfold bkView
  iexists vd
  iframe Hvw
  ipureintro; exact Hvd

/-- The batch transaction's `Unlock()` after a session with no puts. -/
theorem bt_unlock0 (hUL : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    {P : BParams} (hP : bridgeParams P) (γ : BNames) (W Pk : IProp GF) (b t : Loc)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isBackend γ P W Pk b Pr ∗ bF go!"batchTx" b ↦□ t ⊢
      □ ({{ bkLocked γ P b [] Pr ∗ W ∗ Pk }}
          (App (Val #(methods (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty) go!"Unlock" #t)) (Val #()))
        {{ RET #(); True }}) := by
  iintro ⟨#Hpkg, #Hb, #Ht⟩ !> %Φ !> ⟨Hl, HW, HPk⟩ HΦ
  icases isBackend_b γ P W Pk b (Pr := Pr) $$ Hb with ⟨%t', %rt, %db, %lg, -, -, -, -, -, -, -, -, -, -, -,
    %HPw⟩
  iunfold bkLocked at Hl
  icases Hl with ⟨%st, Hl⟩
  iunfold bkLockedAt at Hl
  icases Hl with ⟨Hl, Hwb, %Hs, HPr⟩
  icases batchLocked_wf γ P b st $$ Hl with ⟨Hl, %Hwf⟩
  wp_apply ((backend.batchTxBuffered.Unlock.bareR hUL) γ P W Pk Pr b t st iprop(True) Hs.2.2.2.2 (sessPuts_room HPw Hs)) $$ [$Hb $Ht $Hl $Hwb HW HPk HPr]
  · ileft
    iframe HW HPk HPr
    iapply viewSame_thin γ P st (viewSame_noPuts hP Hwf Hs)
  iapply HΦ; itrivial

/-- Transport the caller's update through the representation of the Key
bucket. The accessor's full logical view must agree with its input, even
though the two shares are held at different points in the update. -/
theorem bkView_publish (γ : BNames) (q : Qp) (E : CoPset) (m m' : Bucket)
    (vd vd' : VData) (h : keyView vd m) (h' : keyView vd' m') (W Q : IProp GF) :
    (bkView γ q m ={⊤, E}=∗ bkView γ 1 m ∗ (bkView γ 1 m' ={E, ⊤}=∗ W ∗ Q)) ⊢
      bView γ q vd ={⊤, E}=∗ bView γ 1 vd ∗ (bView γ 1 vd' ={E, ⊤}=∗ W ∗ Q) := by
  iintro H Hv
  imod H $$ [Hv] with ⟨Hfull, Hback⟩
  · iunfold bkView; iexists vd; iframe Hv; ipureintro; exact h
  iunfold bkView at Hfull
  icases Hfull with ⟨%d, Hfull, %hd⟩
  have he : d = vd := by
    apply GMap.ext
    rintro ⟨n, k⟩
    rw [hd, h]
  subst d
  imodintro
  iframe Hfull
  iintro Hv
  iapply Hback
  iunfold bkView; iexists vd'; iframe Hv; ipureintro; exact h'

/-- The batch transaction's `Unlock()` after a session with the puts `l`: written back into the
view. -/
theorem bt_unlock (hUL : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    {P : BParams} (hP : bridgeParams P) (γ : BNames) (W Pk : IProp GF) (b t : Loc)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isBackend γ P W Pk b Pr ∗ bF go!"batchTx" b ↦□ t ⊢
      □ (∀ (l : Puts) (q : Qp) (m : Bucket) (Q : IProp GF) (E : CoPset),
        {{ bkLocked γ P b l Pr ∗ bkView γ q m ∗
            (bkView γ q m ={⊤, E}=∗ bkView γ 1 m ∗
              (bkView γ 1 (l.foldl (fun m p => GMap.insert p.1 p.2 m) m) ={E, ⊤}=∗ W ∗ Q)) ∗ Pk }}
          (App (Val #(methods (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty) go!"Unlock" #t)) (Val #()))
        {{ RET #(); Q }}) := by
  iintro ⟨#Hpkg, #Hb, #Ht⟩ !> %l %q %m %Q %E %Φ !> ⟨Hl, Hv, Hwand, HPk⟩ HΦ
  icases isBackend_b γ P W Pk b (Pr := Pr) $$ Hb with ⟨%t', %rt, %db, %lg, -, -, -, -, -, -, -, -, -, -, -,
    %HPw⟩
  iunfold bkLocked at Hl
  icases Hl with ⟨%st, Hl⟩
  iunfold bkLockedAt at Hl
  icases Hl with ⟨Hl, Hwb, %Hs, HPr⟩
  icases batchLocked_wf γ P b st $$ Hl with ⟨Hl, %Hwf⟩
  iunfold bkView at Hv
  icases Hv with ⟨%vd, Hv, %Hvd⟩
  icases batchLocked_thin γ P b st q vd $$ [$Hl $Hv] with ⟨Hl, Hv, #Hth⟩
  ihave %Hsub := thinV_sub γ _ _ $$ Hth
  iapply (backend.batchTxBuffered.Unlock.barePubR hUL γ P W Pk Pr b t st Q vd q E
    Hs.2.2.2.2 (sessPuts_room HPw Hs) (sbKept_of_ndel0 Hwf Hs.1) (Hs.writeback_eq Hwf))
    $$ %Φ [Hl Hwb Hv HPk HPr Hwand] HΦ
  iframe Hpkg Hb Ht Hl Hwb Hv HPk HPr
  iapply bkView_publish γ q E _ _ vd _ Hvd (keyView_relog hP Hwf Hs Hvd Hsub) W Q $$ Hwand

/-- **The batch transaction's `Unlock()` after the lessor's delete** (`bkLockedD`; leases T3,
2026-10-25), as `bt_unlock0` and `bt_unlock`: the delete is in a hook's bucket, so the session
still changed nothing the readers see but its puts. -/
theorem bt_unlockD (hUL : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    {P : BParams} (hP : bridgeParams P) (γ : BNames) (W Pk : IProp GF) (b t : Loc) (l : Puts)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isBackend γ P W Pk b Pr ∗ bF go!"batchTx" b ↦□ t ⊢
      unlockAt ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty,
        #t⟩ (bkView γ) W Pk (bkLockedD γ P b l Pr) l := by
  iintro ⟨#Hpkg, #Hb, #Ht⟩
  icases isBackend_b γ P W Pk b (Pr := Pr) $$ Hb with ⟨%t', %rt, %db, %lg, -, -, -, -, -, -, -, -, -, -, -,
    %HPw⟩
  iunfold unlockAt
  isplitr
  · iintro !> %Φ !> ⟨Hl, %Hn, HW, HPk⟩ HΦ
    subst Hn
    iunfold bkLockedD at Hl
    icases Hl with ⟨%st0, %bi, %k, Hl, Hwb, %Hs, Hupd⟩
    imod Hupd with HPr
    obtain ⟨hs, hwf, hb⟩ := Hs
    obtain ⟨-, hroom⟩ := sessPuts_del_room HPw hs hwf
    wp_apply ((backend.batchTxBuffered.Unlock.bareR hUL) γ P W Pk Pr b t (st0.del bi k) iprop(True) hs.2.2.2.2 hroom)
      $$ [$Hb $Ht $Hl $Hwb HW HPk HPr]
    · ileft
      iframe HW HPk HPr
      iapply viewSame_thin γ P _ (viewSame_del hb (viewSame_noPuts hP hwf hs))
    iapply HΦ; itrivial
  · iintro !> %q %m %Q %E %Φ !> ⟨Hl, Hv, Hwand, HPk⟩ HΦ
    iunfold bkLockedD at Hl
    icases Hl with ⟨%st0, %bi, %k, Hl, Hwb, %Hs, Hupd⟩
    imod Hupd with HPr
    obtain ⟨hs, hwf, hb⟩ := Hs
    obtain ⟨-, hroom⟩ := sessPuts_del_room HPw hs hwf
    iunfold bkView at Hv
    icases Hv with ⟨%vd, Hv, %Hvd⟩
    icases batchLocked_thin γ P b (st0.del bi k) q vd $$ [$Hl $Hv] with ⟨Hl, Hv, #Hth⟩
    ihave %Hsub := thinV_sub γ _ _ $$ Hth
    iapply (backend.batchTxBuffered.Unlock.barePubR hUL γ P W Pk Pr b t (st0.del bi k) Q vd q E
      hs.2.2.2.2 hroom (sbKept_del_hook hb (sbKept_of_ndel0 hwf hs.1))
      (hs.writeback_del_eq hwf k hb)) $$ %Φ [Hl Hwb Hv HPk HPr Hwand] HΦ
    iframe Hpkg Hb Ht Hl Hwb Hv HPk HPr
    have hrel : relog P vd (st0.del bi k) = relog P vd st0 :=
      relog_congr P vd (sData_del_HB hb) rfl rfl
    rw [hrel]
    iapply bkView_publish γ q E _ _ vd _ Hvd (keyView_relog hP hwf hs Hvd Hsub) W Q $$ Hwand

/-- A physical lease deletion exposes the tracked image under the batch lock.
The caller can retain it through the MVCC commit step. Unlock requires
the image with exactly this key deleted, even with no pending KV changes. -/
theorem bt_leaseDelOpenCell (secured : Bool)
    (hDel : backend.batchTxBuffered.UnsafeDelete.specCell (GF := GF) (hG := hG) secured)
    (hUL : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    {P : BParams} (hP : bridgeParams P) (γ : BNames) (W Pk : IProp GF) (b t : Loc)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackend γ P W Pk b Pr ∗ bF go!"batchTx" b ↦□ t ⊢
      □ (∀ (l : Puts) (bk : GoInterface) (key : GoSlice) (k : GoString) (dq : DFrac)
          (r : GMap GoString BktData),
        {{ globalAddr go_etcd_io.etcd.server.v3.storage.schema.Lease ↦□ bk ∗ bkLocked γ P b l Pr ∗
            key ↦*{dq} k ∗ iprop(rbCell secured γ leaseName r ∗ ⌜leaseParams P⌝) }}
          (App (App (Val #(methods (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty) go!"UnsafeDelete" #t))
            (Val #bk)) (Val #key))
        {{ RET #(); (∃ (v : GMap GoString BktData) (U : IProp GF),
            ⌜v.lookup leaseName = r.lookup leaseName⌝ ∗ Pr v ∗
            ((|={⊤}=> Pr (rbDel v leaseName k)) -∗ U) ∗
            unlockAt ⟨go.GoType.PointerType
              go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty, #t⟩ (bkView γ) W Pk U l) ∗
            key ↦*{dq} k ∗
            iprop(rbCell secured γ leaseName (rbDel r leaseName k) ∗ ⌜leaseParams P⌝) }}) := by
  iintro ⟨#Hpkg, #Hsch, #Hb, #Ht⟩ !> %l %bk %key %k %dq %r %Φ !> ⟨#HL, Hl, Hkey, ⟨Hrb, %HLp⟩⟩ HΦ
  obtain ⟨hhas, hrb, hhk⟩ := HLp
  icases isBackend_b γ P W Pk b (Pr := Pr) $$ Hb with ⟨%t', %rt, %db, %lg, -, -, -, -, -, -, -, -, -, -, -,
    %HPw⟩
  iunfold bkLocked at Hl
  icases Hl with ⟨%st, Hl⟩
  iunfold bkLockedAt at Hl
  icases Hl with ⟨Hl, Hwb, %Hs, HPr⟩
  icases batchLocked_wf γ P b st $$ Hl with ⟨Hl, %Hwf⟩
  icases batchLocked_rbCell secured γ P b st leaseName r $$ [$Hl $Hrb] with ⟨Hl, Hrb, %Hr⟩
  ihave #Hbk := lease_isBucket hID hName hSafe bk $$ [$Hsch $HL]
  obtain ⟨hroom, -⟩ := sessPuts_del_room HPw Hs Hwf
  have hHB : P.HB leaseBI.name = true := by rw [hP.2.2.1]; decide
  have hrp : rbPutCell (GF := GF) secured γ P leaseBI.name st.S false =
      rbCell secured γ leaseName (rbData P st.S) :=
    rbPutCell_tracked secured γ P leaseName st.S hrb
  have hdS : (st.del leaseBI k).S = st.S.insert leaseName ((bktOf st.S leaseName).delete k) := rfl
  have hrp' : rbPutCell (GF := GF) secured γ P leaseName
      (st.S.insert leaseName ((bktOf st.S leaseName).delete k)) false =
      rbCell secured γ leaseName (rbDel (rbData P st.S) leaseName k) := by
    rw [rbPutCell_tracked secured γ P leaseName _ hrb, rbData_del hrb]
  have hcg : ∀ n, n = leaseName →
      (rbDel (rbData P st.S) leaseName k).lookup n = (rbDel r leaseName k).lookup n := by
    rintro n rfl
    unfold rbDel
    rw [GMap.lookup_insert, GMap.lookup_insert, Hr _ rfl]
  ihave Hrb : rbPutCell secured γ P leaseBI.name st.S false $$ [Hrb]
  · rw [hrp]
    iapply (rbCell_congr secured γ leaseName (rbData P st.S) r (Hr _ rfl)).2 $$ Hrb
  have hsbL : P.SB leaseBI.name = false := by
    rw [hP.2.2.2.1]; exact decide_eq_false (by decide)
  have hDel' := hDel γ P W Pk Pr b t st bk leaseBI key k dq true 1 hhas hroom (hhk k) (lease_not_fk k)
    (fun h => absurd h (by rw [hsbL]; decide))
  simp only [↓reduceIte] at hDel'
  ihave Hdlp := dlPut_other (GF := GF) γ P leaseBI.name hsbL
  ihave Hsrd := srdPut_other (GF := GF) γ P b leaseBI.name 1 hsbL
  wp_apply hDel' $$ [$Hb $Ht $Hl $Hbk $Hkey $Hrb $Hdlp $Hsrd] as ⟨Hl, Hkey, Hrb, -⟩
  ihave Hrb : rbCell secured γ leaseName (rbDel r leaseName k) $$ [Hrb]
  · ihave Hrb : rbPutCell secured γ P leaseName (st.S.insert leaseName ((bktOf st.S leaseName).delete k)) false
        $$ [Hrb]
    · rw [← hdS, show leaseName = leaseBI.name from rfl]; iexact Hrb
    rw [hrp']
    iapply (rbCell_congr secured γ leaseName _ _ (hcg _ rfl)).1 $$ Hrb
  iapply HΦ
  isplitl [Hl Hwb HPr]
  · iexists (rbData P st.S), (bkLockedD γ P b l Pr)
    iframe HPr
    isplitr
    · ipureintro; exact Hr _ rfl
    isplitl [Hl Hwb]
    · iintro Hupd
      iunfold bkLockedD
      iexists st, leaseBI, k
      iframe Hl Hwb
      isplitr
      · ipureintro; exact ⟨Hs, Hwf, hHB⟩
      rw [hdS, show leaseBI.name = leaseName from rfl, rbData_del hrb]
      iexact Hupd
    iapply bt_unlockD hUL hP γ W Pk b t l Pr $$ [$Hpkg $Hb $Ht]
  iframe Hkey Hrb
  ipureintro; exact ⟨hhas, hrb, hhk⟩

theorem bt_leaseDelOpen (hDel : backend.batchTxBuffered.UnsafeDelete.spec (GF := GF) (hG := hG))
    (hUL : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    {P : BParams} (hP : bridgeParams P) (γ : BNames) (W Pk : IProp GF) (b t : Loc)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackend γ P W Pk b Pr ∗ bF go!"batchTx" b ↦□ t ⊢
      □ (∀ (l : Puts) (bk : GoInterface) (key : GoSlice) (k : GoString) (dq : DFrac)
          (r : GMap GoString BktData),
        {{ globalAddr go_etcd_io.etcd.server.v3.storage.schema.Lease ↦□ bk ∗ bkLocked γ P b l Pr ∗
            key ↦*{dq} k ∗ iprop(rbPart γ (· = leaseName) r ∗ ⌜leaseParams P⌝) }}
          (App (App (Val #(methods (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty) go!"UnsafeDelete" #t))
            (Val #bk)) (Val #key))
        {{ RET #(); (∃ (v : GMap GoString BktData) (U : IProp GF),
            ⌜v.lookup leaseName = r.lookup leaseName⌝ ∗ Pr v ∗
            ((|={⊤}=> Pr (rbDel v leaseName k)) -∗ U) ∗
            unlockAt ⟨go.GoType.PointerType
              go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty, #t⟩ (bkView γ) W Pk U l) ∗
            key ↦*{dq} k ∗
            iprop(rbPart γ (· = leaseName) (rbDel r leaseName k) ∗ ⌜leaseParams P⌝) }}) :=
  bt_leaseDelOpenCell false hDel hUL hID hName hSafe hP γ W Pk b t Pr

/-- **The lessor's delete from `Lease` under the batch lock** (leases T3, 2026-10-25), as mvcc's
contract states it (`batchTxSpecG`'s last clause), with the client part of the `Lease` bucket
and the parameters letting the lessor delete from `Lease` (`leaseParams`) as the right `Rb`: the
backend's `UnsafeDelete` of a non-safe-range, tracked bucket, its key not a hook's own; the lock
token then `bkLockedD`. (2026-11-02, the backend-auth-split stage: the part of `Lease`, `rbPart`;
until then the whole client half `rbOwn`.) -/
theorem bt_leaseDel (hDel : backend.batchTxBuffered.UnsafeDelete.spec (GF := GF) (hG := hG))
    (hUL : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    {P : BParams} (hP : bridgeParams P) (γ : BNames) (W Pk : IProp GF) (b t : Loc)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackend γ P W Pk b Pr ∗ bF go!"batchTx" b ↦□ t ⊢
      □ (∀ (l : Puts) (bk : GoInterface) (key : GoSlice) (k : GoString) (dq : DFrac)
          (r : GMap GoString BktData),
        {{ globalAddr go_etcd_io.etcd.server.v3.storage.schema.Lease ↦□ bk ∗ bkLocked γ P b l Pr ∗
            key ↦*{dq} k ∗ iprop(rbPart γ (· = leaseName) r ∗ ⌜leaseParams P⌝) ∗ rbUpd Pr r k }}
          (App (App (Val #(methods (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty) go!"UnsafeDelete" #t))
            (Val #bk)) (Val #key))
        {{ RET #(); (∃ U : IProp GF, U ∗ unlockAt ⟨go.GoType.PointerType
              go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty, #t⟩ (bkView γ) W Pk U l) ∗
            key ↦*{dq} k ∗
            iprop(rbPart γ (· = leaseName) (rbDel r leaseName k) ∗ ⌜leaseParams P⌝) }}) := by
  iintro H
  ihave #Hdel := bt_leaseDelOpen hDel hUL hID hName hSafe hP γ W Pk b t Pr $$ H
  iintro !> %l %bk %key %k %dq %r %Φ !> ⟨#HL, Hl, Hkey, Hrb, HU⟩ HΦ
  iapply Hdel $$ %l %bk %key %k %dq %r %Φ [$HL $Hl $Hkey $Hrb]
  inext
  iintro ⟨⟨%v, %U, %hv, Hpr, Hback, #Hul⟩, Hkey, Hrb⟩
  iapply HΦ
  isplitr [Hkey Hrb]
  rotate_left
  · iframe Hkey Hrb
  iexists U
  iframe Hul
  iapply Hback
  iunfold rbUpd at HU
  iapply HU $$ %v %hv Hpr

end batch

/-! ## The batch transaction, continued: its reads and `NewStore`'s calls -/

section batch2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [schema_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

/-- The batch transaction's `UnsafeRange(schema.Key, k, nil, 0)` under the lock: the bucket
with the session's puts, its slices readable under the lock at the session's state. -/
theorem bt_range (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    {P : BParams} (hP : bridgeParams P) (γ : BNames) (W Pk : IProp GF) (b t : Loc)
    (Del : GoString → IProp GF)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackend γ P W Pk b Pr ∗ bF go!"batchTx" b ↦□ t ∗
      □ (∀ k : GoString, backend.dlIs γ (go!"key", k) -∗ Del k) ⊢
      □ (∀ (l : Puts) (q : Qp) (m : Bucket) (bk : GoInterface) (key : GoSlice) (k : GoString)
          (dq : DFrac),
        {{ globalAddr go_etcd_io.etcd.server.v3.storage.schema.Key ↦□ bk ∗ bkLocked γ P b l Pr ∗
            bkView γ q m ∗ key ↦*{dq} k }}
          (App (App (App (App (Val #(methods (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty) go!"UnsafeRange" #t))
            (Val #bk)) (Val #key)) (Val #(slice.nil))) (Val #(W64 0)))
        {{ (ks vs : GoSlice), RET (PairV #ks #vs); ∃ (Rd : GoSlice → GoString → IProp GF)
            (T : IProp GF), T ∗ (T -∗ bkLocked γ P b l Pr) ∗ rdCap Rd T ∗ bkView γ q m ∗
            key ↦*{dq} k ∗ (keyVals Rd ks vs (l.foldl (fun m p => GMap.insert p.1 p.2 m) m) k ∨
              (Del k ∗ ks ↦*□ ([] : List GoSlice) ∗ vs ↦*□ ([] : List GoSlice))) }}) := by
  iintro ⟨#Hpkg, #Hsch, #Hb, #Ht, #HD⟩ !> %l %q %m %bk %key %k %dq %Φ !> ⟨#HK, Hl, Hv, Hkey⟩ HΦ
  iunfold bkLocked at Hl
  icases Hl with ⟨%st, Hl⟩
  iunfold bkLockedAt at Hl
  icases Hl with ⟨Hl, Hwb, %Hs, HPr⟩
  icases batchLocked_wf γ P b st $$ Hl with ⟨Hl, %Hwf⟩
  iunfold bkView at Hv
  icases Hv with ⟨%vd, Hv, %Hvd⟩
  icases batchLocked_thin γ P b st q vd $$ [$Hl $Hv] with ⟨Hl, Hv, #Hth⟩
  ihave %Hsub := thinV_sub γ _ _ $$ Hth
  ihave #Hdl := thinV_dl γ _ _ $$ Hth
  have hph := keyView_sub (rv := (st.C, st.R)) Hvd Hsub
  ihave #Hbk := key_isBucket hID hName hSafe bk $$ [$Hsch $HK]
  ihave #Hnil : (slice.nil ↦*□ ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  iapply wp_fupd
  wp_apply (hUR γ P W Pk Pr b t st bk keyBI key slice.nil k [] dq DFrac.discard (W64 0) (by simp))
    $$ [$Hb $Ht $Hl $Hbk $Hkey $Hnil] as %ks %vs ⟨Hl, Hkey, -, Hout, #Hcap⟩
  have hS := sData_puts hP Hwf Hs hph
  irevert Hout
  rw [cursorRange_single _ _ _ (bktEnts_sorted _), lastVal_bktEnts]
  erw [bktOf_of_sData hP hS]
  iintro Hout
  imod kvsOutRd_keyVals _ st.tx ks vs _ k $$ Hout with #Hkv
  imodintro
  iapply HΦ
  iexists (rdB st.nm st.tx), (bkLockedAt γ P b st l Pr)
  iframe Hkey
  isplitl [Hl Hwb HPr]
  · iunfold bkLockedAt
    iframe
    ipureintro; exact Hs
  isplitr
  · iintro HT
    iunfold bkLocked
    iexists st
    iexact HT
  isplitr
  · iunfold rdCap
    iintro !> %s %v #HRd HT
    iunfold bkLockedAt at HT
    icases HT with ⟨Hl, Hwb, %Hs', HPr⟩
    ihave Hc := Hcap $$ %s %v %st HRd Hl
    ihave Hc2 := Hc $$ []
    · ipureintro; exact ⟨rfl, rfl⟩
    icases Hc2 with ⟨%dq', Hsl, Hcl⟩
    iexists dq'
    iframe Hsl
    iintro Hsl
    ihave Hl := Hcl $$ Hsl
    iunfold bkLockedAt
    iframe
    ipureintro; exact Hs'
  isplitl [Hv]
  · iunfold bkView
    iexists vd
    iframe Hv
    ipureintro; exact Hvd
  -- the session's puts over the physical `Key` bucket (`keyView_sub`): the logical bucket's at `k`,
  -- or nothing at a key the readers no longer see, registered as deletable (question 2, R11-3)
  have hmpf : (GMap.filter (fun k _ => ((vData P (st.C, st.R)).lookup (keyName, k)).isSome) m).lookup k =
      (m.lookup k).filter (fun _ => ((vData P (st.C, st.R)).lookup (keyName, k)).isSome) := rfl
  by_cases heq : (lastVal l k).or ((m.lookup k).filter
      (fun _ => ((vData P (st.C, st.R)).lookup (keyName, k)).isSome)) = (lastVal l k).or (m.lookup k)
  · ileft
    unfold keyVals
    simp only [foldl_insert_lookup, hmpf]
    rw [heq]
    iexact Hkv
  · iright
    cases hlv : lastVal l k with
    | some v => rw [hlv] at heq; exact absurd rfl heq
    | none =>
      rw [hlv] at heq
      simp only [Option.none_or] at heq
      cases hm : m.lookup k with
      | none => rw [hm] at heq; exact absurd rfl heq
      | some v =>
        rw [hm] at heq
        cases hq : (vData P (st.C, st.R)).lookup (keyName, k) with
        | some w => rw [hq] at heq; simp [Option.filter] at heq
        | none =>
          have hkn : (go!"key" : GoString) = keyName := by rfl
          ihave #Hdk : backend.dlIs γ (go!"key", k) $$ []
          · rw [hkn]
            iapply Hdl
            ipureintro
            refine ⟨?_, hq⟩
            rw [Hvd]; simp [hm]
          isplitr
          · iapply HD $$ Hdk
          unfold keyVals
          simp only [foldl_insert_lookup, hmpf, hlv, hm, hq, Option.none_or, Option.filter,
            Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
          iexact Hkv

/-- The batch transaction's `LockOutsideApply()` (`NewStore`'s): the lock, its resource `W`
dropped (`NewStore`'s first `Unlock` deposits its own). -/
theorem bt_lockOut (hLO : backend.batchTxBuffered.LockOutsideApply.spec (GF := GF) (hG := hG))
    (γ : BNames) (P : BParams) (W Pk : IProp GF) (b t : Loc)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isBackend γ P W Pk b Pr ∗ bF go!"batchTx" b ↦□ t ⊢
      □ ({{ bkRTx γ P b ∗ wbTok γ }}
          (App (Val #(methods (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty) go!"LockOutsideApply" #t))
            (Val #()))
        {{ RET #(); bkLockedO γ P b 0 Pr ∗ W ∗ Pk ∗ bkRTx γ P b }}) := by
  iintro ⟨#Hpkg, #Hb, #Ht⟩ !> %Φ !> ⟨Hrt, Hwb⟩ HΦ
  iunfold bkRTx at Hrt
  icases Hrt with ⟨Hrd, Ho⟩
  wp_apply (hLO γ P W Pk Pr b t rdOpen) $$ [$Hb $Ht $Ho] as ⟨%st, Hl, ⟨%Hfree, %-⟩, ⟨HW, HPk, HPr⟩, Ho⟩
  iapply HΦ
  iframe HW HPk
  isplitl [Hl Hwb HPr]
  · iunfold bkLockedO
    iexists st
    iframe
    ipureintro
    exact ⟨Hfree.2.2.1, by simpa using Hfree.2.1, viewSame_of_freeOk Hfree, by omega,
      Hfree.2.2.2.2.1⟩
  iunfold bkRTx
  iframe Hrd
  iexact Ho

/-- The batch transaction's `LockOutsideApply()` after `NewStore` (the compaction job's): the
lock, a session holding no puts, with the lock's resource `W` (the backend's lock holds the
late-bound `W` from its creation: the deposit witness is `True`). -/
theorem bt_lockOutJ (hLO : backend.batchTxBuffered.LockOutsideApply.spec (GF := GF) (hG := hG))
    {P : BParams} (hP : bridgeParams P) (γ : BNames) (W Pk : IProp GF) (b t : Loc)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isBackend γ P W Pk b Pr ∗ bF go!"batchTx" b ↦□ t ⊢
      □ ({{ iprop(True) ∗ bkRTx γ P b ∗ wbTok γ }}
          (App (Val #(methods (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty) go!"LockOutsideApply" #t))
            (Val #()))
        {{ RET #(); bkLocked γ P b [] Pr ∗ W ∗ Pk ∗ bkRTx γ P b }}) := by
  iintro ⟨#Hpkg, #Hb, #Ht⟩ !> %Φ !> ⟨-, Hrt, Hwb⟩ HΦ
  iunfold bkRTx at Hrt
  icases Hrt with ⟨Hrd, Ho⟩
  wp_apply (hLO γ P W Pk Pr b t rdOpen) $$ [$Hb $Ht $Ho] as ⟨%st, Hl, ⟨%Hfree, %-⟩, ⟨HW, HPk, HPr⟩, Ho⟩
  iapply HΦ
  iframe HW HPk
  isplitl [Hl Hwb HPr]
  · iunfold bkLocked
    iexists st
    iunfold bkLockedAt
    iframe
    ipureintro; exact sessPuts_free hP Hfree
  iunfold bkRTx
  iframe Hrd Ho

/-- The backend's `Size()`: some number. -/
theorem bk_size (hSz : backend.backend.Size.spec (GF := GF) (hG := hG))
    (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isBackend γ P W Pk b Pr ⊢
      □ ({{ True }}
          (App (Val #(methods (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty)
            go!"Size" #b)) (Val #()))
        {{ (n : w64), RET #n; True }}) := by
  iintro ⟨#Hpkg, #Hb⟩ !> %Φ !> - HΦ
  ihave #Hm := metricsInv_of_isBackend γ P W Pk b Pr $$ Hb
  wp_apply (hSz b) $$ [$Hm] as %n -
  iapply HΦ; itrivial

/-- The backend's `SizeInUse()`: some number. -/
theorem bk_sizeInUse (hSzU : backend.backend.SizeInUse.spec (GF := GF) (hG := hG))
    (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isBackend γ P W Pk b Pr ⊢
      □ ({{ True }}
          (App (Val #(methods (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty)
            go!"SizeInUse" #b)) (Val #()))
        {{ (n : w64), RET #n; True }}) := by
  iintro ⟨#Hpkg, #Hb⟩ !> %Φ !> - HΦ
  wp_apply (hSzU γ P W Pk Pr b) $$ [$Hb] as %n -
  iapply HΦ; itrivial

/-- The batch transaction's `UnsafeCreateBucket(b)` of schema's `Key` or `Meta` bucket in
`NewStore`'s session. -/
theorem bt_create (hCB : backend.batchTxBuffered.UnsafeCreateBucket.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    {P : BParams} (hP : bridgeParams P) (γ : BNames) (W Pk : IProp GF) (b t : Loc)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackend γ P W Pk b Pr ∗ bF go!"batchTx" b ↦□ t ⊢
      □ (∀ (n : Nat) (bk : GoInterface),
        {{ bkLockedO γ P b n Pr ∗ ⌜n < 2⌝ ∗
            (globalAddr go_etcd_io.etcd.server.v3.storage.schema.Key ↦□ bk ∨
              globalAddr go_etcd_io.etcd.server.v3.storage.schema.Meta ↦□ bk) }}
          (App (Val #(methods (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty) go!"UnsafeCreateBucket" #t))
            (Val #bk))
        {{ RET #(); bkLockedO γ P b (n + 1) Pr }}) := by
  iintro ⟨#Hpkg, #Hsch, #Hb, #Ht⟩ !> %n %bk %Φ !> ⟨Hl, %Hn, #HKM⟩ HΦ
  icases isBackend_b γ P W Pk b (Pr := Pr) $$ Hb with ⟨%t', %rt, %db, %lg, -, -, -, -, -, -, -, -, -, -, -,
    %HPw⟩
  iunfold bkLockedO at Hl
  icases Hl with ⟨%st, Hl, Hwb, %Hs, HPr⟩
  obtain ⟨hd, hp, hvs, -, hhw⟩ := Hs
  have hlim := HPw.2.2.1
  have hpend : sint.Z st.pend + 1 < 2 ^ 58 := by omega
  have hpz : sint.Z (st.pend + W64 1) = sint.Z st.pend + 1 := by word
  have hpost : ∀ bi : BucketInfo, (st.create bi).ndel = W64 0 ∧
      sint.Z (st.create bi).pend < sint.Z P.limit + ((n + 1 : Nat) : Int) ∧
      viewSame P (st.create bi) ∧ n + 1 ≤ 2 ∧ (st.create bi).cnt.hw = false := by
    intro bi
    refine ⟨hd, ?_, viewSame_create bi hvs, by omega, hhw⟩
    show sint.Z (st.pend + W64 1) < _
    push_cast; omega
  icases HKM with (#HK | #HM)
  · ihave #Hbk := key_isBucket hID hName hSafe bk $$ [$Hsch $HK]
    ihave Hrb := rbPut_other (GF := GF) γ P keyBI.name st.S hP.2.2.2.2.1
    wp_apply (hCB γ P W Pk Pr b t st bk keyBI hP.1 (by decide) (by decide) hpend)
      $$ [$Hb $Ht $Hl $Hbk $Hrb] as ⟨Hl, -⟩
    iapply HΦ
    iunfold bkLockedO
    iexists (st.create keyBI)
    rw [rbData_create_other st keyBI hP.2.2.2.2.1]
    iframe
    ipureintro; exact hpost keyBI
  · ihave #Hbk := meta_isBucket hID hName hSafe bk $$ [$Hsch $HM]
    ihave Hrb := rbPut_other (GF := GF) γ P metaBI.name st.S hP.2.2.2.2.2.1
    wp_apply (hCB γ P W Pk Pr b t st bk metaBI hP.2.1 (by decide) (by decide) hpend)
      $$ [$Hb $Ht $Hl $Hbk $Hrb] as ⟨Hl, -⟩
    iapply HΦ
    iunfold bkLockedO
    iexists (st.create metaBI)
    rw [rbData_create_other st metaBI hP.2.2.2.2.2.1]
    iframe
    ipureintro; exact hpost metaBI

/-- The batch transaction's `Unlock()` in `NewStore`'s session: nothing the readers see
changed; the lock's resources deposited. -/
theorem bt_unlockO (hUL : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    (γ : BNames) (P : BParams) (W Pk : IProp GF) (b t : Loc)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isBackend γ P W Pk b Pr ∗ bF go!"batchTx" b ↦□ t ⊢
      □ (∀ n : Nat,
        {{ bkLockedO γ P b n Pr ∗ W ∗ Pk }}
          (App (Val #(methods (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty) go!"Unlock" #t)) (Val #()))
        {{ RET #(); □ (True : IProp GF) }}) := by
  iintro ⟨#Hpkg, #Hb, #Ht⟩ !> %n %Φ !> ⟨Hl, HW, HPk⟩ HΦ
  icases isBackend_b γ P W Pk b (Pr := Pr) $$ Hb with ⟨%t', %rt, %db, %lg, -, -, -, -, -, -, -, -, -, -, -,
    %HPw⟩
  iunfold bkLockedO at Hl
  icases Hl with ⟨%st, Hl, Hwb, %Hs, HPr⟩
  have hroom : sint.Z st.pend + P.hookMax < 2 ^ 58 := by
    have h1 := HPw.2.2.1
    have h2 := HPw.2.2.2.1
    have h3 := Hs.2.1
    have h4 := Hs.2.2.2.1
    omega
  iapply ((backend.batchTxBuffered.Unlock.bareR hUL) γ P W Pk Pr b t st iprop(□ (True : IProp GF)) Hs.2.2.2.2 hroom) $$ %Φ [Hl Hwb HW HPk HPr] HΦ
  iframe Hpkg Hb Ht Hl Hwb
  ileft
  iframe HW HPk HPr
  ihave ⟨#Hth, %Hnw⟩ := viewSame_thin γ P st Hs.2.2.1
  iframe Hth
  isplitr
  · ipureintro; exact Hnw
  iintro !>
  itrivial

/-- **`Unlock` after a `Meta` put in a fresh session** (the backend-compaction stage, review round 2's
R2-3: the token `bkLockedO … 1`): `unlockAt` with no puts, both of its branches through `bt_unlockO`
(the view unchanged, so the second branch's wand gets it back as it was). -/
theorem bt_unlockOAt (hUL : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    (γ : BNames) (P : BParams) (W Pk : IProp GF) (b t : Loc)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isBackend γ P W Pk b Pr ∗ bF go!"batchTx" b ↦□ t ⊢
      unlockAt ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty,
        #t⟩ (bkView γ) W Pk (bkLockedO γ P b 1 Pr) [] := by
  iintro ⟨#Hpkg, #Hb, #Ht⟩
  ihave #HU := bt_unlockO hUL γ P W Pk b t Pr $$ [$Hpkg $Hb $Ht]
  ihave #HU1 := HU $$ %1
  iunfold unlockAt
  isplitr
  · iintro !> %Φ !> ⟨Hl, -, HW, HPk⟩ HΦ
    wp_apply HU1 $$ [$Hl $HW $HPk]
    iintro -
    iapply HΦ; itrivial
  · iintro !> %q %m %Q %E %Φ !> ⟨Hl, Hv, Hwand, HPk⟩ HΦ
    ihave Hsame : |={⊤}=> (W ∗ Q) $$ [Hwand Hv]
    · imod Hwand $$ Hv with ⟨Hv, Hback⟩
      iapply Hback
      simp only [List.foldl_nil]; iexact Hv
    imod Hsame with ⟨HW, HQ⟩
    wp_apply HU1 $$ [$Hl $HW $HPk]
    iintro -
    iapply HΦ; iexact HQ

/-! #### The values the compaction's writes move (the snapshot image's (b), 2026-11-05) -/

/-- **The client's half of the safe-range deleted entries agrees with the batch lock's state**
(`backend.batchLocked_fkd`'s analogue). -/
theorem batchLocked_dls (γ : BNames) (P : BParams) (b : Loc) (st : BSess) (X : VData) :
    batchLocked (GF := GF) γ P b st ∗ dlsOwn γ X ⊢
      batchLocked γ P b st ∗ dlsOwn γ X ∗ ⌜X = dlR P st.dl⌝ := by
  unfold batchLocked batchLockedAt batchGhost batchGhostAt fkHalf fkHalfF dlsOwn
  iintro ⟨⟨%t, %db, #Ht, Hown, Hph, ⟨Hv, %n0, %w, %u, Hr, Ha, Hm, Hu, Ho, Hk, ⟨⟨Hfk, Hd, Hx⟩, Hokh⟩, #Hbr, %Hok⟩,
    %Hwf⟩, Hc⟩
  icombine Hc Hx gives %Heq
  iframe Hc
  isplitl
  · iexists t, db
    iframe
    iframe #
    ipureintro; exact ⟨Hok, Hwf⟩
  · ipureintro; exact Heq.2

/-- **The write right at its values agrees with the batch lock's state**: its compaction keys'
values are the writer's contents', its deleted entries the session's. -/
theorem batchLocked_bkMW (γ : BNames) (P : BParams) (b : Loc) (st : BSess) (w : FkVals) (X : VData) :
    batchLocked (GF := GF) γ P b st ∗ bkMW γ w X ⊢
      batchLocked γ P b st ∗ bkMW γ w X ∗ ⌜w = fkVals st.S ∧ X = dlR P st.dl⌝ := by
  iintro ⟨Hl, Hmw⟩
  iunfold bkMW at Hmw
  icases Hmw with ⟨Hf, Hw, HX⟩
  icases batchLocked_fkd γ P b st w $$ [$Hl $Hw] with ⟨Hl, Hw, %H1⟩
  icases batchLocked_dls γ P b st X $$ [$Hl $HX] with ⟨Hl, HX, %H2⟩
  iframe Hl
  iunfold bkMW
  iframe Hf Hw HX
  ipureintro; exact ⟨H1, H2⟩

theorem metaName_ne_keyName :
    go_etcd_io.etcd.server.v3.storage.schema.metaName ≠ keyName := by decide

/-- A put at a compaction key of the `Meta` bucket moves the compaction keys' values (`fkPutV`). -/
theorem fkVals_putMeta (S : Data) (k v : GoString) (hk : metaCompactKey k) :
    fkVals (S.insert metaBI.name ((bktOf S metaBI.name).insert k v)) = fkPutV (fkVals S) k v := by
  have hm : metaBI.name = go!"meta" := rfl
  rw [hm]
  rcases hk with rfl | rfl <;>
    simp (config := { decide := true }) [fkVals, fkPutV, dget, bktOf, schedKeyBytes, finKeyBytes,
      GMap.lookup_insert_eq_iff] <;>
    cases S !! go!"meta" <;> simp

/-- A delete from the `Key` bucket leaves the compaction keys' values. -/
theorem fkVals_delKey (S : Data) (k : GoString) :
    fkVals (S.insert keyBI.name ((bktOf S keyBI.name).delete k)) = fkVals S := by
  have hk : keyBI.name = go!"key" := rfl
  rw [hk]
  simp (config := { decide := true }) [fkVals, dget, GMap.lookup_insert_eq_iff]

/-- The session's deleted entries of the `Key` bucket are its safe-range ones (`dlR`). -/
theorem dlR_key {P : BParams} (hP : bridgeParams P) (X : VData) (k : GoString) :
    (dlR P X).lookup (keyName, k) = X.lookup (keyName, k) := by
  unfold dlR
  rw [GMap.lookup_filter]
  have h1 : P.SB keyName = true := by rw [hP.2.2.2.1]; exact decide_eq_true rfl
  have h2 : P.HB keyName = false := key_not_HB hP
  cases X.lookup (keyName, k) <;> simp [Option.filter, h1, h2]

/-- **The range's keys are still there or recorded deleted** (the compacting range's token,
`bkLockedC`): every key of the bucket `m'` the range read is in the writer's `Key` bucket or among
the session's deleted entries. -/
def keysKept (m' : Bucket) (st : BSess) : Prop :=
  ∀ k, (m'.lookup k).isSome → ((bktOf st.S keyName).lookup k).isSome ∨ (st.dl.lookup (keyName, k)).isSome

theorem keysKept_del {m' : Bucket} {st : BSess} (k : GoString) (h : keysKept m' st) :
    keysKept m' (st.del keyBI k) := by
  intro k' hk'
  have hS : (st.del keyBI k).S = st.S.insert keyName ((bktOf st.S keyName).delete k) := rfl
  have hD : (st.del keyBI k).dl = match (bktOf st.S keyName).lookup k with
      | some v => st.dl.insert (keyName, k) v | none => st.dl := rfl
  rw [hS, hD]
  have hb : bktOf (st.S.insert keyName ((bktOf st.S keyName).delete k)) keyName =
      (bktOf st.S keyName).delete k := by
    unfold bktOf; rw [GMap.lookup_insert]; rfl
  rw [hb]
  by_cases he : k' = k
  · subst he
    right
    cases hq : (bktOf st.S keyName).lookup k' with
    | some v => simp
    | none =>
      rcases h k' hk' with h1 | h1
      · rw [hq] at h1; cases h1
      · exact h1
  · rw [GMap.lookup_delete_ne _ (Ne.symm he)]
    rcases h k' hk' with h1 | h1
    · left; exact h1
    · right
      cases (bktOf st.S keyName).lookup k with
      | some v =>
        rw [GMap.lookup_insert_ne _ _ (fun e => he (Prod.mk.inj e).2.symm)]; exact h1
      | none => exact h1

theorem keysKept_putMeta {m' : Bucket} {st : BSess} (k v : GoString) (h : keysKept m' st) :
    keysKept m' (st.put metaBI k v false) := by
  intro k' hk'
  have hS : (st.put metaBI k v false).S =
      st.S.insert metaBI.name ((bktOf st.S metaBI.name).insert k v) := rfl
  have hD : (st.put metaBI k v false).dl = st.dl := rfl
  rw [hS, hD]
  have hb : bktOf (st.S.insert metaBI.name ((bktOf st.S metaBI.name).insert k v)) keyName =
      bktOf st.S keyName := by
    unfold bktOf; rw [GMap.lookup_insert_ne _ _ (show metaBI.name ≠ keyName from metaName_ne_keyName)]
  rw [hb]
  exact h k' hk'

/-- **A compaction delete of a kept key records it** (`dlStep`). -/
theorem dlStep_del {P : BParams} (hP : bridgeParams P) {st : BSess} {k : GoString}
    (hin : ((bktOf st.S keyName).lookup k).isSome ∨ (st.dl.lookup (keyName, k)).isSome) :
    dlStep (dlR P st.dl) (dlR P (st.del keyBI k).dl) k := by
  intro k'
  rw [dlR_key hP, dlR_key hP]
  have hD : (st.del keyBI k).dl = match (bktOf st.S keyName).lookup k with
      | some v => st.dl.insert (keyName, k) v | none => st.dl := rfl
  rw [hD]
  by_cases he : k' = k
  · subst he
    simp only [decide_true, Bool.or_true]
    cases hq : (bktOf st.S keyName).lookup k' with
    | some v => simp
    | none =>
      rcases hin with h1 | h1
      · rw [hq] at h1; cases h1
      · exact h1
  · simp only [he, decide_false, Bool.or_false]
    cases (bktOf st.S keyName).lookup k with
    | some v => rw [GMap.lookup_insert_ne _ _ (fun e => he (Prod.mk.inj e).2.symm)]
    | none => rfl

/-- (S1b, 2026-11-17) **A compaction record fits a bbolt entry**: its key and a revision's bytes. -/
theorem meta_entry_fits {k v : GoString} (hk : metaCompactKey k) (hv : metaRevVal v) :
    k.length + v.length ≤ bbolt.bboltEntryMax := by
  obtain ⟨x, -, rfl⟩ := hv
  rw [revBytes_length]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rcases hk with rfl | rfl <;> decide

/-- **A compaction key put into `Meta` in a fresh session** (the backend-compaction stage, R2-3;
`batchTxSpecG`'s `Meta` clause): the backend's `UnsafePut` into the hook bucket `Meta` (not
safe-range, untracked, the key not a hook's own: `hHK`), from the lock with no puts to the token
`bkLockedO … 1` (one operation over the free lock's, nothing the readers see changed), which only
`Unlock` takes (`bt_unlockOAt`). The value's form (`metaRevVal`) is the backend's well-formed one
(`hFV`: question 4, 2026-10-29), so the backend's bit of the compaction keys stays. -/
theorem bt_metaPut (hUP : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUL : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    {P : BParams} (hP : bridgeParams P)
    (hHK : ∀ k, metaCompactKey k → P.HK go_etcd_io.etcd.server.v3.storage.schema.metaName k = false)
    (hFV : ∀ v, metaRevVal v → P.FV v)
    (γ : BNames) (W Pk : IProp GF) (b t : Loc)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackend γ P W Pk b Pr ∗ bF go!"batchTx" b ↦□ t ⊢
      □ ∀ (w : FkVals) (X : VData), metaPutCap ⟨go.GoType.PointerType
        go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty, #t⟩
        iprop(bkLocked γ P b [] Pr ∗ bkMW γ w X)
        (fun k v => iprop((∃ U : IProp GF, U ∗ unlockAt ⟨go.GoType.PointerType
          go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty, #t⟩ (bkView γ) W Pk U []) ∗
          bkMW γ (fkPutV w k v) X)) := by
  iintro ⟨#Hpkg, #Hsch, #Hb, #Ht⟩ !> %w %X
  iunfold metaPutCap
  iintro !> %bk %key %val %k %v %Hkv %Φ !> ⟨#HM, ⟨Hl, Hfk⟩, #Hk, #Hv⟩ HΦ
  obtain ⟨hk, hv⟩ := Hkv
  icases isBackend_b γ P W Pk b (Pr := Pr) $$ Hb with ⟨%t', %rt, %db, %lg, -, -, -, -, -, -, -, -, -, -, -,
    %HPw⟩
  iunfold bkLocked at Hl
  icases Hl with ⟨%st, Hl⟩
  iunfold bkLockedAt at Hl
  icases Hl with ⟨Hl, Hwb, %Hs, HPr⟩
  icases batchLocked_wf γ P b st $$ Hl with ⟨Hl, %Hwf⟩
  icases batchLocked_bkMW γ P b st w X $$ [$Hl $Hfk] with ⟨Hl, Hfk, %Hwx⟩
  obtain ⟨rfl, rfl⟩ := Hwx
  ihave Hfk := bkMW_fkOwn γ _ _ $$ Hfk
  ihave #Hbk := meta_isBucket hID hName hSafe bk $$ [$Hsch $HM]
  have hvs := viewSame_noPuts hP Hwf Hs
  obtain ⟨hd, hp, -, -, hhw⟩ := Hs
  have hlim := HPw.2.2.1
  have hpend : sint.Z st.pend + 1 < 2 ^ 58 := by simp at hp; omega
  have hpz : sint.Z (st.pend + W64 1) = sint.Z st.pend + 1 := by word
  have hHB : P.HB metaBI.name = true := by rw [hP.2.2.1]; decide
  have hSB : P.SB metaBI.name = true → (∀ kc vc,
      (bktOf st.C metaBI.name).lookup kc = some vc → strLt kc k) ∧
      st.dl.lookup (metaBI.name, k) = none ∧ P.KV k := by
    intro h; rw [hP.2.2.2.1] at h; exact absurd h (by decide)
  have hlen : 0 < k.length ∧ k.length ≤ backend.maxKeySize := by
    rcases hk with rfl | rfl <;> decide
  ihave Hrb := rbPut_other (GF := GF) γ P metaBI.name st.S hP.2.2.2.2.2.1
  ihave Hhk : hkPut γ P metaBI.name k st.S $$ []
  · iapply hkPut_of_not_HK γ P metaBI.name k st.S (hHK k hk)
  ihave Hfp : fkPut γ metaBI.name k $$ [Hfk]
  · rw [fkPut_of_fk γ _ _ (fkKey_meta hk)]; iexact Hfk
  wp_apply (hUP γ P W Pk Pr b t st bk metaBI key val k v hP.2.1 hlen.1 hlen.2 hpend hSB
      (fun _ => hFV v hv) (fun h => by
        have h2 := hHK k hk
        rw [BParams.hvk_eq_hk (by rcases hk with rfl | rfl <;> decide)] at h
        unfold BParams.hk at h
        rw [show metaBI.name = go_etcd_io.etcd.server.v3.storage.schema.metaName from rfl, h2,
          Bool.and_false] at h
        cases h) (fun h => by
        have h2 := hHK k hk
        unfold BParams.hk at h
        rw [show metaBI.name = go_etcd_io.etcd.server.v3.storage.schema.metaName from rfl, h2,
          Bool.and_false] at h
        cases h))
    $$ [$Hb $Ht $Hl $Hbk $Hk $Hv $Hhk $Hrb $Hfp] as ⟨-, Hl, -, -, Hfp⟩
  have hfk : fkPut (GF := GF) γ go_etcd_io.etcd.server.v3.storage.schema.metaName k =
      iprop(∃ f : Nat, fkOwn γ f) := by
    exact fkPut_of_fk γ _ _ (fkKey_meta hk)
  rw [hfk]
  icases Hfp with ⟨%f', Hfp⟩
  icases fkOwn_bkMW γ f' $$ Hfp with ⟨%w', %X', Hfp⟩
  icases batchLocked_bkMW γ P b _ w' X' $$ [$Hl $Hfp] with ⟨Hl, Hfp, %Hwx'⟩
  obtain ⟨rfl, rfl⟩ := Hwx'
  have e1 : fkVals (st.put metaBI k v false).S = fkPutV (fkVals st.S) k v := fkVals_putMeta st.S k v hk
  have e2 : (st.put metaBI k v false).dl = st.dl := rfl
  rw [e1, e2]
  iapply HΦ
  isplitr [Hfp]
  rotate_left
  · iexact Hfp
  iexists (bkLockedO γ P b 1 Pr)
  isplitl [Hl Hwb HPr]
  · iunfold bkLockedO
    iexists (st.put metaBI k v false)
    rw [rbData_put_other st metaBI k v false hP.2.2.2.2.2.1]
    iframe
    ipureintro
    refine ⟨hd, ?_, viewSame_putHB HPw hHB hP.2.1 hvs, by omega, hhw⟩
    show sint.Z (st.pend + W64 1) < _
    simp at hp
    push_cast; omega
  iapply bt_unlockOAt hUL γ P W Pk b t Pr $$ [$Hpkg $Hb $Ht]

/-- The backend's `ForceCommit()`, as mvcc's contract states it (d6 (3b) step 3: relational, the post at the data the
commit committed, synced: `ForceCommit.spec`'s post verbatim). -/
theorem bk_forceCommit (hFC : backend.backend.ForceCommit.spec (GF := GF) (hG := hG))
    (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isBackend γ P W Pk b Pr ⊢
      □ (∀ (X : IProp GF) (Y : backend.Data → IProp GF), {{ bkRTx γ P b ∗ wbTok γ ∗ X ∗ bkReq γ P b X Y }}
          (App (Val #(methods (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty)
            go!"ForceCommit" #b)) (Val #()))
        {{ RET #(); bkRTx γ P b ∗ ∃ D : backend.Data, Y D ∗ bSynced γ D }}) := by
  iintro ⟨#Hpkg, #Hb⟩ !> %X %Y %Φ !> ⟨Hrt, Hwb, HX, #Hrq⟩ HΦ
  iunfold bkRTx at Hrt
  icases Hrt with ⟨Hrd, Ho⟩
  iunfold bkReq at Hrq
  icases Hrq with (#Hw | ⟨%W', %Pk', %Pkh', %Sv', %HkC', %Pr', #Hb', #Hcr⟩)
  · -- a plain wand (D11 (b) layer 2: at the backend's own held resources)
    icases isBackend_S γ P W Pk b Pr $$ Hb with ⟨%Pkh, %Sv, %HkC, #HbS⟩
    ihave #Hcr : commitReqD γ P Pk Pkh Sv b X Y Pr HkC $$ []
    · unfold commitReqD
      ileft
      iexact Hw
    wp_apply (hFC γ P W Pk Pkh Sv Pr HkC b rdOpen X Y) $$ [$HbS $Ho $Hwb $HX] as ⟨Ho, %D, HY, #HD⟩
    · iframe #
    iapply HΦ
    iunfold bkRTx
    iframe Hrd
    isplitl [Ho]
    · iexact Ho
    iexists D
    iframe HY HD
  · -- a request the backend's hooks serve
    wp_apply (hFC γ P W' Pk' Pkh' Sv' Pr' HkC' b rdOpen X Y) $$ [$Hb' $Ho $Hwb $HX] as ⟨Ho, %D, HY, #HD⟩
    · iframe #
    iapply HΦ
    iunfold bkRTx
    iframe Hrd
    isplitl [Ho]
    · iexact Ho
    iexists D
    iframe HY HD

end batch2

section cmpvocab
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The `Key` bucket's deletable keys** (the backend-compaction stage, `notes/backend-cmp-plan.md`
3.2, decision O1; Draft, 2026-10-28): the keys the backend's creator registered (at the backend's
`γ.dlg`, Draft round 2). -/
def bkDel (γ : backend.BNames) (k : GoString) : IProp GF := backend.dlIs γ (go!"key", k)


end cmpvocab

/-! ## The bridge -/

section main
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [schema_sem : go_etcd_io.etcd.server.v3.storage.schema.Assumptions]

/-- **A thin readers' state gives a thinned snapshot of the `Key` bucket** (the backend-compaction
stage's read cases): over a physical view thin of the logical view `vd` whose `Key` bucket is `m`,
the physical `Key` bucket `m'` (`m`'s entries the physical view has) is a key view of it, and every
key of `m` missing from `m'` is a registered deletable key (`bkDel`). -/
theorem keyView_thin (γ : backend.BNames) (P : BParams) (rv : RView) (vd : backend.VData)
    (m : Bucket) (hv : keyView vd m) :
    backend.thinV (GF := GF) γ (vData P rv) vd ⊢
      ∃ m' : Bucket, ⌜keyView (vData P rv) m'⌝ ∗ snapThin m m' (bkDel γ) := by
  iintro #Hth
  ihave %Hsub := backend.thinV_sub γ _ _ $$ Hth
  ihave #Hdl := backend.thinV_dl γ _ _ $$ Hth
  iexists GMap.filter (fun k _ => ((vData P rv).lookup (keyName, k)).isSome) m
  isplitr
  · ipureintro; exact keyView_sub hv Hsub
  iunfold snapThin
  isplitr
  · ipureintro
    intro k v h
    show m.lookup k = some v
    have h' : (m.lookup k).filter _ = some v := h
    cases hm : m.lookup k with
    | none => rw [hm] at h'; simp [Option.filter] at h'
    | some w =>
      rw [hm] at h'
      simp only [Option.filter] at h'
      split at h' <;> simp_all
  iintro !> %k %v %h
  obtain ⟨hm, hm'⟩ := h
  iunfold bkDel
  have hkn : (go!"key" : GoString) = keyName := by rfl
  rw [hkn]
  iapply Hdl
  ipureintro
  constructor
  · rw [hv]; simp [hm]
  · have h' : (m.lookup k).filter (fun _ => ((vData P rv).lookup (keyName, k)).isSome) = none := hm'
    rw [hm] at h'
    simp only [Option.filter] at h'
    split at h'
    · simp at h'
    · rename_i hc
      simpa using hc

/-- Publication needs only the relation from the read buffer to the
logical bucket. In particular, the caller's bView may be in cacheInv. -/
theorem keyWalk_of_thin {P : BParams} (hP : bridgeParams P) (γ : BNames) (rv : RView)
    (vd : VData) (m : Bucket) (hvd : keyView vd m) (hw : rv.2.Wf) (hs : safeRv P rv) :
    thinV (GF := GF) γ (vData P rv) vd ⊢
      ∃ phys : Bucket, snapThin m phys (bkDel γ) ∗
        ⌜entsSorted (rtForEach rv keyBI) ∧
          ∀ k v, (k, v) ∈ rtForEach rv keyBI ↔ phys.lookup k = some v⌝ := by
  iintro #Hth
  icases keyView_thin γ P rv vd m hvd $$ Hth with ⟨%phys, %hphys, #Hthin⟩
  iexists phys
  iframe Hthin
  ipureintro; exact rtForEach_key hP hw hs hphys

/-- Publish a logical bucket with all the new puts. This also covers a
writeback followed by an immediate commit or by a lease-bucket deletion
that leaves the same read buffer and the same non-hook data. -/
theorem sessPuts.publish {P : BParams} (hP : bridgeParams P) (γ : BNames)
    {st : BSess} {l : Puts} (hs : sessPuts P st l) (hwf : sessWf P st)
    (vd : VData) (m : Bucket) (hvd : keyView vd m) :
    thinV (GF := GF) γ (vData P (st.C, st.R)) vd ⊢
      thinV γ (vData P (st.C, writebackR st.W st.R)) (relog P vd st) ∗
      ⌜keyView (relog P vd st) (l.foldl (fun m p => GMap.insert p.1 p.2 m) m)⌝ := by
  iintro #Hth
  ihave %Hsub := thinV_sub γ _ _ $$ Hth
  rw [hs.writeback_eq hwf]
  isplitr
  · iapply thinV_relog γ P vd st $$ Hth
  ipureintro; exact keyView_relog hP hwf hs hvd Hsub

/-- The entries lent to the hashing visitor are precisely the ordered
physical bucket. Relate them to any coexisting share of the logical
bucket before the reader gives up its transaction. -/
theorem rtHeld_keyWalk {P : BParams} (hP : bridgeParams P) (γ : BNames) (b rtx : Loc)
    (rv : RView) (q : Qp) (m : Bucket) :
    rtHeld (GF := GF) γ P b rtx rv ∗ bkView γ q m ⊢
      rtHeld γ P b rtx rv ∗ bkView γ q m ∗
      ∃ phys : Bucket, snapThin m phys (bkDel γ) ∗
        ⌜entsSorted (rtForEach rv keyBI) ∧
          ∀ k v, (k, v) ∈ rtForEach rv keyBI ↔ phys.lookup k = some v⌝ := by
  unfold bkView
  iintro ⟨Hh, %vd, Hv, %hvd⟩
  icases rtHeld_view γ P b rtx rv q vd $$ [$Hh $Hv] with ⟨Hh, Hv, #Hth⟩
  icases rtHeld_wf γ P b rtx rv $$ Hh with ⟨Hh, %hw⟩
  icases rtHeld_safe γ P b rtx rv $$ Hh with ⟨Hh, %hs⟩
  iframe Hh
  isplitl [Hv]
  · iexists vd; iframe Hv; ipureintro; exact hvd
  iapply keyWalk_of_thin hP γ rv vd m hvd hw hs $$ Hth

/-- **`ConcurrentReadTx()` as mvcc's contract states it, over the thin view** (the bridge with the
compaction's first read case): the snapshot is the physical `Key` bucket, thinned from the logical
one by registered deletable keys (`keyView_thin`). -/
theorem bridge_crtC (hCRT : backend.backend.ConcurrentReadTx.spec (GF := GF) (hG := hG))
    (hRL : backend.concurrentReadTx.RLock.spec (GF := GF) (hG := hG))
    (hRU : backend.concurrentReadTx.RUnlock.spec (GF := GF) (hG := hG))
    (hUR : backend.concurrentReadTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    {P : BParams} (hP : bridgeParams P) (γ : BNames) (W Pk : IProp GF) (b : Loc)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackend γ P W Pk b Pr ⊢
      □ (∀ (q : Qp) (m : Bucket),
        {{ bkView γ q m ∗ bkRTx γ P b }}
          (App (Val #(methods (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty)
            go!"ConcurrentReadTx" #b)) (Val #()))
        {{ (rt : GoInterfaceOk), RET #(GoInterface.ok rt); bkView γ q m ∗
            ∃ L : IProp GF, L ∗ keyReadSnap (bkView γ) (bkRTx γ P b) (bkNoCmpF γ) (bkDel γ) false rt m L }}) := by
  iintro ⟨#Hpkg, #Hsch, #Hb⟩ !> %q %m %Φ !> ⟨Hv, Hrt⟩ HΦ
  iunfold bkView at Hv
  icases Hv with ⟨%vd, Hv, %Hvd⟩
  iunfold bkRTx at Hrt
  icases Hrt with ⟨Hrd, Ho⟩
  wp_apply (hCRT γ P W Pk Pr b q rdOpen vd) $$ [$Hb $Hrd $Hv $Ho]
    as %crt %rtx %nm %rv ⟨Hsnap, #Hth, Hback, Hv, Ho⟩
  icases keyView_thin γ P rv vd m Hvd $$ Hth with ⟨%m', %Hv', #Hthin⟩
  iapply HΦ
  isplitl [Hv]
  · iunfold bkView
    iexists vd
    iframe Hv
    ipureintro; exact Hvd
  iexists (crtTok γ P b crt rtx nm rv rdOpen)
  isplitl [Hsnap Hback Ho]
  · iunfold crtTok; iframe
  iunfold keyReadSnap
  iintro !> %q' %Φ' !> ⟨HL, Hv''⟩ HΦ'
  wp_apply (hRL crt)
  iapply HΦ'
  iframe Hv''
  iexists m', (rdB nm rtx), (crtTok γ P b crt rtx nm rv rdOpen)
  iframe HL
  isplitr
  · iapply crt_locked hRU hUR hID hName hSafe hP γ W Pk b crt rtx rv m' Hv' _ $$ [$Hpkg $Hsch]
  iexact Hthin

/-- **`ReadTx()` as mvcc's contract states it, over the thin view** (the bridge with the
compaction's second read case): `RLock` finds the readers' state thin of the caller's view
(`rtHeld_view`), its `Key` bucket thinned by registered deletable keys (`keyView_thin`). -/
theorem bridge_rtC (hRT : backend.backend.ReadTx.spec (GF := GF) (hG := hG))
    (hRL : backend.readTx.RLock.spec (GF := GF) (hG := hG))
    (hRU : backend.readTx.RUnlock.spec (GF := GF) (hG := hG))
    (hUR : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    {P : BParams} (hP : bridgeParams P) (γ : BNames) (W Pk : IProp GF) (b : Loc)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackend γ P W Pk b Pr ∗ keySized γ P b ⊢
      □ (∀ (q : Qp) (m : Bucket),
        {{ bkView γ q m ∗ bkRTx γ P b }}
          (App (Val #(methods (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty)
            go!"ReadTx" #b)) (Val #()))
        {{ (rt : GoInterfaceOk), RET #(GoInterface.ok rt); bkView γ q m ∗
            ∃ L : IProp GF, L ∗ keyReadSnap (bkView γ) (bkRTx γ P b) (bkNoCmpF γ) (bkDel γ) true rt m L }}) := by
  iintro ⟨#Hpkg, #Hsch, #Hb, #Hsafe⟩ !> %q %m %Φ !> ⟨Hv, Hrt⟩ HΦ
  wp_apply (hRT γ P W Pk Pr b) $$ [$Hb] as %rt #Hrtf
  iapply HΦ
  iframe Hv
  iexists (bkRTx γ P b)
  iframe Hrt
  iunfold keyReadSnap
  iintro !> %q' %Φ' !> ⟨HL, Hv'⟩ HΦ'
  iunfold bkRTx at HL
  icases HL with ⟨Hrd, Ho⟩
  wp_apply (hRL γ P W Pk Pr b rt rdOpen) $$ [$Hb $Hrtf $Hrd $Ho] as ⟨%rtx, %rv, Hh, Ho⟩
  iunfold bkView at Hv'
  icases Hv' with ⟨%vd, Hv', %Hvd⟩
  icases rtHeld_view γ P b rtx rv q' vd $$ [$Hh $Hv'] with ⟨Hh, Hv', #Hth⟩
  icases rtHeld_fkRd γ P b rtx rv $$ Hh with ⟨Hh, #Hfk⟩
  icases keyView_thin γ P rv vd m Hvd $$ Hth with ⟨%m', %Hvm', #Hthin⟩
  iapply HΦ'
  isplitl [Hv']
  · iunfold bkView
    iexists vd
    iframe Hv'
    ipureintro; exact Hvd
  iunfold rtHeld at Hh
  icases Hh with ⟨%nm, Hh⟩
  iexists m', (rdB nm rtx), (rtTok γ P b rtx nm rv rdOpen)
  isplitl [Hh Ho]
  · iunfold rtTok; iframe
  isplitr
  · iapply rt_locked (Pr := Pr) hRU hUR hID hName hSafe hP γ W Pk b rt rtx rv m' Hvm'
      $$ [$Hpkg $Hsch $Hb $Hrtf $Hsafe $Hfk]
  iexact Hthin

/-! ### The compacting range (the backend-compaction stage, 3.1-3.5; review round 2, R2-3) -/

/-- The writer's contents off the hook's buckets after a delete from the `Key` bucket: the key
gone, nothing else. -/
theorem sData_delKey_lookup {P : BParams} (hP : bridgeParams P) (S : Data) (k : GoString)
    (nk : GoString × GoString) :
    (sData P (S.insert keyName ((bktOf S keyName).delete k))).lookup nk =
      if nk = (keyName, k) then none else (sData P S).lookup nk := by
  rw [sData_lookup, sData_lookup, dget_insert]
  obtain ⟨n, k'⟩ := nk
  by_cases hn : n = keyName
  · subst hn
    simp only [key_not_HB hP, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, true_and]
    by_cases hk : k' = k
    · subst hk; simp
    · rw [if_neg hk, GMap.lookup_delete_ne _ (Ne.symm hk), dget_bktOf]
  · have hn' : keyName ≠ n := fun e => hn e.symm
    have hne : ¬ ((n, k') = (keyName, k)) := fun e => hn (Prod.mk.inj e).1
    rw [if_neg hn', if_neg hne]

/-- A delete of a registered `Key` key keeps the writer's contents thin of a view. -/
theorem thinV_delKey {P : BParams} (hP : bridgeParams P) (γ : BNames) (S : Data) (V : VData)
    (k : GoString) :
    thinV (GF := GF) γ (sData P S) V ∗ backend.dlIs γ (keyName, k) ⊢
      thinV γ (sData P (S.insert keyName ((bktOf S keyName).delete k))) V := by
  iintro ⟨#Hth, #Hd⟩
  ihave %Hsub := thinV_sub γ _ _ $$ Hth
  ihave #Hdl := thinV_dl γ _ _ $$ Hth
  iapply thinV_intro
  isplitr
  · ipureintro
    intro nk v h
    rw [sData_delKey_lookup hP] at h
    split at h
    · cases h
    · exact Hsub nk v h
  · iintro !> %nk %h
    obtain ⟨hV, hn⟩ := h
    rw [sData_delKey_lookup hP] at hn
    by_cases he : nk = (keyName, k)
    · subst he; iexact Hd
    · rw [if_neg he] at hn
      iapply Hdl
      ipureintro; exact ⟨hV, hn⟩

/-- A put into a hook's bucket leaves the write buffer's other buckets. -/
theorem wbNoKey_putHB {P : BParams} (hWf : P.Wf) {st : BSess} {bi : BucketInfo} {k v : GoString}
    (hb : P.HB bi.name = true) (hhas : P.has bi)
    (h : ∀ n i, P.BT.lookup n = some i → P.HB n = false → bkOf st.W.bks i = []) :
    ∀ n i, P.BT.lookup n = some i → P.HB n = false → bkOf (st.put bi k v false).W.bks i = [] := by
  intro n i hn hnb
  show bkOf (wbAdd st.W.bks bi.id (k, v)) i = []
  rw [bkOf_wbAdd]
  split
  · rename_i hid
    subst hid
    have := hWf.1 n bi.name bi.id hn hhas
    subst this
    rw [hb] at hnb; cases hnb
  · exact h n i hn hnb

/-- The cursor's range of one bucket's sorted entries, with an end key and a positive limit: the
bucket's range, its first `limit` entries. -/
theorem cursorRange_bucket (B : BktData) (klo khi : GoString) (lim : w64) (hne : khi ≠ [])
    (hl : 0 < sint.Z lim) :
    cursorRange (bktEnts B) klo khi lim = (bucketRange B klo khi).take (sint.Z lim).toNat := by
  rw [cursorRange_window _ _ _ _ hne, if_neg (by omega)]
  have h := windows_range (bktEnts B) [] B B klo khi (fun e => mem_bktEnts B e) (bktEnts_sorted B)
    entsSorted_nil (fun k => by simp [lastVal]) (fun _ _ _ _ he => by cases he)
  simp only [window, List.dropWhile_nil, List.takeWhile_nil, List.append_nil] at h
  unfold window
  rw [h]

/-- **The deleted entries agree with a client's view, under the batch lock** (`batchViewQ_bView_dl`
at the held lock). -/
theorem batchLocked_dlsW (γ : BNames) (P : BParams) (b : Loc) (st : BSess) (q : Qp) (vd : VData) :
    batchLocked (GF := GF) γ P b st ∗ bView γ q vd ⊢
      batchLocked γ P b st ∗ bView γ q vd ∗ ⌜dlsW P st vd⌝ := by
  unfold batchLocked batchLockedAt batchGhost batchGhostAt
  iintro ⟨⟨%t, %db, #Ht, Hown, Hph, ⟨Hv, Hrest⟩, %Hwf⟩, Hc⟩
  ihave ⟨Hv, Hc, %Hd⟩ := batchViewQ_bView_dl γ P st q vd $$ [$Hv $Hc]
  iframe Hc
  isplitl
  · iexists t, db
    iframe
    iframe #
    ipureintro; exact Hwf
  ipureintro; exact Hd

/-- **The session's `Key` bucket holds every entry of the physical one** (the logical view `m` but
the deleted entries the session records): what the compacting range reads (the job's cursor; the
snapshot image's tracking, 2026-11-06). -/
theorem key_phys_sub {P : BParams} (hP : bridgeParams P) {st : BSess} {vd : VData} {m m' : Bucket}
    (hvd : keyView vd m) (hS : keyView (sData P st.S) m') (hdl : dlsOk P st vd) (k : GoString)
    (hk : snap.physLookup m (dlR P st.dl) k ≠ none) : (m'.lookup k).isSome := by
  have hsb : P.SB keyName = true := by rw [hP.2.2.2.1]; exact decide_eq_true rfl
  have hhb : P.HB keyName = false := key_not_HB hP
  unfold snap.physLookup at hk
  rw [dlR_key hP] at hk
  cases hx : st.dl.lookup (keyName, k) with
  | some x => rw [hx] at hk; simp at hk
  | none =>
    rw [hx] at hk
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte] at hk
    have hv : vd.lookup (keyName, k) ≠ none := by
      rw [hvd keyName k]; simpa using hk
    have hS' := hS keyName k
    simp only [↓reduceIte] at hS'
    cases hs : (sData P st.S).lookup (keyName, k) with
    | none => exact absurd hx (hdl.1 (keyName, k) hsb hhb hv hs)
    | some v => rw [hs] at hS'; rw [← hS']; rfl

/-- **The compacting range's token** (`batchTxSpecG`'s limited-range clause; review round 2, R2-3):
the batch lock held in a session of the write transaction `tx` the range read, whose operations
since its fresh lock are deletes of registered `Key` keys and puts into `Meta` (so the writer's
contents off the hook's buckets are thin of the readers' view, and the write buffer holds nothing
off the hook's buckets), out of the hook's window, with room for `n` more operations and a commit's
hook, and a write-back's budget: what `Unlock`'s first branch (nothing the readers see changed
but registered deletes) takes. -/
def bkLockedC (γ : BNames) (P : BParams) (b : Loc) (tx : Loc) (nm : DBNames) (m' : Bucket) (n : Nat)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) : IProp GF :=
  iprop(∃ st : BSess, batchLocked γ P b st ∗ wbTok γ ∗
    thinV γ (sData P st.S) (vData P (st.C, st.R)) ∗
    ⌜st.tx = tx ∧ st.nm = nm ∧ st.cnt.hw = false ∧ sint.Z st.pend + n + P.hookMax < 2 ^ 58 ∧
      (∀ n i, P.BT.lookup n = some i → P.HB n = false → bkOf st.W.bks i = []) ∧
      keysKept m' st⌝ ∗ Pr (rbData P st.S))

/-- **The compacting range** (`batchTxSpecG`'s limited-range clause, the real backend's; the
backend-compaction stage, 3.1-3.5; R2-3): `UnsafeRange(Key, lo, hi, limit)` from a fresh session's
lock reads the session's `Key` bucket, the logical bucket `m` thin of the keys the readers no longer
see (registered as deletable); the session then continues in the token `bkLockedC` at the range's
write transaction, whose slices stay readable under it, through deletes of registered keys it
returned and compaction-key puts into `Meta` (with the client's half of the compaction keys' flag,
given back), each one step of the budget, to `Unlock`. -/
theorem bt_rangeC (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hDel : backend.batchTxBuffered.UnsafeDelete.spec (GF := GF) (hG := hG))
    (hUP : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUL : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    {P : BParams} (hP : bridgeParams P)
    (hHK : ∀ k, metaCompactKey k → P.HK go_etcd_io.etcd.server.v3.storage.schema.metaName k = false)
    (hFV : ∀ v, metaRevVal v → P.FV v)
    (γ : BNames) (W Pk : IProp GF) (b t : Loc)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackend γ P W Pk b Pr ∗ bF go!"batchTx" b ↦□ t ⊢
      □ (∀ (q : Qp) (m : Bucket) (bk : GoInterface) (lo hi : GoSlice)
          (klo khi : GoString) (limit : w64) (dqlo dqhi : DFrac) (w0 : FkVals) (X0 : VData),
        ⌜0 < sint.Z limit ∧ sint.Z limit ≤ rangeLimitMax ∧ khi ≠ []⌝ →
        {{ globalAddr go_etcd_io.etcd.server.v3.storage.schema.Key ↦□ bk ∗ bkLocked γ P b [] Pr ∗
            bkView γ q m ∗ lo ↦*{dqlo} klo ∗ hi ↦*{dqhi} khi ∗ bkMW γ w0 X0 }}
          (App (App (App (App (Val #(methods (go.GoType.PointerType
            go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty) go!"UnsafeRange" #t))
            (Val #bk)) (Val #lo)) (Val #hi)) (Val #limit))
        {{ (ks vs : GoSlice), RET (PairV #ks #vs); bkView γ q m ∗ lo ↦*{dqlo} klo ∗
            hi ↦*{dqhi} khi ∗ bkMW γ w0 X0 ∗
            ∃ (m' : Bucket) (Rd : GoSlice → GoString → IProp GF) (U : Nat → IProp GF),
              U ((sint.Z limit).toNat + 1) ∗
              snapThin m m' (bkDel γ) ∗
              ⌜∀ k, snap.physLookup m X0 k ≠ none → (m'.lookup k).isSome⌝ ∗
              (□ ∀ n : Nat, rdCap Rd (U n)) ∗ (□ ∀ n : Nat, rdCap2 Rd (U n)) ∗
              pairVals Rd ks vs ((bucketRange m' klo khi).take (sint.Z limit).toNat) ∗
              □ (∀ (key : GoSlice) (k : GoString) (n : Nat),
                ∀ (w : FkVals) (X : VData),
                {{ globalAddr go_etcd_io.etcd.server.v3.storage.schema.Key ↦□ bk ∗ U (n + 1) ∗
                    bkDel γ k ∗ □ Rd key k ∗ ⌜(m'.lookup k).isSome⌝ ∗ bkMW γ w X ∗ backend.srHeld γ b }}
                  (App (App (Val #(methods (go.GoType.PointerType
                    go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty) go!"UnsafeDelete"
                    #t)) (Val #bk)) (Val #key))
                {{ RET #(); U n ∗ backend.srHeld γ b ∗ ∃ X' : VData, bkMW γ w X' ∗ ⌜dlStep X X' k⌝ }}) ∗
              (□ ∀ (n : Nat) (w : FkVals) (X : VData), metaPutCap ⟨go.GoType.PointerType
                go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty, #t⟩
                iprop(U (n + 1) ∗ bkMW γ w X) (fun k v => iprop(U n ∗ bkMW γ (fkPutV w k v) X))) ∗
              □ (∀ n : Nat, {{ U n ∗ W ∗ Pk }}
                  (App (Val #(methods (go.GoType.PointerType
                    go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty) go!"Unlock" #t))
                    (Val #()))
                  {{ RET #(); True }}) }}) := by
  iintro ⟨#Hpkg, #Hsch, #Hb, #Ht⟩ !> %q %m %bk %lo %hi %klo %khi %lim %dqlo %dqhi %w0 %X0 %Hlim %Φ
    !> ⟨#HK, Hl, Hv, Hlo, Hhi, HMW⟩ HΦ
  obtain ⟨hl0, hlm, hne⟩ := Hlim
  icases isBackend_b γ P W Pk b (Pr := Pr) $$ Hb with ⟨%t', %rt, %db, %lg, -, -, -, -, -, -, -, -, -, -, -,
    %HPw⟩
  iunfold bkLocked at Hl
  icases Hl with ⟨%st, Hl⟩
  iunfold bkLockedAt at Hl
  icases Hl with ⟨Hl, Hwb, %Hs, HPr⟩
  icases batchLocked_wf γ P b st $$ Hl with ⟨Hl, %Hwf⟩
  iunfold bkView at Hv
  icases Hv with ⟨%vd, Hv, %Hvd⟩
  icases batchLocked_thin γ P b st q vd $$ [$Hl $Hv] with ⟨Hl, Hv, #Hth⟩
  ihave %Hsub := thinV_sub γ _ _ $$ Hth
  ihave #Hdl := thinV_dl γ _ _ $$ Hth
  have hph := keyView_sub (rv := (st.C, st.R)) Hvd Hsub
  have hS := sData_puts hP Hwf Hs hph
  have hB : bktOf st.S go_etcd_io.etcd.server.v3.storage.schema.keyName =
      GMap.filter (fun k _ => ((vData P (st.C, st.R)).lookup (keyName, k)).isSome) m :=
    GMap.ext (fun k => bktOf_of_sData hP hS k)
  -- (the job's cursor) the range reads every entry of the physical bucket
  icases batchLocked_bkMW γ P b st w0 X0 $$ [$Hl $HMW] with ⟨Hl, HMW, %HwX⟩
  icases batchLocked_dlsW γ P b st q vd $$ [$Hl $Hv] with ⟨Hl, Hv, %HdW⟩
  have Hphys : ∀ k, snap.physLookup m X0 k ≠ none →
      ((GMap.filter (fun k _ => ((vData P (st.C, st.R)).lookup (keyName, k)).isSome) m).lookup k).isSome := by
    intro k hk
    rw [HwX.2] at hk
    have := key_phys_sub hP Hvd hS (HdW.2.1 (HdW.2.2 Hs.2.2.2.2)) k hk
    simpa using this
  ihave #Hbk := key_isBucket hID hName hSafe bk $$ [$Hsch $HK]
  ihave %Hiff := endKey_nil_iff hi khi dqhi hne $$ Hhi
  iapply wp_fupd
  wp_apply (hUR γ P W Pk Pr b t st bk keyBI lo hi klo khi dqlo dqhi lim Hiff)
    $$ [$Hb $Ht $Hl $Hbk $Hlo $Hhi] as %ks %vs ⟨Hl, Hlo, Hhi, Hout, #Hcap⟩
  irevert Hout
  rw [hB, cursorRange_bucket _ _ _ _ hne hl0]
  iintro Hout
  imod kvsOutRd_pairVals _ st.tx ks vs _ $$ Hout with #Hkv
  imodintro
  iapply HΦ
  iframe Hlo Hhi HMW
  isplitl [Hv]
  · iunfold bkView
    iexists vd
    iframe Hv
    ipureintro; exact Hvd
  iexists (GMap.filter (fun k _ => ((vData P (st.C, st.R)).lookup (keyName, k)).isSome) m),
    (rdB st.nm st.tx), (fun n => bkLockedC γ P b st.tx st.nm
      (GMap.filter (fun k _ => ((vData P (st.C, st.R)).lookup (keyName, k)).isSome) m) n Pr)
  have hroom0 := HPw.2.2.1
  have hhm := HPw.2.2.2.1
  have hp0 := Hs.2.1
  simp only [List.length_nil] at hp0
  have hkn : (go!"key" : GoString) = keyName := by rfl
  -- the token at the start: the fresh session, nothing changed
  isplitl [Hl Hwb HPr]
  · iunfold bkLockedC
    iexists st
    iframe Hl Hwb HPr
    ihave ⟨Hthin, %HW⟩ := viewSame_thin (GF := GF) γ P st (viewSame_noPuts hP Hwf Hs)
    iframe Hthin
    ipureintro
    refine ⟨rfl, rfl, Hs.2.2.2.2, ?_, HW, fun k hk => Or.inl ?_⟩
    rotate_left
    · have hB' := hB
      simp only [keyName] at hB' ⊢
      rw [hB']; exact hk
    unfold rangeLimitMax at hlm
    have : ((sint.Z lim).toNat : Int) = sint.Z lim := Int.toNat_of_nonneg (by omega)
    push_cast
    omega
  -- the bucket read: the logical bucket thin of the registered keys, holding the physical one
  isplitr
  · iunfold snapThin
    isplitr
    · ipureintro
      intro k v h
      simp only [GMap.lookup_filter] at h
      cases hm : m.lookup k with
      | none => rw [hm] at h; cases h
      | some w =>
        rw [hm] at h
        simp only [Option.filter] at h
        split at h
        · exact h
        · cases h
    · iintro !> %k %v %h
      obtain ⟨hm, hm'⟩ := h
      simp only [GMap.lookup_filter, hm, Option.filter] at hm'
      cases hq : (vData P (st.C, st.R)).lookup (keyName, k) with
      | some w => rw [hq] at hm'; simp at hm'
      | none =>
        iunfold bkDel
        rw [hkn]
        iapply Hdl
        ipureintro
        refine ⟨?_, hq⟩
        rw [Hvd]; simp [hm]
  isplitr
  · ipureintro; exact Hphys
  -- its slices, readable under the token
  isplitr
  · iintro !> %n
    iunfold rdCap
    iintro !> %s %v #HRd HU
    iunfold bkLockedC at HU
    icases HU with ⟨%st', Hl', Hwb', #Hth', %Hc, HPr'⟩
    icases batchLocked_rdB γ P b st st' s v $$ [$HRd $Hl'] with ⟨%dq, Hsl, Hback⟩
    · ipureintro; exact ⟨Hc.1, Hc.2.1⟩
    iexists dq
    iframe Hsl
    iintro Hsl
    ihave Hl' := Hback $$ Hsl
    iunfold bkLockedC
    iexists st'
    iframe Hl' Hwb' Hth' HPr'
    ipureintro; exact Hc
  isplitr
  · iintro !> %n
    iunfold rdCap2
    iintro !> %s1 %s2 %v1 %v2 #HR1 #HR2 HU
    iunfold bkLockedC at HU
    icases HU with ⟨%st', Hl', Hwb', #Hth', %Hc, HPr'⟩
    icases batchLocked_rdB2 γ P b st st' s1 s2 v1 v2 $$ [$HR1 $HR2 $Hl'] with
      ⟨%dq1, %dq2, Hs1, Hs2, Hback⟩
    · ipureintro; exact ⟨Hc.1, Hc.2.1⟩
    iexists dq1, dq2
    iframe Hs1 Hs2
    iintro Hs1 Hs2
    ihave Hl' := Hback $$ Hs1 Hs2
    iunfold bkLockedC
    iexists st'
    iframe Hl' Hwb' Hth' HPr'
    ipureintro; exact Hc
  isplitr
  · iexact Hkv
  -- a delete of a registered key the range returned
  isplitr
  · iintro !> %key %k %n %w %X %Φ' !> ⟨#HK', HU, Hd, #HRd, %Hmk, Hmw, Hsh⟩ HΦ'
    -- (#92 landing 2a) the job's share of the safe-range delete right, from its read-locked slot
    iunfold backend.srHeld at Hsh
    icases Hsh with ⟨Hshl, Hsrd⟩
    iunfold bkLockedC at HU
    icases HU with ⟨%st', Hl', Hwb', #Hth', %Hc, HPr'⟩
    ihave %Hsub' := thinV_sub γ _ _ $$ Hth'
    have hsbK : P.SB keyBI.name = true := by
      rw [hP.2.2.2.1]; exact decide_eq_true rfl
    icases batchLocked_bkMW γ P b st' w X $$ [$Hl' $Hmw] with ⟨Hl', Hmw, %Hwx⟩
    obtain ⟨rfl, rfl⟩ := Hwx
    ihave Hmw := bkMW_fkOwn γ _ _ $$ Hmw
    ihave Hdlp := dlPut_sb_intro (GF := GF) γ P keyBI.name hsbK $$ Hmw
    obtain ⟨htx, hnm, hhw, hroom, hW, hK⟩ := Hc
    icases batchLocked_wf γ P b st' $$ Hl' with ⟨Hl', %Hwf'⟩
    have hp0' : 0 ≤ sint.Z st'.pend := Hwf'.2.2.2.2.1
    have hpend : sint.Z st'.pend + 1 < 2 ^ 58 := by push_cast at hroom; omega
    ihave Hrb := rbPut_other (GF := GF) γ P keyBI.name st'.S hP.2.2.2.2.1
    ihave Harg : iprop(∃ own : Bool,
        if own then key ↦*{DFrac.discard} k else txBytes st'.tx st'.nm key k) $$ [HRd]
    · icases (rdB_iff _ _ _ _).1 $$ HRd with (#Hks | #Hks)
      · iexists true
        simp only [↓reduceIte]
        iexact Hks
      · iexists false
        simp only [Bool.false_eq_true, ↓reduceIte]
        rw [htx, hnm]
        iexact Hks
    icases Harg with ⟨%own, Harg⟩
    ihave Hsrd : srdPut γ P b keyBI.name sync.rfrac $$ [Hsrd]
    · rw [srdPut_sb (GF := GF) γ P b keyBI.name sync.rfrac hsbK]; iexact Hsrd
    wp_apply (hDel γ P W Pk Pr b t st' bk keyBI key k DFrac.discard own sync.rfrac hP.1 hpend (key_not_hk hP k)
        (key_not_fk k) (fun _ hs => by
          cases hq : (sData P st'.S).lookup (keyBI.name, k) with
          | none => exact absurd hq hs
          | some v => rw [Hsub' _ v hq]; simp))
      $$ [$Hb $Ht $Hl' $Hbk $Harg $Hrb $Hdlp $Hsrd] as ⟨Hl', -, -, Hdlp, Hsrd⟩
    ihave Hsrd : srdRight γ b sync.rfrac $$ [Hsrd]
    · rw [← srdPut_sb (GF := GF) γ P b go_etcd_io.etcd.server.v3.storage.schema.keyName sync.rfrac hsbK]; iexact Hsrd
    ihave Hmw := dlPut_sb_elim (GF := GF) γ P go_etcd_io.etcd.server.v3.storage.schema.keyName hsbK $$ Hdlp
    icases Hmw with ⟨%f', Hmw⟩
    icases fkOwn_bkMW γ f' $$ Hmw with ⟨%w', %X', Hmw⟩
    icases batchLocked_bkMW γ P b _ w' X' $$ [$Hl' $Hmw] with ⟨Hl', Hmw, %Hwx'⟩
    obtain ⟨rfl, rfl⟩ := Hwx'
    have he : fkVals (st'.del keyBI k).S = fkVals st'.S := fkVals_delKey st'.S k
    rw [he]
    iapply HΦ'
    isplitr [Hmw Hshl Hsrd]
    rotate_left
    · isplitl [Hshl Hsrd]
      · iunfold backend.srHeld; iframe Hshl Hsrd
      iexists _
      iframe Hmw
      ipureintro; exact dlStep_del hP (hK k Hmk)
    iunfold bkLockedC
    iexists (st'.del keyBI k)
    rw [rbData_del_other st' keyBI k hP.2.2.2.2.1]
    iframe Hl' Hwb' HPr'
    isplitl [Hd]
    · have hS' : (st'.del keyBI k).S = st'.S.insert keyName ((bktOf st'.S keyName).delete k) := rfl
      have hC' : (st'.del keyBI k).C = st'.C := rfl
      have hR' : (st'.del keyBI k).R = st'.R := rfl
      rw [hS', hC', hR']
      iapply thinV_delKey hP γ st'.S _ k
      iframe Hth'
      iunfold bkDel at Hd
      rw [← hkn]
      iexact Hd
    · ipureintro
      refine ⟨htx, hnm, hhw, ?_, hW, keysKept_del k hK⟩
      show sint.Z (st'.pend + W64 1) + n + P.hookMax < _
      have : sint.Z (st'.pend + W64 1) = sint.Z st'.pend + 1 := by word
      push_cast at hroom
      omega
  -- a compaction key put into `Meta`, with the flag's half
  isplitr
  · iintro !> %n %w %X
    iunfold metaPutCap
    iintro !> %bk2 %key %val %k %v %Hkv %Φ' !> ⟨#HM, ⟨HU, Hfk⟩, #Hk, #Hv⟩ HΦ'
    obtain ⟨hk, hv⟩ := Hkv
    iunfold bkLockedC at HU
    icases HU with ⟨%st', Hl', Hwb', #Hth', %Hc, HPr'⟩
    obtain ⟨htx, hnm, hhw, hroom, hW, hK⟩ := Hc
    icases batchLocked_wf γ P b st' $$ Hl' with ⟨Hl', %Hwf'⟩
    icases batchLocked_bkMW γ P b st' w X $$ [$Hl' $Hfk] with ⟨Hl', Hfk, %Hwx⟩
    obtain ⟨rfl, rfl⟩ := Hwx
    ihave Hfk := bkMW_fkOwn γ _ _ $$ Hfk
    have hp0' : 0 ≤ sint.Z st'.pend := Hwf'.2.2.2.2.1
    have hpend : sint.Z st'.pend + 1 < 2 ^ 58 := by push_cast at hroom; omega
    ihave #Hbk2 := meta_isBucket hID hName hSafe bk2 $$ [$Hsch $HM]
    have hHB : P.HB metaBI.name = true := by rw [hP.2.2.1]; decide
    have hSB : P.SB metaBI.name = true → (∀ kc vc,
        (bktOf st'.C metaBI.name).lookup kc = some vc → strLt kc k) ∧
        st'.dl.lookup (metaBI.name, k) = none ∧ P.KV k := by
      intro h; rw [hP.2.2.2.1] at h; exact absurd h (by decide)
    have hlen : 0 < k.length ∧ k.length ≤ backend.maxKeySize := by
      rcases hk with rfl | rfl <;> decide
    ihave Hrb := rbPut_other (GF := GF) γ P metaBI.name st'.S hP.2.2.2.2.2.1
    ihave Hhk : hkPut γ P metaBI.name k st'.S $$ []
    · iapply hkPut_of_not_HK γ P metaBI.name k st'.S (hHK k hk)
    ihave Hfp : fkPut γ metaBI.name k $$ [Hfk]
    · rw [fkPut_of_fk γ _ _ (fkKey_meta hk)]; iexact Hfk
    wp_apply (hUP γ P W Pk Pr b t st' bk2 metaBI key val k v hP.2.1 hlen.1 hlen.2 hpend hSB
        (fun _ => hFV v hv) (fun h => by
        have h2 := hHK k hk
        rw [BParams.hvk_eq_hk (by rcases hk with rfl | rfl <;> decide)] at h
        unfold BParams.hk at h
        rw [show metaBI.name = go_etcd_io.etcd.server.v3.storage.schema.metaName from rfl, h2,
          Bool.and_false] at h
        cases h) (fun h => by
        have h2 := hHK k hk
        unfold BParams.hk at h
        rw [show metaBI.name = go_etcd_io.etcd.server.v3.storage.schema.metaName from rfl, h2,
          Bool.and_false] at h
        cases h))
      $$ [$Hb $Ht $Hl' $Hbk2 $Hk $Hv $Hhk $Hrb $Hfp] as ⟨-, Hl', -, -, Hfp⟩
    have hfk : fkPut (GF := GF) γ go_etcd_io.etcd.server.v3.storage.schema.metaName k =
        iprop(∃ f : Nat, fkOwn γ f) := by
      exact fkPut_of_fk γ _ _ (fkKey_meta hk)
    rw [hfk]
    icases Hfp with ⟨%f', Hfp⟩
    icases fkOwn_bkMW γ f' $$ Hfp with ⟨%w', %X', Hfp⟩
    icases batchLocked_bkMW γ P b _ w' X' $$ [$Hl' $Hfp] with ⟨Hl', Hfp, %Hwx'⟩
    obtain ⟨rfl, rfl⟩ := Hwx'
    have e1 : fkVals (st'.put metaBI k v false).S = fkPutV (fkVals st'.S) k v :=
      fkVals_putMeta st'.S k v hk
    have e2 : (st'.put metaBI k v false).dl = st'.dl := rfl
    rw [e1, e2]
    iapply HΦ'
    isplitr [Hfp]
    rotate_left
    · iexact Hfp
    iunfold bkLockedC
    iexists (st'.put metaBI k v false)
    rw [rbData_put_other st' metaBI k v false hP.2.2.2.2.2.1]
    iframe Hl' Hwb' HPr'
    isplitr
    · have hsd : sData P (st'.put metaBI k v false).S = sData P st'.S := sData_insert_HB _ hHB
      have hC' : (st'.put metaBI k v false).C = st'.C := rfl
      have hR' : (st'.put metaBI k v false).R = st'.R := rfl
      rw [hsd, hC', hR']
      iexact Hth'
    · ipureintro
      refine ⟨htx, hnm, hhw, ?_, wbNoKey_putHB HPw hHB hP.2.1 hW, keysKept_putMeta k v hK⟩
      show sint.Z (st'.pend + W64 1) + n + P.hookMax < _
      have : sint.Z (st'.pend + W64 1) = sint.Z st'.pend + 1 := by word
      push_cast at hroom
      omega
  -- `Unlock` from any step: nothing the readers see changed but registered deletes
  iintro !> %n %Φ' !> ⟨HU, HW, HPk⟩ HΦ'
  iunfold bkLockedC at HU
  icases HU with ⟨%st', Hl', Hwb', #Hth', %Hc, HPr'⟩
  obtain ⟨htx, hnm, hhw, hroom, hW, -⟩ := Hc
  have hr : sint.Z st'.pend + P.hookMax < 2 ^ 58 := by omega
  wp_apply ((backend.batchTxBuffered.Unlock.bareR hUL) γ P W Pk Pr b t st' iprop(True) hhw hr) $$ [$Hb $Ht $Hl' $Hwb' HW HPk HPr']
  · ileft
    iframe Hth' HW HPk HPr'
    ipureintro; exact hW
  iapply HΦ'; itrivial

/-- **The real backend's lock-only read** (M6b-1, 2026-12-10; `bareRdC`): a thread's level-`0` token
borrows a reader slot from the backend's pool (`backend.rdPool`, at level `0`: `rdTok_borrowL0`) at the
`ReadTx()` call, whose step strips the slot's later (no later credit: any `HasLC`), and the lock-only `RLock` (`readTx.RLock.specBare`) holds it;
`RUnlock` (`specBare`) gives the slot back and the pool the token (`rdTok_giveBackL0`). No open share:
the pool and the lock serve after the backend's `Close`. -/
theorem bareRdC_of_pool
    (hRT : backend.backend.ReadTx.spec (GF := GF) (hG := hG))
    (hrRLB : backend.readTx.RLock.specBare (GF := GF) (hG := hG))
    (hrRUB : backend.readTx.RUnlock.specBare (GF := GF) (hG := hG))
    (γ : BNames) (P : BParams) (W Pk : IProp GF) (b : Loc)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isBackend γ P W Pk b Pr ∗ backend.rdPool γ P b ⊢
      bareRdC (GF := GF) ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty, #b⟩ := by
  iintro ⟨#Hpkg, #Hb, #Hp⟩
  iunfold bareRdC
  iintro !> %Φ !> Ht HΦ
  imod backend.rdTok_borrowL0 γ P b ⊤ (fun _ _ => CoPset.mem_full) $$ [$Hp $Ht] with ⟨Hr, Hl⟩
  wp_apply (hRT γ P W Pk Pr b) $$ [$Hb] as %rt #Hrtf
  iapply HΦ
  iexists iprop(backend.rdTok γ P b ∗ backend.rdLoanL0 γ P b),
    iprop(backend.rtBare γ P b ∗ backend.rdLoanL0 γ P b)
  iframe Hr Hl
  isplitr
  · iintro !> %Φ' !> ⟨⟨Hr, Hl⟩, -⟩ HΦ'
    wp_apply (hrRLB γ P W Pk Pr b rt) $$ [$Hb $Hrtf $Hr] as Hbare
    iapply HΦ'
    iframe Hbare Hl
  · iintro !> %Φ' !> ⟨Hbare, Hl⟩ HΦ'
    iapply wp_fupd
    wp_apply (hrRUB γ P W Pk Pr b rt) $$ [$Hb $Hrtf $Hbare] as Hr
    imod backend.rdTok_giveBackL0 γ P b ⊤ (fun _ _ => CoPset.mem_full) $$ [$Hl $Hr] with Ht
    imodintro
    iapply HΦ' $$ Ht

/-- **The bridge with the compaction** (the backend-compaction stage, `notes/backend-cmp-plan.md`
section 2; Draft, 2026-10-28): the bridge at the compaction condition `Cmp` (a parameter since stage
R4-4, 2026-10-29: `isKeyBackendG_of_backend` is its instance at `Cmp := False`, weakened under
`dlNoDel`; its compaction-only premises, the three callee specs and `hHK`/`hFV`, are guarded by
`Cmp`; the bit `fkV γ true` is not, since the `Key` walk `keyWalkTx` needs it in either mode, the
backend-model predicate stage, 2026-12-05), the deletable keys those
registered at the backend's names (`bkDel`, decision O1) and the safe-range slot
(`srSlot`/`srHeld`, 3.4). Its non-compaction clauses are the old bridge's proofs, over the same
`bkLocked` (review round 2, R2-3: the compacting range ends its session in a token of its own, so
no clause returns to the lock after a delete and F5's re-proofs are not needed); the compaction's
clauses are the stage's new cases: the compacting range (`bt_rangeC`, its token `bkLockedC`), the
`Meta` put (`bt_metaPut`) and the reads of the compaction keys (`rt_metaWf`), the latter two needing
`hFV` (the backend's value condition `P.FV` is `metaRevVal`) and the bit `fkV γ true` (the
backend's compaction keys well formed: `fkCl`'s, `mvcc.fkV_of_fkCl`; also every `Key` key a revision
key, for the walk `rt_keyWalk`). Proved (no `sorry`, 2026-10-29);
a compacting store (`KBReal.cm`, Q5-1) uses it at `Cmp := True` at the wiring step's core stage
(`kbCmp (some d) := d.cm`). -/
theorem isKeyBackendG_of_backendCI
    (hrFE : backend.readTx.UnsafeForEach.spec (GF := GF) (hG := hG))
    (hCRT : backend.backend.ConcurrentReadTx.spec (GF := GF) (hG := hG))
    (hRT : backend.backend.ReadTx.spec (GF := GF) (hG := hG))
    (hBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (hFC : backend.backend.ForceCommit.spec (GF := GF) (hG := hG))
    (hSz : backend.backend.Size.spec (GF := GF) (hG := hG))
    (hSzU : backend.backend.SizeInUse.spec (GF := GF) (hG := hG))
    (hcRL : backend.concurrentReadTx.RLock.spec (GF := GF) (hG := hG))
    (hcRU : backend.concurrentReadTx.RUnlock.spec (GF := GF) (hG := hG))
    (hcUR : backend.concurrentReadTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hrRL : backend.readTx.RLock.spec (GF := GF) (hG := hG))
    (hrRU : backend.readTx.RUnlock.spec (GF := GF) (hG := hG))
    (hrUR : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hrRLB : backend.readTx.RLock.specBare (GF := GF) (hG := hG))
    (hrRUB : backend.readTx.RUnlock.specBare (GF := GF) (hG := hG))
    (hLI : backend.batchTxBuffered.LockInsideApply.spec (GF := GF) (hG := hG))
    (hLO : backend.batchTxBuffered.LockOutsideApply.spec (GF := GF) (hG := hG))
    (hSP : backend.batchTxBuffered.UnsafeSeqPut.spec (GF := GF) (hG := hG))
    (hUL : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    (hbUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hCB : backend.batchTxBuffered.UnsafeCreateBucket.spec (GF := GF) (hG := hG))
    (hDel : backend.batchTxBuffered.UnsafeDelete.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (Cmp : Prop)
    (hLSR : Cmp → backend.backend.LockForSafeRangeDelete.spec (GF := GF) (hG := hG))
    (hUSR : Cmp → backend.backend.UnlockForSafeRangeDelete.spec (GF := GF) (hG := hG))
    (hUP : Cmp → backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    {P : BParams} (hP : bridgeParams P)
    (hHK : Cmp → ∀ k, metaCompactKey k →
      P.HK go_etcd_io.etcd.server.v3.storage.schema.metaName k = false)
    (hFV : Cmp → ∀ v, P.FV v ↔ metaRevVal v)
    (γ : BNames) (W Pk : IProp GF) (b : Loc)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True))
    (RbU : GMap GoString BktData → GoString → IProp GF := fun _ _ => iprop(True))
    (Op : (Puts → IProp GF) → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackend γ P W Pk b Pr ∗ backend.rdPool γ P b ∗ keySized γ P b ∗ fkV γ true ∗
      □ (∀ r k, RbU r k -∗ rbUpd Pr r k ∨ rbProtected γ leaseName) ∗
      □ Op (fun l => bkLocked γ P b l Pr) ⊢
      isKeyBackendG
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)
        (bkView γ) (bkRTx γ P b) (wbTok γ) (bkNoCmpF γ) keyPutOk (bkDel γ) W W iprop(True) Cmp Pk
        (bkHookIs γ) (bkReq γ P b) (bSynced γ) (fun r => iprop(rbPart γ (· = leaseName) r ∗ ⌜leaseParams P⌝))
        (bkBtWith b Op) (backend.srSlot γ b) (backend.srHeld γ b) (bkMW γ)
        (fun dq => plHookAt γ dq func.nil) (bOpen γ rdOpen) RbU (backend.rtHeldBL γ P b) := by
  iintro ⟨#Hpkg, #Hsch, #Hb, #Hrp, #Hsafe, #Hfv, #HUw, #Hop⟩
  iunfold isKeyBackendG
  iexists ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty, #b⟩
  isplitr
  · ipureintro; rfl
  isplitr
  · iapply bridge_crtC hCRT hcRL hcRU hcUR hID hName hSafe hP γ W Pk b (Pr := Pr) $$ [$Hpkg $Hsch $Hb]
  isplitr
  · iapply bridge_rtC hRT hrRL hrRU hrUR hID hName hSafe hP γ W Pk b (Pr := Pr) $$ [$Hpkg $Hsch $Hb $Hsafe]
  isplitr
  · iintro !> %Φ !> - HΦ
    wp_apply (hBT γ P W Pk Pr b) $$ [$Hb] as %t #Ht
    iapply HΦ
    iunfold isBatchTxG
    iexists (fun l => bkLocked γ P b l Pr), (fun n => bkLockedO γ P b n Pr)
    isplitl []
    · iunfold batchTxSpecG
      isplitr
      · iapply bt_lockIn hLI hP γ W Pk b t (Pr := Pr) $$ [$Hpkg $Hb $Ht]
      isplitr
      · iapply bt_seqPut hSP hID hName hSafe hP γ W Pk b t (Pr := Pr) $$ [$Hpkg $Hsch $Hb $Ht]
      isplitr
      · iapply bt_unlock0 hUL hP γ W Pk b t (Pr := Pr) $$ [$Hpkg $Hb $Ht]
      isplitr
      · iapply bt_unlock hUL hP γ W Pk b t (Pr := Pr) $$ [$Hpkg $Hb $Ht]
      isplitr
      · iapply bt_range hbUR hID hName hSafe hP γ W Pk b t (bkDel γ) (Pr := Pr) $$ [$Hpkg $Hsch $Hb $Ht]
        iintro !> %k Hk
        iunfold bkDel
        iexact Hk
      isplitr
      · iapply bt_lockOutJ hLO hP γ W Pk b t (Pr := Pr) $$ [$Hpkg $Hb $Ht]
      isplitr
      · -- the job's limited range from a fresh session's lock: thin of the bucket, its slices lent
        -- against the range's token `bkLockedC`, the delete of a registered key it returned, the
        -- `Meta` put and `Unlock` from it, the budget local to the call (3.1-3.5; R2-3)
        iintro !> %hc
        iapply bt_rangeC hbUR hDel (hUP hc) hUL hID hName hSafe hP (hHK hc) (fun v h => (hFV hc v).2 h)
          γ W Pk b t (Pr := Pr)
          $$ [$Hpkg $Hsch $Hb $Ht]
      isplitr
      · -- `UnsafePut(Meta, compaction key, revision)` in a fresh session, ending it in a token only
        -- `Unlock` takes (3.3; R2-3)
        iintro !> %hc
        iapply bt_metaPut (hUP hc) hUL hID hName hSafe hP (hHK hc) (fun v h => (hFV hc v).2 h)
          γ W Pk b t (Pr := Pr)
          $$ [$Hpkg $Hsch $Hb $Ht]
      isplitr
      · -- (D11 (b) step (ii)) the lessor's delete, the caller's update `RbU` as `rbUpd` at `Pr` (`hU`)
        ihave #HLD := bt_leaseDel hDel hUL hID hName hSafe hP γ W Pk b t Pr $$ [$Hpkg $Hsch $Hb $Ht]
        iintro !> %l %bk %key %k %dq %r %Φ' !> ⟨#HL, Hl, Hkey, Hrb, HU⟩ HΦ'
        icases HUw $$ %r %k HU with (HU' | Hp)
        rotate_left
        · iapply wp_fupd
          iunfold bkLocked at Hl
          icases Hl with ⟨%st, Hl⟩
          iunfold bkLockedAt at Hl
          icases Hl with ⟨Hl, -⟩
          icases Hrb with ⟨Hrb, -⟩
          imod batchLocked_protected γ P b st leaseName r $$ [$Hp $Hl $Hrb] with Hfalse
          iexfalso; iexact Hfalse
        iapply HLD $$ %l %bk %key %k %dq %r %Φ' [Hl Hkey Hrb HU'] HΦ'
        iframe HL Hl Hkey Hrb HU'
      iintro !> %dq
      iapply bt_lockInNil hLI hP γ W Pk b t dq (Pr := Pr) $$ [$Hpkg $Hb $Ht]
    isplitr
    · iunfold batchTxInitSpec
      isplitr
      · iapply bt_lockOut hLO γ P W Pk b t (Pr := Pr) $$ [$Hpkg $Hb $Ht]
      isplitr
      · iapply bt_create hCB hID hName hSafe hP γ W Pk b t (Pr := Pr) $$ [$Hpkg $Hsch $Hb $Ht]
      iapply bt_unlockO hUL γ P W Pk b t (Pr := Pr) $$ [$Hpkg $Hb $Ht]
    -- the read-only `batchTx` field, which `BatchTx()` returns
    iunfold bkBtWith
    iintro !>
    iframe Hop
    iunfold bkBt
    iexists t
    iframe Ht
    isplitr
    · ipureintro; rfl
    iintro !> %Φ' !> - HΦ'
    wp_apply (hBT γ P W Pk Pr b) $$ [$Hb] as %t' #Ht'
    iapply HΦ' $$ Ht'
  isplitr
  · iapply bk_forceCommit hFC γ P W Pk b (Pr := Pr) $$ [$Hpkg $Hb]
  isplitr
  · iapply bk_size hSz γ P W Pk b (Pr := Pr) $$ [$Hpkg $Hb]
  isplitr
  · iapply bk_sizeInUse hSzU γ P W Pk b (Pr := Pr) $$ [$Hpkg $Hb]
  -- `keyWalkTx`: `ReadTx()` in either mode; `RLock` holds the shared read transaction, under which
  -- `UnsafeForEach` walks the `Key` bucket, every key a revision key (the backend's bit `fkV`)
  isplitr
  · iintro !> %Φ !> - HΦ
    wp_apply (hRT γ P W Pk Pr b) $$ [$Hb] as %rt #Hrtf
    iapply HΦ
    iunfold keyWalkTx
    iintro !> %Φ' !> HL HΦ'
    iunfold bkRTx at HL
    icases HL with ⟨Hrd, Ho⟩
    wp_apply (hrRL γ P W Pk Pr b rt rdOpen) $$ [$Hb $Hrtf $Hrd $Ho] as ⟨%rtx, %rv, Hh, Ho⟩
    icases rtHeld_fkRd γ P b rtx rv $$ Hh with ⟨Hh, #Hfk⟩
    iapply HΦ'
    -- (the late-reader stage) the open share back at once, the reader's slot at `RUnlock`
    iexists (rtHeld γ P b rtx rv), (rdTok γ P b)
    isplitl [Hh]
    · iexact Hh
    isplitl [Ho]
    · iexact Ho
    isplitr
    · iintro !> ⟨Hrd, Ho⟩
      iapply bkRT_x γ P b
      iunfold bkRT
      iframe Hrd Ho
    isplitr
    · iexists rtForEach rv keyBI
      isplitr
      · iapply rt_keyWalk hrFE hID hName hSafe hP γ W Pk b rt rtx rv (Pr := Pr)
          $$ [$Hpkg $Hsch $Hb $Hrtf $Hfk $Hfv]
      iunfold keyWalkView
      iintro !> %q %m ⟨Hh, Hv⟩
      icases rtHeld_keyWalk hP γ b rtx rv q m $$ [$Hh $Hv] with ⟨Hh, Hv, %phys, #Hth, %He⟩
      iframe Hh Hv
      iexists phys
      isplitr
      · imodintro; iexact Hth
      ipureintro; exact He
    iintro !> %Φ'' !> Hh HΦ''
    wp_apply (hrRU γ P W Pk Pr b rt rtx rv) $$ [$Hb $Hrtf $Hh] as Hrd
    iapply HΦ''
    iexact Hrd
  -- (M6b-1) the lock-only read, from the backend's pool at level `0` (`bareRdC_of_pool`)
  isplitr
  rotate_left
  · iapply bareRdC_of_pool hRT hrRLB hrRUB γ P W Pk b (Pr := Pr) $$ [$Hpkg $Hb $Hrp]
  -- `LockForSafeRangeDelete`/`UnlockForSafeRangeDelete` over the slot (3.4), and `ReadTx` of the
  -- `Meta` keys (3.3)
  iintro !> %hc
  isplitr
  · iintro !> %Φ !> Hs HΦ
    iunfold backend.srSlot at Hs
    wp_apply (hLSR hc γ P W Pk Pr b) $$ [$Hb $Hs] as Hh
    iapply HΦ
    iunfold backend.srHeld
    iexact Hh
  isplitr
  · iintro !> %Φ !> Hh HΦ
    iunfold backend.srHeld at Hh
    icases Hh with ⟨Hh1, Hh2⟩
    wp_apply (hUSR hc γ P W Pk Pr b) $$ [$Hb $Hh1 $Hh2] as Hs
    iapply HΦ
    iunfold backend.srSlot
    iexact Hs
  -- `metaReadTx`: `ReadTx()` with no view; `RLock` from the reader's token holds the shared read
  -- transaction, whose `Meta` reads find well-formed values (the backend's bit `fkV`: question 4)
  iintro !> %Φ !> - HΦ
  wp_apply (hRT γ P W Pk Pr b) $$ [$Hb] as %rt #Hrtf
  iapply HΦ
  iunfold metaReadTx
  iintro !> %Φ' !> HL HΦ'
  iunfold bkRTx at HL
  icases HL with ⟨Hrd, Ho⟩
  wp_apply (hrRL γ P W Pk Pr b rt rdOpen) $$ [$Hb $Hrtf $Hrd $Ho] as ⟨%rtx, %rv, Hh, Ho⟩
  icases rtHeld_fkRd γ P b rtx rv $$ Hh with ⟨Hh, #Hfk⟩
  iapply HΦ'
  iunfold rtHeld at Hh
  icases Hh with ⟨%nm, Hh⟩
  iexists (rdB nm rtx), (rtTok γ P b rtx nm rv rdOpen)
  isplitl [Hh Ho]
  · iunfold rtTok; iframe
  isplitr
  · iunfold rdCap
    iintro !> %s %v #HRd Ht
    iunfold rtTok at Ht
    icases Ht with ⟨Hh, Ho⟩
    icases rtHeldN_read γ P b rtx rv rdOpen s v $$ [$Hh $Ho $HRd] with ⟨%dq, Hs, Hcl⟩
    iexists dq
    iframe Hs
    iintro Hs
    ihave Hh := Hcl $$ Hs
    iunfold rtTok
    iframe
  isplitr
  · iintro !>
    iapply rt_metaWf hrUR hID hName hSafe hP (fun v h => (hFV hc v).1 h) γ W Pk b rt rtx rv rdOpen (Pr := Pr)
      $$ [$Hpkg $Hsch $Hb $Hrtf $Hfk $Hfv]
  iintro !> %Φ'' !> Ht HΦ''
  iunfold rtTok at Ht
  icases Ht with ⟨Hh, Ho⟩
  ihave Hh := rtHeld_intro γ P b rtx rv $$ Hh
  wp_apply (hrRU γ P W Pk Pr b rt rtx rv) $$ [$Hb $Hrtf $Hh] as Hrd
  iapply HΦ''
  iapply bkRT_x γ P b
  iunfold bkRT
  iframe Hrd Ho


/-- `isKeyBackendG_of_backendCI` with the per-delete update as a Lean entailment `hU` (the default: `True`, any
`Pr` at `rbUpd_true`'s). -/
theorem isKeyBackendG_of_backendC
    (hrFE : backend.readTx.UnsafeForEach.spec (GF := GF) (hG := hG))
    (hCRT : backend.backend.ConcurrentReadTx.spec (GF := GF) (hG := hG))
    (hRT : backend.backend.ReadTx.spec (GF := GF) (hG := hG))
    (hBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (hFC : backend.backend.ForceCommit.spec (GF := GF) (hG := hG))
    (hSz : backend.backend.Size.spec (GF := GF) (hG := hG))
    (hSzU : backend.backend.SizeInUse.spec (GF := GF) (hG := hG))
    (hcRL : backend.concurrentReadTx.RLock.spec (GF := GF) (hG := hG))
    (hcRU : backend.concurrentReadTx.RUnlock.spec (GF := GF) (hG := hG))
    (hcUR : backend.concurrentReadTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hrRL : backend.readTx.RLock.spec (GF := GF) (hG := hG))
    (hrRU : backend.readTx.RUnlock.spec (GF := GF) (hG := hG))
    (hrUR : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hrRLB : backend.readTx.RLock.specBare (GF := GF) (hG := hG))
    (hrRUB : backend.readTx.RUnlock.specBare (GF := GF) (hG := hG))
    (hLI : backend.batchTxBuffered.LockInsideApply.spec (GF := GF) (hG := hG))
    (hLO : backend.batchTxBuffered.LockOutsideApply.spec (GF := GF) (hG := hG))
    (hSP : backend.batchTxBuffered.UnsafeSeqPut.spec (GF := GF) (hG := hG))
    (hUL : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    (hbUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hCB : backend.batchTxBuffered.UnsafeCreateBucket.spec (GF := GF) (hG := hG))
    (hDel : backend.batchTxBuffered.UnsafeDelete.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (Cmp : Prop)
    (hLSR : Cmp → backend.backend.LockForSafeRangeDelete.spec (GF := GF) (hG := hG))
    (hUSR : Cmp → backend.backend.UnlockForSafeRangeDelete.spec (GF := GF) (hG := hG))
    (hUP : Cmp → backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    {P : BParams} (hP : bridgeParams P)
    (hHK : Cmp → ∀ k, metaCompactKey k →
      P.HK go_etcd_io.etcd.server.v3.storage.schema.metaName k = false)
    (hFV : Cmp → ∀ v, P.FV v ↔ metaRevVal v)
    (γ : BNames) (W Pk : IProp GF) (b : Loc)
    (Pr : GMap GoString BktData → IProp GF := fun _ => iprop(True))
    (RbU : GMap GoString BktData → GoString → IProp GF := fun _ _ => iprop(True))
    (hU : ∀ r k, RbU r k ⊢ rbUpd Pr r k := by intro r k; exact rbUpd_true r k) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackend γ P W Pk b Pr ∗ backend.rdPool γ P b ∗ keySized γ P b ∗ fkV γ true ⊢
      isKeyBackendG
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)
        (bkView γ) (bkRTx γ P b) (wbTok γ) (bkNoCmpF γ) keyPutOk (bkDel γ) W W iprop(True) Cmp Pk
        (bkHookIs γ) (bkReq γ P b) (bSynced γ) (fun r => iprop(rbPart γ (· = leaseName) r ∗ ⌜leaseParams P⌝))
        (bkBtWith b) (backend.srSlot γ b) (backend.srHeld γ b) (bkMW γ)
        (fun dq => plHookAt γ dq func.nil) (bOpen γ rdOpen) RbU (backend.rtHeldBL γ P b) := by
  iintro ⟨#Hpkg, #Hsch, #Hb, #Hrp, #Hsafe, #Hfv⟩
  iapply isKeyBackendG_of_backendCI hrFE hCRT hRT hBT hFC hSz hSzU hcRL hcRU hcUR hrRL hrRU hrUR hrRLB hrRUB
    hLI hLO hSP hUL hbUR hCB hDel hID hName hSafe Cmp hLSR hUSR hUP hP hHK hFV γ W Pk b Pr RbU
    $$ [$Hpkg $Hsch $Hb $Hrp $Hsafe $Hfv]
  isplitr
  · iintro !> %r %k HU
    ileft; iapply (hU r k) $$ HU
  iintro !>; itrivial

/-- **The bridge** (units 4 and 5; the compaction's clauses, the merge with mvcc's unit 5a): the
backend `b` (`isBackend`), with mvcc's parameters (`bridgeParams`: schema's buckets, the hook's
buckets all but `Key`, `Key` the safe-range bucket) is a backend of mvcc's contract
(`isKeyBackendG`) over the `Key` bucket: the view `bkView γ`, the reader's token `bkRTx γ P b`
(a reader's slot and a share of the backend open), the session's token `wbTok γ` (a
write-back's budget), the puts' condition `keyPutOk` (the key above the bucket's and the
session's keys), any deletable keys `Del` (its snapshots are exact), the lock's resource `W`
(its initial resource too), the deposit witness `True`, a compaction condition `Cmp` that does
not hold (the backend does not support mvcc's compaction: the module docstring), and the hooks'
resource `Pk` as mvcc's lock resource and invariant, and the hook: `LockInsideApply` runs the hook
its caller knows is set for good (`bkHookIs γ f`: `plHookRO γ f`, not nil; unit N4, D14b: the
etcd server sets it once, after creating the store and the lessor, so the contract takes the
fact at the call rather than at the backend's creation). The range read of the
`Key` bucket (the watchable store's, through `ReadTx`) rests on the premise `keySized` (fewer
than `2^62` entries); a `ConcurrentReadTx` promises no range. (Question 5's switch, 2026-10-29: the instance of the new bridge `isKeyBackendG_of_backendC` at
`Cmp := False`, weakened by `isKeyBackendG_weaken_noDel` under `dlNoDel`; until then a proof of its
own, whose clauses the new bridge shares.) -/
theorem isKeyBackendG_of_backend
    (hrFE : backend.readTx.UnsafeForEach.spec (GF := GF) (hG := hG))
    (hCRT : backend.backend.ConcurrentReadTx.spec (GF := GF) (hG := hG))
    (hRT : backend.backend.ReadTx.spec (GF := GF) (hG := hG))
    (hBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (hFC : backend.backend.ForceCommit.spec (GF := GF) (hG := hG))
    (hSz : backend.backend.Size.spec (GF := GF) (hG := hG))
    (hSzU : backend.backend.SizeInUse.spec (GF := GF) (hG := hG))
    (hcRL : backend.concurrentReadTx.RLock.spec (GF := GF) (hG := hG))
    (hcRU : backend.concurrentReadTx.RUnlock.spec (GF := GF) (hG := hG))
    (hcUR : backend.concurrentReadTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hrRL : backend.readTx.RLock.spec (GF := GF) (hG := hG))
    (hrRU : backend.readTx.RUnlock.spec (GF := GF) (hG := hG))
    (hrUR : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hrRLB : backend.readTx.RLock.specBare (GF := GF) (hG := hG))
    (hrRUB : backend.readTx.RUnlock.specBare (GF := GF) (hG := hG))
    (hLI : backend.batchTxBuffered.LockInsideApply.spec (GF := GF) (hG := hG))
    (hLO : backend.batchTxBuffered.LockOutsideApply.spec (GF := GF) (hG := hG))
    (hSP : backend.batchTxBuffered.UnsafeSeqPut.spec (GF := GF) (hG := hG))
    (hUL : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    (hbUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hCB : backend.batchTxBuffered.UnsafeCreateBucket.spec (GF := GF) (hG := hG))
    (hDel : backend.batchTxBuffered.UnsafeDelete.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    {P : BParams} (hP : bridgeParams P) (γ : BNames) (W Pk : IProp GF) (b : Loc)
    (Del : GoString → IProp GF) (Cmp : Prop) (hC : ¬ Cmp) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackend γ P W Pk b ∗ backend.rdPool γ P b ∗ keySized γ P b ∗ backend.dlNoDel γ ∗ fkV γ true ⊢
      isKeyBackendG
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #b)
        (bkView γ) (bkRTx γ P b) (wbTok γ) (bkNoCmpF γ) keyPutOk Del W W iprop(True) Cmp Pk
        (bkHookIs γ) (bkReq γ P b) (bSynced γ) (fun r => iprop(rbPart γ (· = leaseName) r ∗ ⌜leaseParams P⌝))
        (bkBtWith b) (MW := bkMW γ) (HN := fun dq => plHookAt γ dq func.nil) (RO := bOpen γ rdOpen)
        (BL := backend.rtHeldBL γ P b) := by
  iintro ⟨#Hpkg, #Hsch, #Hb, #Hrp, #Hsafe, #Hnd, #Hfv⟩
  ihave #HC := isKeyBackendG_of_backendC hrFE hCRT hRT hBT hFC hSz hSzU hcRL hcRU hcUR hrRL hrRU hrUR hrRLB hrRUB
    hLI hLO hSP hUL hbUR hCB hDel hID hName hSafe False False.elim False.elim False.elim hP
    False.elim False.elim γ W Pk b $$ [$Hpkg $Hsch $Hb $Hrp $Hsafe $Hfv]
  iapply isKeyBackendG_weaken_noDel (hC := hC)
  isplitl
  · iexact HC
  iintro !> %k Hk
  iunfold bkDel at Hk
  iapply dlNoDel_noDel γ (go!"key", k) $$ [$Hnd $Hk]

/-- **The store's backend contract with the witness `True`, of the real backend** (D22 receiver
epochs, S6; `storeBackendT`: what `store.Restore` takes of its new backend). As
`storeBackend_of_backend`, which it gives (`storeBackend_of_T`): a backend made for the real
instance `d` (its ghost names `d.γB`, parameters `d.P` with schema's buckets, location `d.be`,
and the late-bound lock resource `lateW d.gx`) gives, for every store `(s, γ)` of that
instance, the contract `NewStore` takes (`mvcc.NewStore.spec`'s premise, `storeBackend`: the
deposit witness `True`; the instance does not compact, `d.cm = false`: question 5's core stage,
part (4), until then of every real instance, `storeCmp` being `kb = none`). -/
theorem storeBackendT_of_backend
    (hrFE : backend.readTx.UnsafeForEach.spec (GF := GF) (hG := hG))
    (hCRT : backend.backend.ConcurrentReadTx.spec (GF := GF) (hG := hG))
    (hRT : backend.backend.ReadTx.spec (GF := GF) (hG := hG))
    (hBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (hFC : backend.backend.ForceCommit.spec (GF := GF) (hG := hG))
    (hSz : backend.backend.Size.spec (GF := GF) (hG := hG))
    (hSzU : backend.backend.SizeInUse.spec (GF := GF) (hG := hG))
    (hcRL : backend.concurrentReadTx.RLock.spec (GF := GF) (hG := hG))
    (hcRU : backend.concurrentReadTx.RUnlock.spec (GF := GF) (hG := hG))
    (hcUR : backend.concurrentReadTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hrRL : backend.readTx.RLock.spec (GF := GF) (hG := hG))
    (hrRU : backend.readTx.RUnlock.spec (GF := GF) (hG := hG))
    (hrUR : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hrRLB : backend.readTx.RLock.specBare (GF := GF) (hG := hG))
    (hrRUB : backend.readTx.RUnlock.specBare (GF := GF) (hG := hG))
    (hLI : backend.batchTxBuffered.LockInsideApply.spec (GF := GF) (hG := hG))
    (hLO : backend.batchTxBuffered.LockOutsideApply.spec (GF := GF) (hG := hG))
    (hSP : backend.batchTxBuffered.UnsafeSeqPut.spec (GF := GF) (hG := hG))
    (hUL : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    (hbUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hCB : backend.batchTxBuffered.UnsafeCreateBucket.spec (GF := GF) (hG := hG))
    (hDel : backend.batchTxBuffered.UnsafeDelete.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (d : KBReal) (hP : bridgeParams d.P) (hcm : d.cm = false) (Pk : IProp GF) (γb : GName) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackend d.γB d.P (lateW d.gx) Pk d.be ∗ backend.rdPool d.γB d.P d.be ∗ keySized d.γB d.P d.be ∗
        backend.dlNoDel d.γB ∗ fkV d.γB true ⊢
      ∀ (s : Loc) (γ : StoreNames), ⌜γ.bucket = γb ∧ γ.kb = some d⌝ →
        storeBackendT
          (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty)
            #d.be) s γ Pk := by
  iintro #H %s %γ %hγ
  obtain ⟨-, hk⟩ := hγ
  have hv : bucketView (GF := GF) γ = bkView d.γB := by
    funext q m; unfold bucketView kbView; rw [hk]
  have hrt : storeRT (GF := GF) γ = bkRTx d.γB d.P d.be := by
    unfold storeRT kbRT bkRTx; rw [hk]
  have hro : storeOpen (GF := GF) γ = bOpen d.γB rdOpen := by
    unfold storeOpen kbOpen; rw [hk]
  have hwt : storeWT (GF := GF) γ = wbTok d.γB := by
    unfold storeWT kbWT; rw [hk]
  have hpo : storePutOk γ = keyPutOk := by
    unfold storePutOk kbPutOk; rw [hk]
  have hw : storeW (GF := GF) s γ = lateW d.gx := by
    unfold storeW; rw [hk]
  have hhf : hookFn (GF := GF) γ = bkHookIs d.γB := by
    funext g; unfold hookFn kbHookIs; rw [hk]
  have hc : ¬ storeCmp γ := by
    unfold storeCmp kbCmp; rw [hk]; unfold kbCmpM; simp [hcm]
  have hrq : storeReq (GF := GF) γ = bkReq d.γB d.P d.be := by
    unfold storeReq kbReq; rw [hk]
  have hsy : storeSyn (GF := GF) γ = bSynced d.γB := by
    unfold storeSyn kbSyn; rw [hk]
  have hrb : storeRb (GF := GF) γ = fun r => iprop(rbPart d.γB (· = leaseName) r ∗ ⌜leaseParams d.P⌝) := by
    unfold storeRb kbRb; rw [hk]
  have hbt : storeBtWith (GF := GF) γ = bkBtWith d.be := by
    rw [storeBtWith_some hk, lockAt, if_neg (by simp [hcm])]
  have hbl : kbBL (GF := GF) γ.kb = backend.rtHeldBL d.γB d.P d.be := by rw [hk]; rfl
  iunfold storeBackendT
  rw [hv, hrt, hro, hwt, hpo, hw, hhf, hrq, hsy, hrb, hbt, hbl, hk]
  simp only [kbWi, kbNoCmpF, kbMWv, kbSR, kbSRh]
  rw [show kbHookNilAt (GF := GF) (some d) = fun dq => plHookAt d.γB dq func.nil from rfl]
  -- (question 5's core stage) the slots of a store that does not compact are anything
  iapply isKeyBackendG_weaken (Del := delKey γ) (Del' := delKey γ) (Cmp := False)
    (SR := iprop(True)) (SRh := iprop(True)) (MW := bkMW d.γB)
    (HN := fun dq => plHookAt d.γB dq func.nil) (hC := hc)
  isplitl
  · iapply isKeyBackendG_of_backend hrFE hCRT hRT hBT hFC hSz hSzU hcRL hcRU hcUR hrRL hrRU hrUR hrRLB hrRUB hLI hLO
      hSP hUL hbUR hCB hDel hID hName hSafe hP d.γB (lateW d.gx) Pk d.be (delKey γ) False id $$ H
  iintro !> %k Hk
  iexact Hk


/-- **The glue for `isKeyBackendG_congrDel` at a compacting store** (review round 17's repair;
proved in the Draft, moved here at the core stage's flip): the backend's registration fixed to the store's deletable keys
(`storeDlReg γB γ.idx`) gives the law's two premises from the bridge's `bkDel γB` to the store's
`delKey γ`: a registered key is the store's up to `◇` (the saved predicate agrees under `▷`;
`delKey` is timeless), and a key the store may delete is registered (no `◇`: `dlIs` is built from
the registration itself). The old equivalence's backward direction, `◇ delKey ⊢ bkDel`, is not
provable: `dlIs` is persistent and has no `◇` to absorb. -/
theorem storeDlReg_congr (γB : backend.BNames) (γ : StoreNames) (Cmp : Prop) :
    storeDlReg (GF := GF) γB γ.idx ⊢
      □ (∀ k, bkDel γB k -∗ ◇ delKey γ k) ∗ □ (⌜Cmp⌝ -∗ ∀ k, delKey γ k -∗ bkDel γB k) := by
  unfold storeDlReg
  iintro #Hr
  isplitl
  · iintro !> %k Hk
    iunfold bkDel at Hk
    ihave Hl : ▷ (⌜(go!"key", k).1 = go_etcd_io.etcd.server.v3.storage.schema.keyName⌝ ∗
        delKeyI γ.idx (go!"key", k).2) $$ [Hk]
    · iapply backend.dlReg_dlIs γB (fun nk : GoString × GoString => iprop(⌜nk.1 = go_etcd_io.etcd.server.v3.storage.schema.keyName⌝ ∗
          delKeyI (GF := GF) γ.idx nk.2)) (go!"key", k)
      iframe Hr Hk
    ihave Hl' : ◇ (⌜(go!"key", k).1 = go_etcd_io.etcd.server.v3.storage.schema.keyName⌝ ∗
        delKeyI γ.idx (go!"key", k).2) $$ [Hl]
    · iapply Timeless.timeless
      iexact Hl
    imod Hl' with ⟨-, Hd⟩
    imodintro
    rw [show delKey (GF := GF) γ k = delKeyI γ.idx k from rfl]
    iexact Hd
  · iintro !> %- %k #Hk
    iunfold bkDel
    iapply backend.dlIs_of_dlReg γB (fun nk : GoString × GoString => iprop(⌜nk.1 = go_etcd_io.etcd.server.v3.storage.schema.keyName⌝ ∗
        delKeyI (GF := GF) γ.idx nk.2)) (go!"key", k)
    iframe Hr
    iintro !>
    isplitr
    · ipureintro; rfl
    rw [show delKeyI (GF := GF) γ.idx k = delKey γ k from rfl]
    iexact Hk

instance storeDlReg_persistent (γB : BNames) (γi : IdxNames) :
    Persistent (storeDlReg (GF := GF) γB γi) := by
  unfold storeDlReg; infer_instance

/-- The real instance's hooks own no compaction key (`KBReal.P`'s `HK`: the consistent index's two
keys of `Meta` only). -/
theorem KBReal_P_HK (d : KBReal) (k : GoString) (h : metaCompactKey k) :
    d.P.HK go_etcd_io.etcd.server.v3.storage.schema.metaName k = false := by
  unfold KBReal.P
  simp only [decide_eq_false_iff_not, not_and, not_or]
  intro _
  rcases h with rfl | rfl <;>
    simp only [schedKeyBytes, finKeyBytes, go_etcd_io.etcd.server.v3.storage.schema.ciKeyBytes,
      go_etcd_io.etcd.server.v3.storage.schema.termKeyBytes] <;> decide

theorem lockAt_bkLocked (d : KBReal) (Pr : Data → IProp GF) :
    prStamp d.gx Pr ⊢ □ lockAt d (fun l => bkLocked d.γB d.P d.be l Pr) := by
  iintro #H !>
  unfold lockAt
  split
  · iexists Pr; iframe H; ipureintro; rfl
  · itrivial

/-- **The store's backend contract of a compacting real backend** (question 5's core stage, part
(4), the flip; `storeBackendT`, the deposit witness `True`): a backend made for the real instance
`d` in compaction mode (`d.cm = true`), whose deletable keys its creator registered as the keys the
store over the index's names `γi` may delete (`storeDlReg d.γB γi`), and whose compaction keys'
values it tracks (`fkV d.γB true`, from the constructor's `fkCl`), gives, for every store `(s, γ)` of
that instance over `γi`, the contract with the compaction (`storeCmp γ`): the new bridge
(`isKeyBackendG_of_backendC` at `Cmp := storeCmp γ`, with the three compaction-only callees, the
instance's `HK`/`FV` facts, `KBReal_P_HK`) over the backend's deletable keys `bkDel d.γB`, which the
registration makes the store's `delKey γ` (`isKeyBackendG_congrDel`, `storeDlReg_congr`). -/
theorem storeBackendT_of_backendC
    (hrFE : backend.readTx.UnsafeForEach.spec (GF := GF) (hG := hG))
    (hCRT : backend.backend.ConcurrentReadTx.spec (GF := GF) (hG := hG))
    (hRT : backend.backend.ReadTx.spec (GF := GF) (hG := hG))
    (hBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (hFC : backend.backend.ForceCommit.spec (GF := GF) (hG := hG))
    (hSz : backend.backend.Size.spec (GF := GF) (hG := hG))
    (hSzU : backend.backend.SizeInUse.spec (GF := GF) (hG := hG))
    (hcRL : backend.concurrentReadTx.RLock.spec (GF := GF) (hG := hG))
    (hcRU : backend.concurrentReadTx.RUnlock.spec (GF := GF) (hG := hG))
    (hcUR : backend.concurrentReadTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hrRL : backend.readTx.RLock.spec (GF := GF) (hG := hG))
    (hrRU : backend.readTx.RUnlock.spec (GF := GF) (hG := hG))
    (hrUR : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hrRLB : backend.readTx.RLock.specBare (GF := GF) (hG := hG))
    (hrRUB : backend.readTx.RUnlock.specBare (GF := GF) (hG := hG))
    (hLI : backend.batchTxBuffered.LockInsideApply.spec (GF := GF) (hG := hG))
    (hLO : backend.batchTxBuffered.LockOutsideApply.spec (GF := GF) (hG := hG))
    (hSP : backend.batchTxBuffered.UnsafeSeqPut.spec (GF := GF) (hG := hG))
    (hUL : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    (hbUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hCB : backend.batchTxBuffered.UnsafeCreateBucket.spec (GF := GF) (hG := hG))
    (hDel : backend.batchTxBuffered.UnsafeDelete.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (hLSR : backend.backend.LockForSafeRangeDelete.spec (GF := GF) (hG := hG))
    (hUSR : backend.backend.UnlockForSafeRangeDelete.spec (GF := GF) (hG := hG))
    (hUP : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (d : KBReal) (hP : bridgeParams d.P) (Pk : IProp GF) (γb : GName) (γi : IdxNames)
    (Pr : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackend d.γB d.P (lateW d.gx) Pk d.be Pr ∗ backend.rdPool d.γB d.P d.be ∗ keySized d.γB d.P d.be ∗
        storeDlReg d.γB γi ∗ fkV d.γB true ∗ rbUpdAllFor d.γB Pr ∗ prStamp d.gx Pr ⊢
      ∀ (s : Loc) (γ : StoreNames), ⌜γ.bucket = γb ∧ γ.kb = some d ∧ γ.idx = γi⌝ →
        storeBackendT
          (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty)
            #d.be) s γ Pk := by
  iintro ⟨#Hpkg, #Hsch, #Hb, #Hrp, #Hsz, #Hreg, #Hfv, #HU, #Hstamp⟩ %s %γ %hγ
  obtain ⟨-, hk, hi⟩ := hγ
  have hv : bucketView (GF := GF) γ = bkView d.γB := by
    funext q m; unfold bucketView kbView; rw [hk]
  have hrt : storeRT (GF := GF) γ = bkRTx d.γB d.P d.be := by
    unfold storeRT kbRT bkRTx; rw [hk]
  have hro : storeOpen (GF := GF) γ = bOpen d.γB rdOpen := by
    unfold storeOpen kbOpen; rw [hk]
  have hwt : storeWT (GF := GF) γ = wbTok d.γB := by
    unfold storeWT kbWT; rw [hk]
  have hpo : storePutOk γ = keyPutOk := by
    unfold storePutOk kbPutOk; rw [hk]
  have hw : storeW (GF := GF) s γ = lateW d.gx := by
    unfold storeW; rw [hk]
  have hhf : hookFn (GF := GF) γ = bkHookIs d.γB := by
    funext g; unfold hookFn kbHookIs; rw [hk]
  have hrq : storeReq (GF := GF) γ = bkReq d.γB d.P d.be := by
    unfold storeReq kbReq; rw [hk]
  have hsy : storeSyn (GF := GF) γ = bSynced d.γB := by
    unfold storeSyn kbSyn; rw [hk]
  have hrb : storeRb (GF := GF) γ = fun r => iprop(rbPart d.γB (· = leaseName) r ∗ ⌜leaseParams d.P⌝) := by
    unfold storeRb kbRb; rw [hk]
  have hbt := storeBtWith_some (GF := GF) hk
  have hsr : kbSR (GF := GF) γ.kb = srSlot d.γB d.be := by unfold kbSR; rw [hk]
  have hsrh : kbSRh (GF := GF) γ.kb = srHeld d.γB d.be := by unfold kbSRh; rw [hk]
  have hmw : kbMWv (GF := GF) γ.kb γ.bucket = bkMW d.γB := by unfold kbMWv; rw [hk]
  have hnc : kbNoCmpF (GF := GF) γ.kb γ.bucket = bkNoCmpF d.γB := by unfold kbNoCmpF; rw [hk]
  have hwi : kbWi (GF := GF) γ.kb = lateW d.gx := by unfold kbWi; rw [hk]
  have hhn : kbHookNilAt (GF := GF) γ.kb = fun dq => plHookAt d.γB dq func.nil := by
    funext dq; unfold kbHookNilAt; rw [hk]
  have hbl : kbBL (GF := GF) γ.kb = backend.rtHeldBL d.γB d.P d.be := by rw [hk]; rfl
  iunfold storeBackendT
  rw [hv, hrt, hro, hwt, hpo, hw, hhf, hrq, hsy, hrb, hbt, hsr, hsrh, hmw, hnc, hwi, hhn, hbl]
  -- the new bridge at the store's compaction condition, over the backend's deletable keys
  ihave #HC := isKeyBackendG_of_backendCI hrFE hCRT hRT hBT hFC hSz hSzU hcRL hcRU hcUR hrRL hrRU hrUR hrRLB hrRUB
    hLI hLO hSP hUL hbUR hCB hDel hID hName hSafe (storeCmp γ) (fun _ => hLSR) (fun _ => hUSR)
    (fun _ => hUP) hP (fun _ k h => KBReal_P_HK d k h) (fun _ _ => Iff.rfl) d.γB (lateW d.gx) Pk d.be Pr
    (Op := lockAt d)
    $$ [$Hpkg $Hsch $Hb $Hrp $Hsz $Hfv]
  · isplitr
    · iapply rbUpdAllFor_open $$ HU
    iapply lockAt_bkLocked $$ Hstamp
  -- the backend's deletable keys are the store's (the registration, `storeDlReg_congr`)
  have hreg : storeDlReg (GF := GF) d.γB γi = storeDlReg d.γB γ.idx := by rw [hi]
  rw [hreg] at *
  iapply isKeyBackendG_congrDel
  iframe HC
  iapply storeDlReg_congr d.γB γ (storeCmp γ) $$ Hreg

/-- **The store's backend contract of a compacting real backend** (`storeBackend`): as
`storeBackendT_of_backendC`, with the witness `True`. -/
theorem storeBackend_of_backendC
    (hrFE : backend.readTx.UnsafeForEach.spec (GF := GF) (hG := hG))
    (hCRT : backend.backend.ConcurrentReadTx.spec (GF := GF) (hG := hG))
    (hRT : backend.backend.ReadTx.spec (GF := GF) (hG := hG))
    (hBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (hFC : backend.backend.ForceCommit.spec (GF := GF) (hG := hG))
    (hSz : backend.backend.Size.spec (GF := GF) (hG := hG))
    (hSzU : backend.backend.SizeInUse.spec (GF := GF) (hG := hG))
    (hcRL : backend.concurrentReadTx.RLock.spec (GF := GF) (hG := hG))
    (hcRU : backend.concurrentReadTx.RUnlock.spec (GF := GF) (hG := hG))
    (hcUR : backend.concurrentReadTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hrRL : backend.readTx.RLock.spec (GF := GF) (hG := hG))
    (hrRU : backend.readTx.RUnlock.spec (GF := GF) (hG := hG))
    (hrUR : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hrRLB : backend.readTx.RLock.specBare (GF := GF) (hG := hG))
    (hrRUB : backend.readTx.RUnlock.specBare (GF := GF) (hG := hG))
    (hLI : backend.batchTxBuffered.LockInsideApply.spec (GF := GF) (hG := hG))
    (hLO : backend.batchTxBuffered.LockOutsideApply.spec (GF := GF) (hG := hG))
    (hSP : backend.batchTxBuffered.UnsafeSeqPut.spec (GF := GF) (hG := hG))
    (hUL : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    (hbUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hCB : backend.batchTxBuffered.UnsafeCreateBucket.spec (GF := GF) (hG := hG))
    (hDel : backend.batchTxBuffered.UnsafeDelete.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (hLSR : backend.backend.LockForSafeRangeDelete.spec (GF := GF) (hG := hG))
    (hUSR : backend.backend.UnlockForSafeRangeDelete.spec (GF := GF) (hG := hG))
    (hUP : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (d : KBReal) (hP : bridgeParams d.P) (Pk : IProp GF) (γb : GName) (γi : IdxNames) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackend d.γB d.P (lateW d.gx) Pk d.be ∗ backend.rdPool d.γB d.P d.be ∗ keySized d.γB d.P d.be ∗
        storeDlReg d.γB γi ∗ fkV d.γB true ∗ prStamp d.gx (fun _ => iprop(True)) ⊢
      ∀ (s : Loc) (γ : StoreNames), ⌜γ.bucket = γb ∧ γ.kb = some d ∧ γ.idx = γi⌝ →
        storeBackend
          (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty)
            #d.be) s γ Pk := by
  iintro ⟨#Hpkg, #Hsch, #Hb, #Hrp, #Hsz, #Hreg, #Hfv, #Hstamp⟩ %s %γ %hγ
  ihave #HU0 := rbUpdAll_true (GF := GF)
  ihave #HU := rbUpdAll_for d.γB _ $$ HU0
  ihave #HT := (storeBackendT_of_backendC hrFE hCRT hRT hBT hFC hSz hSzU hcRL hcRU hcUR hrRL hrRU hrUR hrRLB hrRUB hLI
    hLO hSP hUL hbUR hCB hDel hID hName hSafe hLSR hUSR hUP d hP Pk γb γi)
    $$ [$Hpkg $Hsch $Hb $Hrp $Hsz $Hreg $Hfv $HU $Hstamp] %s %γ %hγ
  iunfold storeBackendT at HT
  iunfold storeBackend
  iexists iprop(True)
  iexact HT

/-- **The clean-view `ReadTx` of the real backend** (the restore plan's R5a; `keyCleanRead`: what
`store.restore` takes of a backend holding data), for every store `(s, γ)` of the real instance
`d`, over the store's clean view `bucketViewC γ`. -/
theorem keyCleanRead_of_backend
    (hRT : backend.backend.ReadTx.spec (GF := GF) (hG := hG))
    (hrRL : backend.readTx.RLock.spec (GF := GF) (hG := hG))
    (hrRU : backend.readTx.RUnlock.spec (GF := GF) (hG := hG))
    (hrUR : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (d : KBReal) (hP : bridgeParams d.P) (Pk : IProp GF) (γb : GName) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackend d.γB d.P (lateW d.gx) Pk d.be ∗ keySized d.γB d.P d.be ∗
        backend.dlNoDel d.γB ⊢
      ∀ (γ : StoreNames), ⌜γ.bucket = γb ∧ γ.kb = some d⌝ →
        keyCleanRead
          (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty)
            #d.be) (bucketViewC γ) (storeRT γ) (kbNoCmpF γ.kb γ.bucket) := by
  iintro ⟨#Hpkg, #Hsch, #Hb, #Hsafe, #Hnd⟩ %γ %hγ
  obtain ⟨-, hk⟩ := hγ
  have hv : bucketViewC (GF := GF) γ = bkViewC d.γB := by
    funext q m; unfold bucketViewC kbViewC; rw [hk]
  have hrt : storeRT (GF := GF) γ = bkRTx d.γB d.P d.be := by
    unfold storeRT kbRT bkRTx; rw [hk]
  have hnc : kbNoCmpF (GF := GF) γ.kb γ.bucket = bkNoCmpF d.γB := by
    unfold kbNoCmpF; rw [hk]
  rw [hv, hrt, hnc]
  iunfold keyCleanRead
  iexists ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty, #d.be⟩
  isplitr
  · ipureintro; rfl
  iapply bridge_rt_clean hRT hrRL hrRU hrUR hID hName hSafe hP d.γB (lateW d.gx) Pk d.be
    $$ [$Hpkg $Hsch $Hb $Hsafe $Hnd]

/-- **The store's backend contract, of the real backend** (unit 5): a backend made for the real
instance `d` (its ghost names `d.γB`, parameters `d.P` with schema's buckets, location `d.be`,
and the late-bound lock resource `lateW d.gx`) gives, for every store `(s, γ)` of that
instance, the contract `NewStore` takes (`mvcc.NewStore.spec`'s premise, `storeBackend`: the
deposit witness `True`; the instance does not compact, `d.cm = false`: question 5's core stage,
part (4), until then of every real instance, `storeCmp` being `kb = none`). -/
theorem storeBackend_of_backend
    (hrFE : backend.readTx.UnsafeForEach.spec (GF := GF) (hG := hG))
    (hCRT : backend.backend.ConcurrentReadTx.spec (GF := GF) (hG := hG))
    (hRT : backend.backend.ReadTx.spec (GF := GF) (hG := hG))
    (hBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (hFC : backend.backend.ForceCommit.spec (GF := GF) (hG := hG))
    (hSz : backend.backend.Size.spec (GF := GF) (hG := hG))
    (hSzU : backend.backend.SizeInUse.spec (GF := GF) (hG := hG))
    (hcRL : backend.concurrentReadTx.RLock.spec (GF := GF) (hG := hG))
    (hcRU : backend.concurrentReadTx.RUnlock.spec (GF := GF) (hG := hG))
    (hcUR : backend.concurrentReadTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hrRL : backend.readTx.RLock.spec (GF := GF) (hG := hG))
    (hrRU : backend.readTx.RUnlock.spec (GF := GF) (hG := hG))
    (hrUR : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hrRLB : backend.readTx.RLock.specBare (GF := GF) (hG := hG))
    (hrRUB : backend.readTx.RUnlock.specBare (GF := GF) (hG := hG))
    (hLI : backend.batchTxBuffered.LockInsideApply.spec (GF := GF) (hG := hG))
    (hLO : backend.batchTxBuffered.LockOutsideApply.spec (GF := GF) (hG := hG))
    (hSP : backend.batchTxBuffered.UnsafeSeqPut.spec (GF := GF) (hG := hG))
    (hUL : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    (hbUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hCB : backend.batchTxBuffered.UnsafeCreateBucket.spec (GF := GF) (hG := hG))
    (hDel : backend.batchTxBuffered.UnsafeDelete.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (d : KBReal) (hP : bridgeParams d.P) (hcm : d.cm = false) (Pk : IProp GF) (γb : GName) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      isBackend d.γB d.P (lateW d.gx) Pk d.be ∗ backend.rdPool d.γB d.P d.be ∗ keySized d.γB d.P d.be ∗
        backend.dlNoDel d.γB ∗ fkV d.γB true ⊢
      ∀ (s : Loc) (γ : StoreNames), ⌜γ.bucket = γb ∧ γ.kb = some d⌝ →
        storeBackend
          (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty)
            #d.be) s γ Pk := by
  iintro #H %s %γ %hγ
  ihave #HT := (storeBackendT_of_backend hrFE hCRT hRT hBT hFC hSz hSzU hcRL hcRU hcUR hrRL hrRU hrUR hrRLB hrRUB hLI
    hLO hSP hUL hbUR hCB hDel hID hName hSafe d hP hcm Pk γb) $$ H %s %γ %hγ
  iunfold storeBackendT at HT
  iunfold storeBackend
  iexists iprop(True)
  iexact HT

end main

end mvcc
end EtcdGrove
end Perennial
