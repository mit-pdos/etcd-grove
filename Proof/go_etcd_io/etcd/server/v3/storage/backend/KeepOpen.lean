/-
**The keep-open stop** (#92 landing 2a, `notes/defrag-proof/plan.md`, "`finishDefrag`: the generation-indexed
backend", step 1): `defragNonBlocking`'s and `defragBlocking`'s `b.batchTx.unsafeCommit(true)`, with the batch lock,
`b.mu`'s write lock and `readTx`'s held: the interval ended and the batch transaction committed (an ordinary commit
point: the registrations armed), no transaction begun again, the backend left open (`payIn`'s stop case at `m ≠ 0`,
paid with a write-back token). What it leaves (`kpOut`): the committed data `S`, the batch lock's database at `S`,
bbolt's writer token, the fields the continuation writes, and the resume: once the continuation has begun a write and
a read transaction on the database at some generation (`swap_back`: the same, `swap_advance`: the reopened one), the
lock's free state and `readTx.mu`'s resource back.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBatch

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace backend

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.backend

section keep
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- **What the keep-open stop leaves** (the batch lock's session was `st`; `G` the guarded specs' predicate of the
writer's contents): the committed data `S` (the session's view, `sData P S = sData P st.S`), the batch lock's
database `db` at `S` at the names `nm`, bbolt's writer token, the batch transaction's field (the committed
transaction), `readTx`'s transaction field (reset to nil), the read transaction's thread token, (#92 2a-bis B3)
the shared read transaction's other fields as the stop's `readTx.reset()` left them (the buffer `R0`, a fresh buckets
map and `WaitGroup`), and the resume: given the database at any generation (`db'`, names `nm'`) at `S`, its pointer a
generation's (`bDB`), a write transaction `txw` and a read transaction `txr` begun on it at `S` (the continuation's
`unsafeBegin(true)` and `unsafeBegin(false)`, stored in the fields), and the read transaction's fields back (the
buffer as the stop left it, `R0`: the error paths, `backend.go:777-779`; or reset once more, `R0.reset`:
`finishDefrag`'s `readTx.reset()`; any fresh map and `WaitGroup`), the lock's free state at a session over `nm'` and
`readTx.mu`'s resource whole. -/
def kpOut (γ : BNames) (P : BParams) (b t rt : Loc) (st : BSess) (G : Data → IProp GF) : IProp GF :=
  iprop(∃ (S : Data) (db : Loc) (nm : DBNames) (R0 : RBuf) (cm : GoMap) (wg : Loc),
    ⌜sData P S = sData P st.S ∧ rbData P S = rbData P st.S⌝ ∗
    ownDBN db γ.db nm S ∗ wrTok nm ∗ (∃ tx' : Loc, txFOf t ↦ tx') ∗ rtxOf (baseOf rt) ↦ Loc.null ∗ threadTok ∗
    ownRB (rbufOf (baseOf rt)) R0 ∗ rbktOf (baseOf rt) ↦ cm ∗ cm ↦$ (∅ : GMap w64 Loc) ∗
    rwgOf (baseOf rt) ↦ wg ∗ wg ↦ (zero_val sync.WaitGroup) ∗
    (∀ (db' : Loc) (nm' : DBNames) (txw txr : Loc) (R2 : RBuf) (cm' : GoMap) (wg' : Loc),
      ⌜R2 = R0 ∨ R2 = R0.reset⌝ -∗
      ownDBN db' γ.db nm' S -∗ bDB γ db' -∗ txFOf t ↦ txw -∗ ownWTx txw nm' S S -∗ txDB txw nm' db' -∗
      rtxOf (baseOf rt) ↦ txr -∗ txLive txr nm' 1 (bbolt.TxView.ro S) -∗ rdRest nm' -∗ isDB db' nm' -∗
      ownRB (rbufOf (baseOf rt)) R2 -∗ rbktOf (baseOf rt) ↦ cm' -∗ cm' ↦$ (∅ : GMap w64 Loc) -∗
      rwgOf (baseOf rt) ↦ wg' -∗ wg' ↦ (zero_val sync.WaitGroup) -∗
      |={⊤}=> rtRes γ P rt 1 ∗ ∃ st' : BSess, sync.ownMutex γ.mu (muOf t) ∗ batchPhys γ P b t db' st' ∗
        batchGhostAt γ P st' true ∗ G st'.S ∗
        ⌜freeOk P st' ∧ vData P (st'.C, st'.R) = sData P st.S ∧ st'.pend = W64 0 ∧
          rbData P st'.S = rbData P st.S ∧ st'.nm = nm'⌝))

/-- A stop's payment at `m = 0` is `CommitAndStop`'s (`stopPay`). -/
theorem payIn_stop0 (γ : BNames) (st : BSess) (u : Nat) :
    payIn (GF := GF) γ st true 0 u ⊣⊢ stopPay γ := by
  unfold payIn stopPay
  simp only [↓reduceIte]
  exact .rfl

/-- A keep-open stop's payment (`m ≠ 0`) is `Commit`'s (a write-back token, `m = 0`, not stopping). -/
theorem payIn_keep (γ : BNames) (st : BSess) (m u : Nat) (h : m ≠ 0) :
    payIn (GF := GF) γ st true m u ⊣⊢ payIn γ st false 0 u := by
  unfold payIn
  simp only [↓reduceIte, Bool.false_eq_true, h]
  exact .rfl

end keep

end backend
end EtcdGrove
end Perennial
