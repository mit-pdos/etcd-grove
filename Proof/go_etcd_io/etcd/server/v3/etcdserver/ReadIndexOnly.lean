/-
**How a `Range` answered from mvcc's index can fail** (#102 item 9, 2026-12-22; the health checks' reads,
`etcdhttp/health.go`'s `readCheck` and `checkAPI`). Lean-first (no Rocq counterpart).

A read at the current revision (`Revision` 0) that mvcc answers from its in-memory index alone (`CountOnly`, or
`KeysOnly` not sorted by value) fails only if the auth checks refuse it or, if it is linearizable, if waiting for
the read index fails (`rangeIndexWhy`). So a serializable one never fails with auth off:
* it does not wait for the read index (`EtcdServer.Range`: `if !r.Serializable`);
* the revision read is the read transaction's own, never in the future, and not compacted: `store.Compact`
  takes `s.mu`, which the read transaction holds shared (the compaction revision is at most the log's last);
* a done context does not fail it: `rangeKeys` selects on `ctx.Done()` only in its loop over the bucket,
  after the index-only answers have returned, and `doSerialize` never looks.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReadWhy

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

/-- **A read at the current revision, answered from mvcc's index alone.** -/
def rangeFromIndex (o : OpFull) : Prop :=
  sint.Z o.base.rev ≤ 0 ∧
    (o.base.countOnly = true ∨ txn.fastKeysOnly o = true)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **Why a read answered from the index failed** (persistent): if `rangeFromIndex o`, the error of the
range read `o` is an auth refusal with its reason (`rangeWhy`) or, only if `o` is linearizable, the read
index's (`readErrIs`: the context's own error, `ErrStopped`, `ErrLeaderChanged` or `ErrTimeout`). (#102 item 6,
2026-12-23) Or the auth store is closed (`auth.authStopped`), on a server that has stopped; not with auth off
(`v3rpc.readOff_authStopped`). -/
def rangeIndexWhy (s : Loc) (M : auth.AuthMode) (n : Nat) (tok : Option GoString) (o : OpFull)
    (err : GoInterface) : IProp GF :=
  iprop(□ (⌜rangeFromIndex o⌝ → rangeWhy s M n tok o err ∨
    (⌜o.base.serializable = false⌝ ∗ readErrIs err) ∨ auth.authStopped M err))

instance rangeIndexWhy_persistent (s : Loc) (M : auth.AuthMode) (n : Nat) (tok : Option GoString)
    (o : OpFull) (err : GoInterface) : Persistent (rangeIndexWhy (GF := GF) s M n tok o err) := by
  unfold rangeIndexWhy; infer_instance

theorem rangeIndexWhy_of_why (s : Loc) (M : auth.AuthMode) (n : Nat) (tok : Option GoString) (o : OpFull)
    (err : GoInterface) : rangeWhy (GF := GF) s M n tok o err ⊢ rangeIndexWhy s M n tok o err := by
  unfold rangeIndexWhy; iintro #H !> -; ileft; iexact H

/-- A linearizable read's read-index error. -/
theorem rangeIndexWhy_of_read (s : Loc) (M : auth.AuthMode) (n : Nat) (tok : Option GoString) (o : OpFull)
    (err : GoInterface) (h : o.base.serializable = false) :
    readErrIs (GF := GF) err ⊢ rangeIndexWhy s M n tok o err := by
  unfold rangeIndexWhy
  iintro #H !> -
  iright; ileft; iframe H; ipureintro; exact h

/-- A read refused by a closed auth store. -/
theorem rangeIndexWhy_of_authStopped (s : Loc) (M : auth.AuthMode) (n : Nat) (tok : Option GoString) (o : OpFull)
    (err : GoInterface) : auth.authStopped (GF := GF) M err ⊢ rangeIndexWhy s M n tok o err := by
  unfold rangeIndexWhy; iintro #H !> -; iright; iright; iexact H

/-- **The txn package never fails a read answered from the index** at the log's last revision, with a
compaction revision no later than it. -/
theorem rangeIndexWhy_of_result (s : Loc) (M : auth.AuthMode) (n : Nat) (tok : Option GoString) (o : OpFull)
    (resp : Loc) (ei : GoInterfaceOk) (log : mvcc.Log) (crev : Int)
    (hl : 1 ≤ log.length ∧ log.length + 3 ≤ 2 ^ 63 ∧ crev ≤ (log.length : Int) - 1) :
    txn.rangeResult (GF := GF) resp (GoInterface.ok ei) log (W64 ((log.length : Int) - 1)) crev o true ⊢
      rangeIndexWhy s M n tok o (GoInterface.ok ei) := by
  have hz : sint.Z (W64 ((log.length : Int) - 1)) = (log.length : Int) - 1 := by
    obtain ⟨h1, h2, -⟩ := hl; word
  unfold rangeIndexWhy
  iunfold txn.rangeResult
  iintro #H !> %hi
  obtain ⟨hrev, hix⟩ := hi
  iexfalso
  icases H with (⟨%H, -⟩ | ⟨%H, -⟩ | ⟨%H, -⟩ | ⟨%H, -⟩)
  · have := H.1; rw [hz] at this; omega
  · rcases hix with h | h
    · rw [H.2.1] at h; cases h
    · rw [H.2.2.1] at h; cases h
  · cases H.2.1
  · have h2 := H.2.1
    have hr : mvcc.rangeRev (W64 ((log.length : Int) - 1)) o.base.rev = W64 ((log.length : Int) - 1) := by
      unfold mvcc.rangeRev; simp [hrev]
    rw [hr, hz] at h2; omega

end defs

end EtcdGrove
end Perennial
