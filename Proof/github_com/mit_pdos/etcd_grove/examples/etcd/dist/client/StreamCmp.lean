/- Lean-first (no Rocq counterpart).

**`checkStream`'s comparison, purely** (#101 item 7): a streamed range served exactly at a read `sv` and a
unary `Range` of the same request at a KV state `kvStateOf Y`, both at one positive revision of two logs one
a prefix of the other, return the same key-values, `More` and `Count`. The two logs agree up to the shorter's
end (`stateAt_cmp`); the stream's `rangeExact` bound is the read's (`logCh sv.log < 2 ^ 62`: a state has at
most its log's changes); the unary page of an exact request is the first `limit` of the range
(`rstream.srvRangeOk_exact`), as the stream's chunks are.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RangeStreamModel
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVModelDefs
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Api.StateOk
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.WatchPos

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

section pure
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]

/-- **Two logs, one a prefix of the other, agree up to the shorter's end.** -/
theorem stateAt_cmp {X Y : mvcc.Log} (h : X <+: Y ∨ Y <+: X) (r : Nat) (hx : r < X.length)
    (hy : r < Y.length) : mvcc.stateAt X r = mvcc.stateAt Y r := by
  unfold mvcc.stateAt
  congr 1
  rcases h with h | h
  · rw [List.prefix_iff_eq_take.mp h, List.take_take, Nat.min_eq_left (by omega)]
  · rw [List.prefix_iff_eq_take.mp h, List.take_take, Nat.min_eq_left (by omega)]

/-- A state of a log has fewer than `2 ^ 62` key-values in a range, if the log has fewer changes. -/
theorem rangeIn_stateAt_lt (L : mvcc.Log) (r : Nat) (o : OpFull) (h : mvcc.logCh L < 2 ^ 62) :
    (rangeIn (mvcc.stateAt L r) o).length < 2 ^ 62 := by
  have h1 : (rangeIn (mvcc.stateAt L r) o).length ≤ (mvcc.stateAt L r).length := by
    unfold rangeIn; exact List.length_filter_le _ _
  have h2 := mvcc.api.stateAfter_length_le (L.take (r + 1))
  have h3 := mvcc.logCh_take_le L (r + 1)
  unfold mvcc.stateAt at h1 ⊢
  omega

/-- The first `streamLen` of the stream's key-values are the first `limit` of them. -/
theorem take_streamLen (o : OpFull) (st : List EtcdKv) :
    (rstream.streamKvs o st).take (rstream.streamLen o st) =
      mvcc.takeLimit (mvcc.limitOf o.base.limit) (rstream.streamKvs o st) := by
  unfold rstream.streamKvs rstream.streamLen
  generalize rangeIn st o = R
  cases mvcc.limitOf o.base.limit with
  | none => simp only [mvcc.takeLimit]; exact List.take_of_length_le (by simp)
  | some n =>
    simp only [mvcc.takeLimit, List.length_take]
    rcases Nat.le_total n R.length with h | h
    · rw [Nat.min_eq_left h]
    · rw [Nat.min_eq_right h, List.take_of_length_le (by simp), List.take_of_length_le (by simp; omega)]

/-- **A stream and a `Range` at one revision agree** (see the file header). -/
theorem stream_get_agree (o : OpFull) (sv : RangeRead) (Y : mvcc.Log) (lt : LeaseTable)
    (hx : rstream.exactOrd o) (hco : o.base.countOnly = false) (hr : 0 < sint.Z o.base.rev)
    (hcmp : sv.log <+: Y ∨ Y <+: sv.log)
    (hhdr : sint.Z o.base.rev ≤ sint.Z sv.hdr)
    (hrv : sv.rv = sint.nat (mvcc.rangeRev sv.hdr o.base.rev))
    (hch : mvcc.logCh sv.log < 2 ^ 62) (h63 : sv.log.length + 3 ≤ 2 ^ 63) (h2 : 2 ≤ sv.log.length)
    (hY : sint.Z o.base.rev ≤ ((kvStateOf Y lt).rev : Int))
    (gk : List EtcdKv) (gm : Bool)
    (hg : txn.srvRangeOk o ((kvStateOf Y lt).at ((kvStateOf Y lt).readRev o.base.rev)).kvs gk gm) :
    rangeExact o sv ∧
      (rstream.streamKvs o sv.st).take (rstream.streamLen o sv.st) = gk ∧
      txn.srvMore o (rangeIn sv.st o) = gm ∧
      txn.srvCount o sv.st true =
        txn.srvCount o ((kvStateOf Y lt).at ((kvStateOf Y lt).readRev o.base.rev)).kvs true := by
  have hhz : sint.Z sv.hdr = (sv.log.length : Int) - 1 := by
    unfold RangeRead.hdr; word
  have hrv' : sv.rv = sint.nat o.base.rev := by
    rw [hrv]; unfold mvcc.rangeRev
    simp only [show ¬ sint.Z o.base.rev ≤ 0 by omega, ↓reduceIte]
  have hnat : ((sint.nat o.base.rev : Nat) : Int) = sint.Z o.base.rev := by
    unfold sint.nat; word
  rw [kvStateOf_rev] at hY
  have hrr : (kvStateOf Y lt).readRev o.base.rev = sint.nat o.base.rev := by
    unfold KVState.readRev
    simp only [show ¬ sint.Z o.base.rev ≤ 0 by omega, ↓reduceIte]
  have hYl : sint.nat o.base.rev ≤ Y.length - 1 := by omega
  have hst : sv.st = ((kvStateOf Y lt).at ((kvStateOf Y lt).readRev o.base.rev)).kvs := by
    rw [hrr, kvStateOf_at_kvs Y _ hYl]
    unfold RangeRead.st
    rw [hrv']
    exact stateAt_cmp hcmp _ (by omega) (by omega)
  have hn : (rangeIn sv.st o).length < 2 ^ 62 := by
    unfold RangeRead.st; exact rangeIn_stateAt_lt _ _ _ hch
  rw [← hst] at hg
  obtain ⟨hk, hm⟩ := rstream.srvRangeOk_exact o sv.st gk gm hx hco hn hg
  refine ⟨⟨hx, by omega, hn⟩, ?_, ?_, by rw [hst]⟩
  · rw [take_streamLen, hk]
  · rw [hm]; rfl

end pure

end etcd_dist_client
end EtcdGrove
end Perennial
