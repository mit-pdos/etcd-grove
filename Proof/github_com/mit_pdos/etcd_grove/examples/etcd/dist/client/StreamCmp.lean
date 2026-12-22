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
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVPfxDist

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open etcd_dist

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

/-- **A stream and a `Range` at one revision agree** (see the file header): the stream's read `sv` at a positive
revision of the request `o`, and a `Range` of `o` whose state `stG` is `sv`'s log's at that revision. -/
theorem stream_get_agree (o : OpFull) (sv : RangeRead) (stG : List EtcdKv)
    (hx : rstream.exactOrd o) (hco : o.base.countOnly = false) (hr : 0 < sint.Z o.base.rev)
    (hrv : sv.rv = sint.nat (mvcc.rangeRev sv.hdr o.base.rev))
    (hch : mvcc.logCh sv.log < 2 ^ 62)
    (hst : mvcc.stateAt sv.log (sint.nat o.base.rev) = stG)
    (gk : List EtcdKv) (gm : Bool) (hg : txn.srvRangeOk o stG gk gm) :
    rangeExact o sv ∧
      (rstream.streamKvs o sv.st).take (rstream.streamLen o sv.st) = gk ∧
      txn.srvMore o (rangeIn sv.st o) = gm ∧
      txn.srvCount o sv.st true = txn.srvCount o stG true := by
  have hrv' : sv.rv = sint.nat o.base.rev := by
    rw [hrv]; unfold mvcc.rangeRev
    simp only [show ¬ sint.Z o.base.rev ≤ 0 by omega, ↓reduceIte]
  have hst' : sv.st = stG := by unfold RangeRead.st; rw [hrv', hst]
  have hn : (rangeIn sv.st o).length < 2 ^ 62 := by
    unfold RangeRead.st; exact rangeIn_stateAt_lt _ _ _ hch
  rw [← hst'] at hg
  obtain ⟨hk, hm⟩ := rstream.srvRangeOk_exact o sv.st gk gm hx hco hn hg
  refine ⟨⟨hx, by omega, hn⟩, ?_, ?_, by rw [hst']⟩
  · rw [take_streamLen, hk]
  · rw [hm]; rfl

/-- **A later state's revision agrees with the stream's read** (see the file header): `σn` the KV state when the
read's log `X` was a prefix of `σn`'s (`kvStateOf M`), `σ` a later state extending `σn`'s changes, both from the
start `σ₀`: at a revision of `X`, `σ` reads `X`'s state. -/
theorem stateAt_later (σ₀ σn σ : KVState) (X M : mvcc.Log) (lt : LeaseTable)
    (hn : σn = kvStateOf M lt) (hXM : X <+: M) (hen : KVExt σ₀ σn) (he : KVExt σ₀ σ)
    (hp : σn.changes <+: σ.changes) (r : Nat) (hr : r < X.length) :
    (σ.at r).kvs = mvcc.stateAt X r := by
  have hlen := hXM.length_le
  have hrn : r ≤ σn.rev := by rw [hn, kvStateOf_rev]; omega
  rw [← KVExt.at_eq hen he hp r hrn, hn, kvStateOf_at_kvs M r (by omega)]
  exact (stateAt_cmp (Or.inl hXM) r hr (by omega)).symm

end pure

end etcd_dist_client
end EtcdGrove
end Perennial
