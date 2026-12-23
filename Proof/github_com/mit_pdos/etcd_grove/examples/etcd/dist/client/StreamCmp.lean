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
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.RangeStreamSpec
public import Proof.go_etcd_io.etcd.client.v3.InvKVConn

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open etcd_dist EtcdPb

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

/-- What the chunks `P` received so far, merged into `acc`, satisfy (`chunks_merge`): `acc`'s key-values are the
chunks', a prefix of the result `SK`; before a last chunk no header, `Count` `0`, `More` `false`; after one a
header, the range's `Count` `N` and `More` `MO`, and all of the result. -/
def chunksInv (SK : List EtcdKv) (len : Nat) (N : w64) (MO : Bool) (P : List RangeStreamRespC)
    (acc : RangeRespC) : Prop :=
  acc.kvs.map kvOfC = rsKvs P ∧ rsKvs P = SK.take (rsKvsLen P) ∧
    ((acc.header = none ∧ acc.count = W64 0 ∧ acc.more = false ∧ rsKvsLen P ≤ len) ∨
      (acc.header ≠ none ∧ acc.count = N ∧ acc.more = MO ∧ rsKvsLen P = len))

/-- The merge of one received chunk. -/
abbrev chunkMerge (acc : RangeRespC) (m : RangeStreamRespC) : RangeRespC :=
  rangeRespMergeC acc (m.resp.getD rangeRespEmpty)

theorem chunksInv_step (o : OpFull) (S : List EtcdKv) (hco : o.base.countOnly = false)
    (P : List RangeStreamRespC) (acc : RangeRespC) (m : RangeStreamRespC) (c : RangeChunkM) (cid mid : w64)
    (sv : RangeRead) (hS : sv.st = S) (hm : rangeChunkMsgOk c cid mid m)
    (hc : rangeChunkAt o sv (rsKvsLen P) c)
    (hI : chunksInv (rstream.streamKvs o S) (rstream.streamLen o S) (txn.srvCount o S true)
      (txn.srvMore o (rangeIn S o)) P acc) :
    chunksInv (rstream.streamKvs o S) (rstream.streamLen o S) (txn.srvCount o S true)
      (txn.srvMore o (rangeIn S o)) (P ++ [m]) (chunkMerge acc m) := by
  obtain ⟨hk, hp, hst⟩ := hI
  have hmk := rsMsgKvs_of_ok c cid mid m hm
  obtain ⟨r, rfl, -, hrk, -, hfin⟩ := hm
  unfold rangeChunkAt at hc
  simp only [hco, Bool.false_eq_true, ↓reduceIte] at hc
  obtain ⟨hsl, hcf⟩ := hc
  subst hS
  have hstep := rsKvs_step o sv P ⟨some r, []⟩ c hmk hp hsl
  have hlen : rsKvsLen (P ++ [⟨some r, []⟩]) = rsKvsLen P + c.kvs.length := by
    unfold rsKvsLen; rw [rsKvs_snoc, hmk, List.length_append]
  refine ⟨?_, ?_, ?_⟩
  · simp only [chunkMerge, rangeRespMergeC, Option.getD_some, List.map_append, hk, rsKvs_snoc]
    unfold rsMsgKvs; simp only
  · rw [hlen]; exact hstep
  · simp only [chunkMerge, Option.getD_some, rangeRespMergeC]
    rw [hlen]
    rcases hf : c.fin with _ | ⟨h, n, mo⟩
    · rw [hf] at hfin hcf
      obtain ⟨hh, hmo, hn⟩ := hfin
      rw [hh, hmo, hn]
      rcases hst with ⟨h0, h1, h2, -⟩ | ⟨-, -, -, h3⟩
      · left
        refine ⟨h0, ?_, by simp [h2], by omega⟩
        simp [h1]
      · exfalso; omega
    · rw [hf] at hfin hcf
      obtain ⟨⟨t, l, hh⟩, hmo, hn⟩ := hfin
      obtain ⟨hl, -, hN, hM⟩ := hcf
      rw [hh, hmo, hn]
      right
      refine ⟨by simp, ?_, ?_, by omega⟩
      · by_cases hz : n = 0
        · rw [if_pos hz]
          rcases hst with ⟨-, h1, -, -⟩ | ⟨-, h1, -, -⟩
          · rw [h1, ← hN, hz]; rfl
          · exact h1
        · rw [if_neg hz]; exact hN
      · rcases hst with ⟨-, -, h2, -⟩ | ⟨-, -, h2, -⟩
        · rw [h2, hM]; simp
        · rw [h2, hM]; simp

/-- **The received chunks, merged** (`GetStreamToGetResponse`'s fold; see the file header): if every chunk is the
stream's at a read of the state `S` (its offset the key-values before it) and the merge has a header, the merge's
key-values are the first `streamLen` of the result, its `Count` and `More` the range's. -/
theorem chunks_merge (o : OpFull) (S : List EtcdKv) (hco : o.base.countOnly = false) :
    ∀ (Q P : List RangeStreamRespC) (acc : RangeRespC),
      chunksInv (rstream.streamKvs o S) (rstream.streamLen o S) (txn.srvCount o S true)
        (txn.srvMore o (rangeIn S o)) P acc →
      (∀ (j : Nat) (m : RangeStreamRespC), (P ++ Q)[j]? = some m → P.length ≤ j →
        ∃ (c : RangeChunkM) (cid mid : w64) (sv : RangeRead),
          sv.st = S ∧ rangeChunkMsgOk c cid mid m ∧ rangeChunkAt o sv (rsKvsLen ((P ++ Q).take j)) c) →
      chunksInv (rstream.streamKvs o S) (rstream.streamLen o S) (txn.srvCount o S true)
        (txn.srvMore o (rangeIn S o)) (P ++ Q) (Q.foldl chunkMerge acc)
  | [], P, acc, hI, _ => by simpa using hI
  | m :: Q, P, acc, hI, hall => by
    obtain ⟨c, cid, mid, sv, hS, hm, hc⟩ := hall P.length m (by simp) (Nat.le_refl _)
    rw [show (P ++ m :: Q).take P.length = P by simp] at hc
    have hI' := chunksInv_step o S hco P acc m c cid mid sv hS hm hc hI
    have := chunks_merge o S hco Q (P ++ [m]) (chunkMerge acc m) hI' (by
      intro j m' hj hle
      have h := hall j m' (by simpa using hj) (by simp at hle; omega)
      simpa using h)
    simpa using this

/-- The empty merge, before any chunk. -/
theorem chunksInv_nil (SK : List EtcdKv) (len : Nat) (N : w64) (MO : Bool) :
    chunksInv SK len N MO [] rangeRespEmpty := by
  unfold chunksInv
  refine ⟨rfl, rfl, Or.inl ⟨rfl, rfl, rfl, by simp [rsKvsLen, rsKvs]⟩⟩

/-- `checkStream`'s request (`GetStream`/`Get` of compact's prefix, a non-empty key, with `WithPrefix()`, `WithRev(rev)`,
`WithLimit(n)`): its sort is the key order, it has no revision filter and is not count-only, at `rev`. -/
abbrev csOpts (rev n : w64) : List (OpFull → OpFull) := [withPrefixM, withRevM rev, withLimitM n]

theorem csOp_facts (key : GoString) (hk : key ≠ []) (rev n : w64) :
    rstream.exactOrd (rangeWireOf (opGetModel key (csOpts rev n))) ∧
      (rangeWireOf (opGetModel key (csOpts rev n))).base.countOnly = false ∧
      (rangeWireOf (opGetModel key (csOpts rev n))).base.rev = rev := by
  unfold rstream.exactOrd txn.hasRevFilters
  simp [rangeWireOf, opGetModel, opFold, withPrefixM, withRevM, withLimitM, OpFull.getInit, txn.rangeOpOf,
    hk, sortOrderWire, sortTargetWire, OpFull.newOp, OpModel.zero]

/-- The merge's unknown fields are all empty (the chunks' are, `rangeChunkMsgOk`). -/
def ufNil (acc : RangeRespC) : Prop :=
  acc.uf = [] ∧ (∀ h, acc.header = some h → h.uf = []) ∧ ∀ k ∈ acc.kvs, k.uf = []

theorem ufNil_empty : ufNil rangeRespEmpty := ⟨rfl, by simp [rangeRespEmpty], by simp [rangeRespEmpty]⟩

theorem ufNil_step (acc : RangeRespC) (m : RangeStreamRespC) (c : RangeChunkM) (cid mid : w64)
    (hm : rangeChunkMsgOk c cid mid m) (h : ufNil acc) : ufNil (chunkMerge acc m) := by
  obtain ⟨r, rfl, hru, -, hku, hfin⟩ := hm
  obtain ⟨h1, h2, h3⟩ := h
  simp only [chunkMerge, Option.getD_some, rangeRespMergeC, ufNil]
  refine ⟨by rw [h1, hru]; rfl, ?_, ?_⟩
  · intro hh he
    rcases hr : r.header with _ | sh
    · rw [hr] at he; exact h2 hh he
    · rw [hr] at he
      simp only [Option.some.injEq] at he
      subst he
      have hsh : sh.uf = [] := by
        rcases hf : c.fin with _ | ⟨x, y, z⟩
        · rw [hf] at hfin; rw [hfin.1] at hr; cases hr
        · rw [hf] at hfin
          obtain ⟨⟨t, l, ht⟩, -⟩ := hfin
          rw [ht] at hr; cases hr; rfl
      unfold hdrMergeC
      simp only [hsh, List.append_nil]
      rcases hah : acc.header with _ | ah
      · rfl
      · exact h2 ah hah
  · intro k hk
    rcases List.mem_append.mp hk with hk | hk
    · exact h3 k hk
    · exact hku k hk

theorem ufNil_fold : ∀ (Q : List RangeStreamRespC) (acc : RangeRespC), ufNil acc →
    (∀ m ∈ Q, ∃ (c : RangeChunkM) (cid mid : w64), rangeChunkMsgOk c cid mid m) →
    ufNil (Q.foldl chunkMerge acc)
  | [], _, h, _ => h
  | m :: Q, acc, h, hall => by
    obtain ⟨c, cid, mid, hm⟩ := hall m (by simp)
    exact ufNil_fold Q _ (ufNil_step acc m c cid mid hm h) (fun m' hm' => hall m' (by simp [hm']))

theorem ufNil_valid (c : RangeRespC) (h : ufNil c) : rangeRespUfValid c := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨by rw [h1]; exact ufWire_nil _, fun hh he => by rw [h2 hh he]; exact ufWire_nil _,
    fun k hk => by rw [h3 k hk]; exact ufWire_nil _⟩

end pure

end etcd_dist_client
end EtcdGrove
end Perennial
