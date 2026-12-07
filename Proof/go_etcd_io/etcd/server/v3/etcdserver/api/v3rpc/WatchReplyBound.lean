/-
**The Watch handler's reply bound at a workload** (#81, the Watch reply bound's step W4, 2026-12-06; plan
`grpc/s14w/WATCH-PLAN.md` §2.2 (W-a), §4 W4). Lean-first (no Rocq counterpart). Proof-internal: no trust, no spec,
no statement of an existing spec changes.

**The largest watch reply** (`watchReplyMax w`): at most `watchBatchMax` revisions (1000, `eventBatch.add`'s cap),
each at most `max 1 w.writesMax` events (`kvModel_revsLe`: a put makes one change, a delete or transaction at most
`writesMax`), each a key-value and a previous one within `w` (`EtcdPb.eventRecMax`), and a response's other fields
(`EtcdPb.watchRespFixedMax`). Its values at the step-5 deployments that fit (plan §2.1's table) are below `2 ^ 32`
(`watchReplyMax_k8s`, ...; `watchReplyMax_le_lin` the closed form they use).

**The amortized bound** (option (B), step B1: `watchReplyMaxB w R`): the values counted apart, at most `R` new value
bytes per revision and the previous values at most the new ones plus one stored value per key (`mvcc.watchEvs_amort`,
`mvcc/WatchAmort.lean`); a reply within it (`watchRespSize_le_maxB`, pure, over the counts as hypotheses). It fits
at dist kv's workload at `R = MaxRequestBytes` (`watchReplyMaxB_kv`), where `watchReplyMax` does not.

**The certified logs within the workload** (`histLbInW W w`): every log the server's watch side certifies
(`W.histLb`) is within the workload's keys and values (`mvcc.LogIn`) and of at most `max 1 w.writesMax` changes per
revision (`mvcc.LogRevsLe`). At an auth-off member it holds of `etcdstart.srvWOf` (`etcd_dist/ServeOffWatchBound.lean`),
from the KV invariant's pin (`kvInv_inRevsA` here).

**The handler-level bound** (`mvccOk_replyLe`): a response of mvcc's stream the send loop sent (`mvccOk`), as any
content `c` that reads as it (`watchRespToW c = watchRespWire m`, no unknown fields, the old model's shape: what the
restated `send` holds), is at most `watchReplyMax w`. Its events are the received response's (`evsSentOk`): the key-values the
log's (`mvcc.logEvents_in`), the previous ones a state of a certified log, the one the events are of (prefix-comparable,
`srvWOk`'s law; revision `1` empty, so every event with a previous key-value is at revision `2` or later), and there
are at most `1000 · max 1 w.writesMax` of them (`mvcc.evs_length_le`).

**W5's fact, a hypothesis until it lands** (`wsRecvBatchOk`): each received response's events are a sublist of the
notified log's at no more than `watchBatchMax` revisions. Coordinator-E approved it as a conjunct of `wsRecvOk`'s
item 1 (#81 7462907276); helper s14e adds it there (W5). After that, `wsRecvBatchOk` is a theorem of `wsRecvOk` and
the hypothesis goes.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvWatch
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.WatchRespCodec
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.ReplyBound
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVWorkloadRevs
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.WatchReplySize
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.WatchRevCount

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver

namespace v3rpc

/-! ## The largest watch reply -/

/-- **The largest watch reply** a member of a cluster with the workload `w` sends: at most `watchBatchMax`
revisions (1000), each at most `max 1 w.writesMax` events (D1), each with a key-value and a previous one within
`w`. -/
def watchReplyMax (w : KVWl) : Nat :=
  EtcdPb.watchRespFixedMax + mvcc.api.watchBatchMax * max 1 w.writesMax * EtcdPb.eventRecMax w.keyMax w.valMax

/-- A record's length at a content below `128 ^ (k + 1)`. -/
theorem msgLen_le_of {n : Nat} (k : Nat) (h : n < 128 ^ (k + 1)) : EtcdPb.msgLen n ≤ n + k + 2 := by
  have := varintSize_le_of_lt128 k n h
  unfold EtcdPb.msgLen; omega

/-- **`watchReplyMax`'s closed form** at keys shorter than 128 bytes and values shorter than `2097152` (`128 ^ 3`). -/
theorem watchReplyMax_le_lin (w : KVWl) (hk : w.keyMax < 128) (hv : w.valMax < 2097152) :
    watchReplyMax w ≤ 214 + 1000 * max 1 w.writesMax * (2 * w.keyMax + 2 * w.valMax + 126) := by
  have h1 : varintSize w.keyMax ≤ 0 + 1 :=
    varintSize_le_of_lt128 0 _ (by rw [show (128 : Nat) ^ (0 + 1) = 128 from rfl]; exact hk)
  have h2 : varintSize w.valMax ≤ 2 + 1 :=
    varintSize_le_of_lt128 2 _ (by rw [show (128 : Nat) ^ (2 + 1) = 2097152 from rfl]; exact hv)
  have hs : EtcdPb.kvSizeMax w.keyMax w.valMax ≤ w.keyMax + w.valMax + 50 := by
    unfold EtcdPb.kvSizeMax; omega
  have hr : EtcdPb.kvRecMax w.keyMax w.valMax ≤ w.keyMax + w.valMax + 55 := by
    unfold EtcdPb.kvRecMax
    have := EtcdPb.msgLen_mono hs
    have := msgLen_le_of 3 (n := w.keyMax + w.valMax + 50)
      (by rw [show (128 : Nat) ^ (3 + 1) = 268435456 from rfl]; omega)
    omega
  have he : EtcdPb.eventRecMax w.keyMax w.valMax ≤ 2 * w.keyMax + 2 * w.valMax + 126 := by
    unfold EtcdPb.eventRecMax
    have := EtcdPb.msgLen_mono (show 11 + 2 * EtcdPb.kvRecMax w.keyMax w.valMax ≤
      11 + 2 * (w.keyMax + w.valMax + 55) by omega)
    have := msgLen_le_of 3 (n := 11 + 2 * (w.keyMax + w.valMax + 55))
      (by rw [show (128 : Nat) ^ (3 + 1) = 268435456 from rfl]; omega)
    omega
  unfold watchReplyMax mvcc.api.watchBatchMax
  rw [EtcdPb.watchRespFixedMax_eq]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ he) _

/-- **A workload of keys of at most `km` bytes, values of at most `vm` and one write per request** (`km < 128`,
`vm < 2097152`, `2 * km + 2 * vm + 126 ≤ 4294966`): its watch replies are below `2 ^ 32`. -/
theorem watchReplyMax_lt_of (w : KVWl) (km vm : Nat) (hk : w.keyMax ≤ km) (hv : w.valMax ≤ vm)
    (hw : w.writesMax ≤ 1) (hkm : km < 128) (hvm : vm < 2097152) (hc : 2 * km + 2 * vm + 126 ≤ 4294966) :
    watchReplyMax w < 2 ^ 32 := by
  have h := watchReplyMax_le_lin w (by omega) (by omega)
  have h1 : max 1 w.writesMax = 1 := by omega
  rw [h1] at h
  rw [show (2 : Nat) ^ 32 = 4294967296 from rfl]
  omega

/-! ### The step-5 deployments that fit (plan §2.1's table) -/

/-- etcd's `MaxRequestBytes` (`embed.DefaultMaxRequestBytes`, 1.5 MiB), every member's configured request limit
(`dist/server/MemberDefs.lean`'s `MaxRequestBytes'`). -/
@[word_unfold] def maxRequestBytesW : Nat := 1572864

/-- **k8s** (FIT step-5 draft §2.3, §6.2): the store's keys (`/registry/objs/` and `workloadKeys`,
`k8setcd3.go:1344-1346`), the compactor's (`compactor.go:131`, Kubernetes' `compact_rev_key`), values up to
`MaxRequestBytes`, one key per request. -/
def k8sWatchWl : KVWl :=
  ⟨[go!"/registry/objs/ns-1/pod-1", go!"/registry/objs/ns-1/pod-11", go!"/registry/objs/ns-2/pod-2",
    go!"/registry/objs/ns-11/pod-1", go!"/registry/objs/w", go!"compact_rev_key"], maxRequestBytesW, 1⟩

theorem k8sWatchWl_keyMax : k8sWatchWl.keyMax = 26 := by decide

/-- **k8s's watch replies fit** (3,145,906,214 < 2^32 by the closed form; exactly 3,145,904,214). -/
theorem watchReplyMax_k8s : watchReplyMax k8sWatchWl < 2 ^ 32 :=
  watchReplyMax_lt_of _ 26 maxRequestBytesW (Nat.le_of_eq k8sWatchWl_keyMax) (Nat.le_refl _) (Nat.le_refl _)
    (by decide) (by decide) (by decide)

/-- **dist, the cache workload alone** (step-5 draft §6.2 item 3: kv and cache write alone; cache-only `writesMax`
1): txnwork's keys `k0 k1 k2`, values up to `MaxRequestBytes`. -/
def distCacheWatchWl : KVWl := ⟨[go!"k0", go!"k1", go!"k2"], maxRequestBytesW, 1⟩

theorem distCacheWatchWl_keyMax : distCacheWatchWl.keyMax = 2 := by decide

/-- **dist cache-only's watch replies fit** (exactly 3,145,856,214). -/
theorem watchReplyMax_distCache : watchReplyMax distCacheWatchWl < 2 ^ 32 :=
  watchReplyMax_lt_of _ 2 maxRequestBytesW (Nat.le_of_eq distCacheWatchWl_keyMax) (Nat.le_refl _) (Nat.le_refl _)
    (by decide) (by decide) (by decide)

/-- **dist, the other programs** (step-5 draft §2.1's `distWl`: 332 literal keys of at most 6 bytes, values of
at most 3 bytes, one key per request): any such workload's watch replies fit (exactly 132,214). The keys are not
listed: only `keyMax` enters the bound. -/
theorem watchReplyMax_distOthers (w : KVWl) (hk : w.keyMax ≤ 6) (hv : w.valMax ≤ 3) (hw : w.writesMax ≤ 1) :
    watchReplyMax w < 2 ^ 32 :=
  watchReplyMax_lt_of w 6 3 hk hv hw (by decide) (by decide) (by decide)

/-- **The putget family** (`"k"`, `"v"`). -/
def putgetWatchWl : KVWl := ⟨[go!"k"], 1, 1⟩

theorem putgetWatchWl_keyMax : putgetWatchWl.keyMax = 1 := by decide

/-- **The putget family's watch replies fit** (exactly 117,214). -/
theorem watchReplyMax_putget : watchReplyMax putgetWatchWl < 2 ^ 32 :=
  watchReplyMax_lt_of _ 1 1 (Nat.le_of_eq putgetWatchWl_keyMax) (Nat.le_refl _) (Nat.le_refl _) (by decide) (by decide)
    (by decide)

/-- **k8s/all's compactor cluster** (step-5 draft §2.3: `/registry/objs/w` and `compact_rev_key`, values of at most
20 bytes, `strconv.FormatInt`). -/
def k8sCompactorWatchWl : KVWl := ⟨[go!"/registry/objs/w", go!"compact_rev_key"], 20, 1⟩

theorem k8sCompactorWatchWl_keyMax : k8sCompactorWatchWl.keyMax = 16 := by decide

/-- **k8s/all's compactor cluster's watch replies fit** (exactly 186,214). -/
theorem watchReplyMax_k8sCompactor : watchReplyMax k8sCompactorWatchWl < 2 ^ 32 :=
  watchReplyMax_lt_of _ 16 20 (Nat.le_of_eq k8sCompactorWatchWl_keyMax) (Nat.le_refl _) (Nat.le_refl _) (by decide)
    (by decide) (by decide)

/-! ## The amortized bound (option (B)) -/

/-- **The largest watch reply, its values amortized** (#81, option (B) of the Watch reply bound, step B1,
2026-12-06; plan `grpc/s14p/B-PLAN.md` §2, §4), for a cluster whose revisions put at most `R` value bytes each
(the request budget): at most `watchBatchMax` revisions of at most `max 1 w.writesMax` events, each an event's record
without its two values (`EtcdPb.eventRecMax w.keyMax w.valMax - 2 * w.valMax`), the new values at most `R` per
revision, the previous values at most the new ones plus one stored value per key (`mvcc.watchEvs_amort`). -/
def watchReplyMaxB (w : KVWl) (R : Nat) : Nat :=
  EtcdPb.watchRespFixedMax +
    mvcc.api.watchBatchMax * max 1 w.writesMax * (EtcdPb.eventRecMax w.keyMax w.valMax - 2 * w.valMax) +
    2 * mvcc.api.watchBatchMax * R + w.keys.length * w.valMax

/-- **A reply within the amortized bound**: no unknown fields, a bounded cancel reason, its events within `w`, at
most `watchBatchMax * max 1 w.writesMax` of them, their values at most `watchBatchMax * R`, their previous values at
most their values plus one stored value per key of `w`: at most `watchReplyMaxB w R`. -/
theorem watchRespSize_le_maxB (w : KVWl) (R : Nat) (c : EtcdPb.WatchRespC) (hu : c.uf = [])
    (hh : ∀ h, c.header = some h → h.uf = []) (hr : c.cancelReason.length ≤ EtcdPb.cancelReasonMax)
    (he : ∀ e ∈ c.events, EtcdPb.eventIn w.keyMax w.valMax e)
    (hn : c.events.length ≤ mvcc.api.watchBatchMax * max 1 w.writesMax)
    (hv : (c.events.map fun e => EtcdPb.optValLen e.kv).sum ≤ mvcc.api.watchBatchMax * R)
    (hp : (c.events.map fun e => EtcdPb.optValLen e.prevKv).sum ≤
      (c.events.map fun e => EtcdPb.optValLen e.kv).sum + w.keys.length * w.valMax) :
    EtcdPb.watchRespSize c ≤ watchReplyMaxB w R := by
  have h1 := EtcdPb.watchRespSize_le_vals c hu hh hr he
  unfold watchReplyMaxB
  generalize EtcdPb.eventRecMax w.keyMax w.valMax - 2 * w.valMax = X at h1 ⊢
  have h2 := Nat.mul_le_mul_right X hn
  unfold mvcc.api.watchBatchMax at hn hv h2 ⊢
  omega

/-- **`eventRecMax` at keys shorter than 128 bytes and values shorter than `2097152`**: at most `2 * km + 2 * vm +
126` (as in `watchReplyMax_le_lin`). -/
theorem eventRecMax_le_lin (km vm : Nat) (hk : km < 128) (hv : vm < 2097152) :
    EtcdPb.eventRecMax km vm ≤ 2 * km + 2 * vm + 126 := by
  have h1 : varintSize km ≤ 0 + 1 :=
    varintSize_le_of_lt128 0 _ (by rw [show (128 : Nat) ^ (0 + 1) = 128 from rfl]; exact hk)
  have h2 : varintSize vm ≤ 2 + 1 :=
    varintSize_le_of_lt128 2 _ (by rw [show (128 : Nat) ^ (2 + 1) = 2097152 from rfl]; exact hv)
  have hs : EtcdPb.kvSizeMax km vm ≤ km + vm + 50 := by
    unfold EtcdPb.kvSizeMax; omega
  have hr : EtcdPb.kvRecMax km vm ≤ km + vm + 55 := by
    unfold EtcdPb.kvRecMax
    have := EtcdPb.msgLen_mono hs
    have := msgLen_le_of 3 (n := km + vm + 50)
      (by rw [show (128 : Nat) ^ (3 + 1) = 268435456 from rfl]; omega)
    omega
  unfold EtcdPb.eventRecMax
  have := EtcdPb.msgLen_mono (show 11 + 2 * EtcdPb.kvRecMax km vm ≤ 11 + 2 * (km + vm + 55) by omega)
  have := msgLen_le_of 3 (n := 11 + 2 * (km + vm + 55))
    (by rw [show (128 : Nat) ^ (3 + 1) = 268435456 from rfl]; omega)
  omega

/-- **dist, the kv/txnlin/partition workload** (step-5 draft §6.2; plan `grpc/s14w/WATCH-PLAN.md` F1): txnwork's
keys `k0 k1 k2`, values up to `MaxRequestBytes`, up to three writes per request. Its simple bound does not fit
(`watchReplyMax`: 9,437,568,214). -/
def distKvWatchWl : KVWl := ⟨[go!"k0", go!"k1", go!"k2"], maxRequestBytesW, 3⟩

theorem distKvWatchWl_keyMax : distKvWatchWl.keyMax = 2 := by decide

/-- **dist kv's watch replies fit the amortized bound** at the request budget `MaxRequestBytes` (exactly
3,150,830,806; at most 3,150,836,806 by the closed form). -/
theorem watchReplyMaxB_kv : watchReplyMaxB distKvWatchWl maxRequestBytesW < 2 ^ 32 := by
  have he := eventRecMax_le_lin distKvWatchWl.keyMax distKvWatchWl.valMax
    (by rw [distKvWatchWl_keyMax]; decide) (by decide)
  rw [distKvWatchWl_keyMax] at he
  have hw : max 1 distKvWatchWl.writesMax = 3 := rfl
  have hl : distKvWatchWl.keys.length = 3 := rfl
  have hv : distKvWatchWl.valMax = 1572864 := rfl
  unfold watchReplyMaxB mvcc.api.watchBatchMax
  rw [hw, hl, distKvWatchWl_keyMax, EtcdPb.watchRespFixedMax_eq]
  rw [hv] at he ⊢
  unfold maxRequestBytesW
  rw [show (2 : Nat) ^ 32 = 4294967296 from rfl]
  omega

/-! ## W5's per-response fact -/

/-- **Each received response's events are the notified log's, at no more than `watchBatchMax` revisions** (W5's
conjunct of `wsRecvOk`'s item 1, approved by coordinator-E, #81 7462907276): a hypothesis of `mvccOk_replyLe`
until W5 lands it in `wsRecvOk`, after which it is a theorem and goes. -/
def wsRecvBatchOk : Prop :=
  ∀ (σ : mvcc.api.MvccState) (S : mvcc.api.StreamState) (rs : List mvcc.api.WResp), mvcc.api.wsRecvOk σ S rs →
    ∀ x ∈ rs, List.Sublist x.evs (mvcc.logEvents σ.notifiedLog 0 σ.notifiedLog.length) ∧
      (mvcc.api.evRevs x.evs).length ≤ mvcc.api.watchBatchMax

/-- W5 landed the fact in `wsRecvOk`'s item 1: `wsRecvBatchOk` holds. -/
theorem wsRecvBatchOk_holds : wsRecvBatchOk :=
  fun _ _ _ h x hx => (h.1 x hx).2.2.2.2.2.2

/-! ## Pure lemmas -/

/-- Two prefix-comparable logs have the same state at a revision both hold. -/
theorem stateAt_cmp {l L : mvcc.Log} (h : l <+: L ∨ L <+: l) (r : Nat) (hl : r < l.length) (hL : r < L.length) :
    mvcc.stateAt l r = mvcc.stateAt L r := by
  unfold mvcc.stateAt
  rcases h with h | h
  · obtain ⟨t, rfl⟩ := h
    rw [List.take_append_of_le_length (by omega)]
  · obtain ⟨t, rfl⟩ := h
    rw [List.take_append_of_le_length (by omega)]

/-- A revision empty in a log is empty in any log prefix-comparable with it (at an index the first one holds). -/
theorem getD_cmp {l L : mvcc.Log} (h : l <+: L ∨ L <+: l) (r : Nat) (hl : r < l.length)
    (h0 : l.getD r [] = []) : L.getD r [] = [] := by
  rcases h with h | h
  · obtain ⟨t, rfl⟩ := h
    rw [List.getD_eq_getElem?_getD] at h0 ⊢
    rw [List.getElem?_append_left hl]; exact h0
  · obtain ⟨t, rfl⟩ := h
    rw [List.getD_eq_getElem?_getD] at h0 ⊢
    by_cases hL : r < L.length
    · rw [List.getElem?_append_left hL] at h0; exact h0
    · rw [List.getElem?_eq_none (by omega)]; rfl

/-- **An event of a log with a previous key-value read from a comparable log** (the send loop's `pkWritten`,
its log `L'` comparable with `L`, `L'`'s revision `1` empty): the previous key-value is a key-value of a state of
`L`, so within the workload when `L` is. -/
theorem pk_in {ks : List GoString} {vm : Nat} {L L' : mvcc.Log} (hin : mvcc.LogIn ks vm L)
    (hlen : L.length < 2 ^ 63) (hcmp : L' <+: L ∨ L <+: L') (ev0 : mvcc.EvM) (kv : EtcdKv)
    (hev : ev0 ∈ mvcc.logEvents L 0 L.length) (hpos : 0 < sint.Z ev0.kv.modRev)
    (h1 : 1 < L'.length) (h1e : L'.getD 1 [] = []) (hlt : sint.Z ev0.kv.modRev - 1 < L'.length)
    (hk : 2 ≤ sint.Z ev0.kv.modRev →
      mvcc.findKey ev0.kv.key (mvcc.stateAt L' (sint.nat ev0.kv.modRev - 1)) = some kv) :
    mvcc.KvIn ks vm kv := by
  obtain ⟨j, -, -, hev'⟩ := (mvcc.mem_logEvents L 0 L.length ev0).1 hev
  obtain ⟨hjL, hmod⟩ := mvcc.evsOfRevM_getD_rev L j ev0 hev'
  have hj : sint.Z ev0.kv.modRev = j := by rw [hmod]; word
  have hjn : sint.nat ev0.kv.modRev = j := by rw [hmod]; word
  have h2 : 2 ≤ j := by
    refine Classical.byContradiction fun hc => ?_
    have hj1 : j = 1 := by omega
    subst hj1
    have he : L.getD 1 [] = [] := getD_cmp hcmp 1 h1 h1e
    rw [he, mvcc.evsOfRevM_nil] at hev'
    cases hev'
  have hkv := hk (by omega)
  rw [hjn, stateAt_cmp hcmp (j - 1) (by omega) (by omega)] at hkv
  exact findKey_in _ (mvcc.stateAt_in hin (j - 1)) kv hkv

/-- A key-value read back from protobuf's content, within the workload, with no unknown fields: within its
bounds. -/
theorem kvIn_of_watchKvToM (w : KVWl) (k : EtcdPb.KvC) (h : mvcc.KvIn w.keys w.valMax (watchKvToM k))
    (hu : k.uf = []) : EtcdPb.kvIn w.keyMax w.valMax k :=
  ⟨w.length_le_keyMax h.1, h.2, hu⟩

end v3rpc

/-! ## The handler-level bound -/

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [mvcc_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

namespace v3rpc

/-- **The certified logs are within the workload** (persistent): every log the server's watch side certifies is
within `w`'s keys and values, and of at most `max 1 w.writesMax` changes per revision. -/
def histLbInW (W : SrvW GF) (w : KVWl) : IProp GF :=
  iprop(□ ∀ L, W.histLb L ={⊤}=∗ ⌜mvcc.LogIn w.keys w.valMax L ∧ mvcc.LogRevsLe (max 1 w.writesMax) L⌝)

instance histLbInW_persistent (W : SrvW GF) (w : KVWl) : Persistent (histLbInW W w) := by
  unfold histLbInW; infer_instance

/-- **A response of mvcc's stream the send loop sent is at most `watchReplyMax w`** (see the file header), as any
content that reads as it with no unknown fields and the old model's shape. `mvccOk` is given back. -/
theorem mvccOk_replyLe (hP : mvcc.api.persistent.law (GF := GF)) (hB : wsRecvBatchOk) (r : WRun GF) (wsl : Loc)
    (wsN' : Namespace) (j : Nat) (m : WatchRespM) (w : KVWl) :
    ⊢ srvWOk r.W wsl wsN' -∗ histLbInW r.W w -∗ mvccOk r j m ={⊤}=∗ mvccOk r j m ∗
      ⌜∀ c, watchRespToW c = watchRespWire m → watchRespNoUf c → watchRespShape c →
        EtcdPb.watchRespSize c ≤ watchReplyMax w⌝ := by
  have := srvWOk_persistent hP r.W wsl wsN'
  unfold histLbInW
  iintro #HW #Hin Hm
  ihave #HW0 := HW
  iunfold srvWOk at HW0
  icases HW0 with ⟨-, -, -, -, #Hpers, #Hcmp, -, #Hpure, -⟩
  iunfold mvccOk at Hm
  icases Hm with ⟨%n, %x, %pre, %Ls, %σ, %S, %Hp, #HL, #Hrcv, Hsnap, #Hevs⟩
  iunfold rcvSnap at Hsnap
  iunfold rcvSnapG at Hsnap
  icases Hsnap with ⟨%Hrok, Hh, Hc, #Hreg⟩
  ihave #Hh := Hpers $$ %σ.notifiedLog Hh
  ihave %Hσ := Hpure $$ %σ.notifiedLog Hh
  obtain ⟨hwf, hlen, -, -⟩ := Hσ
  imod Hin $$ %σ.notifiedLog Hh with %Hir
  obtain ⟨hin, hrevs⟩ := Hir
  have hx : x ∈ pre ++ [x] := List.mem_append_right _ (List.mem_singleton_self x)
  obtain ⟨hsub, hcnt⟩ := hB σ S (pre ++ [x]) Hrok.1 x hx
  have hpos := (Hrok.1.1 x hx).2.2.2.2.2.1
  -- the events' previous key-values, through `evsSentOk`
  ihave %Hpk : ⌜∀ (k : Nat) (ev0 ev : mvcc.EvM), x.evs[k]? = some ev0 → m.evs[k]? = some ev →
      ev.kv = ev0.kv ∧ ∀ kv, ev.prevKv = some kv → mvcc.KvIn w.keys w.valMax kv⌝ $$ []
  · iunfold evsSentOk at Hevs
    icases Hevs with ⟨-, #Hall⟩
    iapply pure_forall.2; iintro %k
    iapply pure_forall.2; iintro %ev0
    iapply pure_forall.2; iintro %ev
    iapply pure_forall.2; iintro %hk0
    iapply pure_forall.2; iintro %hk
    ihave Hw := Hall $$ %k %ev0 %ev %hk0 %hk
    iunfold pkWritten at Hw
    have hev0 : ev0 ∈ mvcc.logEvents σ.notifiedLog 0 σ.notifiedLog.length :=
      hsub.subset (List.mem_of_getElem? hk0)
    icases Hw with (%he | ⟨%kv, %L', %Hk, #HL', -⟩)
    · subst he
      ipureintro
      refine ⟨rfl, fun kv hkv => ?_⟩
      rw [mvcc.logEvents_prevKv _ _ _ ev hev0] at hkv
      cases hkv
    · obtain ⟨he, -, h1, h1e, hlt, hkk⟩ := Hk
      ihave %Hc := Hcmp $$ %L' %σ.notifiedLog HL' Hh
      ipureintro
      subst he
      refine ⟨rfl, fun kv' hkv => ?_⟩
      simp only [Option.some.injEq] at hkv
      subst hkv
      exact pk_in hin hlen Hc ev0 kv hev0 (hpos ev0 (List.mem_of_getElem? hk0)).1 h1 h1e hlt hkk
  ihave %Hlen : ⌜m.evs.length = x.evs.length⌝ $$ []
  · iunfold evsSentOk at Hevs
    icases Hevs with ⟨%h, -⟩
    ipureintro; exact h
  imodintro
  isplitl [Hc]
  · iunfold mvccOk
    iexists n, x, pre, Ls, σ, S
    isplitr
    · ipureintro; exact Hp
    iframe HL Hrcv Hevs
    iunfold rcvSnap
    iunfold rcvSnapG
    iframe Hh Hc Hreg
    ipureintro; exact Hrok
  ipureintro
  intro c hc hnu _hsh
  unfold watchRespNoUf at hnu
  obtain ⟨hu, hhd, hev⟩ := hnu
  have hm := Hp.1
  have hcr : c.cancelReason = [] := by
    have e1 := congrArg WatchRespM.cancelReason hc
    have e2 := congrArg WatchRespM.cancelReason hm
    simp only [watchRespToW, watchRespWire, mvccResp] at e1 e2
    rw [e1, e2]
  have hevs : c.events.map watchEvToM = m.evs := by
    have e1 := congrArg WatchRespM.evs hc
    simpa only [watchRespToW, watchRespWire] using e1
  -- the count
  have hcnt' : x.evs.length ≤ mvcc.api.watchBatchMax * max 1 w.writesMax :=
    mvcc.evs_length_le hlen hrevs 0 _ x.evs hsub hcnt
  have hclen : c.events.length = x.evs.length := by
    rw [← Hlen, ← hevs, List.length_map]
  -- each event within the workload
  have hin' : ∀ e ∈ c.events, EtcdPb.eventIn w.keyMax w.valMax e := by
    intro e he
    obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 he
    have hmi : m.evs[i]? = some (watchEvToM e) := by
      simp only [← hevs, List.getElem?_map, hi, Option.map_some]
    have hilt : i < x.evs.length := by
      have := (List.getElem?_eq_some_iff.1 hi).1
      omega
    obtain ⟨ev0, hx0⟩ : ∃ ev0, x.evs[i]? = some ev0 := ⟨x.evs[i], List.getElem?_eq_getElem hilt⟩
    obtain ⟨hkv, hpk⟩ := Hpk i ev0 (watchEvToM e) hx0 hmi
    have hev0 : ev0 ∈ mvcc.logEvents σ.notifiedLog 0 σ.notifiedLog.length :=
      hsub.subset (List.mem_of_getElem? hx0)
    have hk0 := mvcc.logEvents_in hin hwf 0 _ ev0 hev0
    obtain ⟨heu, hku, hpu⟩ := hev e he
    refine ⟨heu, fun k hk => ?_, fun k hk => ?_⟩
    · have : (watchEvToM e).kv = watchKvToM k := by simp [watchEvToM, hk]
      rw [this] at hkv
      rw [← hkv] at hk0
      exact kvIn_of_watchKvToM w k hk0 (hku k hk)
    · have : (watchEvToM e).prevKv = some (watchKvToM k) := by simp [watchEvToM, hk]
      exact kvIn_of_watchKvToM w k (hpk _ this) (hpu k hk)
  have hsz := EtcdPb.watchRespSize_le c hu hhd (by rw [hcr]; simp [EtcdPb.cancelReasonMax]) hin'
  rw [← hclen] at hcnt'
  have h3 := Nat.mul_le_mul_right (EtcdPb.eventRecMax w.keyMax w.valMax) hcnt'
  unfold watchReplyMax
  exact Nat.le_trans hsz (Nat.add_le_add_left h3 _)

end v3rpc

end lemmas

end EtcdGrove
end Perennial
