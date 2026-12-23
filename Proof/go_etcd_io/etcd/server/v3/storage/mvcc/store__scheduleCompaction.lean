/-
Proof of the spec of the same name (the mvcc store's compaction job, unit 5c).
The hypotheses are the callees' specs, in the order of `etc/link-lean-first-mvcc.txt`.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.store__scheduleCompaction
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.treeIndex__Keep
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.treeIndex__Compact
public import Perennial.Proof.time
public import Spec.encoding.binary.bigEndian__PutUint64
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.newKVHasher
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.BytesToRev
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.kvHasher__WriteKeyValue
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.UnsafeSetFinishedCompact
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.kvHasher__Hash
public import Spec.go_uber_org.zap.Int64
public import Spec.go_uber_org.zap.Duration
public import Spec.go_uber_org.zap.Int
public import Spec.go_uber_org.zap.Uint32
public import Spec.go_uber_org.zap.String
public import Spec.github_com.dustin.go_humanize.Bytes
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.RevToBytes
public import Spec.time.Time__Unix
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Errorf
public import Proof.ReceiptTactics
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.InvWatchStore
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.CompactionCoverage
public import Perennial.Proof.encoding.binary.Base

@[expose] public section

set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage.mvcc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-! Pure facts of the job's batches: the keys a batch reads below `u64Be (rev + 1)` are revision
keys with a main at most `rev`, and one not kept is one compaction may delete (`KeyDel`). -/

theorem mvcc.sc_not_lt_prefix : ∀ (p x : List w8), ¬ go.GoStringLt (p ++ x) p
  | [], x => by intro h; unfold go.GoStringLt at h; cases h
  | a :: p, x => by
    intro h
    unfold go.GoStringLt at h
    cases h with
    | cons h' => exact mvcc.sc_not_lt_prefix p x h'
    | rel hr => exact absurd hr (Int.lt_irrefl _)

theorem mvcc.sc_u64Be_lt_inv (a b : w64) (x : List w8)
    (h : go.GoStringLt (u64Be a ++ x) (u64Be b)) : uint.Z a < uint.Z b := by
  rcases Int.lt_trichotomy (uint.Z a) (uint.Z b) with hlt | heq | hlt
  · exact hlt
  · have hab : a = b := by word
    subst hab
    exact absurd h (mvcc.sc_not_lt_prefix _ _)
  · have h2 := mvcc.RevOrder.u64Be_lt b a hlt [] x
    rw [List.append_nil] at h2
    exact absurd h (go.goStringLt_asymm h2)

theorem mvcc.sc_entry {ilog : mvcc.Log} (hcs : ∀ cs ∈ ilog, cs.length < 2 ^ 63)
    (hlen : ilog.length < 2 ^ 63) {m' : mvcc.Bucket}
    (hsub : ∀ k v, m'.lookup k = some v → (mvcc.bucketMap ilog).lookup k = some v)
    (klo : GoString) (rev : w64) (hrev0 : 0 ≤ sint.Z rev) (hrev1 : sint.Z rev < 2 ^ 63 - 1) (n : Nat)
    {p : GoString × GoString}
    (hp : p ∈ (mvcc.bucketRange m' klo (u64Be (rev + W64 1))).take n) :
    ∃ (r : mvcc.Rev) (t : Bool), p.1 = mvcc.revBytes r t ∧ 0 ≤ sint.Z r.main ∧
      0 ≤ sint.Z r.sub ∧ sint.Z r.main ≤ sint.Z rev := by
  have hp' := List.mem_of_mem_take hp
  have hmem := (((mvcc.bucketRange_eq_iff m' klo _ _).1 rfl).2 p.1 p.2).1 (by simpa using hp')
  obtain ⟨hl, -, hlt⟩ := hmem
  obtain ⟨r, i, t, hr, hi, hk⟩ := mvcc.RevOrder.bucketMap_key ilog hcs (hsub _ _ hl)
  refine ⟨⟨W64 r, W64 i⟩, t, hk, ?_, ?_, ?_⟩
  · simp only; word
  · simp only; word
  · rw [hk] at hlt
    unfold mvcc.revBytes at hlt
    rw [List.append_assoc, List.append_assoc] at hlt
    have := mvcc.sc_u64Be_lt_inv _ _ _ hlt
    simp only
    word

theorem mvcc.sc_keyDel (log : mvcc.Log) (rev : w64) (A : GMap Revision Unit)
    (hA : mvcc.keepSetIs A log (sint.Z rev)) (hrl : sint.Z rev < log.length) (r : mvcc.Rev)
    (t : Bool) (key : GoString) (hk : key = mvcc.revBytes r t) (h0 : 0 ≤ sint.Z r.main)
    (h1 : sint.Z r.main ≤ sint.Z rev) (hnot : (A.lookup (mvcc.revVal r)).isSome = false) :
    mvcc.KeyDel log (sint.Z rev) key :=
  ⟨hrl, r, t, hk, h0, h1, fun hk' => by have := (hA r).2 hk'; rw [hnot] at this; cases this⟩

/-! Counting the keys the job deletes (item 8, 2026-10-17): distinct revision keys of the job's
log up to `rev` (`sc_space`), so no more than its changes, fewer than `2 ^ 62` (`CompactSmall`,
from the certificate's time receipts: `CompactSmall_of_cert`):
`keyCompactions` (an `int`) stays non-negative, as `dbCompactionKeysCounter.Add` needs. -/

/-- `k` is the bucket key of a change of `log` at a revision at most `c`. -/
def mvcc.sc_space (log : mvcc.Log) (c : Int) (k : GoString) : Prop :=
  ∃ (r i : Nat) (ch : mvcc.Change), (r : Int) ≤ c ∧ (log.getD r [])[i]? = some ch ∧
    k = mvcc.revBytes ⟨W64 r, W64 i⟩ ch.isDel

theorem mvcc.sc_sum_range (log : mvcc.Log) : ∀ n : Nat,
    ((List.range n).map fun r => (log.getD r []).length).sum = ((log.take n).map List.length).sum
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, mvcc.sc_sum_range log n,
      List.take_add_one, List.map_append, List.sum_append]
    congr 1
    cases h : log[n]? <;> simp [List.getD_eq_getElem?_getD, h]

theorem mvcc.sc_count (log : mvcc.Log) (c : Int) (D : List GoString) (hnd : D.Nodup)
    (hD : ∀ k ∈ D, mvcc.sc_space log c k) :
    D.length ≤ ((log.take (c.toNat + 1)).map List.length).sum := by
  let U : List GoString := (List.range (c.toNat + 1)).flatMap fun r =>
    (log.getD r []).zipIdx.map fun p => mvcc.revBytes ⟨W64 r, W64 p.2⟩ p.1.isDel
  have hsub : D ⊆ U := by
    intro k hk
    obtain ⟨r, i, ch, hr, hi, rfl⟩ := hD k hk
    simp only [U, List.mem_flatMap, List.mem_range, List.mem_map]
    exact ⟨r, by omega, (ch, i), List.mem_zipIdx_iff_getElem?.2 hi, rfl⟩
  have hlen : U.length = ((log.take (c.toNat + 1)).map List.length).sum := by
    simp only [U, List.length_flatMap, List.length_map, List.length_zipIdx]
    exact mvcc.sc_sum_range log _
  calc D.length ≤ U.length := (List.subperm_of_subset hnd hsub).length_le
    _ = _ := hlen

theorem mvcc.sc_mem_bucketOfRev {r : Nat} {before : List EtcdKv} {cs : List mvcc.Change}
    {p : GoString × GoString} (h : p ∈ mvcc.bucketOfRev r before cs) :
    ∃ (i : Nat) (ch : mvcc.Change), cs[i]? = some ch ∧ p.1 = mvcc.revBytes ⟨W64 r, W64 i⟩ ch.isDel := by
  unfold mvcc.bucketOfRev at h
  rw [List.mem_filterMap] at h
  obtain ⟨⟨c, i⟩, hi, hp⟩ := h
  rw [List.mem_zipIdx_iff_getElem?] at hi
  cases hk : mvcc.changeKv (W64 r) before cs i with
  | none => rw [hk] at hp; simp at hp
  | some kv =>
    rw [hk] at hp
    simp only [Option.map_some, Option.some.injEq] at hp
    exact ⟨i, c, hi, by rw [← hp]⟩

theorem mvcc.sc_bucketMap_key (log : mvcc.Log) {k v : GoString}
    (h : (mvcc.bucketMap log).lookup k = some v) :
    ∃ (r i : Nat) (ch : mvcc.Change), r < log.length ∧ (log.getD r [])[i]? = some ch ∧
      k = mvcc.revBytes ⟨W64 r, W64 i⟩ ch.isDel := by
  unfold mvcc.bucketMap at h
  rw [mvcc.lookup_foldl_insert] at h
  cases hf : (mvcc.bucketOf log).reverse.find? (fun p => decide (p.1 = k)) with
  | none =>
    rw [hf] at h
    have h0 : (GMap.empty : GMap GoString GoString) !! k = none := rfl
    rw [h0] at h; cases h
  | some p =>
    have hp := List.mem_reverse.1 (List.mem_of_find?_eq_some hf)
    have hk : p.1 = k := by simpa using List.find?_some hf
    unfold mvcc.bucketOf at hp
    rw [List.mem_flatten] at hp
    obtain ⟨l, hl, hp⟩ := hp
    rw [List.mem_map] at hl
    obtain ⟨⟨cs, r⟩, hz, rfl⟩ := hl
    rw [List.mem_zipIdx_iff_getElem?] at hz
    simp only at hz
    have hr : r < log.length := (List.getElem?_eq_some_iff.1 hz).1
    obtain ⟨i, ch, hi, hpi⟩ := mvcc.sc_mem_bucketOfRev hp
    refine ⟨r, i, ch, hr, ?_, by rw [← hk, hpi]⟩
    rw [List.getD_eq_getElem?_getD, hz]; exact hi

/-- A key a batch reads (`sc_entry`'s), of a revision at most `rev`, is in the job's space. -/
theorem mvcc.sc_mem (log ilog : mvcc.Log) (rev : w64) (hrev : sint.Z rev < log.length)
    (hilen : ilog.length < 2 ^ 63) (hpre : log <+: ilog ∨ ilog <+: log) {m' : mvcc.Bucket}
    (hsub : ∀ k v, m'.lookup k = some v → (mvcc.bucketMap ilog).lookup k = some v)
    {k v : GoString} (hkv : m'.lookup k = some v) (r : mvcc.Rev) (t : Bool)
    (hk : k = mvcc.revBytes r t) (hm : sint.Z r.main ≤ sint.Z rev) :
    mvcc.sc_space log (sint.Z rev) k := by
  obtain ⟨r', i, ch, hr', hi, hk'⟩ := mvcc.sc_bucketMap_key ilog (hsub _ _ hkv)
  rw [hk] at hk'
  obtain ⟨-, hrr⟩ := mvcc.revBytes_inj _ _ _ _ hk'
  have hmain : r.main = W64 r' := by rw [hrr]
  have hrz : (r' : Int) ≤ sint.Z rev := by
    rw [hmain] at hm
    have : sint.Z (W64 (r' : Int)) = r' := by word
    omega
  have hget : log.getD r' [] = ilog.getD r' [] := by
    have h1 : r' < log.length := by omega
    rcases hpre with ⟨t', rfl⟩ | ⟨t', rfl⟩
    · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h1]
    · simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hr']
  exact ⟨r', i, ch, hrz, by rw [hget]; exact hi, by rw [hk, ← hk']⟩

omit [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics clockExt] [ClockSemOk]
  [HasExt clockExt] go_gctx in
/-- Appends between two batches cannot change the key or the value of
an entry at or below the job's revision. -/
theorem mvcc.compactionReads_batch (log ilog : mvcc.Log) (rev : w64)
    (hb : mvcc.LogB log) (hi : mvcc.LogB ilog) (hr : sint.Z rev < log.length)
    (hp : log <+: ilog ∨ ilog <+: log) (L : List (GoString × GoString))
    (hm : ∀ p ∈ L, (mvcc.bucketMap ilog).lookup p.1 = some p.2)
    (hk : ∀ p ∈ L, ∃ (r : mvcc.Rev) (t : Bool), p.1 = mvcc.revBytes r t ∧
      0 ≤ sint.Z r.main ∧ 0 ≤ sint.Z r.sub ∧ sint.Z r.main ≤ sint.Z rev) :
    mvcc.compactionReads log (sint.Z rev) L := by
  intro p h
  have hmem := (mvcc.bucketMap_lookup_iff ilog hi.1 hi.2 p.1 p.2).mp (hm p h)
  rw [mvcc.bucketOf_logEnts, List.mem_map] at hmem
  obtain ⟨e, he, heq⟩ := hmem
  obtain ⟨r, t, hkey, _, _, hle⟩ := hk p h
  have hpair : e.pair = p := heq
  have hrev : e.rev = r := (mvcc.revBytes_inj e.rev r e.tomb t
    (calc mvcc.revBytes e.rev e.tomb = p.1 := congrArg Prod.fst hpair
          _ = _ := hkey)).2
  rw [← hrev] at hle
  refine ⟨e, ?_, hpair, hle⟩
  rcases hp with ⟨tail, rfl⟩ | ⟨tail, rfl⟩
  · obtain ⟨xs, hxs, hlate⟩ := mvcc.logEnts_append_later log tail hi
    rw [hxs, List.mem_append] at he
    exact he.resolve_right (fun h => by have := hlate e h; omega)
  · obtain ⟨xs, hxs, _⟩ := mvcc.logEnts_append_later ilog tail hb
    rw [hxs]
    exact List.mem_append_left _ he

set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
theorem mvcc.store.scheduleCompaction.wp_proof
    (h0 : mvcc.treeIndex.Compact.spec (GF := GF) (hG := hG))
    (h2 : binary.bigEndian.PutUint64.spec (GF := GF) (hG := hG))
    (h3 : mvcc.newKVHasher.spec (GF := GF) (hG := hG))
    (h4 : mvcc.BytesToRev.spec (GF := GF) (hG := hG))
    (h5 : mvcc.kvHasher.WriteKeyValue.spec (GF := GF) (hG := hG))
    (h6 : mvcc.UnsafeSetFinishedCompact.spec (GF := GF) (hG := hG))
    (h7 : mvcc.kvHasher.Hash.spec (GF := GF) (hG := hG))
    (h8 : zap.Int64.spec (GF := GF) (hG := hG))
    (h9 : zap.Duration.spec (GF := GF) (hG := hG))
    (h10 : zap.Int'.spec (GF := GF) (hG := hG))
    (h11 : zap.Uint32.spec (GF := GF) (hG := hG))
    (h12 : zap.String.spec (GF := GF) (hG := hG))
    (h13 : go_humanize.Bytes.spec (GF := GF) (hG := hG))
    (h14 : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (h15 : mvcc.RevToBytes.spec (GF := GF) (hG := hG))
    (h16 : time.Time.Unix.spec (GF := GF) (hG := hG))
    (h17 : mvcc.treeIndex.Keep.spec (GF := GF) (hG := hG)) :
    mvcc.store.scheduleCompaction.spec (GF := GF) (hG := hG) := by
  intro s γ rev prev q o cq cache hq hcache0
  have hcache := fun (hc : cache = true) => (hcache0 hc).1
  wp_start as ⟨#Hjob, Hfs, #Hstopch, Htok⟩
  ihave #Hbin : isPkgInit (PROP := IProp GF) pkg_id.encoding.binary $$ []
  · iPkgInit
  ihave #Hbinit := encoding.binary.isInit_access $$ Hbin
  icases Hbinit with ⟨-, #Hbe, -⟩
  imod machineClockLb_min with #Hmclk
  iunfold mvcc.compactJobPre at Hjob
  icases Hjob with ⟨#Hs, -, %Hcmp, #Hlb, #HsupM, #HcLb, #HregJ, #Hfloor, %log, #Hcert, #Hnevc, #Hprefix, %Hrev'⟩
  have Hrev : 0 ≤ sint.Z rev ∧ sint.Z rev < log.length := Hrev'
  ihave %Hsmall : ⌜mvcc.CompactSmall log (sint.Z rev)⌝ $$ []
  · iapply mvcc.CompactSmall_of_cert s γ log (sint.Z rev) $$ [Hs Hcert]
    iframe Hs Hcert
  ihave #Hs0 := Hs
  iunfold mvcc.isStore at Hs0
  iNamed Hs0
  ihave %Hlgnn := zapLoggerOk_ne_null _ $$ Hlgnn
  -- the compaction's objects, read through the job's leased share (M2, the storage side, item 17)
  icases mvcc.fieldShareAt_acc s γ q o $$ Hfs with ⟨Hflds, #Hph, Hfclose⟩
  iunfold mvcc.storeFields at Hflds
  iNamed Hflds
  obtain ⟨b, ti, ssched, sstop⟩ := o
  iunfold mvcc.physOk at Hph
  iNamed Hph
  try simp only
  -- (question 5's core stage) the store's compaction facts: the write right's invariant (the swap
  -- of the key for the compaction keys' write right), its registration, the write-back supply
  have hcmpM : mvcc.kbCmpM γ.kb := mvcc.storeCmp_cmpM γ Hcmp
  icases (mvcc.physCmp_on s γ hcmpM).1 $$ HmwP with ⟨#Hmwi, #Hrg⟩
  -- (M2, the storage side, Q1 (a)) the supply from the job's premise
  ihave #Hsup := (mvcc.kbWTSupplyM_on γ.kb hcmpM).1 $$ HsupM
  ihave #Hswk := mvcc.mwSwap_of_inv γ iprop(True) $$ Hmwi
  -- the store's contract with its compaction on (its tokens, lock resource, slots, write right)
  ihave #Hbk' := mvcc.isKeyBackendG_cmpOn _ s γ _ _ _ Hcmp $$ Hbk
  iunfold mvcc.isKeyBackendG at Hbk'
  icases Hbk' with ⟨%bi, %Hbi, -, -, #HBT, #HForce, #HSize, #HSizeU, -, #HCmp, -⟩
  icases HCmp $$ [] with ⟨#HLSR, #HUSR, -⟩
  · ipureintro; trivial
  subst Hbi
  ihave Hmi : (mvccInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hmi with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    ⟨%hIdx, #HIdxG, #HIdx⟩, ⟨%hPause, #HPauseG, #HPause⟩, ⟨%hTot, #HTotG, #HTot⟩,
    ⟨%cKeys, #HKeysG, #HKeys⟩, ⟨%gLast, #HLastG, #HLast⟩, -⟩
  ihave #Htime : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  iunfold mvcc.compactTok at Htok
  icases Htok with ⟨⟨%c', %hc', Htok⟩, Hjr, ⟨%jcv0, Hjc0, %Hjc0⟩, Hkey⟩
  -- the job's budgets (question 5's core stage): its reader's token, the safe-range slot
  icases (mvcc.compactJobResM_on γ.kb hcmpM).1 $$ Hjr with ⟨HRT, HSR⟩
  wp_auto_lc 2
  -- (defrag-proof, 2026-12-17) the job's slot of the index's lock, for the `Keep` calls below
  imod mvcc.idxJobSlot_take γ _ $$ Hjslot Hkey Hlc1 with ⟨HslotR, Hgv⟩
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply HLSR $$ [$HSR] as HSRh
  (try wp_auto)
  -- (defrag-proof, 2026-12-17; the fork's `3677461a6`) the hash's keep set, `hashByRev`'s at `(rev, prev)`,
  -- before the index is compacted: `Keep(rev)`, or `Keep(prev)` with `exactKeep` when it is empty, under
  -- the job's slot of the index's lock (`idxJobSlot`, its key in the token) and the compactor's token as
  -- the bound of the index's levels
  ihave Htok : mvcc.idxLevelUB false γ.idx 1 c' $$ [Htok]
  · iExactEq Htok; rfl
  ihave Hkn : mvcc.idxKnows γ.idx (.cert log) $$ []
  · rw [mvcc.idxKnows_cert]; iframe #
  wp_apply (h17 ti γ.idx (.cert log) rev false _ c') $$ [$HslotR $Htok $Hkn]
    as %hk0 ⟨HslotR, Hkn, Htok, %K0, Hhk, %hK0⟩
  · iframe #; ipureintro; intro h; cases h
  (try wp_auto)
  have hkrev : mvcc.keepOfIs K0 log rev := hK0 ⟨Int.le_trans hc' hq, Hrev⟩
  wp_apply (wp_map_len_lt hk0 K0 (DFrac.own 1)) $$ [$Hhk] as ⟨Hhk, %Hsz⟩
  wp_join iprop(∃ (hk : GoMap) (Kh : GMap Revision Unit) (eb : Bool), hashKeep_ptr ↦ hk ∗
      ownMap hk (DFrac.own 1) Kh ∗ exactKeep_ptr ↦ eb ∗
      ⌜cache = true → mvcc.hashKeepIs Kh eb (mvcc.hashKeep log (sint.Z prev) (sint.Z rev))
        (mvcc.hashFilt log (sint.Z prev) (sint.Z rev))⌝ ∗ mvcc.idxReader ti γ.idx ∗
      mvcc.idxKnows γ.idx (.cert log) ∗ mvcc.idxLevelUB false γ.idx 1 c' ∗
      prevCompactRev_ptr ↦ prev ∗ s_ptr ↦ s ∗
      (s.[store, go!"kvindex"] ↦{DFrac.own q}
        (interface.mkOk (go.GoType.PointerType treeIndex.ty) #ti : GoInterface) : IProp GF)) at next
    with [hashKeep exactKeep Hhk HslotR Hkn Htok prevCompactRev s Hfidx]
    as ⟨%hk, %Kh, %eb, hashKeep, Hhk, exactKeep, %Hfilter, HslotR, Hkn, Htok, prevCompactRev, s, Hfidx⟩
  · wp_if_destruct
    all_goals (try wp_auto)
    all_goals (try wp_if_destruct)
    all_goals (try wp_auto)
    all_goals (try wp_if_destruct)
    all_goals (try wp_auto)
    all_goals (try wp_join_done)
    all_goals (try (iexists hk0, K0, false; iframe; ipureintro; intro _
                    apply mvcc.hashKeepIs.primary hkrev
                    intro he
                    word))
    all_goals
      iclear Hhk
      wp_apply (h17 ti γ.idx (.cert log) prev false _ c') $$ [$HslotR $Htok $Hkn]
        as %hk2 ⟨HslotR, Hkn, Htok, %K2, Hhk, %hK2⟩
      all_goals (try (iframe #; ipureintro; intro h; cases h))
      (try wp_auto)
      (try wp_join_done)
      iexists hk2, K2, true
      iframe
      ipureintro
      intro hcacheable
      have he : K0.size = 0 := by word
      have hp : 0 < sint.Z prev := by word
      have hc := hcache hcacheable
      exact mvcc.hashKeepIs.fallback hkrev he hp (hK2 ⟨by omega, by omega, by
        change sint.Z prev < log.length
        omega⟩)
  -- the slot back, the compactor's token as such
  imod mvcc.idxJobSlot_give γ _ $$ Hjslot HslotR Hgv Hlc2 with Hkey
  iclear Hkn
  ihave Htok : mvcc.idxCompactor γ.idx c' $$ [Htok]
  · iExactEq Htok; rfl
  (try wp_auto)
  wp_apply (time.wp_Now _) $$ [$Hmclk] as %t0 -
  (try wp_auto)
  wp_apply h0 ti γ.idx rev log c' $$ [$Htok] as %keep ⟨Htok, %A, Hkeep, %HA⟩
  · iframe #; ipureintro; exact ⟨Int.le_trans hc' hq, Hrev.1, Hrev.2⟩
  (try wp_auto)
  iunfold histSpec at HIdx HPause HTot
  iunfold counterSpec at HKeys
  icases HKeys with ⟨-, -, #HKeysAdd⟩
  iunfold gaugeSetSpec at HLast
  wp_apply (time.wp_Since _) $$ [$Hmclk] as %d1 -
  (try wp_auto)
  wp_apply HIdx
  (try wp_auto)
  wp_apply (time.wp_Now _) $$ [$Hmclk] as %t1 -
  (try wp_auto)
  wp_apply wp_slice_make2 (V := w8) (W64 8) as %endS ⟨HendS, -⟩
  · ipureintro; decide
  (try wp_auto)
  wp_apply (wp_bePutUint64 h2 _ endS _ (rev + W64 1) (by simp)) $$ [$HendS] as HendS
  (try wp_auto)
  ihave #HcfgS := Hcfg
  iStructNamedSuffix HcfgS "C"
  (try wp_auto)
  wp_apply h3 as %hv0 ⟨Hok, %Hhv0⟩
  (try wp_auto)
  -- The exactKeep assignment leaves the digest empty. The same hasher
  -- and keep map are used in every batch, including the last short one.
  ihave Hok : mvcc.kvHasherAt ({ hv0 with exactKeep' := eb } : kvHasher) [] $$ [Hok]
  · iExactEq Hok; rfl
  generalize hinitHv : ({ hv0 with exactKeep' := eb } : kvHasher) = hv at ⊢
  have Hhv : hv.keep' = hk := by rw [← hinitHv]; exact Hhv0.2.2
  wp_apply wp_slice_make2 (V := w8) (W64 17) as %lastS ⟨HlastS, HlastC⟩
  · ipureintro; decide
  (try wp_auto)
  -- the schema's `Key` bucket
  ihave #Hsch : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  ihave Hsi : (go_etcd_io.etcd.server.v3.storage.schema.schemaInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hsch
  icases Hsi with ⟨-, -, -, ⟨%bK, #HKeyG, -⟩, -⟩
  ihave #Hc2 := Hcert
  iunfold mvcc.idxCert at Hc2
  icases Hc2 with ⟨-, %Hlwf, -⟩
  have Hparams : cache = true → mvcc.kvHashParams hv Kh (sint.Z prev) (sint.Z rev)
      (mvcc.hashKeep log (sint.Z prev) (sint.Z rev)) (mvcc.hashFilt log (sint.Z prev) (sint.Z rev)) := by
    intro hc
    rw [← hinitHv]
    exact mvcc.hashKeepIs.params (Hfilter hc) Hhv0.1 Hhv0.2.1 (L := log) ⟨Hlwf.2.1, Hlwf.2.2⟩
      (by rwa [← hcache hc]) Hrev.2
  have Hrz : sint.Z rev < 2 ^ 63 - 1 := by have := Hrev.2; have := Hlwf.2.1; omega
  irename «end» => endP
  -- A hash destined for the cache must start at the previous cut. On resume
  -- the queue can already be past prev, but the caller never caches this job.
  let initialCut := if cache then sint.Z prev else cq
  have hinit : initialCut = cq := by
    unfold initialCut
    split
    · exact (hcache ‹cache = true›).symm
    · rfl
  have hwf : mvcc.LogWf log :=
    ⟨Hlwf.1.1 (List.ne_nil_of_length_pos (by have := Hrev.1; have := Hrev.2; omega)), Hlwf.1.2⟩
  iunfold mvcc.jobCur at Hjc0
  icases Hjc0 with ⟨%saved0, Hjc0⟩
  -- the batches
  -- `D`: the keys deleted so far (item 8): distinct keys of the job's space, below the cursor
  ihave HI : iprop(∃ (lst : GoSlice) (bs : List w8) (kc : w64) (seen : List (GoString × GoString)) (D : List GoString),
      "last" ∷ last_ptr ↦ lst ∗ "HlastS" ∷ lst ↦* bs ∗ "HlastC" ∷ ownSliceCap w8 lst (DFrac.own 1) ∗
      "%Hbs" ∷ ⌜bs.length = 17⌝ ∗ "keyCompactions" ∷ keyCompactions_ptr ↦ kc ∗
      "h" ∷ (h_ptr ↦ hv ∗ mvcc.kvHasherAt hv (mvcc.kvHashBytes hv Kh seen)) ∗
      "%Hseen" ∷ ⌜mvcc.compactionReads log (sint.Z rev) seen⌝ ∗
      "%Horder" ∷ ⌜(seen.map Prod.fst).Pairwise go.GoStringLt ∧
        ∀ p ∈ seen, go.GoStringLt p.1 bs⌝ ∗
      "%HD" ∷ ⌜sint.Z kc = D.length ∧ D.Nodup ∧
        ∀ k ∈ D, mvcc.sc_space log (sint.Z rev) k ∧ go.GoStringLt k bs⌝ ∗
      -- (the snapshot image's tracking) the job's half of the cursor: the last job's before the
      -- first batch (`bs` the zeros), the job's own at `bs` after
      "Hjc" ∷ (∃ (jcv : Int × mvcc.Rev) (saved : List GoString), mvcc.jobCurAt γ jcv saved ∗
        ⌜jcv.1 ≤ sint.Z rev ∧ ((bs = List.replicate 17 (W8 0) ∧ jcv.1 ≤ initialCut) ∨
          (jcv.1 = sint.Z rev ∧ mvcc.snap.bsCur bs jcv.2 ∧
            ∀ d, γ.kb = some d → d.cm = true → cache = true →
              mvcc.scanPending log (sint.Z prev) (sint.Z rev) bs seen saved))⌝))
    $$ [last HlastS HlastC keyCompactions h Hok Hjc0]
  · iexists lastS, _, W64 0, [], []
    simp only [named]
    iframe
    ipureintro
    refine ⟨by simp, by simp [mvcc.compactionReads], by simp, by simp, Int.le_trans Hjc0 hq, Or.inl ⟨rfl, by rwa [hinit]⟩⟩
  wp_for HI
  (try wp_auto)
  wp_apply +noauto (time.wp_Now _) $$ [$Hmclk] as %tst -
  -- (question 5's core stage) a receipt for the session's write-back token
  wp_take_receipt as Hr1
  imod mvcc.kbWTSupply_take γ.kb $$ [$Hsup $Hr1] with Hwt1
  (try wp_auto)
  wp_apply HBT as %bt #Hbt
  (try wp_auto)
  iunfold mvcc.isBatchTxG at Hbt
  icases Hbt with ⟨%Locked, %LockedO, #HbtS, -⟩
  ihave #HbtS0 := HbtS
  iunfold mvcc.batchTxSpecG at HbtS0
  icases HbtS0 with ⟨-, -, -, -, -, #HLockOut, #HRng, -⟩
  wp_bind (App (Val #(methods bt.ty _ bt.v)) (Val #()))
  iapply HLockOut $$ [HRT Hwt1]
  · iframe HRT Hwt1; iframe #
  inext
  iintro ⟨Hlocked, HW, HP, HRT⟩
  -- (the snapshot image's (d)) the store registered (`updateCompactRev`'s, the job's premise): no
  -- snapshot's loan of the registration
  imod mvcc.storeW_open s γ ⊤ (by solve_ndisj) (mvcc.storeRegd s γ) (mvcc.storeRegd_regLent s γ)
    $$ Hrg HregJ HW with ⟨HW, #Hreg, -⟩
  -- (question 5's core stage, part (1)) a later credit for the last batch's swap of the key
  wp_auto_lc 1
  iunfold mvcc.writerRes at HW
  icases HW with ⟨%ilog, HW⟩
  iNamedSuffix HW "W"
  -- the writer's view's bucket `mW`, thin of `ilog`'s (M2's item 15)
  iunfold mvcc.bucketViewL at HbvW
  icases HbvW with ⟨%mW, HbvW, #HblW⟩
  ihave #HthW := mvcc.bucketLog_thin γ ilog mW $$ HblW
  ihave #HcW' := HcertW
  ihave %Hpre : ⌜log <+: ilog ∨ ilog <+: log⌝ $$ []
  · iapply mvcc.idxCert_prefix $$ [Hcert HcertW]
    iframe Hcert HcertW
  iunfold mvcc.idxCert at HcW'
  icases HcW' with ⟨-, %HilWf, -⟩
  have hbI : mvcc.LogB ilog := ⟨HilWf.2.1, HilWf.2.2⟩
  have hbL : mvcc.LogB log := ⟨Hlwf.2.1, Hlwf.2.2⟩
  have hLI : 0 < ilog.length := List.length_pos_iff.2 HneW
  -- (2026-11-04, probe M2) the key in the batch lock's resource swapped for the compaction keys'
  -- write right for the whole batch (lent to the range, whose reads it makes exact; the deletes;
  -- the last batch's `Meta` put); swapped back before `Unlock`
  iunfold mvcc.compactRes at HcresW
  icases HcresW with ⟨%sched, %fin, %nf, %mC, Hmeta, Hfin, %Hnf, Hmk, HbmC, HtrC⟩
  ihave %HmWC := mvcc.bucketView_agree γ _ _ mW mC $$ [HbvW HbmC]
  · iframe HbvW HbmC
  ihave Hmk := (mvcc.mwSlot_on γ hcmpM).1 $$ Hmk
  ihave #Hswk0 := Hswk
  iunfold mvcc.mwSwap at Hswk0
  imod Hswk0 $$ [Hmk Hlc1] with ⟨HMWf, Hback⟩
  · iframe Hmk Hlc1
  -- (the snapshot image's (a)) the values' halves from the tracked compaction: the right at the
  -- records' values; the rest, with the job's half of the cursor, the session's tracking at the
  -- job's revision and its cursor `pc` (`⟨0, 0⟩` at the first batch)
  icases (mvcc.cmpTrack_split γ hcmpM ilog mC ⟨fin, sched⟩).1 $$ HtrC with ⟨%X0, Hv0, Hrest⟩
  ihave HMW0 := (mvcc.kbMWv_split γ.kb γ.bucket (mvcc.recBytes fin, mvcc.recBytes sched) X0).2
    $$ [HMWf Hv0]
  · iframe HMWf Hv0
  icases Hjc with ⟨%jcv, %saved, Hjc, %Hjcv⟩
  obtain ⟨pc, cin, hpc, hin, hout, hphase, hopen⟩ : ∃ (pc : mvcc.Rev) (cin : Int),
      mvcc.snap.bsCur bs pc ∧ jcv.1 ≤ cin ∧ cin ≤ sint.Z rev ∧
      ((cin = initialCut ∧ bs = List.replicate 17 (W8 0)) ∨ (∀ d, γ.kb = some d → d.cm = true →
        cache = true → mvcc.scanPending log (sint.Z prev) (sint.Z rev) bs seen saved)) ∧
      (jcv.1 ≤ sint.Z rev ∧ (pc = ⟨W64 0, W64 0⟩ ∨ jcv = (sint.Z rev, pc))) := by
    rcases Hjcv with ⟨h1, ⟨h2, hcut⟩ | ⟨h3, h4, hpending⟩⟩
    · exact ⟨⟨W64 0, W64 0⟩, initialCut, Or.inl ⟨h2, rfl⟩, hcut,
        by rwa [hinit], Or.inl ⟨rfl, h2⟩, h1, Or.inl rfl⟩
    · exact ⟨jcv.2, sint.Z rev, h4, h1, Int.le_refl _, Or.inr hpending, h1, Or.inr (by rw [← h3])⟩
  icases mvcc.sess_open γ ilog hbI mC ⟨fin, sched⟩ X0 jcv (sint.Z rev) pc saved cin hLI hin hout hopen
    $$ [Hrest Hjc HcLb] with ⟨%HinputCut, Hsess⟩
  · iframe Hrest Hjc HcLb
  ispecialize HRng $$ []
  · ipureintro; trivial
  wp_bind (App (App (App (App (Val #(methods bt.ty _ bt.v)) (Val #bK)) (Val #lst)) (Val #endS)) (Val #_))
  iapply HRng $$ %(1 : Qp).half.half.half %mW %bK %lst %endS %bs %(u64Be (rev + W64 1))
    %scfg.CompactionBatchLimit' %(DFrac.own 1) %(DFrac.own 1) %(mvcc.recBytes fin, mvcc.recBytes sched)
    %X0 [] [Hlocked HbvW HlastS HendS HMW0]
  · ipureintro
    refine ⟨Hcfgl.1, Hcfgl.2, ?_⟩
    intro hn
    have := congrArg List.length hn
    simp [u64Be_length] at this
  · iframe; iframe #
  inext
  -- (the backend-compaction stage, R2-3) the session ends in the range's token `U`, at the budget
  -- `limit + 1`: a delete or the `Meta` put spends one, `Unlock` takes any
  iintro %ks %vs ⟨HbvW, HlastS, HendS, HMW0, %m', %Rd, %U, HU, #Hthin0, %Hex, #Hcap, #Hcap2, #Hpv,
    #HDelC, #HMetaC, #HUnlU⟩
  rw [HmWC] at Hex
  ihave #Hthin := mvcc.snapThin_trans (mvcc.bucketMap ilog) mW m' _ $$ [HthW Hthin0]
  · iframe HthW Hthin0
  ihave HbvW : mvcc.bucketViewL γ (1 : Qp).half.half.half ilog $$ [HbvW]
  · iunfold mvcc.bucketViewL; iexists mW; iframe HbvW; iexact HblW
  (try wp_auto)
  rename_i igo
  irename : (igo ↦ zero_val w64 : IProp GF) => Higo
  iunfold mvcc.snapThin at Hthin
  icases Hthin with ⟨%Hsub, -⟩
  (try simp only [List.foldl_nil] at Hsub)
  generalize hL : (mvcc.bucketRange m' bs (u64Be (rev + W64 1))).take
    (sint.Z scfg.CompactionBatchLimit').toNat = L
  have HLent : ∀ p ∈ L, ∃ (r : mvcc.Rev) (t : Bool), p.1 = mvcc.revBytes r t ∧ 0 ≤ sint.Z r.main ∧
      0 ≤ sint.Z r.sub ∧ sint.Z r.main ≤ sint.Z rev := by
    intro p hp
    rw [← hL] at hp
    exact mvcc.sc_entry HilWf.2.2 HilWf.2.1 Hsub bs rev Hrev.1 Hrz _ hp
  have HLsrt : (L.map Prod.fst).Pairwise go.GoStringLt := by
    rw [← hL]
    exact (((mvcc.bucketRange_eq_iff _ _ _ _).1 rfl).1).sublist
      (List.Sublist.map _ (List.take_sublist _ _))
  have HLmem : ∀ p ∈ L, m'.lookup p.1 = some p.2 ∧ go.GoStringLe bs p.1 := by
    intro p hp
    rw [← hL] at hp
    have := (((mvcc.bucketRange_eq_iff m' bs _ _).1 rfl).2 p.1 p.2).1
      (by simpa using List.mem_of_mem_take hp)
    exact ⟨this.1, this.2.1⟩
  have Hreads : mvcc.compactionReads log (sint.Z rev) (seen ++ L) := by
    have hnew := mvcc.compactionReads_batch log ilog rev hbL hbI Hrev.2 Hpre L
      (fun p hp => Hsub _ _ (HLmem p hp).1) HLent
    intro p hp
    exact (List.mem_append.mp hp).elim (Hseen p) (hnew p)
  have Hsorted := mvcc.compactionPairwiseAppend Horder.1 Horder.2 HLsrt (fun p hp => (HLmem p hp).2)
  have Hrange : ∀ d, γ.kb = some d → d.cm = true → cache = true →
      mvcc.scanRange log (sint.Z prev) (sint.Z rev) seen
        (mvcc.bucketRange m' bs (u64Be (rev + W64 1))) mC X0 := by
    intro d hd hcm hc
    obtain ⟨hc0, hri, hkeys, hcut⟩ := HinputCut d hd hcm
    apply mvcc.scanRange_open hbL hbI hwf Hpre (by rwa [← hcache hc]) Hrev.2 hri Hrz Hsub Hex hkeys
    rcases hphase with ⟨hcin, hbs⟩ | hp
    · have hprev : cin = sint.Z prev := by rw [hcin, hinit, hcache hc]
      rw [hprev] at hc0 hcut
      exact Or.inl ⟨hbs, hc0, hcut⟩
    exact Or.inr (hp d hd hcm hc)
  have Hlt_le : ∀ {a b c : GoString}, go.GoStringLt a b → go.GoStringLe b c → go.GoStringLt a c := by
    intro a b c h1 h2
    rcases h2 with rfl | h2
    · exact h1
    · exact go.goStringLt_trans h1 h2
  iunfold mvcc.pairVals at Hpv
  icases Hpv with ⟨%kss, %vss, #Hks, #Hvs, %Hlens, #Hel⟩
  ihave %Hvl := ownSlice_len _ _ _ $$ Hvs
  ihave %Hkl := ownSlice_len _ _ _ $$ Hks
  ihave IH : iprop(∃ (n k kc : w64) (rv : Revision) (D : List GoString),
      "i" ∷ i_ptr ↦ n ∗ "Higo" ∷ igo ↦ k ∗ "keyCompactions" ∷ keyCompactions_ptr ↦ kc ∗
      "h" ∷ (h_ptr ↦ hv ∗ mvcc.kvHasherAt hv (mvcc.kvHashBytes hv Kh (seen ++ L.take (sint.nat n)))) ∗ "rev" ∷ rev_ptr ↦ rv ∗
      "Hlocked" ∷ (∃ c : Nat, U c ∗ ⌜L.length + 1 ≤ c + sint.nat n⌝) ∗
      "HMW" ∷ (∃ (X : backend.VData) (pc' : mvcc.Rev),
        mvcc.kbMWv γ.kb γ.bucket (mvcc.recBytes fin, mvcc.recBytes sched) X ∗
        mvcc.sessTrk γ ilog mC ⟨fin, sched⟩ X (sint.Z rev, pc') ∗
        ⌜mvcc.scanDeletes L X0 X ∧
          ((sint.nat n = 0 ∧ pc' = pc) ∨
            (∃ (r0 : mvcc.Rev) (t0 : Bool), 0 < sint.nat n ∧
              (L[sint.nat n - 1]?).map Prod.fst = some (mvcc.revBytes r0 t0) ∧ mvcc.snap.RevOk r0 ∧
              pc' = mvcc.snap.revSucc r0 ∧ rv = mvcc.revVal r0))⌝) ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.nat n ≤ L.length⌝ ∗
      "%HD" ∷ ⌜sint.Z kc = D.length ∧ D.Nodup ∧ (∀ k ∈ D, mvcc.sc_space log (sint.Z rev) k) ∧
        (∀ k ∈ D, ∀ j (hj : j < L.length), sint.nat n ≤ j → go.GoStringLt k (L[j]).1) ∧
        (sint.Z n = 0 ∨ ∀ k ∈ D, go.GoStringLt k
          (mvcc.revBytes (mvcc.revOf ⟨rv.Main', rv.Sub' + W64 1⟩) false))⌝)
    $$ [i Higo keyCompactions h rev HU HMW0 Hsess]
  · iexists W64 0, _, _, _, D
    simp only [named]
    ihave h : iprop(h_ptr ↦ hv ∗ mvcc.kvHasherAt hv
        (mvcc.kvHashBytes hv Kh (seen ++ L.take (sint.nat (W64 0))))) $$ [h]
    · rw [show sint.nat (W64 0) = 0 by decide, List.take_zero, List.append_nil]
      iexact h
    ihave HU : iprop(∃ c : Nat, U c ∗ ⌜L.length + 1 ≤ c + sint.nat (W64 0)⌝) $$ [HU]
    · iexists _; iframe HU; ipureintro
      have : L.length ≤ (sint.Z scfg.CompactionBatchLimit').toNat := by
        rw [← hL]; exact List.length_take_le _ _
      have h0 : sint.nat (W64 0) = 0 := by decide
      rw [h0]; omega
    iframe
    ipureintro
    refine ⟨⟨⟨fun k h => h, fun _ _ => rfl⟩, Or.inl ⟨by decide, rfl⟩⟩, ⟨by decide, by simp⟩, HD.1, HD.2.1,
      fun k hk => (HD.2.2 k hk).1, ?_, Or.inl (by decide)⟩
    intro k hk j hj _
    exact Hlt_le (HD.2.2 k hk).2 (HLmem _ (List.getElem_mem hj)).2
  wp_for IH
  wp_if_destruct
  · have hlen1 : kss.length = L.length := by simpa using Hlens.1
    have hlen2 : vss.length = L.length := by simpa using Hlens.2
    have Hlt : sint.nat n < L.length := by rw [← hlen1, Hkl.1]; word
    have Hbnd2 : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z ks.len := ⟨Hn.1, Hif⟩
    simp only [Hbnd2, _root_.and_self, ↓reduceIte]
    obtain ⟨e, He⟩ : ∃ e, L[sint.nat n]? = some e := ⟨_, List.getElem?_eq_getElem Hlt⟩
    icases (BigSepL.bigSepL_lookup_acc He).1 $$ Hel with ⟨⟨%ksl, %vsl, %Hkv, #Hksl, #Hvsl⟩, -⟩
    obtain ⟨r, t, Hk, Hr0, Hs0, Hrm⟩ := HLent e (List.mem_of_getElem? He)
    wp_apply wp_load_slice_index ks (sint.Z n) kss DFrac.discard ksl Hn.1 $$ [$Hks] as -
    · ipureintro; exact Hkv.1
    (try wp_auto)
    simp only [Hbnd2, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index ks (sint.Z n) kss DFrac.discard ksl Hn.1 $$ [$Hks] as -
    · ipureintro; exact Hkv.1
    have Hkb : e.1 = mvcc.revBytes r false ++ (if t then [W8 116] else []) := by
      rw [Hk]; cases t <;> simp [mvcc.revBytes]
    -- (backend-cmp, 3.5; R2-3) the key slice read under the range's token
    icases Hlocked with ⟨%c, Hlocked, %Hc⟩
    ihave #Hcap' := Hcap $$ %c
    iunfold mvcc.rdCap at Hcap'
    icases Hcap' $$ %ksl %e.1 Hksl Hlocked with ⟨%dqk, Hkp, Hkback⟩
    wp_apply (h4 ksl r (if t then [W8 116] else []) dqk (by cases t <;> simp) Hr0 Hs0)
      $$ [Hkp] as Hkp
    · rw [← Hkb]; iexact Hkp
    ihave Hlocked := Hkback $$ [Hkp]
    · rw [Hkb]; iexact Hkp
    (try wp_auto)
    wp_apply (wp_map_lookup2 Revision.ty (go.GoType.StructType []) keep A (mvcc.revVal r) (DFrac.own 1))
      $$ [$Hkeep] as Hkeep
    (try wp_auto)
    obtain ⟨HnL, HeL⟩ := List.getElem?_eq_some_iff.1 He
    have Henotin : e.1 ∉ D := fun hm =>
      go.goStringLt_irrefl _ (by have := HD.2.2.2.1 e.1 hm (sint.nat n) HnL (Nat.le_refl _); rwa [HeL] at this)
    have Hesp : mvcc.sc_space log (sint.Z rev) e.1 :=
      mvcc.sc_mem log ilog rev Hrev.2 HilWf.2.1 Hpre Hsub (HLmem e (List.mem_of_getElem? He)).1 r t
        Hk Hrm
    -- (the snapshot image's tracking) the entry's step of the cut: no physical entry between the
    -- cursor and it (`job_gap`), the entry deleted or kept moves the cursor past it
    icases HMW with ⟨%X, %pc', HMW, Hsess, %Hcur⟩
    have hmB : (mvcc.bucketMap ilog).lookup (mvcc.revBytes r t) = some e.2 := by
      rw [← Hk]; exact Hsub _ _ (HLmem e (List.mem_of_getElem? He)).1
    have hgap : mvcc.snap.gapOk mC X pc' r :=
      mvcc.snap.job_gap Hex Hcur.1.1 hL HnL (by rw [HeL]; exact Hk) ⟨Hr0, Hs0⟩
        (by rcases Hcur.2 with ⟨h0, rfl⟩ | ⟨r0, t0, h0, hk0, hr0, hpc', -⟩
            · exact Or.inl ⟨h0, hpc⟩
            · exact Or.inr ⟨r0, t0, h0, hk0, hr0, hpc'⟩)
    have hconv : ∀ _ : mvcc.snap.cmpOk ilog mC X ⟨fin, sched⟩ (sint.Z rev, pc'), ∀ k,
        mvcc.KeyDel log (sint.Z rev) k ↔ mvcc.KeyDel ilog (sint.Z rev) k := fun h k =>
      mvcc.snap.KeyDel_conv Hpre hbL hbI (by omega) Hrev.2 (mvcc.snap.cmpOk_jc_lt h hLI).2 k
    wp_join iprop(∃ (kc' : w64) (D' : List GoString), keyCompactions_ptr ↦ kc' ∗
        (∃ c' : Nat, U c' ∗ ⌜L.length + 1 ≤ c' + (sint.nat n + 1)⌝) ∗
        (∃ X' : backend.VData, mvcc.kbMWv γ.kb γ.bucket (mvcc.recBytes fin, mvcc.recBytes sched) X' ∗
          mvcc.sessTrk γ ilog mC ⟨fin, sched⟩ X' (sint.Z rev, mvcc.snap.revSucc r) ∗
          ⌜mvcc.scanDeletes L X0 X'⌝) ∗
        keys_ptr ↦ ks ∗ igo ↦ n ∗ tx_ptr ↦ GoInterface.ok bt ∗
        -- (#92 landing 2a) the job's read-locked safe-range slot, with its share of the delete right,
        -- which the delete borrows
        mvcc.kbSRh γ.kb ∗
        ⌜sint.Z kc' = D'.length ∧ D'.Nodup ∧ (∀ k ∈ D', mvcc.sc_space log (sint.Z rev) k) ∧
          ∀ k ∈ D', k = e.1 ∨ k ∈ D⌝)
      with [keyCompactions Hlocked HMW Hsess keys Higo tx HSRh]
      as ⟨%kc', %D', keyCompactions, Hlocked, HMW, keys, Higo, tx, HSRh, %HD'⟩
    · iexists kc, D
      ihave Hlocked : iprop(∃ cc : Nat, U cc ∗ ⌜L.length + 1 ≤ cc + (sint.nat n + 1)⌝) $$ [Hlocked]
      · iexists c; iframe Hlocked; ipureintro; omega
      -- the entry kept: compaction at `rev` keeps it, so it is not deletable
      ihave Hsess := mvcc.sess_mono γ ilog mC ⟨fin, sched⟩ X X (sint.Z rev, pc')
        (sint.Z rev, mvcc.snap.revSucc r)
        (fun h => mvcc.snap.cmpOk_step hbI HilWf.1 h hgap hmB (Or.inr ⟨fun hd =>
          mvcc.snap.not_KeyDel_of_keep t ((HA r).1 Hif) ((hconv h _).2 hd), rfl⟩)) $$ Hsess
      iframe
      ipureintro
      exact ⟨Hcur.1, HD.1, HD.2.1, HD.2.2.1, fun k hk => Or.inr hk⟩
    · (try wp_auto)
      simp only [Hbnd2, _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index ks (sint.Z n) kss DFrac.discard ksl Hn.1 $$ [$Hks] as -
      · ipureintro; exact Hkv.1
      have hnk : (A.lookup (mvcc.revVal r)).isSome = false := by
        revert Hif; cases (A !! mvcc.revVal r).isSome <;> simp
      have hdelL : mvcc.KeyDel log (sint.Z rev) e.1 :=
        mvcc.sc_keyDel log rev A HA Hrev.2 r t e.1 Hk Hr0 Hrm hnk
      ihave #Hdk : mvcc.delKey γ e.1 $$ []
      · iunfold mvcc.delKey
        iexists (sint.Z rev), log
        iframe Hlb Hcert
        ipureintro
        exact ⟨by omega, hdelL⟩
      (try wp_auto)
      wp_bind (App (App (Val #(methods bt.ty _ bt.v)) (Val #bK)) (Val #ksl))
      -- (Draft round 2) the key slice `keys[i]` passed lent, as the range returned it; (R2-3) one
      -- of the range's budget spent (`c ≥ 2`: a key left to read, and the `Meta` put's)
      obtain ⟨c'', rfl⟩ : ∃ c'', c = c'' + 1 := ⟨c - 1, by omega⟩
      iapply HDelC $$ %ksl %e.1 %c'' %(mvcc.recBytes fin, mvcc.recBytes sched) %X [Hlocked HMW HSRh]
      · iframe Hlocked HMW HSRh; iframe #
        ipureintro; rw [(HLmem e (List.mem_of_getElem? He)).1]; rfl
      inext
      iintro ⟨Hlocked, HSRh, %X', HMW, %HdX⟩
      -- the entry deleted, the backend recording it (`dlStep`): `cutAt_del`
      rw [Hk] at HdX hdelL
      ihave Hsess := mvcc.sess_mono γ ilog mC ⟨fin, sched⟩ X X' (sint.Z rev, pc')
        (sint.Z rev, mvcc.snap.revSucc r)
        (fun h => mvcc.snap.cmpOk_step hbI HilWf.1 h hgap hmB
          (Or.inl ⟨(hconv h _).1 hdelL, HdX⟩)) $$ Hsess
      have HX0' : mvcc.scanDeletes L X0 X' := by
        apply mvcc.scanDeletes.step Hcur.1 (List.mem_of_getElem? He)
        rw [Hk]; exact HdX
      ihave HMW : iprop(∃ X' : backend.VData,
          mvcc.kbMWv γ.kb γ.bucket (mvcc.recBytes fin, mvcc.recBytes sched) X' ∗
          mvcc.sessTrk γ ilog mC ⟨fin, sched⟩ X' (sint.Z rev, mvcc.snap.revSucc r) ∗
          ⌜mvcc.scanDeletes L X0 X'⌝)
        $$ [HMW Hsess]
      · iexists X'; iframe HMW Hsess; ipureintro; exact HX0'
      (try wp_auto)
      wp_join_done
      -- the key deleted: one more in `D`, still fewer than the job's changes
      have Hnd' : (e.1 :: D).Nodup := List.nodup_cons.2 ⟨Henotin, HD.2.1⟩
      have Hsp' : ∀ k ∈ e.1 :: D, mvcc.sc_space log (sint.Z rev) k := by
        intro k hk
        rcases List.mem_cons.1 hk with rfl | hk
        · exact Hesp
        · exact HD.2.2.1 k hk
      have Hcnt := mvcc.sc_count log (sint.Z rev) _ Hnd' Hsp'
      have Hsm : ((log.take ((sint.Z rev).toNat + 1)).map List.length).sum < 2 ^ 62 := Hsmall
      rw [List.length_cons] at Hcnt
      have HDk := HD.1
      iexists kc + W64 1, e.1 :: D
      ihave Hlocked : iprop(∃ cc : Nat, U cc ∗ ⌜L.length + 1 ≤ cc + (sint.nat n + 1)⌝) $$ [Hlocked]
      · iexists c''; iframe Hlocked; ipureintro; omega
      iframe
      ipureintro
      refine ⟨?_, Hnd', Hsp', fun k hk => ?_⟩
      · rw [List.length_cons]; word
      · rcases List.mem_cons.1 hk with rfl | hk
        · exact Or.inl rfl
        · exact Or.inr hk
    (try wp_auto)
    simp only [Hbnd2, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index ks (sint.Z n) kss DFrac.discard ksl Hn.1 $$ [$Hks] as -
    · ipureintro; exact Hkv.1
    (try wp_auto)
    have Hbnd3 : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z vs.len := by
      refine ⟨Hn.1, ?_⟩; have := Hvl.1; rw [hlen2] at this; word
    simp only [Hbnd3, _root_.and_self, ↓reduceIte]
    wp_apply wp_load_slice_index vs (sint.Z n) vss DFrac.discard vsl Hn.1 $$ [$Hvs] as -
    · ipureintro; exact Hkv.2
    (try wp_auto)
    icases h with ⟨h, Hok⟩
    -- (backend-cmp, 3.5; R2-3) the key and its value read together under the range's token
    icases Hlocked with ⟨%c', Hlocked, %Hc'⟩
    ihave #Hcap2' := Hcap2 $$ %c'
    iunfold mvcc.rdCap2 at Hcap2'
    icases Hcap2' $$ %ksl %vsl %e.1 %e.2 Hksl Hvsl Hlocked with ⟨%dqk, %dqv, Hkp, Hvp, Hkvback⟩
    wp_apply (h5 h_ptr hv hk (DFrac.own 1) Kh ksl vsl e.1 e.2 dqk dqv (mvcc.kvHashBytes hv Kh (seen ++ L.take (sint.nat n))))
      $$ [$h $Hok $Hhk $Hkp $Hvp] as ⟨h, Hok, Hhk, Hkp, Hvp⟩
    · iframe #
      ipureintro
      exact ⟨⟨r, _, Hkb, by cases t <;> simp, Hr0, Hs0⟩, Hhv⟩
    ihave Hlocked := Hkvback $$ Hkp Hvp
    (try wp_auto)
    wp_for_post
    have Hn1 : sint.nat (n + W64 1) = sint.nat n + 1 := by word
    ihave Hok : mvcc.kvHasherAt hv (mvcc.kvHashBytes hv Kh (seen ++ L.take (sint.nat (n + W64 1)))) $$ [Hok]
    · have hbytes : mvcc.kvHashBytes hv Kh (seen ++ L.take (sint.nat n + 1)) =
          mvcc.kvHashBytes hv Kh (seen ++ L.take (sint.nat n)) ++ mvcc.kvHashOut hv Kh e.1 e.2 := by
        rw [mvcc.kvHashBytes_append, mvcc.kvHashBytes_take_succ He, ← List.append_assoc,
          ← mvcc.kvHashBytes_append]
      rw [Hn1, hbytes]
      iexact Hok
    -- (the snapshot image's tracking) the cursor past the entry
    icases HMW with ⟨%X', HMW, Hsess, %HX'⟩
    have hrok := mvcc.snap.bucketMap_revOk hbI hmB
    ihave HMW : iprop(∃ (X : backend.VData) (pc'' : mvcc.Rev),
        mvcc.kbMWv γ.kb γ.bucket (mvcc.recBytes fin, mvcc.recBytes sched) X ∗
        mvcc.sessTrk γ ilog mC ⟨fin, sched⟩ X (sint.Z rev, pc'') ∗
        ⌜mvcc.scanDeletes L X0 X ∧
          ((sint.nat (n + W64 1) = 0 ∧ pc'' = pc) ∨
            (∃ (r0 : mvcc.Rev) (t0 : Bool), 0 < sint.nat (n + W64 1) ∧
              (L[sint.nat (n + W64 1) - 1]?).map Prod.fst = some (mvcc.revBytes r0 t0) ∧
              mvcc.snap.RevOk r0 ∧ pc'' = mvcc.snap.revSucc r0 ∧ mvcc.revVal r = mvcc.revVal r0))⌝)
      $$ [HMW Hsess]
    · iexists X', mvcc.snap.revSucc r
      iframe HMW Hsess
      ipureintro
      refine ⟨HX', Or.inr ⟨r, t, by omega, ?_, hrok, rfl, rfl⟩⟩
      rw [Hn1, Nat.add_sub_cancel, He]
      simp [Hk]
    iframe
    ihave Hlocked : iprop(∃ cc : Nat, U cc ∗ ⌜L.length + 1 ≤ cc + sint.nat (n + W64 1)⌝) $$ [Hlocked]
    · iexists c'; iframe Hlocked; ipureintro; rw [Hn1]; exact Hc'
    iexists n + W64 1, n, kc', mvcc.revVal r, D'
    simp only [named]
    iframe
    ipureintro
    have Hsrt := List.pairwise_iff_getElem.1 HLsrt
    have Hnext : ∀ j (hj : j < L.length), sint.nat n < j → go.GoStringLt e.1 (L[j]).1 := by
      intro j hj hnj
      have := Hsrt (sint.nat n) j (by simpa using HnL) (by simpa using hj) hnj
      simpa [HeL] using this
    have Hsucc : go.GoStringLt e.1
        (mvcc.revBytes (mvcc.revOf ⟨(mvcc.revVal r).Main', (mvcc.revVal r).Sub' + W64 1⟩) false) := by
      rw [Hk]
      apply mvcc.RevOrder.revBytes_lt
      right
      simp only [mvcc.revOf, mvcc.revVal]
      refine ⟨?_, ?_⟩ <;> first | trivial | rfl | word
    refine ⟨⟨by word, by word⟩, HD'.1, HD'.2.1, HD'.2.2.1, ?_, Or.inr ?_⟩
    · intro k hk j hj hnj
      rcases HD'.2.2.2 k hk with rfl | hk
      · exact Hnext j hj (by omega)
      · exact HD.2.2.2.1 k hk j hj (by omega)
    · intro k hk
      rcases HD'.2.2.2 k hk with rfl | hk
      · exact Hsucc
      · exact go.goStringLt_trans
          (by have := HD.2.2.2.1 k hk (sint.nat n) HnL (Nat.le_refl _); rwa [HeL] at this) Hsucc
  -- (R2-3) the range's token at the loop's end: one left at least, for the `Meta` put
  icases Hlocked with ⟨%c, HU, %Hc⟩
  have HnL' : sint.nat n ≤ L.length := Hn.2
  have hnend : L.length ≤ sint.nat n := by
    have hlen : kss.length = L.length := by simpa using Hlens.1
    rw [← hlen, Hkl.1]
    word
  ihave h : iprop(h_ptr ↦ hv ∗ mvcc.kvHasherAt hv (mvcc.kvHashBytes hv Kh (seen ++ L))) $$ [h]
  · iExactEq h; rw [List.take_of_length_le hnend]
  have hnfull : sint.nat n = L.length := Nat.le_antisymm HnL' hnend
  have hlen : kss.length = L.length := by simpa using Hlens.1
  obtain ⟨c0, rfl⟩ : ∃ c0, c = c0 + 1 := ⟨c - 1, by omega⟩
  -- the batch read: short (the last), or full
  wp_if_destruct
  · -- the last batch: `finishedCompactRev = rev`, the compaction finished
    (try wp_auto)
    have Hshort : L.length < (sint.Z scfg.CompactionBatchLimit').toNat := by
      rw [← hlen, Hkl.1]
      word
    -- (question 5's core stage, part (1)) the key in the batch lock's resource, swapped for the
    -- compaction keys' write right for the `Meta` put, and back
    wp_bind (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.mvcc.UnsafeSetFinishedCompact))
      (Val #(GoInterface.ok bt))) (Val #rev))
    icases HMW with ⟨%X, %pc', HMW, Hsess, %Hcur⟩
    iapply (h6 bt iprop(U (c0 + 1) ∗
        mvcc.kbMWv γ.kb γ.bucket (mvcc.recBytes fin, mvcc.recBytes sched) X)
      (fun k v => iprop(U c0 ∗ mvcc.kbMWv γ.kb γ.bucket
        (mvcc.fkPutV (mvcc.recBytes fin, mvcc.recBytes sched) k v) X)) rev Hrev.1) $$ [HU HMW]
    · iframe HU HMW; iframe #
      iapply HMetaC
    inext
    iintro ⟨HU, HMW⟩
    have hfin : mvcc.fkPutV (mvcc.recBytes fin, mvcc.recBytes sched) mvcc.finKeyBytes
        (mvcc.revBytes ⟨rev, W64 0⟩ false) = (mvcc.recBytes (some rev), mvcc.recBytes sched) := by
      unfold mvcc.fkPutV; simp only [↓reduceIte]; rfl
    rw [hfin]
    icases (mvcc.kbMWv_split γ.kb γ.bucket _ X).1 $$ HMW with ⟨HMWf, Hv⟩
    imod Hback $$ HMWf with ⟨Hmk, -⟩
    ihave Hmk := (mvcc.mwSlot_on γ hcmpM).2 $$ Hmk
    -- (the snapshot image's (a)) the tracked compaction at the finished record and the deletes
    -- (`cmpOk_fin`), the cursor's halves the lock's and the job's
    ihave Hsess := mvcc.sess_fin γ ilog hbI hLI mC fin sched X (sint.Z rev) pc' rev (by word)
      $$ [Hsess HcLb]
    · iframe Hsess HcLb
    imod mvcc.sess_close γ ilog mC ⟨some rev, sched⟩ X (sint.Z rev, pc') hbI $$ Hsess with ⟨Hrest, %saved', Hjc, %Hsaved⟩
    ihave HtrC := (mvcc.cmpTrack_split γ hcmpM ilog mC ⟨some rev, sched⟩).2 $$ [Hrest Hv]
    · iexists X; iframe Hrest Hv
    (try wp_auto)
    iunfold mvcc.metaCompact at Hmeta
    imod ghostVar_update (sched, some rev) γ.cmeta _ $$ Hmeta with Hmeta
    imod mono_nat_own_update (max nf (mvcc.crevN (sint.Z rev))) (Nat.le_max_left _ _) $$ Hfin
      with ⟨Hfin, #Hflb⟩
    ihave #Hdone : mvcc.compactedAt γ (sint.Z rev) $$ []
    · iunfold mvcc.compactedAt
      iapply monoNatLbOwn_le _ (Nat.le_max_right _ _) $$ Hflb
    wp_bind (App (Val #(methods bt.ty _ bt.v)) (Val #()))
    iapply HUnlU $$ %c0 [HU HwkW HwvW HbvW Hmeta Hfin Hmk HbmC HtrC HP HpinW]
    · iframe HU HP
      iapply mvcc.storeW_put s γ
      iframe Hreg
      iunfold mvcc.writerRes
      iexists ilog
      simp only [named]
      iframe
      iframe #
      isplitr
      · ipureintro; exact HneW
      isplitr
      · ipureintro; exact HshW
      iunfold mvcc.compactRes
      iexists sched, some rev, _, mC
      iunfold mvcc.metaCompact
      iframe
      ipureintro
      exact Nat.le_max_right _ _
    inext
    iintro -
    (try wp_auto)
    wp_apply (time.wp_Since _) $$ [$Hmclk] as %d2 -
    (try wp_auto)
    wp_apply HPause
    (try wp_auto)
    icases h with ⟨h, Hok⟩
    wp_apply h7 h_ptr hv (mvcc.kvHashBytes hv Kh (seen ++ L)) $$ [$h $Hok] as %hash ⟨h, Hok, %Hhash⟩
    (try wp_auto)
    wp_apply HSize as %sz -
    wp_apply HSizeU as %szu -
    (try wp_auto)
    wp_apply h8 as %f0 -
    (try wp_auto)
    wp_apply (time.wp_Since _) $$ [$Hmclk] as %d3 -
    (try wp_auto)
    wp_apply h9 as %f1 -
    (try wp_auto)
    wp_apply h10 as %f2 -
    (try wp_auto)
    wp_apply h11 as %f3 -
    (try wp_auto)
    wp_apply h8 as %f4 -
    (try wp_auto)
    wp_apply h13 as %str5 -
    (try wp_auto)
    wp_apply h12 as %f5 -
    (try wp_auto)
    wp_apply h8 as %f6 -
    (try wp_auto)
    wp_apply h13 as %str7 -
    (try wp_auto)
    wp_apply h12 as %f7 -
    (try wp_auto)
    wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field) [f0, f1, f2, f3, f4, f5, f6, f7]
    isplitr
    · ipureintro; rfl
    iintro %fsl ⟨-, -⟩
    (try wp_auto)
    wp_apply h14 lg _ _ $$ []
    · iexact Hlgnn
    (try wp_auto)
    wp_for_post
    wp_apply (time.wp_Now _) $$ [$Hmclk] as %tn -
    (try wp_auto)
    wp_apply h16 as %un -
    (try wp_auto)
    wp_apply HLast
    (try wp_auto)
    have hkc0 : 0 ≤ sint.Z kc := by have := HD.1; omega
    ihave #HKA := HKeysAdd $$ %kc %hkc0
    wp_apply HKA
    (try wp_auto)
    wp_apply (time.wp_Since _) $$ [$Hmclk] as %d4 -
    (try wp_auto)
    wp_apply HTot
    (try wp_auto)
    wp_apply HUSR $$ [$HSRh] as HSR
    (try wp_auto)
    iapply HΦ
    iframe Htok Hkey
    isplitl [Hfclose Hfb Hfidx Hfsch Hfstop]
    · iapply Hfclose; iunfold mvcc.storeFields; simp only [named]; iframe
    isplitl [HRT HSR]
    · iapply (mvcc.compactJobResM_on γ.kb hcmpM).2; iframe HRT HSR
    isplitl [Hjc]
    · iexists (sint.Z rev, pc'); iunfold mvcc.jobCur; iframe Hjc; ipureintro; exact Int.le_refl _
    ileft
    iframe Hdone
    isplitr
    · ipureintro; rfl
    have hc : hv.compactRevision' = prev := by rw [← hinitHv]; exact Hhv0.1
    have hr : hv.revision' = rev := by rw [← hinitHv]; exact Hhv0.2.1
    have hcanonical : ∀ d, γ.kb = some d → d.cm = true → cache = true →
        -1 ≤ sint.Z prev ∧ sint.Z prev < sint.Z rev ∧
        hash.Hash' = mvcc.hashOfLog log (sint.Z prev) (sint.Z rev) := by
      intro d hd hcm hstore
      have hfull := Hrange d hd hcm hstore
      exact ⟨hfull.1, by rw [← hcache hstore]; exact (hcache0 hstore).2, Hhash.1.trans
        (mvcc.compactionReads_hash Hreads Hsorted (hfull.short hL Hshort) hbL (Hparams hstore))⟩
    isplitr
    · iunfold mvcc.compactionDigest
      iexists log
      iframe Hcert
      ipureintro
      exact ⟨Hhash.2.1.trans hc, Hhash.2.2.trans hr, Hrev.2, hcanonical, seen ++ L, hv, Kh,
        Hreads, hc, hr, Hparams, Hhash.1⟩
    by_cases hpub : cache = true ∧ γ.kb.isSome = true
    · rw [ite_eq_left hpub]
      obtain ⟨d, hd⟩ := Option.isSome_iff_exists.mp hpub.2
      have hcm : d.cm = true := by
        unfold mvcc.kbCmpM at hcmpM
        rwa [hd] at hcmpM
      iunfold mvcc.api.storedHash
      iexists log
      rw [Hhash.2.2.trans hr, Hhash.2.1.trans hc]
      iframe Hfloor
      isplitr
      · iExactEq Hprefix
        rw [mvcc.jobNotified, ite_eq_left (hcache0 hpub.1).2]
      ipureintro
      obtain ⟨hl, hlt, heq⟩ := hcanonical d hd hcm hpub.1
      exact ⟨hbL, hl, hlt, Hrev.2, heq⟩
    · rw [ite_eq_right hpub]; itrivial
  -- a full batch: committed, then the next one after the sleep, unless the store stops
  icases HMW with ⟨%X, %pc', HMW, Hsess, %Hcur⟩
  icases (mvcc.kbMWv_split γ.kb γ.bucket _ X).1 $$ HMW with ⟨HMWf, Hv⟩
  imod Hback $$ HMWf with ⟨Hmk, -⟩
  ihave Hmk := (mvcc.mwSlot_on γ hcmpM).2 $$ Hmk
  -- (the snapshot image's (a)) the tracked compaction at the batch's deletes, the cursor's halves
  -- the lock's and the job's
  imod mvcc.sess_close γ ilog mC ⟨fin, sched⟩ X (sint.Z rev, pc') hbI $$ Hsess with ⟨Hrest, %saved', Hjc, %Hsaved⟩
  ihave HtrC := (mvcc.cmpTrack_split γ hcmpM ilog mC ⟨fin, sched⟩).2 $$ [Hrest Hv]
  · iexists X; iframe Hrest Hv
  ihave HcresW : mvcc.compactRes γ ilog $$ [Hmeta Hfin Hmk HbmC HtrC]
  · iunfold mvcc.compactRes; iexists sched, fin, nf, mC; iframe; ipureintro; exact Hnf
  wp_bind (App (Val #(methods bt.ty _ bt.v)) (Val #()))
  iapply HUnlU $$ %(c0 + 1) [HU HwkW HwvW HbvW HcresW HP HpinW]
  · iframe HU HP
    iapply mvcc.storeW_put s γ
    iframe Hreg
    iunfold mvcc.writerRes
    iexists ilog
    simp only [named]
    iframe
    iframe #
    ipureintro; exact ⟨HneW, HshW⟩
  inext
  iintro -
  -- (question 5's core stage) a receipt for `ForceCommit`'s write-back token
  wp_take_receipt as Hr2
  imod mvcc.kbWTSupply_take γ.kb $$ [$Hsup $Hr2] with Hwt2
  wp_apply (h15 _ lst bs (Or.inl Hbs)) $$ [$HlastS $HlastC] as %lst2 ⟨HlastS, HlastC⟩
  (try wp_auto)
  wp_apply HForce $$ %iprop(True) %(fun _ : backend.Data => iprop(True)) [HRT Hwt2] as ⟨HRT, -⟩
  · iframe HRT Hwt2
    isplitr; · itrivial
    iapply mvcc.storeReq_true
  (try wp_auto)
  wp_apply (time.wp_Since _) $$ [$Hmclk] as %d5 -
  (try wp_auto)
  wp_apply HPause
  (try wp_auto)
  wp_apply +noauto (time.After.spec_pkgInit time.wp_After _) as %tch %γt #Hbag
  wp_auto_lc 2
  ihave #Hstcc := Hstopch
  iunfold mvcc.isStopChan at Hstcc
  icases Hstcc with ⟨%γs, #Hstcc⟩
  ihave #Hfmt : isPkgInit (PROP := IProp GF) pkg_id.fmt $$ []
  · iPkgInit
  wp_apply_core chan.wp_select_blocking
  iapply BigAndL.bigAndL_cons.2
  isplit
  · simp only [chan.blockingClausePre]
    iexists time.Time, inferInstance, inferInstance, inferInstance, inferInstance, tch, γt
    isplitr
    · ipureintro; rfl
    isplitr
    · iapply is_bag_is_chan $$ Hbag
    iapply bag_recv_au $$ [$Hlc1 $Hlc2] Hbag
    inext
    iintro %tm' -
    wp_auto
    wp_for_post
    iframe
    have HDk := HD
    iexists lst2, _, kc, seen ++ L, D
    simp only [named]
    iframe
    ipureintro
    have hdrop : List.drop 17 bs = [] := List.drop_eq_nil_of_le (by omega)
    obtain ⟨r0, t0, hpos, hlast, hr0, hpc', hrv⟩ := Hcur.2.resolve_left (by
      rintro ⟨h0, _⟩
      have h0' : sint.Z n = 0 := by have := Hn.1; word
      exact absurd h0' (by omega))
    rw [hnfull] at hlast hpos
    subst hpc' hrv
    have hs := ((mvcc.bucketRange_eq_iff m' bs (u64Be (rev + W64 1)) _).mp rfl).1
    have hkeys := mvcc.batch_keys_lt_cursor hs hL hr0 hlast hpos
    rw [hdrop, List.append_nil]
    refine ⟨mvcc.revBytes_length _ false, Hreads, ⟨Hsorted, ?_⟩,
      ⟨HD.1, HD.2.1, fun k hk => ⟨HD.2.2.1 k hk, ?_⟩⟩, Int.le_refl _,
      Or.inr ⟨rfl, Or.inr ⟨rfl, hr0.1, ?_⟩, ?_⟩⟩
    · intro p hp
      rcases List.mem_append.mp hp with h | h
      · have hfirst := List.getElem_mem (l := L) (n := 0) hpos
        exact go.goStringLt_trans (Hlt_le (Horder.2 _ h) (HLmem _ hfirst).2) (hkeys _ hfirst)
      · exact hkeys _ h
    · rcases HD.2.2.2.2 with h0 | hlt
      · exfalso; clear HDk; exact absurd h0 (by omega)
      · exact hlt k hk
    · obtain ⟨_, h1, h2⟩ := hr0
      show 0 ≤ sint.Z (r0.sub + W64 1)
      word
    · intro d hd hcm hc
      exact mvcc.scanRange.next hbL Hreads hs hL hr0 hlast hpos Hcur.1
        (Hrange d hd hcm hc) (Hsaved d hd hcm)
  iapply BigAndL.bigAndL_cons.2
  isplit
  · simp only [chan.blockingClausePre]
    iexists Unit, inferInstance, inferInstance, inferInstance, inferInstance, sstop, γs
    isplitr
    · ipureintro; rfl
    isplitr
    · iapply ownBroadcastChan_is_chan $$ Hstcc
    iapply broadcast_chan_receive _ _ _ _ _ $$ Hstcc
    iintro ⟨-, #Hdone⟩
    wp_auto
    wp_apply (mvcc.wp_Errorf_errorfIs go!"interrupted due to stop signal" _ (by decide)) $$ []
      as %err #Herr
    · iframe #; iapply ownSlice_nil
    (try wp_auto)
    wp_for_post
    wp_apply (time.wp_Now _) $$ [$Hmclk] as %tn -
    (try wp_auto)
    wp_apply h16 as %un -
    (try wp_auto)
    wp_apply HLast
    (try wp_auto)
    have hkc0 : 0 ≤ sint.Z kc := by have := HD.1; omega
    ihave #HKA := HKeysAdd $$ %kc %hkc0
    wp_apply HKA
    (try wp_auto)
    wp_apply (time.wp_Since _) $$ [$Hmclk] as %d4 -
    (try wp_auto)
    wp_apply HTot
    (try wp_auto)
    wp_apply HUSR $$ [$HSRh] as HSR
    (try wp_auto)
    iapply HΦ
    iframe Htok Hkey
    isplitl [Hfclose Hfb Hfidx Hfsch Hfstop]
    · iapply Hfclose; iunfold mvcc.storeFields; simp only [named]; iframe
    isplitl [HRT HSR]
    · iapply (mvcc.compactJobResM_on γ.kb hcmpM).2; iframe HRT HSR
    isplitl [Hjc]
    · iexists (sint.Z rev, pc'); iunfold mvcc.jobCur; iframe Hjc; ipureintro; exact Int.le_refl _
    iright
    iframe Herr
    iunfold mvcc.storeStopped
    iexists sstop, γs
    iframe Hdone
    iunfold mvcc.stopPayAt at Hpay
    icases Hpay with ⟨#Hx, -⟩
    iexact Hx
  iapply BigAndL.bigAndL_nil.2
  itrivial

end proof

end EtcdGrove
end Perennial

