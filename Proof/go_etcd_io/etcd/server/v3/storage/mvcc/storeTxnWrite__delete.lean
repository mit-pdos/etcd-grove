/-
Proof of the spec of the same name. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.storeTxnWrite__delete
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.NewRevBytes
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.newBucketKey
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.BucketKeyToBytes
public import Spec.google_golang_org.protobuf.proto.Marshal
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.treeIndex__TombstoneSize
public import Perennial.Spec.sync.atomic.AddInt64
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Logger__Error

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.mvcc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
variable [go_etcd_io.etcd.cache.v3.Assumptions]

theorem mvcc.storeTxnWrite.delete.wp_proof
    (hNewRev : mvcc.NewRevBytes.spec (GF := GF) (hG := hG))
    (hNewBK : mvcc.newBucketKey.spec (GF := GF) (hG := hG))
    (hBKTo : mvcc.BucketKeyToBytes.spec (GF := GF) (hG := hG))
    (hMarshal : proto.Marshal.spec (GF := GF) (hG := hG))
    (hTomb : mvcc.treeIndex.TombstoneSize.spec (GF := GF) (hG := hG))
    (hAdd : sync.atomic.AddInt64.spec (GF := GF) (hG := hG))
    (hZapErr : zap.Error.spec (GF := GF) (hG := hG))
    (hLogErr : zap.Logger.Error.spec (GF := GF) (hG := hG)) :
    mvcc.storeTxnWrite.delete.spec (GF := GF) (hG := hG) := by
  intro trace tw s γ ilog pend key k L crev Z w
  wp_start as ⟨Htw, #Hkey, Hown, %Hpresent, %Hwm, %Hkvb⟩
  try simp only [go_etcd_io.etcd.server.v3.lease.NoLease]
  iunfold mvcc.storeTxnWriteIs at Htw
  iNamed Htw
  ihave #Hs0 : mvcc.isStore s γ $$ []
  · iexact Hs
  iunfold mvcc.isStore at Hs
  iNamedSuffix Hs "S"
  -- the bound on the pending changes, from the writer's receipts (D19c)
  icases mvcc.idxWriter_lt γ.idx ilog pend $$ Hw with ⟨%Hrlt, Hw⟩
  have HBM : pend.length + 1 < mvcc.putMax γ := by have := mvcc.putMax_ge γ; omega
  have Hbm := HBM
  have Hb : pend.length + 1 < 2 ^ 63 := Nat.lt_of_lt_of_le Hbm (mvcc.kbPutMax_le _)
  -- the transaction's tree index (D22 receiver epochs, S5b: its `s.mu` share's)
  icases mvcc.muHeld_tree s γ crev ti $$ Hmu with ⟨Hmu, #HtiS⟩
  -- package facts: `ErrRevisionNotFound`, the `Key` bucket, zap, protobuf, traceutil
  ihave Hmi : (mvccInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hmi with ⟨⟨%e0, #Herr⟩, -, -, -, -, -, -, -, -⟩
  ihave #Hsch : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  ihave Hsi : (go_etcd_io.etcd.server.v3.storage.schema.schemaInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hsch
  icases Hsi with ⟨-, -, -, ⟨%bK, #HKeyG, -⟩, -⟩
  ihave #Hzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Hproto : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto $$ []
  · iPkgInit
  ihave #Htu : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.traceutil $$ []
  · iPkgInit
  -- the lessor and the batch transaction
  iunfold mvcc.isLessor at HlessorS
  icases HlessorS with ⟨%lp, %Hli, #Hpin, #HGetL, #HAttach, #HDetach, -⟩
  subst Hli
  ihave #Hbt0 : mvcc.batchTxSpecG bt (mvcc.bucketView γ) (mvcc.storeRT γ) (mvcc.storeWT γ)
      (mvcc.storePutOk γ) (mvcc.delKey γ) (mvcc.storeW s γ) _ (mvcc.storeCmp γ) Locked Pw (mvcc.hookFn γ) (mvcc.storeRb γ)
      (mvcc.kbMWv γ.kb γ.bucket) $$ []
  · iexact Hbt
  iunfold mvcc.batchTxSpecG at Hbt
  icases Hbt with ⟨-, #HSeqPut, -, -, -⟩
  -- the writer's log
  ihave %Hwf := mvcc.idxWriter_wf γ.idx ilog pend $$ Hw
  obtain ⟨Hwf', Hlen, Hplen, Hcs⟩ := Hwf
  have hpos : 0 < ilog.length := List.length_pos_iff.2 Hne
  have hwfL : mvcc.LogWf (ilog ++ [pend]) := mvcc.LogWf.of_wf' Hwf' (by simp)
  have hlenL : (ilog ++ [pend]).length < 2 ^ 63 := by simp; omega
  have hcsL : ∀ cs ∈ ilog ++ [pend], cs.length < 2 ^ 63 := by
    intro cs hcs'
    rcases List.mem_append.1 hcs' with h | h
    · exact Hcs cs h
    · rw [List.mem_singleton] at h; rw [h]; exact Hplen
  have hrev : (W64 ((ilog.length : Int) - 1) : w64) + W64 1 = W64 (ilog.length : Int) := by
    rw [← mvcc.W64_add_one]; simp
  ihave %Hchl := ownSlice_len chs (DFrac.own 1) ps $$ Hchs
  have hcl : chs.len = W64 (pend.length : Int) := by
    rw [← Hps, Hchl.1]; exact (mvcc.W64_sint_nat chs.len Hchl.2).symm
  have hkvm' : mvcc.changeKv (W64 (ilog.length : Int)) (mvcc.stateAfter ilog) (pend ++ [.del k])
      pend.length = some ({ key := k, createRev := 0, modRev := 0, version := 0, value := [], lease := 0 } : EtcdKv) := by
    unfold mvcc.changeKv
    rw [List.getElem?_append_right (Nat.le_refl _), Nat.sub_self]
    rfl
  ihave #Hnil : (slice.nil ↦*□ ([] : GoString) : IProp GF) $$ []
  · iapply (ownSlice_nil DFrac.discard)
  (try wp_auto)
  -- `ibytes := NewRevBytes()`
  wp_apply hNewRev as %ib ⟨Hib, Hibcap, -⟩
  (try wp_auto)
  -- `idxRev := newBucketKey(tw.beginRev+1, int64(len(tw.changes)), true)`
  wp_apply (hNewBK _ _ true)
  (try wp_auto)
  (try rw [hrev])
  (try rw [hcl])
  -- `ibytes = BucketKeyToBytes(idxRev, ibytes)`
  wp_apply (hBKTo _ ib (List.replicate 17 (W8 0)) (Or.inl (List.length_replicate))) $$ [$Hib $Hibcap] as %ib' ⟨Hib, Hibcap⟩
  (try wp_auto)
  rw [mvcc.bucketKeyBytes_true]
  -- `kv := &mvccpb.KeyValue{Key: key}`; `d, err := proto.Marshal(kv)`
  wp_apply (hMarshal «$r0_ptr» _ ({ key := k, createRev := 0, modRev := 0, version := 0, value := [], lease := 0 } : EtcdKv) DFrac.discard DFrac.discard)
    $$ [$«$r0» $Hkey $Hnil]
    as %d ⟨⟨%sc, Hkv⟩, -, -, Hd, Hdcap, %Hdlen⟩
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
  (try wp_auto)
  -- `if err != nil { Fatal }`: not taken (`err` is `nil`: resolved by `wp_auto`)
  -- `tw.tx.UnsafeSeqPut(schema.Key, ibytes, d)`
  -- the backend keeps the key and the value: read-only for good
  ipersist Hib
  ipersist Hd
  -- the view's bucket `m`, thin of `ilog`'s (M2's item 15): the put's condition holds of it
  iunfold mvcc.bucketViewL at Hbv
  icases Hbv with ⟨%m, Hbv, #Hbl⟩
  ihave %Hmsub := mvcc.bucketLog_sub γ ilog m $$ Hbl
  ihave #HSeqPut' := HSeqPut $$ %(mvcc.pendPuts ilog pend) %mvcc.txQ %m
    %bK %ib' %d %_ %_
  -- (by hand: `wp_apply` loses the context here)
  wp_bind (App (App (App (Val #(methods bt.ty go!"UnsafeSeqPut" bt.v)) _) _) _)
  iapply HSeqPut' $$ [Hlocked Hbv]
  · iframe Hlocked Hbv HKeyG Hib Hd
    ipureintro
    exact mvcc.storePutOk_mono γ _ m _ _ _ Hmsub
      (mvcc.storePutOk_next γ ilog pend true _ (by omega) Hcs Hbm
        (by simp only [List.length_nil] at Hdlen; unfold etcdKeyMax at Hkvb;
            unfold bbolt.bboltEntryMax; omega))
  inext
  iintro ⟨Hlocked, Hbv⟩
  ihave Hbv : mvcc.bucketViewL γ mvcc.txQ ilog $$ [Hbv]
  · iunfold mvcc.bucketViewL; iexists m; iframe Hbv; iexact Hbl
  icases mvcc.muHeld_idx s γ crev ti $$ Hmu with ⟨Hidxf, HmuI⟩
  (try wp_auto)
  -- `prevSize, err := tw.s.kvindex.TombstoneSize(key, idxRev.Revision)` (etcd-io/etcd#22096)
  wp_apply (hTomb ti γ.idx ilog pend key k _) $$ [$HtiS $Hw $Hkey] as %prevSize Hw
  · ipureintro
    refine ⟨rfl, hpos, Hb, mvcc.LogWf'.append_change Hwf' Hne _ (fun k' h => ?_)⟩
    rw [← mvcc.Change.del.inj h]; exact Hpresent
  ihave Hmu := HmuI $$ Hidxf
  (try wp_auto)
  -- `if err != nil { Fatal }`: not taken (`err` is `nil`: resolved by `wp_auto`)
  -- `atomic.AddInt64(&tw.s.logicalBytes, -prevSize)`: the counter's invariant (`lbInv`)
  wp_apply_core hAdd $$ [] [-]
  · iPkgInit
  imod mvcc.lbInv_open s $$ HlbInvS with ⟨%lb0, Hlb, Hlbc⟩
  imodintro
  inext
  iexists lb0
  iframe Hlb
  iintro Hlb
  imod Hlbc $$ Hlb with -
  imodintro
  (try wp_auto)
  -- `tw.changes = append(tw.changes, kv)`
  wp_apply wp_slice_literal (l := [«$r0_ptr»])
  isplitr
  · ipureintro; rfl
  iintro %lit ⟨Hlit, -⟩
  (try wp_auto)
  wp_apply wp_slice_append $$ [$Hchs $Hcap $Hlit] as %chs' ⟨Hchs, Hcap, -⟩
  (try wp_auto)
  -- the transaction with the delete, for every lease outcome (a wand: the code still reads
  -- `tw.s` for the lease, through `tw`'s points-to)
  ihave Hpack : (tw ↦ ({
        storeTxnCommon' := {
          s' := s, tx' := GoInterface.ok bt, firstRev' := W64 0, rev' := W64 0, trace' := trace },
        tx' := GoInterface.ok bt, beginRev' := W64 ((ilog.length : Int) - 1),
        changes' := chs' } : storeTxnWrite) -∗ lease.lessorRdOf γ.leases -∗
      mvcc.storeTxnWriteIs tw s γ trace ilog (pend ++ [.del k]) crev Z : IProp GF)
      $$ [Htoks Htok Hchs Hcap Hkvs Hlocked Hw Hclog Hcur Hbv Hwv HY Htko Hmu HrevMu Hti Hrt Hcres Hkv]
  · iintro Htw Hlrd
    iunfold mvcc.storeTxnWriteIs
    iexists ti, bt, Locked, chs', (ps ++ [«$r0_ptr»]), ntok, Pw, fw, Dep
    simp only [named]
    rw [mvcc.pendPuts_append ilog pend (.del k) _ hkvm']
    simp only [mvcc.revOf, mvcc.Change.isDel]
    iframe Htoks Htok Htw Hchs Hcap Hlocked Hw Hclog Hcur Hbv Hwv HY Htko Hmu HrevMu Hti Hrt Hcres Hlrd
    iframe #
    isplitl []
    · ipureintro; exact Hbudget
    isplitl []
    · ipureintro; simp [Hps]
    isplitl [Hkvs Hkv]
    · iapply (mvcc.changesAre_snoc ps ilog pend (.del k) «$r0_ptr» _ Hps hkvm') $$ [Hkvs Hkv]
      iframe Hkvs
      iunfold mvcc.kvPtrIs
      iexists key, _, _, sc
      iframe Hkey
      simp only [↓reduceIte]
      iexists slice.nil
      isplitl []
      · iexact Hnil
      iexact Hkv
    ipureintro; exact ⟨Hne, Htrnn, Hcrev⟩
  -- `item := lease.LeaseItem{Key: string(key)}`; `leaseID := tw.s.le.GetLease(item)`
  wp_apply (wp_bytes_to_string key k DFrac.discard) $$ [$Hkey] as -
  (try wp_auto)
  iunfold lease.lessorRdOf at Hlrd
  icases Hlrd with ⟨%lpr, #Hpinr, Hrd⟩
  ihave %Hlpeq := lease.lessorPin_agree γ.leases lp lpr $$ [$Hpin $Hpinr]
  subst Hlpeq
  ihave #HGetL' := HGetL $$ %({ Key' := k } : go_etcd_io.etcd.server.v3.lease.LeaseItem) %L
    %(mvcc.pendItems ilog pend) %w
  (try wp_auto)
  wp_apply HGetL' $$ [$Hrd $Hown] as ⟨Hrd, Hown⟩
  generalize hold : ((mvcc.findKey k (mvcc.applyChanges (W64 ilog.length) (mvcc.stateAfter ilog)
    pend)).bind mvcc.kvLease).getD (W64 0) = lid
  have hIk := mvcc.leaseItemsOf_getD (mvcc.applyChanges (W64 ilog.length) (mvcc.stateAfter ilog)
    pend) ({ Key' := k } : go_etcd_io.etcd.server.v3.lease.LeaseItem) lid hold
  ihave Hlrd : lease.lessorRdOf γ.leases $$ [Hrd]
  · iunfold lease.lessorRdOf; iexists lp; iframe Hpin Hrd
  (try wp_auto)
  -- `if leaseID != lease.NoLease { Detach }`: the first goal is `leaseID == NoLease`
  wp_if_destruct
  · (try wp_auto)
    -- the key has no lease: the item map is the delete's
    ihave Hown := lease.leaseOwnW_eq (mvcc.pendItems_del ilog pend k _ (fun _ _ => rfl)
      (by rw [hIk]; simp)).symm $$ Hown
    iapply HΦ; iframe Hown; iapply Hpack $$ Htw Hlrd
  · (try wp_auto)
    have hl0 : lid ≠ W64 0 := fun h => by subst h; first | exact Hif rfl | simp at Hif
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %items ⟨Hitems, -⟩
    (try wp_auto)
    have hfin := mvcc.pendItems_del ilog pend k
      (lease.deleteAll (mvcc.pendItems ilog pend)
        [({ Key' := k } : go_etcd_io.etcd.server.v3.lease.LeaseItem)])
      (fun it hit => by
        rw [lease.deleteAll_lookup, if_neg (by
          intro hm; rw [List.mem_singleton] at hm; exact hit (by rw [hm]))])
      (by rw [lease.deleteAll_lookup, if_pos (List.mem_singleton_self _)])
    ihave #HDetach' := HDetach $$ %lid %_ %_ %(DFrac.own 1) %L %(mvcc.pendItems ilog pend) %w
    wp_apply HDetach' $$ [$Hitems $Hown] as ⟨Hown, -⟩
    · ipureintro
      refine ⟨?_, List.cons_ne_nil _ _, ?_⟩
      · rw [← hfin]; exact lease.winStep_of_move Hwm
      intro it hit
      rw [List.mem_singleton] at hit; subst hit
      rw [hIk, if_neg hl0]
    (try wp_auto)
    -- `if err != nil { Error }`: not taken (resolved by `wp_auto`); the key detached
    ihave Hown := lease.leaseOwnW_eq hfin.symm $$ Hown
    iapply HΦ; iframe Hown; iapply Hpack $$ Htw Hlrd

end proof

end EtcdGrove
end Perennial
