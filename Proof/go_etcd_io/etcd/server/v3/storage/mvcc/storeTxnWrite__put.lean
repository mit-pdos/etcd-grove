/-
Proof of the spec of the same name. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.storeTxnWrite__put
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.treeIndex__Get
public import Spec.go_etcd_io.etcd.pkg.v3.traceutil.Trace__Step
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.NewRevBytes
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.RevToBytes
public import Spec.google_golang_org.protobuf.proto.Marshal
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.treeIndex__Put
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Logger__Error
public import Proof.go_etcd_io.raft.v3.FrameH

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

set_option hygiene false in
/-- `trace.Step` and the return, with the transaction packed (`Hpack`): the end of every lease
outcome. -/
local macro "tw_step_return" : tactic => `(tactic| (
    wp_apply (hStep trace te _ slice.nil) $$ [Htrc] as Htrc
    · iframe #; iframe Htrc; iapply traceutil.ownFields_nil
    (try wp_auto)
    iapply HΦ; iframe Hown Htrc; iapply Hpack; iexact Htw
  ))

set_option hygiene false in
/-- `if leaseID != lease.NoLease { Attach }`, taken (every `oldLease` outcome): the key attached
to `leaseID` in the owner's item map `J` (the key on no lease in it, `hJnone`; the pending
state's off the key, `hJoff`), which is then the put's (`pendItems_put`), then
`tw_step_return`. -/
local macro "tw_attach" J:term:max : tactic => `(tactic| (
    rcases Hlease with h0 | Hin
    · exfalso; subst h0; first | exact Hif rfl | simp at Hif
    have hl0 : leaseID ≠ W64 0 := fun h => by subst h; first | exact Hif rfl | simp at Hif
    -- `tw.s.le == nil` is false (resolved by `wp_auto`)
    wp_apply (wp_bytes_to_string key k DFrac.discard) $$ [$(frameH `Hkey)] as -
    (try wp_auto)
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %items ⟨Hitems, -⟩
    (try wp_auto)
    have hfin := mvcc.pendItems_put ilog pend k v leaseID
        (lease.insertAll $J [{ Key' := k }] leaseID)
        (fun it hit => by
          rw [lease.insertAll_lookup, if_neg (by
            intro hm; rw [List.mem_singleton] at hm; exact hit (by rw [hm]))]
          try exact hJoff it hit)
        (by rw [lease.insertAll_lookup, if_pos (List.mem_singleton_self _), if_neg hl0])
    wp_apply HAttach $$ %leaseID %_ %_ %(DFrac.own 1) %L %$J %w [$(frameH `Hown)
        $(frameH `Hitems)] as ⟨Hown, -⟩
    · ipureintro
      refine ⟨?_, Hin, ?_, ?_⟩
      · rw [← hfin]
        refine lease.winStep_post Hwm (fun it hit => ?_)
        by_cases hk : it.Key' = k
        · have hit' : it = ({ Key' := k } : go_etcd_io.etcd.server.v3.lease.LeaseItem) := by
            cases it; simp at hk; subst hk; rfl
          subst hit'
          rw [mvcc.pendItems_put_lookup, if_pos rfl, if_neg hl0]
          exact hIk'
        · exfalso; apply hit
          rw [mvcc.pendItems_put_lookup, if_neg hk]
          try exact hJoff it hk
      · intro it hit
        rw [List.mem_singleton] at hit; subst hit
        left; exact hJnone
      · intro it hit
        rw [List.mem_singleton] at hit; subst hit
        exact Hklen
    (try wp_auto)
    -- `if err != nil { panic }`: not taken (resolved by `wp_auto`)
    ihave Hown := lease.leaseOwnW_eq hfin.symm $$ Hown
    tw_step_return
  ))

set_option hygiene false in
/-- `if leaseID != lease.NoLease { Attach }`, not taken: the owner's item map `J` (as for
`tw_attach`) is the put's, then `tw_step_return`. -/
local macro "tw_noattach" J:term:max : tactic => `(tactic| (
    ihave Hown := lease.leaseOwnW_eq (mvcc.pendItems_put ilog pend k v (W64 0) $J hJoff
      (by rw [hJnone]; simp)).symm $$ Hown
    tw_step_return
  ))

set_option hygiene false in
/-- The change written (the key existing or not; `cr`, `vr` its new create revision and version):
the revision bytes, the marshalled `KeyValue`, `UnsafeSeqPut`, `kvindex.Put`, the append to
`tw.changes`, the transaction packed as `Hpack`, and `if oldLease == leaseID { return }`. -/
local macro "tw_write" cr:term:max vr:term:max : tactic => `(tactic| (
    have hkvm' : mvcc.changeKv (W64 (ilog.length : Int)) (mvcc.stateAfter ilog)
        (pend ++ [.put k v leaseID]) pend.length =
          some { key := k, createRev := $cr, modRev := W64 ilog.length,
                 version := $vr, value := v, lease := leaseID } := by
      rw [hkvm, hg]; rfl
    -- `ibytes := NewRevBytes()`; `idxRev := Revision{Main: rev, Sub: int64(len(tw.changes))}`
    wp_apply hNewRev as %ib ⟨Hib, Hibcap, -⟩
    (try wp_auto)
    -- `ibytes = RevToBytes(idxRev, ibytes)`
    wp_apply (hRevTo _ ib (List.replicate 17 (W8 0)) (Or.inl List.length_replicate))
      $$ [$(frameH `Hib) $(frameH `Hibcap)]
      as %ib' ⟨Hib, Hibcap⟩
    (try wp_auto)
    rw [List.drop_of_length_le (by simp), List.append_nil]
    (try rw [hcl])
    -- `kv := &mvccpb.KeyValue{...}` (allocated by `wp_auto` as `«$r0_ptr»`)
    (try wp_auto)
    -- `d, err := proto.Marshal(kv)`
    wp_apply (hMarshal «$r0_ptr» _
        { key := k, createRev := $cr, modRev := W64 ilog.length,
          version := $vr, value := v, lease := leaseID }
        DFrac.discard DFrac.discard) $$ [$(frameH `«$r0») $(frameH `Hkey) $(frameH `Hval)]
      as %d ⟨⟨%sc, Hkv⟩, -, -, Hd, Hdcap, %Hdlen⟩
    · ipureintro; exact ⟨rfl, rfl, rfl, rfl⟩
    (try wp_auto)
    -- `if err != nil { Fatal }`: not taken (resolved by `wp_auto`)
    wp_apply (hStep trace te _ slice.nil) $$ [Htrc] as Htrc
    · iframe #; iframe Htrc; iapply traceutil.ownFields_nil
    (try wp_auto)
    -- `tw.tx.UnsafeSeqPut(schema.Key, ibytes, d)`
    -- the backend keeps the key and the value: read-only for good
    ipersist Hib
    ipersist Hd
    -- the view's bucket `m`, thin of `ilog`'s (M2's item 15): the put's condition holds of it
    iunfold mvcc.bucketViewL at Hbv
    icases Hbv with ⟨%m, Hbv, #Hbl⟩
    ihave %Hmsub := mvcc.bucketLog_sub γ ilog m $$ Hbl
    wp_apply HSeqPut $$ %(mvcc.pendPuts ilog pend) %mvcc.txQ %m %bK %ib'
      %d %_ %_ [$(frameH `HKeyG) $(frameH `Hlocked) $(frameH `Hbv) $(frameH `Hib)
          $(frameH `Hd)] as ⟨Hlocked, Hbv⟩
    · ipureintro
      exact mvcc.storePutOk_mono γ _ m _ _ _ Hmsub
        (mvcc.storePutOk_next γ ilog pend false _ (by omega) Hcs Hb
          (by simp only at Hdlen; unfold etcdKeyMax at Hkvb; unfold bbolt.bboltEntryMax; omega))
    ihave Hbv : mvcc.bucketViewL γ mvcc.txQ ilog $$ [Hbv]
    · iunfold mvcc.bucketViewL; iexists m; iframe Hbv; iexact Hbl
    icases mvcc.muHeld_idx s γ crev ti $$ Hmu with ⟨Hidxf, HmuI⟩
    (try wp_auto)
    -- `tw.s.kvindex.Put(key, idxRev)`
    wp_apply (hPutI ti γ.idx ilog pend key k _ v leaseID) $$ [$(frameH `HtiS) $(frameH `Hw)
        $(frameH `Hkey)] as Hw
    · ipureintro
      refine ⟨rfl, hpos, Hb63, mvcc.LogWf'.append_change Hwf' Hne _ (fun _ h => by cases h)⟩
    ihave Hmu := HmuI $$ Hidxf
    (try wp_auto)
    -- `tw.changes = append(tw.changes, kv)`
    wp_apply wp_slice_literal (l := [«$r0_ptr»])
    isplitr
    · ipureintro; rfl
    iintro %lit ⟨Hlit, -⟩
    (try wp_auto)
    wp_apply wp_slice_append $$ [$(frameH `Hchs) $(frameH `Hcap)
        $(frameH `Hlit)] as %chs' ⟨Hchs, Hcap, -⟩
    (try wp_auto)
    wp_apply (hStep trace te _ slice.nil) $$ [Htrc] as Htrc
    · iframe #; iframe Htrc; iapply traceutil.ownFields_nil
    (try wp_auto)
    -- the transaction with the put, for every lease outcome (a wand: the lease code still reads
    -- `tw.s` through `tw`'s points-to)
    ihave Hpack : (tw ↦ ({
          storeTxnCommon' := {
            s' := s, tx' := GoInterface.ok bt, firstRev' := W64 0, rev' := W64 0, trace' := trace },
          tx' := GoInterface.ok bt, beginRev' := W64 ((ilog.length : Int) - 1),
          changes' := chs' } : storeTxnWrite) -∗
        mvcc.storeTxnWriteIs tw s γ trace ilog (pend ++ [.put k v leaseID]) crev Z : IProp GF)
        $$ [Htoks Htok Hchs Hcap Hkvs Hlocked Hw Hclog Hcur Hbv Hwv HY Htko Hmu HrevMu Hti Hrt Hcres Hlrd Hkv]
    · iintro Htw
      iunfold mvcc.storeTxnWriteIs
      iexists ti, bt, Locked, chs', (ps ++ [«$r0_ptr»]), ntok, Pw, fw, Dep
      simp only [named]
      rw [mvcc.pendPuts_append ilog pend (.put k v leaseID) _ hkvm']
      simp only [mvcc.revOf, mvcc.Change.isDel]
      iframe Htoks Htok Htw Hchs Hcap Hlocked Hw Hclog Hcur Hbv Hwv HY Htko Hmu HrevMu Hti Hrt Hcres Hlrd
      iframe #
      isplitl []
      · ipureintro; exact Hbudget
      isplitl []
      · ipureintro; simp [Hps]
      isplitl [Hkvs Hkv]
      · iapply (mvcc.changesAre_snoc ps ilog pend (.put k v leaseID) «$r0_ptr» _ Hps hkvm') $$ [Hkvs Hkv]
        iframe Hkvs
        iunfold mvcc.kvPtrIs
        iexists key, _, _, sc
        iframe Hkey
        simp only [↓reduceIte]
        iexists value
        iframe Hval
        iexact Hkv
      ipureintro; exact ⟨Hne, Htrnn, Hcrev⟩
    -- `if oldLease == leaseID { trace.Step; return }`: the item map unchanged (`hsame`)
    wp_if_destruct
    · (try wp_auto)
      ihave Hown := lease.leaseOwnW_eq
        (hsame (by first | rfl | exact Hif | (simp at Hif; exact Hif) | simpa using Hif)).symm $$ Hown
      tw_step_return
    (try wp_auto)
  ))

/-- Before the first change of the transaction, the index answers at `tw.beginRev` as at the
pending revision `beginRev + 1`: no event is at the pending revision yet. -/
private theorem kiGetVal_writer_nil (ilog : mvcc.Log) (k : GoString) (hne : ilog ≠ [])
    (hwf : mvcc.LogWf' (ilog ++ [[]])) (hlen : ilog.length + 1 < 2 ^ 63)
    (hcs : ∀ cs ∈ ilog, cs.length < 2 ^ 63) (e : GoInterface) (cs : w64) :
    mvcc.kiGetVal (mvcc.kiOfKey (mvcc.evsOf (ilog ++ [[]])) k) (W64 ((ilog.length : Int) - 1)) e cs =
      mvcc.kiGetVal (mvcc.kiOfKey (mvcc.evsOf (ilog ++ [[]])) k) (W64 (ilog.length : Int)) e cs := by
  have hev : mvcc.evsOf (ilog ++ [[]]) = mvcc.evsOf ilog := by
    rw [mvcc.evsOf_append]; simp [mvcc.evsOfRev]
  have hlink := mvcc.keyLink_of_rev k ilog.reverse (by simp; omega)
    (fun c hc => hcs c (List.mem_reverse.1 hc)) (by rw [List.reverse_reverse]; exact hwf.prefix)
  rw [List.reverse_reverse] at hlink
  have hpos := List.length_pos_iff.2 hne
  have ha1 : mvcc.KiAbove (mvcc.kiOfKey (mvcc.evsOf ilog) k)
      ⟨W64 ((ilog.length : Int) - 1), W64 0⟩ := by
    intro x hx; have := hlink.revs x hx; simp only; word
  have ha2 : mvcc.KiAbove (mvcc.kiOfKey (mvcc.evsOf ilog) k) ⟨W64 (ilog.length : Int), W64 0⟩ := by
    intro x hx; have := hlink.revs x hx; simp only; word
  unfold mvcc.kiGetVal
  rw [hev, mvcc.kiGet_top hlink.wf ha1, mvcc.kiGet_top hlink.wf ha2]

set_option hygiene false in
/-- The rest of `put` after `tw.s.kvindex.Get(key, rrev)`, its answer that of the pending revision
`rev` (in both branches of `rrev`: `tw.beginRev`, or one more when `tw.changes` is non-empty). -/
local macro "put_tail" : tactic => `(tactic| (
    cases hg : mvcc.kiGet (mvcc.kiOfKey (mvcc.evsOf (ilog ++ [pend])) k) (W64 (ilog.length : Int)) with
    | some a =>
      obtain ⟨m, c, ver⟩ := a
      simp only [mvcc.kiGetVal, hg]
      (try wp_auto)
      -- `err == nil`: the key exists (resolved by `wp_auto`)
      -- `oldLease = tw.s.le.GetLease(lease.LeaseItem{Key: string(key)})`
      wp_apply (wp_bytes_to_string key k DFrac.discard) $$ [$(frameH `Hkey)] as -
      (try wp_auto)
      iunfold lease.lessorRdOf at Hlrd
      icases Hlrd with ⟨%lpr, #Hpinr, Hrd⟩
      ihave %Hlpeq := lease.lessorPin_agree γ.leases lp lpr $$ [$(frameH `Hpin) $(frameH `Hpinr)]
      subst Hlpeq
      wp_apply HGetL $$ %({ Key' := k } : go_etcd_io.etcd.server.v3.lease.LeaseItem) %L
        %(mvcc.pendItems ilog pend) %w [$(frameH `Hrd) $(frameH `Hown)] as ⟨Hrd, Hown⟩
      generalize hold : ((mvcc.findKey k (mvcc.applyChanges (W64 ilog.length) (mvcc.stateAfter ilog)
        pend)).bind mvcc.kvLease).getD (W64 0) = oldL
      have hIk := mvcc.leaseItemsOf_getD (mvcc.applyChanges (W64 ilog.length) (mvcc.stateAfter ilog)
        pend) ({ Key' := k } : go_etcd_io.etcd.server.v3.lease.LeaseItem) oldL hold
      have hsame : oldL = leaseID →
          mvcc.pendItems ilog (pend ++ [.put k v leaseID]) = mvcc.pendItems ilog pend :=
        fun h => mvcc.pendItems_put ilog pend k v leaseID _ (fun _ _ => rfl) (by rw [hIk, h])
      ihave Hlrd : lease.lessorRdOf γ.leases $$ [Hrd]
      · iunfold lease.lessorRdOf; iexists lp; iframe Hpin Hrd
      (try wp_auto)
      wp_apply (hStep trace te _ slice.nil) $$ [Htrc] as Htrc
      · iframe #; iframe Htrc; iapply traceutil.ownFields_nil
      (try wp_auto)
      tw_write c (ver + W64 1)
      have hneq : oldL ≠ leaseID := fun h => by subst h; first | exact Hif rfl | simp at Hif
      -- `if oldLease != lease.NoLease { Detach }`: the first goal is `oldLease == NoLease`
      wp_if_destruct
      · (try wp_auto)
        have hIk' : (mvcc.pendItems ilog pend).lookup
            ({ Key' := k } : go_etcd_io.etcd.server.v3.lease.LeaseItem) ≠ some leaseID := by
          rw [hIk]; simp
        have hJnone : (mvcc.pendItems ilog pend).lookup
            ({ Key' := k } : go_etcd_io.etcd.server.v3.lease.LeaseItem) = none := by
          rw [hIk]; simp
        have hJoff : ∀ it : go_etcd_io.etcd.server.v3.lease.LeaseItem, it.Key' ≠ k →
            (mvcc.pendItems ilog pend).lookup it = (mvcc.pendItems ilog pend).lookup it :=
          fun _ _ => rfl
        clear Hif
        -- `if leaseID != lease.NoLease { Attach }`: the first goal is `leaseID == NoLease`
        wp_if_destruct
        · (try wp_auto)
          tw_noattach (mvcc.pendItems ilog pend)
        · (try wp_auto)
          tw_attach (mvcc.pendItems ilog pend)
      · (try wp_auto)
        have ho0 : oldL ≠ W64 0 := fun h => by subst h; first | exact Hif rfl | simp at Hif
        -- `tw.s.le == nil` is false (resolved by `wp_auto`)
        wp_apply (wp_bytes_to_string key k DFrac.discard) $$ [$(frameH `Hkey)] as -
        (try wp_auto)
        wp_apply wp_slice_literal
        isplitr
        · ipureintro; rfl
        iintro %items ⟨Hitems, -⟩
        (try wp_auto)
        have hIk' : (mvcc.pendItems ilog pend).lookup
            ({ Key' := k } : go_etcd_io.etcd.server.v3.lease.LeaseItem) ≠ some leaseID := by
          rw [hIk, if_neg ho0]; intro h; exact hneq (Option.some.inj h)
        wp_apply HDetach $$ %oldL %_ %_ %(DFrac.own 1) %L %(mvcc.pendItems ilog pend) %w
          [$(frameH `Hown) $(frameH `Hitems)] as ⟨Hown, -⟩
        · ipureintro
          refine ⟨?_, List.cons_ne_nil _ _, ?_⟩
          · refine lease.winStep_pre Hwm (fun it hit => ?_)
            by_cases hk : it.Key' = k
            · have hit' : it = ({ Key' := k } : go_etcd_io.etcd.server.v3.lease.LeaseItem) := by
                cases it; simp at hk; subst hk; rfl
              subst hit'
              rw [mvcc.pendItems_put_lookup, if_pos rfl, hIk, if_neg ho0]
              split
              · simp
              · intro h; exact hneq (Option.some.inj h)
            · exfalso; apply hit
              rw [lease.deleteAll_lookup, if_neg (by
                intro hm; rw [List.mem_singleton] at hm; exact hk (by rw [hm]))]
          intro it hit
          rw [List.mem_singleton] at hit; subst hit
          rw [hIk, if_neg ho0]
        (try wp_auto)
        -- `if err != nil { Error }`: not taken (resolved by `wp_auto`)
        have hJnone : (lease.deleteAll (mvcc.pendItems ilog pend)
            [({ Key' := k } : go_etcd_io.etcd.server.v3.lease.LeaseItem)]).lookup
            ({ Key' := k } : go_etcd_io.etcd.server.v3.lease.LeaseItem) = none := by
          rw [lease.deleteAll_lookup, if_pos (List.mem_singleton_self _)]
        have hJoff : ∀ it : go_etcd_io.etcd.server.v3.lease.LeaseItem, it.Key' ≠ k →
            (lease.deleteAll (mvcc.pendItems ilog pend)
              [({ Key' := k } : go_etcd_io.etcd.server.v3.lease.LeaseItem)]).lookup it =
            (mvcc.pendItems ilog pend).lookup it := fun it hit => by
          rw [lease.deleteAll_lookup, if_neg (by
            intro hm; rw [List.mem_singleton] at hm; exact hit (by rw [hm]))]
        clear Hif
        -- `if leaseID != lease.NoLease { Attach }`: the first goal is `leaseID == NoLease`
        wp_if_destruct
        · (try wp_auto)
          tw_noattach (lease.deleteAll (mvcc.pendItems ilog pend)
            [({ Key' := k } : go_etcd_io.etcd.server.v3.lease.LeaseItem)])
        · (try wp_auto)
          tw_attach (lease.deleteAll (mvcc.pendItems ilog pend)
            [({ Key' := k } : go_etcd_io.etcd.server.v3.lease.LeaseItem)])
    | none =>
      simp only [mvcc.kiGetVal, hg]
      (try wp_auto)
      -- `err == nil` fails: `oldLease` stays `NoLease` (resolved by `wp_auto`); the key has no
      -- entry in the item map
      have hJnone := mvcc.pendItems_absent ilog pend k hwfL hlenL hcsL hg
      have hJoff : ∀ it : go_etcd_io.etcd.server.v3.lease.LeaseItem, it.Key' ≠ k →
          (mvcc.pendItems ilog pend).lookup it = (mvcc.pendItems ilog pend).lookup it :=
        fun _ _ => rfl
      have hsame : W64 0 = leaseID →
          mvcc.pendItems ilog (pend ++ [.put k v leaseID]) = mvcc.pendItems ilog pend :=
        fun h => mvcc.pendItems_put ilog pend k v leaseID _ (fun _ _ => rfl)
          (by rw [hJnone, ← h, if_pos rfl])
      tw_write (W64 ilog.length) (W64 0 + W64 1)
      have hIk' : (mvcc.pendItems ilog pend).lookup
          ({ Key' := k } : go_etcd_io.etcd.server.v3.lease.LeaseItem) ≠ some leaseID := by
        rw [hJnone]; simp
      -- `if oldLease != lease.NoLease { Detach }`: `oldLease` is `NoLease` (resolved by `wp_auto`)
      -- `if leaseID != lease.NoLease { Attach }`: the first goal is `leaseID == NoLease`
      wp_if_destruct
      · (try wp_auto)
        tw_noattach (mvcc.pendItems ilog pend)
      · (try wp_auto)
        tw_attach (mvcc.pendItems ilog pend)
  ))

set_option maxHeartbeats 400000 in
theorem mvcc.storeTxnWrite.put.wp_proof
    (hGet : mvcc.treeIndex.Get.spec (GF := GF) (hG := hG))
    (hStep : traceutil.Trace.Step.spec (GF := GF) (hG := hG))
    (hNewRev : mvcc.NewRevBytes.spec (GF := GF) (hG := hG))
    (hRevTo : mvcc.RevToBytes.spec (GF := GF) (hG := hG))
    (hMarshal : proto.Marshal.spec (GF := GF) (hG := hG))
    (hPutI : mvcc.treeIndex.Put.spec (GF := GF) (hG := hG))
    (hZapErr : zap.Error.spec (GF := GF) (hG := hG))
    (hLogErr : zap.Logger.Error.spec (GF := GF) (hG := hG)) :
    mvcc.storeTxnWrite.put.spec (GF := GF) (hG := hG) := by
  intro trace tw s γ ilog pend key value k v leaseID L te crev Z w
  wp_start as ⟨Htw, #Hkey, #Hval, %Hklen, %Hkvb, Hown, %Hlease, Htrc, %Hwm⟩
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
  have Hb := HBM
  have Hb63 : pend.length + 1 < 2 ^ 63 := Nat.lt_of_lt_of_le Hb (mvcc.kbPutMax_le _)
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
  have hkvm := mvcc.changeKv_put ilog pend k v leaseID hwfL hlenL hcsL
  (try wp_auto)
  (try rw [hrev])
  -- `rrev := tw.beginRev; if len(tw.changes) > 0 { rrev++ }`
  wp_if_destruct
  · -- a change: the pending revision
    have hpend : pend ≠ [] := by
      intro h; subst h
      rw [hcl] at Hif
      simp at Hif
    clear Hif
    (try wp_auto)
    (try rw [hrev])
    -- `tw.s.kvindex.Get(key, rrev)` by the writer
    ihave Hkn : mvcc.idxKnows γ.idx (.writer ilog pend) $$ [Hw]
    · rw [mvcc.idxKnows_writer]; iexact Hw
    icases mvcc.muHeld_crev_idx s γ crev ti $$ Hmu with ⟨Hcu, Hidxf, Hmub⟩
    (try wp_auto)
    wp_apply (hGet ti γ.idx (.writer ilog pend) key k (W64 (ilog.length : Int)) e0 _ crev)
      $$ [$HtiS $Hti $Hkn $Hkey $Herr $Hcu] as %cs ⟨Hti, Hw, Hcu, -⟩
    · ipureintro; rw [mvcc.IdxKnow.log_writer]
      have h : sint.Z (W64 (ilog.length : Int) : w64) = ilog.length := by
        word
      simp only [List.length_append, List.length_singleton]
      refine ⟨⟨Hcrev.1, by have := Hcrev.2; omega⟩, by omega, by omega⟩
    ihave Hmu := Hmub $$ Hcu Hidxf
    rw [mvcc.idxKnows_writer, mvcc.IdxKnow.log_writer]
    put_tail
  · -- no change yet: `tw.beginRev`, where the index answers as at the pending revision
    have hpend : pend = [] := by
      rw [hcl] at Hif
      apply List.length_eq_zero_iff.1
      have hpz : sint.Z (W64 (pend.length : Int) : w64) = pend.length := by
        unfold sint.Z W64
        rw [BitVec.toInt_ofInt_eq_self (by decide)
          (by rw [show (64 - 1 : Nat) = 63 from rfl]; omega)
          (by rw [show (64 - 1 : Nat) = 63 from rfl]; omega)]
      have h0 : sint.Z (W64 0 : w64) = 0 := by decide
      first
        | (rw [hpz, h0] at Hif; omega)
        | (have h := congrArg sint.Z Hif; rw [hpz, h0] at h; omega)
    clear Hif
    (try wp_auto)
    (try rw [hrev])
    -- `tw.s.kvindex.Get(key, rrev)` by the writer
    ihave Hkn : mvcc.idxKnows γ.idx (.writer ilog pend) $$ [Hw]
    · rw [mvcc.idxKnows_writer]; iexact Hw
    icases mvcc.muHeld_crev_idx s γ crev ti $$ Hmu with ⟨Hcu, Hidxf, Hmub⟩
    (try wp_auto)
    wp_apply (hGet ti γ.idx (.writer ilog pend) key k (W64 ((ilog.length : Int) - 1)) e0 _ crev)
      $$ [$HtiS $Hti $Hkn $Hkey $Herr $Hcu] as %cs ⟨Hti, Hw, Hcu, -⟩
    · ipureintro; rw [mvcc.IdxKnow.log_writer]
      have h1 : sint.Z (W64 ((ilog.length : Int) - 1) : w64) = ilog.length - 1 := by
        have := Hbudget; have := List.length_pos_iff.2 Hne; word
      simp only [List.length_append, List.length_singleton]
      refine ⟨⟨Hcrev.1, by have := Hcrev.2; omega⟩, by omega, by omega⟩
    ihave Hmu := Hmub $$ Hcu Hidxf
    rw [mvcc.idxKnows_writer, mvcc.IdxKnow.log_writer]
    have hgv := kiGetVal_writer_nil ilog k Hne (by rw [← hpend]; exact Hwf') Hlen Hcs
      (GoInterface.ok e0) cs
    rw [← hpend] at hgv
    rw [hgv]
    put_tail

end proof

end EtcdGrove
end Perennial
