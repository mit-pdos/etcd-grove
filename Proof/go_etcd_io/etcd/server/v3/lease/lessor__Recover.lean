/-
Proof of `Spec/go_etcd_io/etcd/server/v3/lease/lessor__Recover.lean`. Lean-first (no Rocq
counterpart); until the lease-expiry plan's S1 (2026-11-04) an axiom at the trust boundary.
(etcd#22861, 2026-11-27) `Recover` holds `initAndRecover`'s body (its proof moved here, into
`Recover.wp_core`) and returns an error; `NewLessor` calls it on the fresh lessor (`wp_proofFresh`).
`wp_core` is the body over an abstract lock: the caller's `Lock` gives the fields, its `Unlock` takes
them back recovered.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.lease.lessor__Recover
public import Spec.go_etcd_io.etcd.server.v3.lease.LeaseExpiredNotifier__Init
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.UnsafeCreateLeaseBucket
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.UnsafeGetAllLeases
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__BatchTx
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__ForceCommit
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__LockOutsideApply
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__UnsafeCreateBucket
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__Unlock
public import Spec.container.heap.Init_
public import Proof.go_etcd_io.etcd.server.v3.lease.QueueLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.BackendBridge
public import Proof.ReceiptTactics
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorRecoverLemmas
public import Proof.go_etcd_io.etcd.server.v3.lease.NotifCell

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.lease lease
open _root_.Perennial.go_etcd_io.etcd.server.v3.storage

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The lessor's fields `Recover` writes, before it: `b`, `rd`, `leaseMap`, `itemMap` at any value,
the notifier `np` and the checkpoint heap. -/
def recoverFieldsPre (lp np : Loc) : IProp GF :=
  iprop(∃ (b0 : GoInterface) (rd0 : GoFunc) (lm0 im0 : Loc) (h : GoSlice) (hx : List (Loc × w64)),
    lF go!"b" lp ↦ b0 ∗ lF go!"rd" lp ↦ rd0 ∗ lF go!"leaseMap" lp ↦ lm0 ∗ lF go!"itemMap" lp ↦ im0 ∗
    lF go!"leaseExpiredNotifier" lp ↦ np ∗ notifierAt np 1 ∗
    lF go!"leaseCheckpointHeap" lp ↦ h ∗ queueAt h hx 1)

/-- The lessor's fields after `Recover`'s body: `b` the backend `be`, `rd`, a fresh map of the
recovered leases (`ls`, one per record), a fresh empty item map, with a receipt of their number. -/
def recoverFieldsPost (lp np be : Loc) (rd : GoFunc) (mt : w64) (recs : List (w64 × w64 × w64))
    (ls : List Loc) : IProp GF :=
  iprop(∃ (lm im : Loc) (h' : GoSlice) (hx' : List (Loc × w64)),
    ⌜ls.length = recs.length⌝ ∗
    lF go!"b" lp ↦ (interface.mkOk (go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #be : GoInterface) ∗
    lF go!"rd" lp ↦ rd ∗
    lF go!"leaseMap" lp ↦ lm ∗ lm ↦$ recMap (recs.zip ls) ∗
    lF go!"itemMap" lp ↦ im ∗ im ↦$ (∅ : GMap LeaseItem w64) ∗
    ([∗list] p ∈ recs.zip ls, recLease mt p.1 p.2) ∗ ⧖ recs.length ∗
    lF go!"leaseExpiredNotifier" lp ↦ np ∗ notifierAt np 1 ∗
    lF go!"leaseCheckpointHeap" lp ↦ h' ∗ queueAt h' hx' 1)

/-- The lock `Recover`'s body takes (`wp_core`): `le.mu.Lock()` gives the fields and an `Unlock` that
takes them back recovered and gives `Q` (a definition, so that the method calls in it stay folded). -/
def recoverLock (lp be : Loc) (rd : GoFunc) (mt : w64) (recs : List (w64 × w64 × w64)) (Q : IProp GF) :
    IProp GF :=
  iprop(∀ Φ : val → IProp GF,
    ((▷ |={⊤}=> ∃ np : Loc, recoverFieldsPre lp np ∗
      ∀ ls : List Loc, recoverFieldsPost lp np be rd mt recs ls -∗
        ∀ Ψ : val → IProp GF, (Q -∗ Ψ #()) -∗
          WP (App (Val ((lF go!"mu" lp) @!! go.GoType.PointerType _root_.Perennial.sync.RWMutex.ty @!!
            go!"Unlock")) (Val #())) {{ Ψ }}) -∗ Φ #()) -∗
    WP (App (Val ((lF go!"mu" lp) @!! go.GoType.PointerType _root_.Perennial.sync.RWMutex.ty @!! go!"Lock"))
      (Val #())) {{ Φ }})

/-- **`Recover`'s body over an abstract lock**: the caller's `le.mu.Lock()` gives the fields
(`recoverFieldsPre`) and a frame `K np`; its `le.mu.Unlock()` takes the frame and the recovered
fields (`recoverFieldsPost`) and gives `Q`. -/
theorem lease.lessor.Recover.wp_core
    (hBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (hLO : backend.batchTxBuffered.LockOutsideApply.spec (GF := GF) (hG := hG))
    (hCB : backend.batchTxBuffered.UnsafeCreateBucket.spec (GF := GF) (hG := hG))
    (hCLB : schema.UnsafeCreateLeaseBucket.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (hGA : schema.UnsafeGetAllLeases.spec (GF := GF) (hG := hG))
    (hUL : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    (hLen : lease.LeaseQueue.Len.spec (GF := GF) (hG := hG))
    (hLess : lease.LeaseQueue.Less.spec (GF := GF) (hG := hG))
    (hSwap : lease.LeaseQueue.Swap.spec (GF := GF) (hG := hG))
    (hPush : lease.LeaseQueue.Push.spec (GF := GF) (hG := hG))
    (hInit : heap.Init_.spec (GF := GF) (hG := hG))
    (hNI : lease.LeaseExpiredNotifier.Init.spec (GF := GF) (hG := hG))
    (hFC : backend.backend.ForceCommit.spec (GF := GF) (hG := hG))
    (lp : Loc) (mt : w64) (rd : GoFunc) (γB : backend.BNames)
    (P : backend.BParams) (W Pk : IProp GF) (be : Loc) (qo : Qp) (S : GoString → Prop)
    (r : GMap GoString backend.BktData) (recs : List (w64 × w64 × w64))
    (Q : IProp GF)
    (hS : S mvcc.leaseName) (hLp : mvcc.leaseParams P)
    (hrecs : backend.bktEnts ((r.lookup mvcc.leaseName).getD ∅) = recs.map leaseRecEnc) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease ∗
        recoverLock lp be rd mt recs Q ∗
        lF go!"minLeaseTTL" lp ↦□ mt ∗
        backend.isBackend γB P W Pk be ∗ backend.bOpen γB qo ∗ ownToks γB.wb 2 ∗
        backend.rbPart γB S r }}
      (App (App (Val (lp @!! go.GoType.PointerType go_etcd_io.etcd.server.v3.lease.lessor.ty @!!
          go!"Recover")) (Val #(interface.mkOk
          (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty) #be)))
        (Val #rd))
    {{ RET #(GoInterface.nil); Q ∗ backend.bOpen γB qo ∗
        backend.rbOwnIn γB S (r.insert mvcc.leaseName ((r.lookup mvcc.leaseName).getD ∅)) }} := by
  wp_start as ⟨HLk, #Hmt, #HB, Ho, Htoks, Hrb⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  wp_auto
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_bind (App (Val ((lF go!"mu" lp) @!! go.GoType.PointerType _root_.Perennial.sync.RWMutex.ty @!! go!"Lock"))
    (Val #()))
  iunfold recoverLock at HLk
  iapply HLk
  iintro HL
  wp_pure_lc Hlc
  imod lc_fupd_elim_later (E := ⊤) $$ Hlc HL with HL
  imod HL with ⟨%np, Hfp, HU⟩
  iunfold recoverFieldsPre at Hfp
  icases Hfp with ⟨%b0, %rd0, %lm0, %im0, %h, %hx, Hb, Hrdw, Hlm, Himw, Hnp, Hnot, Hh, Hhq⟩
  (try wp_auto)
  ihave Hli : (leaseInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hli with ⟨-, -, -, ⟨#Hfor, -⟩, -⟩
  ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Hspkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  ihave Hsi : (go_etcd_io.etcd.server.v3.storage.schema.schemaInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hspkg
  icases Hsi with ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨%bk, #HL, -⟩, -⟩
  ihave #Hbk := mvcc.lease_isBucket hID hName hSafe bk $$ [$Hspkg $HL]
  icases backend.isBackend_b γB P W Pk be $$ HB with ⟨%t', %rt, %db, %lg, -, -, -, -, -, -, -, -,
    -, -, -, %HPw⟩
  obtain ⟨hhas, hRB, hhk⟩ := hLp
  (try wp_auto)
  wp_apply (hBT γB P W Pk be) $$ [$HB] as %t #Ht
  (try wp_auto)
  wp_apply (hLO γB P W Pk be t qo) $$ [$HB $Ht $Ho] as ⟨%st, Hl, %Hfree, ⟨HW, HPk⟩, Ho⟩
  (try wp_auto)
  -- the lease bucket's part apart from the rest
  have hsplit : ∀ n, S n ↔ (n = mvcc.leaseName ∨ (S n ∧ n ≠ mvcc.leaseName)) := by
    intro n; by_cases hn : n = mvcc.leaseName
    · subst hn; exact ⟨fun _ => Or.inl rfl, fun _ => hS⟩
    · exact ⟨fun h => Or.inr ⟨h, hn⟩, fun h => h.elim (fun e => absurd e hn) And.left⟩
  ihave Hrb := (backend.rbPart_set γB S _ r hsplit).1 $$ Hrb
  icases (backend.rbPart_split γB (· = mvcc.leaseName) (fun n => S n ∧ n ≠ mvcc.leaseName) r
    (fun n h1 h2 => h2.2 h1)).1 $$ Hrb with ⟨HrbL, HrbR⟩
  icases backend.batchLocked_rbPart γB P be st (· = mvcc.leaseName) r $$ [$Hl $HrbL]
    with ⟨Hl, HrbL, %Hag⟩
  have hagL : (backend.rbData P st.S).lookup mvcc.leaseName = r.lookup mvcc.leaseName := Hag _ rfl
  have hrp : backend.rbPut (GF := GF) γB P mvcc.leaseBI.name st.S =
      backend.rbPart γB (· = mvcc.leaseName) (backend.rbData P st.S) := by
    unfold backend.rbPut; rw [show mvcc.leaseBI.name = mvcc.leaseName from rfl, hRB]; rfl
  ihave HrbL : backend.rbPut γB P mvcc.leaseBI.name st.S $$ [HrbL]
  · rw [hrp]
    iapply (backend.rbPart_congr γB _ (backend.rbData P st.S) r (fun n hn => Hag n hn)).2 $$ HrbL
  have hlim := HPw.2.2.1
  have hpend : sint.Z st.pend + 1 < 2 ^ 58 := by have := Hfree.2.1; omega
  -- `UnsafeCreateLeaseBucket(tx)`: the bucket present
  wp_apply (hCLB ⟨go.GoType.PointerType backend.batchTxBuffered.ty, #t⟩
      iprop(backend.batchLocked γB P be st ∗ backend.rbPut γB P mvcc.leaseBI.name st.S)
      iprop(backend.batchLocked γB P be (st.create mvcc.leaseBI) ∗
        backend.rbPut γB P mvcc.leaseBI.name (st.create mvcc.leaseBI).S))
    $$ [Hl HrbL] as ⟨Hl, HrbL⟩
  · iframe Hl HrbL
    iintro !> %b0 %Φ' !> ⟨⟨Hl, HrbL⟩, #HL0⟩ HΦ'
    icombine HL HL0 gives %Hb0
    subst Hb0
    wp_apply (hCB γB P W Pk be t st bk mvcc.leaseBI hhas (by decide) (by decide) hpend)
      $$ [$HB $Ht $Hl $Hbk $HrbL] as ⟨Hl, HrbL⟩
    iapply HΦ'; iframe
  (try wp_auto)
  -- the bucket's contents: the part's
  have hSr : st.S.lookup mvcc.leaseName = r.lookup mvcc.leaseName := by
    rw [← hagL, backend.rbData_lookup, hRB]; rfl
  have hS1 : (st.create mvcc.leaseBI).S.lookup mvcc.leaseName =
      some ((r.lookup mvcc.leaseName).getD ∅) := by
    show (if st.S.lookup mvcc.leaseName = none then st.S.insert mvcc.leaseName ∅ else st.S).lookup
      mvcc.leaseName = _
    rw [← hSr]
    rcases hc : st.S.lookup mvcc.leaseName with _ | b
    · simp
    · simp [hc]
  have hbk1 : backend.bktOf (st.create mvcc.leaseBI).S mvcc.leaseBI.name =
      (r.lookup mvcc.leaseName).getD ∅ := by
    unfold backend.bktOf; rw [show mvcc.leaseBI.name = mvcc.leaseName from rfl, hS1]; rfl
  -- `MustUnsafeGetAllLeases(tx)`: the records
  wp_apply (hGA γB P W Pk be t (st.create mvcc.leaseBI) bk mvcc.leaseBI recs
      (by rw [hbk1]; exact hrecs)) $$ [$HB $Ht $Hl $HL $Hbk] as %s ⟨Hl, %ps, Hs, %Hps, Hlps⟩
  (try wp_auto)
  -- the part back, at the bucket present
  have hr1 : ∀ n, n = mvcc.leaseName →
      (backend.rbData P (st.create mvcc.leaseBI).S).lookup n =
        (r.insert mvcc.leaseName ((r.lookup mvcc.leaseName).getD ∅)).lookup n := by
    rintro n rfl
    rw [backend.rbData_lookup, hRB, GMap.lookup_insert]; exact hS1
  ihave HrbL : backend.rbPart γB (· = mvcc.leaseName)
      (r.insert mvcc.leaseName ((r.lookup mvcc.leaseName).getD ∅)) $$ [HrbL]
  · ihave HrbL : backend.rbPart γB (· = mvcc.leaseName)
        (backend.rbData P (st.create mvcc.leaseBI).S) $$ [HrbL]
    · have hrp' : backend.rbPut (GF := GF) γB P mvcc.leaseBI.name (st.create mvcc.leaseBI).S =
          backend.rbPart γB (· = mvcc.leaseName) (backend.rbData P (st.create mvcc.leaseBI).S) := by
        unfold backend.rbPut; rw [show mvcc.leaseBI.name = mvcc.leaseName from rfl, hRB]; rfl
      rw [← hrp']; iExactEq HrbL; rfl
    iapply (backend.rbPart_congr γB _ _ _ hr1).1 $$ HrbL
  ihave HrbR : backend.rbPart γB (fun n => S n ∧ n ≠ mvcc.leaseName)
      (r.insert mvcc.leaseName ((r.lookup mvcc.leaseName).getD ∅)) $$ [HrbR]
  · iapply (backend.rbPart_congr γB _ _ _ (fun n hn => by
      rw [GMap.lookup_insert_ne _ _ (Ne.symm hn.2)])).1 $$ HrbR
  ihave Hrb := (backend.rbPart_split γB (· = mvcc.leaseName) (fun n => S n ∧ n ≠ mvcc.leaseName) _
    (fun n h1 h2 => h2.2 h1)).2 $$ [$HrbL $HrbR]
  ihave Hrb := (backend.rbPart_set γB S _ _ hsplit).2 $$ Hrb
  -- `tx.Unlock()`: nothing the readers see changed; the part idle
  icases (ownToks_add 1 1 γB.wb).1 $$ Htoks with ⟨Hwb1, Hwb2⟩
  ihave Hwb1 : backend.wbTok γB $$ [Hwb1]
  · iunfold backend.wbTok; iexact Hwb1
  ihave Hwb2 : backend.wbTok γB $$ [Hwb2]
  · iunfold backend.wbTok; iexact Hwb2
  have hvs := mvcc.viewSame_create mvcc.leaseBI (backend.viewSame_of_freeOk Hfree)
  have hroom : sint.Z (st.create mvcc.leaseBI).pend + P.hookMax < 2 ^ 58 := by
    have h1 := HPw.2.2.1
    have h2 := HPw.2.2.2.1
    have h3 := Hfree.2.1
    have hpz : sint.Z (st.pend + W64 1) = sint.Z st.pend + 1 := by word
    show sint.Z (st.pend + W64 1) + P.hookMax < 2 ^ 58
    omega
  ihave ⟨#Hth, %Hnw⟩ := backend.viewSame_thin γB P _ hvs
  wp_apply (backend.batchTxBuffered.Unlock.spec_free hUL γB P W Pk be t (st.create mvcc.leaseBI) iprop(True) S
      (r.insert mvcc.leaseName ((r.lookup mvcc.leaseName).getD ∅)) Hfree.2.2.2.2.1 hroom)
    $$ [$HB $Ht $Hl $Hwb1 $Hrb HW HPk] as ⟨-, Hrb⟩
  · ileft; iframe HW HPk Hth; ipureintro; exact Hnw
  (try wp_auto)
  (try wp_auto)
  -- `le.b = b`, `le.rd = rd`, fresh `leaseMap` and `itemMap`
  wp_apply (wp_map_make2 (K := LeaseID) (V := Loc) _ LeaseID.ty (go.GoType.PointerType Lease.ty)) as %lm HM
  (try wp_auto)
  wp_apply (wp_map_make1 (V := w64) LeaseItem.ty LeaseID.ty) as %im HI
  (try wp_auto)
  -- the loop: one lease per record
  ihave Hlps : iprop([∗list] p; x ∈ ps.drop 0; recs.drop 0,
      ∃ v : go_etcd_io.etcd.server.v3.lease.leasepb.Lease, p ↦ v ∗
        ⌜v.ID' = x.1 ∧ v.TTL' = x.2.1 ∧ v.RemainingTTL' = x.2.2⌝) $$ [Hlps]
  · simp only [List.drop_zero]; iexact Hlps
  ihave %Hslen := ownSlice_len s _ _ $$ Hs
  imod preceipt_zero (GF := GF) with #Hr0
  ihave IH : iprop(∃ (n : w64) (lv : Loc) (ls : List Loc),
      "Hi" ∷ i_ptr ↦ n ∗ "Hlpb" ∷ lpb_ptr ↦ lv ∗ "HM" ∷ lm ↦$ recMap ((recs.take (sint.nat n)).zip ls) ∗
      "Hrl" ∷ ([∗list] p ∈ (recs.take (sint.nat n)).zip ls, recLease mt p.1 p.2) ∗
      "#Hr" ∷ ⧖ (sint.nat n) ∗
      "Hlps" ∷ ([∗list] p; x ∈ ps.drop (sint.nat n); recs.drop (sint.nat n),
        ∃ v : go_etcd_io.etcd.server.v3.lease.leasepb.Lease, p ↦ v ∗
          ⌜v.ID' = x.1 ∧ v.TTL' = x.2.1 ∧ v.RemainingTTL' = x.2.2⌝) ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z s.len ∧ ls.length = sint.nat n⌝)
      $$ [i lpb HM Hlps]
  · iexists W64 0, _, []
    have h0 : sint.nat (W64 0) = 0 := by word
    rw [h0]
    simp only [List.take_zero, List.zip_nil_left, recMapFrom, List.foldl_nil]
    iframe i lpb HM Hlps Hr0
    isplitr
    · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; itrivial
    ipureintro; refine ⟨by word, by word, rfl⟩
  wp_for IH
  wp_if_destruct
  · have Hlt : sint.nat n < ps.length := by rw [Hslen.1]; word
    have Hlt' : sint.nat n < recs.length := by rw [← Hps]; exact Hlt
    have Hbnd' : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z s.len := ⟨Hn.1, Hif⟩
    simp only [Hbnd', _root_.and_self]
    have h1 : sint.nat (n + W64 1) = sint.nat n + 1 := by word
    have hb1 : 0 ≤ sint.Z (n + W64 1) ∧ sint.Z (n + W64 1) ≤ sint.Z s.len := by
      constructor <;> word
    wp_apply wp_load_slice_index s (sint.Z n) ps (DFrac.own 1) (ps[sint.nat n]'Hlt) Hn.1
      $$ [Hs] as Hs
    · iframe; ipureintro
      rw [show (sint.Z n).toNat = sint.nat n by word]; exact List.getElem?_eq_getElem Hlt
    rw [List.drop_eq_getElem_cons Hlt, List.drop_eq_getElem_cons Hlt']
    icases Hlps with ⟨⟨%v, Hv, %Hvx⟩, Hlps⟩
    iStructNamedPrefix Hv "p"
    (try wp_auto)
    -- `if lpb.TTL < le.minLeaseTTL { lpb.TTL = le.minLeaseTTL }`
    wp_join iprop(le_ptr ↦ lp ∗ lpb_ptr ↦ (ps[sint.nat n]'Hlt) ∗
        structFieldRef go_etcd_io.etcd.server.v3.lease.leasepb.Lease go!"TTL" (ps[sint.nat n]'Hlt) ↦
          grantTTL mt v.TTL') with [le Hlpb pTTL] as ⟨le, Hlpb, pTTL⟩
    · (try wp_auto)
      unfold grantTTL; rw [if_pos (by assumption)]
      iframe le Hlpb
      iexact pTTL
    · unfold grantTTL; rw [if_neg (by assumption)]
      iframe le Hlpb
      iexact pTTL
    wp_apply +noauto wp_map_make1 (K := LeaseItem) (V := Unit) as %sm Hsm
    wp_raise_receipt Hr
    wp_apply chan.wp_make1 (V := Unit) as %c %γc ⟨#Hch, -, Hown⟩
    -- (prove-ps2-renew) `revokec` a close-once channel: its invariant and its close token
    imod (token_alloc (GF := GF)) with ⟨%γt, Htok⟩
    imod (inv_alloc onceChanN ⊤ (onceChanInv γc γt)) $$ [Hown] with #Hci
    · inext; iunfold onceChanInv; iexists .Idle; dsimp only; iframe Hown
    (try wp_auto)
    irename «$r0» => Hl
    generalize «$r0_ptr» = l at *
    ihave %Hnn := typedPointsto_not_null _ _ _ $$ Hl
    iStructNamedPrefix Hl "l"
    wp_apply (wp_mapInsert LeaseID.ty lm _ v.ID' l) $$ HM as HM
    wp_for_post
    iframe
    iexists n + W64 1, _, ls ++ [l]
    have htk : recs.take (sint.nat n + 1) = recs.take (sint.nat n) ++ [recs[sint.nat n]'Hlt'] :=
      List.take_succ_eq_append_getElem Hlt'
    have hlen : (recs.take (sint.nat n)).length = ls.length := by
      rw [List.length_take, Hn.2.2]; omega
    have hz : (recs.take (sint.nat n + 1)).zip (ls ++ [l]) =
        (recs.take (sint.nat n)).zip ls ++ [(recs[sint.nat n]'Hlt', l)] := by
      rw [htk, List.zip_append hlen]; rfl
    rw [h1, hz]
    have hM : recMap ((recs.take (sint.nat n)).zip ls ++ [(recs[sint.nat n]'Hlt', l)]) =
        (recMap ((recs.take (sint.nat n)).zip ls)).insert v.ID' l := by
      simp only [recMapFrom, List.foldl_append, List.foldl_cons, List.foldl_nil, Hvx.1]
    rw [hM]
    iframe Hi HM Hr Hlpb Hlps
    isplitl [Hrl lID lttl lremainingTTL lexpiryMu lexpiry lmu litemSet lrevokec Hsm Htok]
    · iapply (BigSepL.bigSepL_snoc (PROP := IProp GF)).2
      iframe Hrl
      iunfold recLease
      simp only [← Hvx.1, ← Hvx.2.1, ← Hvx.2.2]
      iframe lID lttl lremainingTTL lexpiryMu lexpiry lmu
      isplitr
      · ipureintro; exact Hnn
      isplitl [litemSet Hsm]
      · iexists sm; iframe
      iexists c; iframe lrevokec
      iunfold revokeCloser
      iexists γt; iframe Htok
      iunfold onceRecv
      iexists γc; iframe Hch Hci
    ipureintro
    refine ⟨hb1.1, hb1.2, by simp [Hn.2.2]⟩
  · have hnl : sint.nat n = recs.length := by rw [← Hps, Hslen.1]; word
    rw [hnl, List.take_of_length_le (Nat.le_refl _)]
    (try wp_auto)
    -- `le.leaseExpiredNotifier.Init()`
    wp_apply (hNI np) $$ [$Hnot] as Hnot
    -- `heap.Init(&le.leaseCheckpointHeap)`
    ihave #Hheap : isPkgInit (PROP := IProp GF) pkg_id.container.heap $$ []
    · iPkgInit
    ihave #Hiface := queue_heapIface hLen hLess hSwap hPush (lF go!"leaseCheckpointHeap" lp)
      $$ Hpkg
    wp_apply (hInit (Loc × w64) (interface.mk (go.GoType.PointerType LeaseQueue.ty)
        #(lF go!"leaseCheckpointHeap" lp)) (queueHeap (lF go!"leaseCheckpointHeap" lp)) queueElem hx)
      $$ [$Hheap $Hiface Hh Hhq] as ⟨%ys, Hys, -⟩
    · iunfold queueHeap; iexists h; iframe
    iunfold queueHeap at Hys
    icases Hys with ⟨%h', Hh, Hhq⟩
    -- `le.b.ForceCommit()`
    ihave #Hcr := backend.commitReq_true (GF := GF) γB P Pk be
    wp_apply (hFC γB P W Pk be qo iprop(True) iprop(True)) $$ [$HB $Ho $Hwb2 $Hcr] as ⟨Ho, -⟩
    ihave HU := HU $$ %ls [Hb Hrdw Hlm HM Himw HI Hrl Hnp Hnot Hh Hhq]
    · iunfold recoverFieldsPost
      iexists lm, im, h', ys
      iframe
      isplitr
      · ipureintro; rw [Hn.2.2, hnl]
      rw [← hnl]; iexact Hr
    wp_bind (App (Val ((lF go!"mu" lp) @!! go.GoType.PointerType _root_.Perennial.sync.RWMutex.ty @!!
      go!"Unlock")) (Val #()))
    iapply HU
    iintro HQ
    (try wp_auto)
    iapply HΦ
    iframe

theorem lease.lessor.Recover.wp_proof
    (hBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (hLO : backend.batchTxBuffered.LockOutsideApply.spec (GF := GF) (hG := hG))
    (hCB : backend.batchTxBuffered.UnsafeCreateBucket.spec (GF := GF) (hG := hG))
    (hCLB : schema.UnsafeCreateLeaseBucket.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (hGA : schema.UnsafeGetAllLeases.spec (GF := GF) (hG := hG))
    (hUL : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    (hLen : lease.LeaseQueue.Len.spec (GF := GF) (hG := hG))
    (hLess : lease.LeaseQueue.Less.spec (GF := GF) (hG := hG))
    (hSwap : lease.LeaseQueue.Swap.spec (GF := GF) (hG := hG))
    (hPush : lease.LeaseQueue.Push.spec (GF := GF) (hG := hG))
    (hInit : heap.Init_.spec (GF := GF) (hG := hG))
    (hNI : lease.LeaseExpiredNotifier.Init.spec (GF := GF) (hG := hG))
    (hFC : backend.backend.ForceCommit.spec (GF := GF) (hG := hG)) :
    lease.lessor.Recover.spec (GF := GF) (hG := hG) := by
  intro lp γl oldbe d W Pk qo S r rd rd0 L I mono recs U reqOf Lr hS hLp hrecs hmono hU hrq hLr
  wp_start_folded as ⟨#Hinv, #Hcfg, #Hmode, HUo, #Hrq, Hbo, Hown, Hrvk, Hro, #Hgr, #HB, Ho, Htoks, Hrb⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hinv' := Hinv
  iunfold lessorInv at Hinv'
  icases Hinv' with ⟨%Hlp, #Hpin, #Hmu, #Hrd⟩
  ihave #Hcfg' := Hcfg
  iunfold lessorCfg at Hcfg'
  icases Hcfg' with ⟨%mt, %cpp, %cl, %ci, %lg, %rr, #Hmt, -, -, -, -, -, -, -⟩
  have hS' : S mvcc.leaseName := hS
  have hrecs' : backend.bktEnts ((r.lookup mvcc.leaseName).getD ∅) = recs.map leaseRecEnc := hrecs
  wp_apply (lease.lessor.Recover.wp_core hBT hLO hCB hCLB hID hName hSafe hGA hUL hLen hLess hSwap hPush hInit hNI hFC lp mt rd d.γB d.P W Pk d.be qo S r recs
      (Q := iprop(lease.lessorBeOn lp d.be ∗ lease.leaseOwn γl Lr ∅ ∗
        (if recs = [] then iprop(True) else lease.leaseEver γl (U ++ recs.map (·.1))) ∗
        □ ([∗list] x ∈ recs, lease.leaseReqIs γl x.1 (reqOf x.1)) ∗
        lease.leaseRevokers γl Lr ∗ lease.rdOwn γl rd ∗
        ∃ (i : Nat) (ls : List Loc) (mt : w64), ⌜ls.length = recs.length⌝ ∗
          lease.lF go!"minLeaseTTL" lp ↦□ mt ∗
          lease.lessorAt γl i (lease.recMap (recs.zip ls), ∅, lease.recTTLs mt recs)))
      hS' hLp hrecs')
    $$ [$Hpkg $Hmt $HB $Ho $Htoks $Hrb HUo Hbo Hown Hrvk Hro]
    as ⟨HQ, Ho, Hrb⟩
  · iunfold recoverLock
    -- `le.mu.Lock()`: the fields, the frame kept for `Unlock`
    iintro %Φ' HΦ'
    wp_apply sync.RWMutex.wp_Lock_guard $$ [$Hmu] as ⟨Hlk, HR⟩
    iapply HΦ'
    inext
    iunfold lessorMu at HR
    icases HR with ⟨%lm, %im, %M, %I', %rd1, %L', Hlm, HM, Him, HI, Hrdf, Ha, Hg, %HL, #Hsz, #Hls,
      Hx, Hhist⟩
    iunfold leaseOwn at Hown; iunfold leaseOwnW at Hown
    icases Hown with ⟨Hown, Hcls⟩
    ihave %Hag := leaseFrag_agree γl _ _ _ _ $$ [$Hown $Hg]
    subst Hag
    iunfold lessorExtra at Hx
    icases Hx with ⟨%dc, %np, %h, %hx, %bl, Hdc, Hnp, Hnot, Hh, Hhq, Hcp, -, Hbl, Hdt⟩
    imod (notif_wopen lp γl np ⊤ (fun _ _ => CoPset.mem_full)) $$ [$Hnp $Hnot] with ⟨Hnp, Hnot, Hntk⟩
    iunfold leaseClosers at Hcls
    icases Hcls with ⟨%lp', %γga, %γcl, %C, %im0, #Hp, %HC, Him0, HI0, -, -, Hcs, Hch⟩
    -- `le.b`, `le.rd`, `le.itemMap`: the two halves made whole
    iunfold lessorBeOn at Hbo
    icases ptsto_halves_combine _ _ _ $$ [Hbo Hbl] with ⟨-, Hb⟩
    · iframe
    iunfold rdOwn at Hro
    icases Hro with ⟨%lp2, #Hpin2, Hro⟩
    ihave %Hlp2 := lessorPin_agree γl lp lp2 $$ [$Hpin $Hpin2]
    subst Hlp2
    icases ptsto_halves_combine _ _ _ $$ [Hro Hrdf] with ⟨-, Hrdw⟩
    · iframe
    ihave #Hpin3 : lessorPin γl lp' $$ []
    · iunfold lessorPin; iexists γga, γcl; iexact Hp
    ihave %Hlp3 := lessorPin_agree γl lp lp' $$ [$Hpin $Hpin3]
    subst Hlp3
    icases ptsto_halves_combine _ _ _ $$ [Him0 Him] with ⟨-, Himw⟩
    · iframe

    imodintro
    iexists np
    isplitl [Hb Hrdw Hlm Himw Hnp Hnot Hh Hhq]
    · iunfold recoverFieldsPre
      iexists _, _, _, _, h, hx
      iframe
    -- `le.mu.Unlock()`: the recovered leases in place of the old ones
    iintro %ls Hfp %Φ'' HΦ''
    iunfold recoverFieldsPost at Hfp
    icases Hfp with ⟨%lm', %im', %h', %hx', %Hlen, Hb, Hrdw, Hlm, HM', Himw, HI', Hrl, #Hr, Hnp, Hnot, Hh,
      Hhq⟩
    (try wp_auto)
    -- the ghost step: the recovered leases in place of the old ones
    have hfst : (recs.zip ls).map Prod.fst = recs := List.map_fst_zip (by omega)
    have hids : (recs.zip ls).map (·.1.1) = recs.map (·.1) := by
      calc (recs.zip ls).map (·.1.1) = ((recs.zip ls).map Prod.fst).map (·.1) := by
            rw [List.map_map]; rfl
        _ = recs.map (·.1) := by rw [hfst]
    have hnd : ((recs.zip ls).map (·.1.1)).Nodup := by
      rw [hids]; exact leaseRecs_nodup _ recs hrecs
    have hmono' : mono = true → ∀ id ∈ L, id ∈ (recs.zip ls).map (·.1.1) := by
      rw [hids]; exact hmono
    ihave #Hgr' : iprop([∗list] id ∈ (recs.zip ls).map (·.1.1), leaseGranted (GF := GF) γl id) $$ []
    · rw [hids]; iexact Hgr
    icases ptsto_halves_split _ _ $$ Himw with ⟨Himw, Himw'⟩
    icases ownMap_halves_split im' (∅ : GMap LeaseItem w64) $$ HI' with ⟨HI', HI''⟩
    iapply fupd_wp
    ihave HUo : iprop(⌜recs.zip ls = []⌝ ∨ leaseEver (GF := GF) γl U) $$ [HUo]
    · by_cases hr : recs = []
      · ileft; ipureintro; rw [hr]; rfl
      · irevert HUo; rw [if_neg hr]; iintro HUo
        iright; iexact HUo
    ihave #Hrq' : iprop([∗list] id ∈ (recs.zip ls).map (·.1.1),
        ⌜id ∉ U⌝ ∨ leaseReqIs (GF := GF) γl id (reqOf id)) $$ []
    · rw [hids, BigSepL.bigSepL_map (fun x : w64 × w64 × w64 => x.1)
        (Φ := fun _ id => iprop(⌜id ∉ U⌝ ∨ leaseReqIs (GF := GF) γl id (reqOf id)))]
      iexact Hrq
    imod closers_recover γl lp lp L M C I I' mono mt (recs.zip ls) im' γga γcl ⊤
        (fun _ _ => CoPset.mem_full) HL hnd hmono' U (by rw [hids]; exact hU) reqOf
        (fun p hp => hrq p.1 (List.of_mem_zip hp).1)
      $$ [$Hrd $Hmode $HUo $Hrq' $Ha $Hg $Hown $Hp $Hcs $Hch $Hhist $Hrvk $Himw' $HI'' $Hgr' $Hrl]
      with ⟨Ha, Hg, Hown, Hrvk, Hhist, #Hlos, Hmetas, HUo, #HrqOut, %i, #Hat⟩
    -- (S2–S4, Q-S7) the live set in the caller's order
    have hLr' : Lr.Perm ((recs.zip ls).map (·.1.1)) := by rw [hids]; exact hLr
    imod lessor_live_perm γl lp _ Lr _ ∅ hLr' $$ [$Ha $Hg $Hown $Hrvk] with ⟨Ha, Hg, Hown, Hrvk⟩
    ihave HUo : iprop(if recs = [] then iprop(True)
        else leaseEver (GF := GF) γl (U ++ (recs.zip ls).map (·.1.1))) $$ [HUo]
    · by_cases hr : recs = []
      · rw [if_pos hr]; itrivial
      · rw [if_neg hr]
        icases HUo with (%Hx | HUo)
        · have := congrArg List.length Hx
          rw [List.length_zip, Hlen, Nat.min_self] at this
          exact absurd (List.length_eq_zero_iff.1 this) hr
        · iexact HUo
    imodintro
    ihave #Hsz' : ⧖ (GMap.size (recMap (recs.zip ls))) $$ []
    · iapply (preceipt_mono (GF := GF) (m := GMap.size (recMap (recs.zip ls)))
        (n := recs.length) ?_) $$ Hr
      have := recMap_size (recs.zip ls)
      rw [List.length_zip] at this
      omega
    icases ptsto_halves_split _ _ $$ Hb with ⟨Hb, Hbl⟩
    icases ptsto_halves_split _ _ $$ Hrdw with ⟨Hrdw, Hrdf⟩
    imod (notif_wclose lp γl np ⊤ (fun _ _ => CoPset.mem_full)) $$ [$Hnp $Hnot $Hntk] with ⟨Hnp, Hnot⟩
    ihave Hx : lessorExtra lp γl (recMap (recs.zip ls)) 1 $$ [Hdc Hnp Hnot Hh Hhq Hcp Hmetas Hbl Hdt]
    · iunfold lessorExtra; iexists dc, np, h', hx', _; iframe

    wp_apply sync.RWMutex.wp_Unlock_guard $$ [$Hlk Hlm HM' Himw HI' Hrdf Ha Hg Hx Hhist]
    · iframe #
      inext
      iunfold lessorMu
      iexists lm', im', recMap (recs.zip ls), ∅, rd, Lr
      iframe
      iframe Hsz' Hlos
      ipureintro; intro x; rw [hLr'.mem_iff]; exact (recMap_isSome _ x).symm

    (try wp_auto)
    iapply HΦ''
    ihave #HrqR : iprop([∗list] x ∈ recs, leaseReqIs (GF := GF) γl x.1 (reqOf x.1)) $$ []
    · rw [← BigSepL.bigSepL_map (fun x : w64 × w64 × w64 => x.1)
        (Φ := fun _ id => leaseReqIs (GF := GF) γl id (reqOf id)), ← hids]
      iexact HrqOut

    rw [← hids]
    iframe Hown Hrvk HUo HrqR
    isplitl [Hb]
    · iunfold lessorBeOn; iexact Hb
    isplitl [Hrdw]
    · iunfold rdOwn; iexists lp; iframe Hpin Hrdw
    iexists i, ls, mt
    iframe Hmt
    isplitr
    · ipureintro; exact Hlen
    have hσ : recSnap mt (recs.zip ls) = (recMap (recs.zip ls), ∅, recTTLs mt recs) := by
      unfold recSnap; rw [hfst]
    rw [← hσ]
    iexact Hat
  icases HQ with ⟨Hq1, Hq2, Hq3, #Hq4, Hq5, Hq6, Hq7⟩
  iapply HΦ
  iframe Hq1 Hq2 Hq3 Hq4 Hq5 Hq6 Hq7 Ho
  rw [show (go!"lease" : GoString) = mvcc.leaseName from rfl]; iexact Hrb

/-- **`Recover` on the fresh lessor** (`NewLessor`'s call): its lock made here, at the protocol level
(`init_RWMutex`), taken and released by `Lock` and `Unlock`'s logically atomic specs. -/
theorem lease.lessor.Recover.wp_proofFresh
    (hBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (hLO : backend.batchTxBuffered.LockOutsideApply.spec (GF := GF) (hG := hG))
    (hCB : backend.batchTxBuffered.UnsafeCreateBucket.spec (GF := GF) (hG := hG))
    (hCLB : schema.UnsafeCreateLeaseBucket.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (hGA : schema.UnsafeGetAllLeases.spec (GF := GF) (hG := hG))
    (hUL : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    (hLen : lease.LeaseQueue.Len.spec (GF := GF) (hG := hG))
    (hLess : lease.LeaseQueue.Less.spec (GF := GF) (hG := hG))
    (hSwap : lease.LeaseQueue.Swap.spec (GF := GF) (hG := hG))
    (hPush : lease.LeaseQueue.Push.spec (GF := GF) (hG := hG))
    (hInit : heap.Init_.spec (GF := GF) (hG := hG))
    (hNI : lease.LeaseExpiredNotifier.Init.spec (GF := GF) (hG := hG))
    (hFC : backend.backend.ForceCommit.spec (GF := GF) (hG := hG))  :
    lease.lessor.Recover.specFresh (GF := GF) (hG := hG) := by
  intro lp np h hx mt lm0 im0 b0 rd0 rd γB P W Pk be qo S r recs hS hLp hrecs
  wp_start_folded as ⟨Hmu, Hb, Hrd, Hlm, Him, #Hmt, Hnpf, Hnot, Hhf, Hhq, #HB, Ho, Htoks, Hrb⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  imod (sync.rwmutex.init_RWMutex (E := ⊤) (nroot.@"rw") (lF go!"mu" lp)) $$ Hmu
    with ⟨%γm, #His, Hst, Hrtoks⟩
  wp_apply (lease.lessor.Recover.wp_core hBT hLO hCB hCLB hID hName hSafe hGA hUL hLen hLess hSwap hPush hInit hNI hFC lp mt rd γB P W Pk be qo S r recs
      (Q := iprop(sync.rwmutex.ownRWMutex γm (.RLocked 0) ∗
        ∃ ls : List Loc, recoverFieldsPost lp np be rd mt recs ls))
      hS hLp hrecs)
    $$ [$Hpkg $Hmt $HB $Ho $Htoks $Hrb Hst Hb Hrd Hlm Him Hnpf Hnot Hhf Hhq]
    as ⟨⟨Hst, %ls, Hfp⟩, Ho, Hrb⟩
  · iunfold recoverLock
    iintro %Φ' HΦ'
    -- `le.mu.Lock()` on the lock this thread alone holds
    wp_apply_core (sync.rwmutex.RWMutex.wp_Lock γm (lF go!"mu" lp) (nroot.@"rw")) $$ [] [-]
    · iframe #
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hmask
    iexists _
    iframe Hst
    iintro %_ Hst
    imod Hmask with _
    imodintro
    iapply HΦ'
    inext
    imodintro
    iexists np
    isplitl [Hb Hrd Hlm Him Hnpf Hnot Hhf Hhq]
    · iunfold recoverFieldsPre
      iexists _, _, _, _, h, hx
      iframe
    iintro %ls Hfp %Ψ HΨ
    -- `le.mu.Unlock()`
    wp_apply_core (sync.rwmutex.RWMutex.wp_Unlock γm (lF go!"mu" lp) (nroot.@"rw")) $$ [] [-]
    · iframe #
    iapply fupd_mask_intro Std.LawfulSet.empty_subset
    iintro Hmask
    iframe Hst
    iintro Hst
    imod Hmask with _
    imodintro
    iapply HΨ
    iframe Hst
    iexists ls
    iexact Hfp
  iunfold recoverFieldsPost at Hfp
  icases Hfp with ⟨%lm, %im, %h', %hx', %Hlen, Hb, Hrd, Hlm, HM, Him, HI, Hrl, #Hr, Hnpf, Hnot, Hhf, Hhq⟩
  iapply HΦ
  iexists lm, im, ls, h', hx', γm
  iframe
  iframe His Hr
  ipureintro; exact Hlen

end proof

end EtcdGrove
end Perennial
