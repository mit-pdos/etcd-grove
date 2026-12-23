/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__ApplyLeasePrimary.lean` (lease timing S5
stage B, #90, 2026-12-06; the first slice, safety; the fork at `7da211ad`, lease-fix3): the backend's batch
transaction (`s.Backend()`, the apply thread's backend `d` by its share of `E.γbe`), the claim record's read and
write under its lock (2026-12-07, ledger 2026-12-07: `LockInsideApply` under the caller's critical-section contract,
the server's `srvBeHooked` contract of `d` at `E.Pk d`; `schema.UnsafeReadLeasePrimaryClaim`'s read of the batch
transaction, `bt_claimRange`; `schema.UnsafeUpdateLeasePrimaryClaim`'s put of the next number, the backend's
`UnsafePut` of an untracked, non-hook key of the hooks' bucket `Meta`; `Unlock`, nothing the readers see changed,
one write-back), then the claim stored into `leaseClaimLatest` (a fresh read-only `leaseClaim`), and
`leasePromote` at this member's claim, else `leaseDemote`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__ApplyLeasePrimary
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Backend
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__MemberID
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeasePrimaryCall
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__leaseDemote
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__BatchTx
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__ForceCommit
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__LockInsideApply
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__UnsafePut
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__UnsafeRange
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.UnsafeReadLeasePrimaryClaim
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.UnsafeUpdateLeasePrimaryClaim
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.UnlockBare
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.MemberBkts
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeasePrimaryOps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MetaReadAnyBackend
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ClaimKeyTie
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.ApiLaws

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The batch transaction's raw read of the lease-primary claim**, holding its lock (`batchLocked γ P b st`,
the token, unchanged): no value or one, any bytes, readable while the lock is held (`claimRangeSpec`, persistently; as
`rt_claimRange` for the shared read transaction). -/
theorem ApplyLeasePrimary.bt_claimRange
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (γ : backend.BNames) (P : backend.BParams) (W Pk : IProp GF) (b t : Loc) (st : backend.BSess) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      backend.isBackend γ P W Pk b ∗ backend.bF go!"batchTx" b ↦□ t ⊢
      □ claimRangeSpec ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty, #t⟩
        (backend.batchLocked γ P b st) := by
  iintro ⟨#Hpkg, #Hsch, #Hb, #Ht⟩
  imodintro
  unfold claimRangeSpec
  iintro %bk %key %Φ #HM #Hkey Hl HΦ
  ihave #Hbk := mvcc.meta_isBucket hID hName hSafe bk $$ [$Hsch $HM]
  ihave #Hnil : (slice.nil ↦*□ ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  iapply wp_fupd
  wp_apply (hUR γ P W Pk (fun _ => iprop(True)) b t st bk mvcc.metaBI key slice.nil go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes [] DFrac.discard
      DFrac.discard (W64 0) (by simp) false)
    $$ [$Hb $Ht $Hl $Hbk $Hkey $Hnil] as %ks %vs ⟨Hl, -, -, Hout, #Hcap⟩
  irevert Hout
  rw [backend.cursorRange_single _ _ _ (backend.bktEnts_sorted _), backend.lastVal_bktEnts]
  split
  next v _ =>
    iintro Hout
    imod backend.kvsOutRd_single _ _ st.tx ks vs go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes v $$ Hout
      with ⟨%ksl, %vsl, -, -, #Hv, #Hrv1⟩
    imodintro
    iapply HΦ $$ %ks %vs
    isplitr [Hl]
    · unfold svValsA
      iexists [vsl]
      iframe Hv
      iright
      iexists vsl, []
      isplitr
      · ipureintro; rfl
      iintro !> Hl
      ihave Hc := Hcap $$ %vsl %v %st Hrv1 Hl
      ihave Hc2 := Hc $$ []
      · ipureintro; exact ⟨rfl, rfl⟩
      icases Hc2 with ⟨%dq, Hs, Hcl⟩
      iexists dq, v
      iframe Hs
      iexact Hcl
    · iexact Hl
  next _ =>
    iintro Hout
    imod backend.kvsOutRd_nil _ _ st.tx ks vs $$ Hout with ⟨-, #Hv⟩
    imodintro
    iapply HΦ $$ %ks %vs
    isplitr [Hl]
    · unfold svValsA
      iexists []
      iframe Hv
      ileft
      ipureintro; rfl
    · iexact Hl

set_option maxHeartbeats 2000000 in
theorem EtcdServer.ApplyLeasePrimary.wp_proofAt
    (recorded : Bool) (row : LeaseSpenderRow GF) (hraw : recorded = false → row = spRow)
    (hB : EtcdServer.Backend.spec (GF := GF) (hG := hG))
    (hBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (hLI : backend.batchTxBuffered.LockInsideApply.spec (GF := GF) (hG := hG))
    (hUR : schema.UnsafeReadLeasePrimaryClaim.spec (GF := GF) (hG := hG))
    (hRg : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hUU : schema.UnsafeUpdateLeasePrimaryClaim.spec (GF := GF) (hG := hG))
    (hUP : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUL : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (hM : EtcdServer.MemberID.spec (GF := GF) (hG := hG))
    (hP : EtcdServer.leasePromote.specAt (GF := GF) (hG := hG) recorded)
    (hD : EtcdServer.leaseDemote.spec (GF := GF) (hG := hG))
    (hU64 : binary.bigEndian.Uint64.spec (GF := GF) (hG := hG))
    (hFC : backend.backend.ForceCommit.spec (GF := GF) (hG := hG)) :
    EtcdServer.ApplyLeasePrimary.specAt (GF := GF) (hG := hG) recorded row := by
  intro PrW TMs TMh R hTM s γk γ ci cl E γr member d dq c Pre Q Post q L
  wp_start as ⟨#Hbh, #HR, %hfnn, #Hlf, #Hainv, Hch, Hck, ⟨%nok, Hok⟩, Hbr, Htt, Hep, %Hnw, Htie, Hkey, #Hhk, Hwt, Hwt2, Hrt, Hcs, HLL, Hev⟩
  iunfold srvLeaseFacts at Hlf
  icases Hlf with ⟨%l, %id, %lon, #Hci, #Hcf, #Hl, #Hlok, #Hmid, #Hlead⟩
  -- (ruling 1) the apply thread's epoch half, at the lessor field's `l`
  iunfold srvLessorEpochAt at Hep
  icases Hep with ⟨%l', %ε, #Hl', Hep, #Hpool, %Hεc, Hrv⟩
  icombine Hl Hl' gives %Hll
  subst Hll
  -- the server's backend contract (`srvBeHooked`): `d` is the environment's backend
  iunfold srvBeHooked at Hbh
  icases Hbh with ⟨%B, %bh, %lgh, %gx, %HBp, -, -, -, #HBe, -⟩
  ihave %HdB : ⌜d = B⌝ $$ [Htie]
  · rw [HBp.1]; iunfold srvBkTie at Htie; iexact Htie
  subst HdB
  obtain ⟨hTie, hKeys, -, hPkd, -, -, hγck, hγok, -⟩ := HBp
  ihave #HBd : backend.isBackend d.γB d.P (mvcc.api.mvccW gx) (E.Pk d) d.be PrW $$ []
  · rw [hPkd]; iapply (srvHookLock_backend _ _ _ _ _ _ PrW _); iexact HBe
  ihave ⟨#Hev, Hforce⟩ := primaryEvidence_open s recorded row γk E.lg member (c + W64 1) L
    (mvcc.api.mvccLeases E.γ) d Post (mvcc.api.mvccW gx) (E.Pk d) PrW hraw $$ [$Hev $HBd]
  ihave #Pbe : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Psc : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  iunfold apply.cPreLP at Hcs
  icases Hcs with ⟨HPre, Hrun, Hacc⟩
  wp_auto
  -- `s.Backend()`: `d`'s, by the apply thread's share of `E.γbe`
  wp_apply (hB s E.γbe E.γlv (some (dq, bkKey d))) $$ [Hbr Hkey] as %b ⟨Hbr, Hkey, %d', ⟨%Hb, %Hk⟩, -⟩
  · iframe #; iframe Hbr; iexact Hkey
  have hk : bkKey d = bkKey d' := Hk _ rfl
  have hbe : d'.be = d.be := (congrArg Prod.snd hk).symm
  subst Hb
  rw [hbe]
  (try wp_auto)
  wp_apply (hBT d.γB d.P (mvcc.api.mvccW gx) (E.Pk d) PrW d.be) $$ [] as %tx #Htx
  · iframe #
  -- the basic steps only (`wp_auto` would go into `LockInsideApply`'s body)
  repeat (first | wp_pure | wp_load | wp_store | wp_alloc_auto)
  -- `tx.LockInsideApply()`: the hook's triple from the caller's contract
  ihave Hrun := mvcc.api.hookRun_lent (GF := GF) (E.Pk d) E.f Pre Q _ hfnn $$ Hrun
  iunfold apply.bkRT at Hrt
  icases Hrt with ⟨Hrd, Ho⟩
  wp_apply (hLI d.γB d.P (mvcc.api.mvccW gx) (E.Pk d) PrW d.be tx backend.rdOpen DFrac.discard E.f Pre Q)
    $$ [$Pbe $HBd $Htx $Ho $Hhk $HPre Hrun] as ⟨%st, Hlk, %Hfree, HW, HQ, HprW, Ho, -⟩
  · iright
    isplitr
    · ipureintro; exact hfnn
    iexact Hrun
  -- (2026-12-14, #84 7703922381) the contract's accessor on `Q` (`apply.lpCl`, at the claim `c` the thread holds):
  -- the claim the hook keys see is `c`, and their client half at `st`, lent until the put
  iunfold apply.lpCl at Hacc
  imod Hacc $$ %st Hlk HQ Hck with ⟨%Hc, Hlk, Hhk, Hck, Hcont⟩
  repeat (first | wp_pure | wp_load | wp_store | wp_alloc_auto)
  icases backend.isBackend_b d.γB d.P (mvcc.api.mvccW gx) (E.Pk d) d.be PrW $$ HBd with ⟨%t', %rt, %db, %lg', -, -, -, -, -,
    -, -, -, -, -, -, %HPw⟩
  have hlim := HPw.2.2.1
  have hp0 := Hfree.2.1
  -- the claim's key: `Meta`'s, untracked, (claim tie step 4, ledger 2026-12-08) a hook key, no compaction key
  have hhas : d.P.has mvcc.metaBI := hKeys.1
  have hHB : d.P.HB mvcc.metaBI.name = true := hKeys.2.1
  have hRB : d.P.RB mvcc.metaBI.name = false := hKeys.2.2.2.2.2.2.1
  have hSB : d.P.SB mvcc.metaBI.name = false := schema.kb_SB d _ (by decide)
  have hHK : d.P.HK mvcc.metaBI.name go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true := by
    simp only [mvcc.KBReal.P]; decide
  have hk : d.P.hk mvcc.metaBI.name go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true := by
    unfold backend.BParams.hk; rw [hHB, hHK]; try rfl
  -- (G1(a) part 2) the claim key an open-value key: its put takes the client's half of the flag
  have ho : d.P.ok mvcc.metaBI.name go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true := by
    unfold backend.BParams.ok backend.BParams.hk backend.okKey
    simp only [mvcc.KBReal.P]
    decide
  have hput : ∀ S, backend.hkPut (GF := GF) d.γB d.P mvcc.metaBI.name
      go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes S =
      iprop(backend.hkOwn d.γB (backend.hkData d.P S) ∗ ∃ f : Nat, backend.okOwn d.γB f) := fun S => by
    unfold backend.hkPut; simp only [ho, ↓reduceIte]
  ihave Hok : backend.okOwn (GF := GF) d.γB nok $$ [Hok]
  · unfold backend.okOwn; rw [← hγok]; iexact Hok
  have hfk : ¬ backend.fkKey mvcc.metaBI.name go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes := by
    unfold backend.fkKey; decide
  have hlen0 : 0 < go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes.length := by decide
  have hlen1 : go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes.length ≤ backend.maxKeySize := by
    unfold backend.maxKeySize; decide
  have hhv : ∀ v, d.P.hvk mvcc.metaBI.name go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true →
      d.P.HV go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes v := by
    intro v _
    show mvcc.kbHV _ v
    refine ⟨fun h => ?_, fun h => absurd h (by decide)⟩
    exfalso
    rcases h with h | h <;> revert h <;> decide
  -- `schema.UnsafeReadLeasePrimaryClaim(tx)`: the previous claim, under the lock, the bytes at `st` (`bt_claimRangeV`)
  ihave #Hcr := bt_claimRangeV hRg hID hName hSafe d.γB d.P (mvcc.api.mvccW gx) (E.Pk d) PrW d.be tx st
    $$ [$Pbe $Psc $HBd $Htx]
  -- (claim tie step 4) the previous claim is `c`: the bytes at `st` (`bt_claimRangeV`) and the accessor's `claimOfP`
  wp_apply (UnsafeReadLeasePrimaryClaim_val hU64 ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty, #tx⟩
      iprop(backend.batchLocked d.γB d.P d.be st) _) $$ [Hlk] as %prev %mem' %ok ⟨%Hv, Hlk⟩
  · iframe Hlk
    iframe #
    (try (iExactEq Hcr; try rfl))
  have Hprev : prev = c := by rw [Hv.1, ← Hc]; exact (claimOfP_hk (by exact hk) st.S).symm
  subst Hprev
  -- (#90 r47) the new claim is one more than the old, as a number (no wrap, the caller's)
  have hn1 : uint.nat (prev + W64 1) = uint.nat prev + 1 := by word
  repeat (first | wp_pure | wp_load | wp_store | wp_alloc_auto)
  let st1 := st.put mvcc.metaBI go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes (u64Be (prev + W64 1) ++ u64Be member)
    false false
  -- `schema.UnsafeUpdateLeasePrimaryClaim(tx, number, member)`: its put triple, the backend's `UnsafePut`
  wp_apply (hUU ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered.ty, #tx⟩
      iprop(backend.batchLocked d.γB d.P d.be st ∗ backend.hkOwn d.γB (backend.hkData d.P st.S) ∗
        backend.okOwn d.γB nok)
      iprop(backend.batchLocked d.γB d.P d.be st1 ∗ backend.hkOwn d.γB (backend.hkData d.P st1.S) ∗
        ∃ f : Nat, backend.okOwn d.γB f) (prev + W64 1)
      member) $$ [Hlk Hhk Hok]
  · iframe Hlk Hhk Hok
    iintro !> %bk %key %val %Φ' !> ⟨#Hmb, #Hk, Hv, Hl, Hhkp, Hok⟩ HΦ'
    ipersist Hv
    ihave #Hbk : backend.isBucket bk mvcc.metaBI $$ []
    · iapply mvcc.meta_isBucket hID hName hSafe $$ [$Psc $Hmb]
    ihave Hhkp : backend.hkPut (GF := GF) d.γB d.P mvcc.metaBI.name
        go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes st.S $$ [Hhkp Hok]
    · rw [hput st.S]; iframe Hhkp; iexists nok; iexact Hok
    ihave Hfkp := backend.fkPut_other (GF := GF) d.γB mvcc.metaBI.name go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes hfk
    ihave Hrbp : backend.rbPut d.γB d.P mvcc.metaBI.name st.S $$ []
    · simp only [backend.rbPut, hRB, Bool.false_eq_true, ↓reduceIte]; itrivial
    wp_apply (hUP d.γB d.P (mvcc.api.mvccW gx) (E.Pk d) PrW d.be tx st bk mvcc.metaBI key val
        go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes (u64Be (prev + W64 1) ++ u64Be member) hhas hlen0 hlen1 (by omega)
        (fun h => absurd h (by rw [hSB]; decide)) (fun h => absurd h hfk) (hhv _)
        (fun _ h => by rw [ho] at h; cases h) false false
        (_hkc := by decide))
      $$ [$Pbe $HBd $Htx $Hl $Hbk $Hk $Hv $Hhkp $Hrbp $Hfkp] as ⟨-, Hl, Hhkp, -, -⟩
    iapply HΦ'
    isplitl [Hl]
    · iexact Hl
    · have ho' : d.P.ok go_etcd_io.etcd.server.v3.storage.schema.metaName
          go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes = true := ho
      have hconv : ∀ S, backend.hkPut (GF := GF) d.γB d.P go_etcd_io.etcd.server.v3.storage.schema.metaName
          go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes S ⊢
          iprop(backend.hkOwn d.γB (backend.hkData d.P S) ∗ ∃ f : Nat, backend.okOwn d.γB f) := fun S => by
        unfold backend.hkPut; simp only [ho', ↓reduceIte]
        exact .rfl
      have hS : st1.S = (st.S.insert go_etcd_io.etcd.server.v3.storage.schema.metaName
          ((backend.bktOf st.S go_etcd_io.etcd.server.v3.storage.schema.metaName).insert
            go_etcd_io.etcd.server.v3.storage.schema.leasePrimaryClaimKeyBytes
            (u64Be (prev + W64 1) ++ u64Be member))) := rfl
      rw [hS]
      iapply hconv
      iexact Hhkp
  iintro ⟨Hlk, Hhk, %nok', Hok⟩
  -- (G1(a) part 2) the flag back to the environment's name
  ihave Hok : (∃ n : Nat, monoNatAuthOwn (GF := GF) E.γok (1 : Qp).half n) $$ [Hok]
  · iexists nok'; unfold backend.okOwn; rw [hγok]; iexact Hok
  -- (2026-12-14) the accessor's continuation, at the put's bytes (whose claim is `prev + 1`): the claim ghost moves to
  -- the claim put (the thread's `⅜` back at `prev + 1`); then the close with the thread's share
  ihave Hhk : backend.hkOwn d.γB (backend.hkData d.P
      (claimPutS st.S (u64Be (prev + W64 1) ++ u64Be member))) $$ [Hhk]
  · have hS1 : st1.S = claimPutS st.S (u64Be (prev + W64 1) ++ u64Be member) := rfl
    rw [← hS1]; iexact Hhk
  imod Hcont $$ %(u64Be (prev + W64 1) ++ u64Be member) %(claimNum_enc _ _) Hhk Hck with ⟨Hck, %Qd, HQd, Hclose⟩
  imod Hclose $$ HQd Hck with ⟨HPk', HPost, Hck⟩
  repeat (first | wp_pure | wp_load | wp_store | wp_alloc_auto)
  -- `tx.Unlock()`: a write into a hook bucket, nothing the readers see changed; one write-back
  have hvs : backend.viewSame d.P st1 :=
    mvcc.viewSame_putHB HPw hHB hhas (backend.viewSame_of_freeOk Hfree)
  have hroom : sint.Z st1.pend + d.P.hookMax < 2 ^ 58 := by
    have h2 := HPw.2.2.2.1
    have : sint.Z st1.pend = sint.Z st.pend + 1 := by
      show sint.Z (st.pend + W64 1) = _; word
    omega
  ihave ⟨#Hth, %Hnw⟩ := backend.viewSame_thin d.γB d.P _ hvs
  iunfold apply.bkWT at Hwt
  -- I-L. This put only touches Meta. Return the rest resource unchanged.
  ihave HprW1 : PrW (backend.rbData d.P st1.S) $$ [HprW]
  · unfold st1
    rw [backend.rbData_put_other _ _ _ _ _ hRB]
    iexact HprW
  wp_apply (backend.batchTxBuffered.Unlock.bareR hUL d.γB d.P (mvcc.api.mvccW gx) (E.Pk d) PrW d.be tx st1 Post
      Hfree.2.2.2.2.1 hroom) $$ [$Pbe $HBd $Htx $Hlk $Hwt HW HPk' HprW1 HPost] as HPost
  · ileft; iframe HW HPk' HprW1 HPost Hth; ipureintro; exact Hnw
  -- `wp_auto` allocates the claim (`«$a0_ptr»`)
  (try wp_auto)
  ipersist «$a0»
  -- (#90 S7b, pg34) the store raises T3′'s floor with the claim (`appliedFloor_raise`)
  wp_apply (srvClaimLatest_wp_storeF s E γr «$a0_ptr» prev (prev + W64 1) (by word)) $$ [Hch] as Hch
  · iframe #; iframe Hch; iunfold claimPtrAt; iright; iexists _; iframe «$a0»; ipureintro; rfl
  (try wp_auto)
  wp_apply (hM s id) $$ []
  · iframe #
  (try wp_auto)
  wp_if_destruct
  · -- (lease-fix8, 2026-12-08) a claim of this member's own: `s.Backend().ForceCommit()` with the second
    -- write-back token (ledger 2026-12-08 "fix8's promote branch"), the backend's open share lent from the
    -- reader token and the caller's commit request, then `s.leasePromote(number)`
    wp_apply (hB s E.γbe E.γlv (some (dq, bkKey d))) $$ [Hbr Hkey] as %b2 ⟨Hbr, Hkey, %d2, ⟨%Hb2, %Hk2⟩, -⟩
    · iframe #; iframe Hbr; iexact Hkey
    have hk2 : bkKey d = bkKey d2 := Hk2 _ rfl
    have hbe2 : d2.be = d.be := (congrArg Prod.snd hk2).symm
    subst Hb2
    rw [hbe2]
    (try wp_auto)
    iunfold apply.bkWT at Hwt2
    ispecialize Hforce $$ []
    · first | (rw [Hif]; iexact Hmid) | (rw [← Hif]; iexact Hmid)
    iunfold primaryForce at Hforce
    ihave ⟨%Wc, %Pk, %Pkh, %Sv, %Pr, %HkC, %X, %Y, #HbS, HX, Hreq, Hafter⟩ := Hforce $$ HPost
    wp_apply (hFC d.γB d.P Wc Pk Pkh Sv Pr HkC d.be backend.rdOpen X Y)
      $$ [$Pbe $HbS $Ho $Hwt2 $HX $Hreq] as ⟨Ho, %D, HY, #Hsync⟩
    -- (#90 r47) `Promote(n)` at the new claim itself: the epoch is at most the old claim (`srvLessorEpoch`'s tie) and
    -- the new one is one more (no wrap, the caller's)
    -- (S5c of the promise ghost, ledger 2026-12-10 pg19) in a revocable deployment, the apply thread's spender row
    -- (`srvLessorEpoch`'s, of the member in `memberID`, the claim's member here), below the new claim: what
    -- `leasePromote` spends with the claim's evidence
    ihave Hrow : ∃ (γa : GName) (f0 : Nat), ⌜γk.lm = .revocable⌝ -∗
        row γk member γa f0 ∗ ⌜f0 < uint.nat (prev + W64 1)⌝ $$ [Hrv]
    · by_cases hlm : γk.lm = .revocable
      · ihave ⟨-, %mid, %γa, %f0, #Hm, Hr, %hf⟩ := Hrv $$ %hlm
        icombine Hm Hmid gives %Hmm
        have hmm : mid = member := by
          first | (rw [Hmm, Hif]) | (rw [Hmm, ← Hif]) | (rw [← Hmm, Hif]) | (rw [← Hmm, ← Hif])
        iexists γa, f0
        iintro -
        rw [← hmm]
        iframe Hr
        ipureintro; rw [hn1]; omega
      · iexists E.γcl, 0
        iintro %h
        exact absurd h hlm
    icases Hrow with ⟨%γa, %f0, Hrow⟩
    iapply wp_ncfupd _ _ rfl
    iintro Hnc
    ispecialize Hafter $$ %D HY Hsync %γa %f0 Hrow
    imod Hafter $$ Hnc with ⟨Hnc, HPost, Hinput, Hout⟩
    imodintro; iframe Hnc
    (try wp_auto)
    wp_apply (hP s γk E.γcl E.lg lon l (prev + W64 1) (mvcc.api.mvccLeases E.γ) ε q L member γa f0)
        $$ [Htt Hep HLL Hinput] as ⟨Htt, Hep, HLL, Hsp⟩
    · iframe #; iframe Htt Hep HLL
      isplitr
      · ipureintro; rw [hn1]; omega
      iintro %hlm; isplitr
      · first | (rw [Hif]; iexact Hmid) | (rw [← Hif]; iexact Hmid)
      iapply Hinput $$ %hlm
    (try wp_auto)
    -- (S5c) the epoch is primary at the new claim, with the evidence's prefix through its entry, and the row at it
    ihave Hep : srvLessorEpochAt (GF := GF) row s γk (mvcc.api.mvccLeases E.γ) (prev + W64 1) $$ [Hep Hsp Hout]
    · iunfold srvLessorEpochAt; iexists l, uint.nat (prev + W64 1); iframe Hl Hep Hpool
      isplitr
      · ipureintro; exact Nat.le_refl _
      iintro %hlm
      ihave ⟨Hr, #Heo, Hτ⟩ := Hsp $$ %hlm
      ihave Hr := Hout $$ %hlm Hr
      isplitl [Hτ]
      · iright
        isplitr
        · ipureintro; rfl
        iframe Heo Hτ
        iunfold srvLPEv at Hev
        rw [if_pos hlm]
        icases Hev with ⟨-, -, %Pc, #HPc, %hPc⟩
        iexists Pc
        iframe HPc
        ipureintro; exact hPc.1
      iexists member, γa, uint.nat (prev + W64 1)
      isplitl []
      · first | (rw [Hif]; iexact Hmid) | (rw [← Hif]; iexact Hmid)
      iframe Hr
      ipureintro; exact Nat.le_refl _
    iapply HΦ
    iframe
    iunfold apply.bkRT; iframe
  · -- (S5c of the promise ghost, ledger 2026-12-10 pg19) the apply thread's epoch half lent to `Demote`, which ends
    -- the epoch (`epochEnded`, `srvLessorEpoch`'s S5 arm); the row kept (its floor at most the old claim)
    ihave HepO : lessorEpochO (GF := GF) γk l (some (mvcc.api.mvccLeases E.γ, ε)) $$ [Hep]
    · iExactEq Hep; rfl
    wp_apply (hD s γk E.γcl E.lg lon l (some (mvcc.api.mvccLeases E.γ, ε))) $$ [HepO] as ⟨HepO, Hend⟩
    · iframe #; iexact HepO
    (try wp_auto)
    ihave #Hee := Hend $$ %(mvcc.api.mvccLeases E.γ) %ε %rfl
    ihave Hep : srvLessorEpochAt (GF := GF) row s γk (mvcc.api.mvccLeases E.γ) (prev + W64 1) $$ [HepO Hrv]
    · iunfold srvLessorEpochAt; iexists l, ε; iframe Hl Hpool
      isplitl [HepO]
      · iExactEq HepO; rfl
      isplitr
      · ipureintro; rw [hn1]; omega
      iintro %hlm
      ihave ⟨-, %mid, %γa, %f0, #Hm, Hr, %hf⟩ := Hrv $$ %hlm
      isplitl []
      · ileft; iexact Hee
      iexists mid, γa, f0
      iframe Hm Hr
      ipureintro; rw [hn1]; omega
    iapply HΦ
    iframe
    iunfold apply.bkRT; iframe

theorem EtcdServer.ApplyLeasePrimary.wp_proof
    (hB : EtcdServer.Backend.spec (GF := GF) (hG := hG))
    (hBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (hLI : backend.batchTxBuffered.LockInsideApply.spec (GF := GF) (hG := hG))
    (hUR : schema.UnsafeReadLeasePrimaryClaim.spec (GF := GF) (hG := hG))
    (hRg : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hUU : schema.UnsafeUpdateLeasePrimaryClaim.spec (GF := GF) (hG := hG))
    (hUP : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUL : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (hM : EtcdServer.MemberID.spec (GF := GF) (hG := hG))
    (hP : EtcdServer.leasePromote.spec (GF := GF) (hG := hG))
    (hD : EtcdServer.leaseDemote.spec (GF := GF) (hG := hG))
    (hU64 : binary.bigEndian.Uint64.spec (GF := GF) (hG := hG))
    (hFC : backend.backend.ForceCommit.spec (GF := GF) (hG := hG)) :
    EtcdServer.ApplyLeasePrimary.spec (GF := GF) (hG := hG) :=
  EtcdServer.ApplyLeasePrimary.wp_proofAt false spRow (fun _ => rfl)
    hB hBT hLI hUR hRg hUU hUP hUL hID hName hSafe hM hP hD hU64 hFC

end proof

end EtcdGrove
end Perennial
