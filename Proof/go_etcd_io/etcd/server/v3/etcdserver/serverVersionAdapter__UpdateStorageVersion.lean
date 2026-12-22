/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/serverVersionAdapter__UpdateStorageVersion.lean`: the read lock of `s.bemu`
names the backend, the caller's lend gives a reader's token of it, the write budget's pool a write-back token; under the batch
lock `schema.UnsafeMigrate` runs on the held transaction (`MigrateBatch.lean`'s laws), and `Unlock` finds nothing the readers see
changed. (#102 item 11 stage 2, 2026-12-22.) Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.serverVersionAdapter__UpdateStorageVersion
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MigrateBatch
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.UnlockBare
public import Proof.ReceiptTactics
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__BatchTx
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__LockOutsideApply
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.batchTxBuffered__Unlock
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.UnsafeMigrate

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 4000000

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

set_option maxHeartbeats 1000000 in
theorem serverVersionAdapter.UpdateStorageVersion.wp_proof (hL : svBackendLaw)
    (hBT : backend.backend.BatchTx.spec (GF := GF) (hG := hG))
    (hLO : backend.batchTxBuffered.LockOutsideApply.spec (GF := GF) (hG := hG))
    (hUL : backend.batchTxBuffered.Unlock.spec (GF := GF) (hG := hG))
    (hUR : backend.batchTxBuffered.UnsafeRange.spec (GF := GF) (hG := hG))
    (hUP : backend.batchTxBuffered.UnsafePut.spec (GF := GF) (hG := hG))
    (hUD : backend.batchTxBuffered.UnsafeDelete.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (hUM : schema.UnsafeMigrate.spec (GF := GF) (hG := hG)) :
    serverVersionAdapter.UpdateStorageVersion.spec (GF := GF) (hG := hG) := by
  intro hrb va s lg w E γp Tok x o hx
  wp_start as ⟨#Hva, #Hlg, #Hz, #Hrs, #Hlend, #Hpool, Hbr, HT⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Hspkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  iunfold srvBemuReaderAt at Hbr
  iunfold srvBkLend at Hlend
  wp_auto_lc 2
  wp_apply +noauto wp_with_defer as %defer defer
  wp_to_instr
  wp_alloc_auto
  wp_take_receipt as Hrc
  (try wp_auto)
  wp_apply sync.RWMutex.wp_RLock $$ [$Hbr] as ⟨Hlk, HP⟩
  iunfold bemuP at HP
  icases HP with ⟨%d, Hb, Hg, #Hro, Hop⟩
  -- a write-back token from the pool, and the caller's reader token, at the lock's backend
  iapply fupd_wp
  imod srvWTPool_take_extra_d E γp d _ $$ Hpool Hrc Hlc1 Hg with ⟨Hwt, Hg⟩
  ihave Hld := Hlend $$ %d HT Hlc2 Hg
  imod Hld with ⟨%d', %he, #Hro', Hrt, Hback⟩
  imodintro
  have hγ : d.γB = d'.γB := congrArg Prod.fst he
  have hbe : d.be = d'.be := congrArg Prod.snd he
  isimp only [hγ] at Hwt
  isimp only [hbe] at Hb
  iunfold srvBeRO at Hro'
  icases Hro' with ⟨%gx, %Pk, %Pr, #HB, #Hhv, -, -, -, %hci⟩
  icases backend.isBackend_b d'.γB d'.P (mvcc.api.mvccW gx) Pk d'.be Pr $$ HB with ⟨%t', %rt, %db, %lg', -, -, -, -, -,
    -, -, -, -, -, -, %HPw⟩
  iunfold apply.bkRT at Hrt
  icases Hrt with ⟨Hrd, Ho⟩
  (try wp_auto)
  wp_apply (hBT d'.γB d'.P (mvcc.api.mvccW gx) Pk Pr d'.be) $$ [$Hbpkg $HB] as %t #Ht
  repeat (first | wp_pure | wp_load | wp_store | wp_alloc_auto)
  wp_apply (hLO d'.γB d'.P (mvcc.api.mvccW gx) Pk Pr d'.be t backend.rdOpen) $$ [$Hbpkg $HB $Ht $Ho]
    as ⟨%st0, Hl, %hf, ⟨HW, HPk, HPr⟩, Ho⟩
  obtain ⟨hfree, -⟩ := hf
  repeat (first | wp_pure | wp_load | wp_store | wp_alloc_auto)
  iapply fupd_wp
  imod receipt_zero (GF := GF) with Hr0
  imodintro
  ihave Hmt : migTok d' st0 $$ [Hl Hr0]
  · iunfold migTok; iexists st0, 0; iframe Hl Hr0; ipureintro; exact migReach_init hfree
  ihave #Hci := bt_metaAny hUR hID hName hSafe d' hci (mvcc.api.mvccW gx) Pk Pr t st0 (Or.inl rfl)
    $$ [$Hbpkg $Hspkg $HB $Ht $Hhv]
  ihave #Hte := bt_metaAny hUR hID hName hSafe d' hci (mvcc.api.mvccW gx) Pk Pr t st0 (Or.inr rfl)
    $$ [$Hbpkg $Hspkg $HB $Ht $Hhv]
  ihave #Hsv := bt_svRange hL hUR hID hName hSafe d' (mvcc.api.mvccW gx) Pk Pr t st0
    $$ [$Hbpkg $Hspkg $HB $Ht $Hhv]
  ihave #Hpu := bt_svPut hL hrb hUP hID hName hSafe d' hci HPw (mvcc.api.mvccW gx) Pk Pr t st0 hfree.2.1
    $$ [$Hbpkg $Hspkg $HB $Ht]
  ihave #Hde := bt_svDelete hrb hUD hID hName hSafe d' hci HPw (mvcc.api.mvccW gx) Pk Pr t st0 hfree.2.1
    $$ [$Hbpkg $Hspkg $HB $Ht]
  wp_apply (hUM lg (btIface t) w
      (github_com.Masterminds.semver.v3.Version.mk x.major' x.minor' (W64 0) go!"" go!"" o) storageVersionOk (migTok d' st0) (fun v hd hp => svDetects_not_above hx o v hd hp))
    $$ [$Hmt] as %err Hmt
  · iframe #
    iunfold metaReaderAny
    iframe #
  (try wp_auto)
  -- the deferred `tx.Unlock()`, then `s.bemu.RUnlock()`
  iunfold migTok at Hmt
  icases Hmt with ⟨%st, %n, Hl, Hrn, %hr⟩
  ihave %hn := receipt_lt n $$ Hrn
  obtain ⟨-, -, hvs, hhw, hpd, hrd⟩ := hr
  have hroom : sint.Z st.pend + d'.P.hookMax < 2 ^ 58 := by
    have h1 := HPw.2.2.1
    have h2 := HPw.2.2.2.1
    have h3 := hfree.2.1
    omega
  ihave ⟨#Hth, %Hnw⟩ := backend.viewSame_thin d'.γB d'.P _ hvs
  wp_apply (backend.batchTxBuffered.Unlock.bareR hUL d'.γB d'.P (mvcc.api.mvccW gx) Pk Pr d'.be t st iprop(True)
      hhw hroom) $$ [$Hbpkg $HB $Ht $Hl $Hwt HW HPk HPr]
  · ileft
    rw [hrd]
    iframe HW HPk HPr Hth
    ipureintro; exact Hnw
  iapply fupd_wp
  ihave Hbk := Hback $$ [Hrd Ho]
  · iunfold apply.bkRT; iframe Hrd Ho
  imod Hbk with ⟨HT, Hg⟩
  imodintro
  (try wp_auto)
  wp_apply sync.RWMutex.wp_RUnlock $$ [$Hlk Hb Hg Hop] as Hbr
  · inext; iunfold bemuP; iexists d
    isimp only [hbe]
    iframe Hb Hg Hro Hop
  iapply HΦ
  iunfold srvBemuReaderAt
  iframe Hbr HT

end proof

end EtcdGrove
end Perennial
