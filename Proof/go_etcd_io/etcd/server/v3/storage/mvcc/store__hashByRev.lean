/- Lean-first (no Rocq counterpart).

Proof of `Spec/.../mvcc/store__hashByRev.lean` (the late-reader stage, 2026-12-05; until then the interim
trust-boundary axiom of #85 S6, option (B), coordinator-E #85 7431609045, reviewed in
`notes/axiom-review/peer-routes-s6.md`, T3).

`s.hashByRev(rev)` (`kvstore.go:167-195`) reads the revisions under `s.mu.RLock()` and `s.revMu.RLock()`,
returns early on a compacted or future revision, and otherwise takes the index's `Keep(rev)` and the
backend's shared read transaction (`ReadTx()`, `RLock()`, `defer RUnlock()`), and **releases `s.mu`
before its walk**: a `Restore` can run while it walks. So the reader leaves its slot late
(`readerPool_detach`, `ReaderLate.lean`): before `s.mu.RUnlock()` it leaves its index slot and the open
share `RLock` gave back (`keyWalkTx`, `InvStore.lean`) in the readers' pool, with a late reader's ticket
of the current epoch; after the walk and the deferred `RUnlock()` it comes back with what `RUnlock` gave
back (`readerPool_lateIn`): an idle reader's ticket, whether or not a restore ran in between.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.store__hashByRev
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.treeIndex__Keep
public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.unsafeHashByRev
public import Spec.time.Duration__Seconds
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.ReaderLate
public import Perennial.Proof.time

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.mvcc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

set_option maxHeartbeats 2000000 in
theorem mvcc.store.hashByRev.wp_proof
    (hKeep : mvcc.treeIndex.Keep.spec (GF := GF) (hG := hG))
    (hUH : mvcc.unsafeHashByRev.spec (GF := GF) (hG := hG))
    (hSeconds : time.Duration.Seconds.spec (GF := GF) (hG := hG)) :
    mvcc.store.hashByRev.spec (GF := GF) (hG := hG) := by
  intro s γ rev
  wp_start as ⟨#Hs, Hrd⟩
  imod machineClockLb_min with #Hmclk
  ihave #Hs0 : mvcc.isStore s γ $$ []
  · iexact Hs
  iunfold mvcc.isStore at Hs
  iNamed Hs
  ihave #Htime : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  ihave Hmi : (mvccInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hmi with ⟨-, ⟨%eC, #HeC⟩, ⟨%eF, #HeF⟩, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, ⟨-, -, -, -, -, ⟨%hr, #Hhr, #HhrS⟩⟩⟩
  iunfold histSpec at HhrS
  iunfold mvcc.storeReaderC at Hrd
  iNamedSuffix Hrd "R"
  wp_auto
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply (time.wp_Now _) $$ [$Hmclk] as %t0 -
  (try wp_auto)
  -- `s.mu.RLock()`: its part of `s.mu`'s resource, at the compaction revision `cm`
  wp_apply +noauto sync.RWMutex.wp_RLock $$ [$HmuR] as ⟨Hmul, HmuP⟩
  wp_auto_lc 2
  imod (lc_fupd_elim_later (E := ⊤) (P := mvcc.muInv s γ sync.rfrac)) $$ Hlc1 HmuP with HmuP
  iunfold mvcc.muInv at HmuP
  icases HmuP with ⟨%cm, HmuP, Hwr, Hfs⟩
  -- the share of the fields at the current objects and physical names `p`
  iunfold mvcc.fieldShare at Hfs
  icases Hfs with ⟨%p, %o, Hfs⟩
  ihave #Hpool' : mvcc.readerPool (γ.withPhys p) $$ []
  · rw [mvcc.readerPool_withPhys]; iexact Hpool
  iunfold mvcc.fieldShareAt at Hfs
  iNamed Hfs
  iunfold mvcc.physOk at Hph
  iNamed Hph
  withPhys_simp
  -- a slot of the index's lock, out of the readers' pool
  icases (mvcc.wDep_halves γ).1 $$ Hwr with ⟨Hwr, Hwr2⟩
  imod mvcc.readerPool_checkout_p γ p _ o $$ Hlc2 Hpool Hcur HtkR Hwr2 with ⟨Hslot, Htko, Hcur⟩
  iunfold mvcc.idxSlot at Hslot
  icases Hslot with ⟨HtiR, HrtR⟩
  iunfold mvcc.storeFields at Hflds
  iNamed Hflds
  iunfold mvcc.muInvAt at HmuP
  iNamed HmuP
  ihave #Hbk0 := Hbk
  iunfold mvcc.isKeyBackendG at Hbk
  icases Hbk with ⟨%bi, %Hbi, -, -, -, -, -, -, #HW, -⟩
  -- `s.revMu.RLock()`: the current revision and the log
  wp_apply +noauto sync.RWMutex.wp_RLock $$ [$HrevMuR] as ⟨Hrevl, HP⟩
  wp_auto_lc 1
  imod (lc_fupd_elim_later (E := ⊤) (P := mvcc.revMuInv s γ sync.rfrac)) $$ Hlc1 HP with HP
  icases mvcc.revMuInv_open_pin s γ p _ _ _ o $$ [HP Hfrst Hcur] with ⟨HP, HrstR, Hfrst, Hcur⟩
  · iframe HP Hfrst Hcur
  icases mvcc.revMuBodyL_mu s γ _ _ _ _ cm HcM $$ [$HP $HcmpM $HcrevM] with ⟨HP, HcmpM, HcrevM⟩
  iunfold mvcc.revMuBody at HP
  icases HP with ⟨%log, %ntok, %c, HP⟩
  iNamed HP
  ihave %Hcc := mvcc.crevUB_agree γ.idx _ _ cm c HcM Hc.1 $$ HcrevM Hcrev
  subst Hcc
  (try wp_auto)
  -- `s.revMu.RUnlock()`
  wp_apply +noauto sync.RWMutex.wp_RUnlock
      $$ [$Hrevl Hrev Hbucket Hclog Hcert Htoks Hlog Hcmp Hcrev HX HrstR] as HrevMuR
  · inext
    iapply mvcc.revMuInv_close; iframe HrstR; iunfold mvcc.revMuBody
    iexists log, ntok, cm
    simp only [named]
    iframe Hrev Hbucket Hclog Htoks Hlog Hcmp Hcrev HX
    iframe #
    ipureintro; exact ⟨Hne, Hbudget, Hc⟩
  -- two later credits: the slot back (an early return) or the late reader's two steps (the walk)
  wp_auto_lc 2
  -- the branches: `rev > 0 && rev < compactRev` (`ErrCompacted`), `rev > 0 && rev > currentRev`
  -- (`ErrFutureRev`), then `rev == 0`
  wp_if_destruct
  all_goals (try wp_auto)
  all_goals (try wp_if_destruct)
  all_goals (try wp_auto)
  all_goals (try wp_if_destruct)
  all_goals (try wp_auto)
  all_goals (try wp_if_destruct)
  all_goals (try wp_auto)
  all_goals (try wp_if_destruct)
  all_goals (try wp_auto)
  all_goals first
    | -- an early return: the slot checked back in, then `s.mu.RUnlock()`
      (ihave Hslot : mvcc.idxSlot (γ.withPhys p) o $$ [HtiR HrtR]
       · iunfold mvcc.idxSlot; iframe HtiR HrtR
       ihave Htko : ownToks (γ.withPhys p).tko 1 $$ [Htko]
       · iExactEq Htko; rfl
       ihave #Hpool2 : mvcc.readerPool (γ.withPhys p) $$ []
       · rw [mvcc.readerPool_withPhys]; iexact Hpool
       imod mvcc.readerPool_checkin (γ.withPhys p) _ o $$ Hlc1 Hpool2 Hcur Hslot Htko
         with ⟨Htk, Hwr2, Hcur⟩
       ihave Hfs : mvcc.fieldShareAt s (γ.withPhys p) sync.rfrac.half o $$ [Hcur Hfb Hfidx Hfsch Hfstop Hfrst]
       · iunfold mvcc.fieldShareAt
         simp only [named]
         withPhys_simp
         iframe Hcur Hfrst
         isplitl
         · iunfold mvcc.storeFields; simp only [named]; rw [Hbi]; iframe Hfb Hfidx Hfsch Hfstop
         iunfold mvcc.physOk
         iexists Ph, Dep
         simp only [named]
         withPhys_simp
         rw [Hbi]
         iframe #
         ipureintro; simpa using Hcmt
       wp_apply +noauto sync.RWMutex.wp_RUnlock $$ [$Hmul HcmpM HcrevM HwcM Hwr Hwr2 Hfs] as HmuR
       · inext
         iunfold mvcc.muInv
         iexists cm
         isplitl [HcmpM HcrevM HwcM]
         · iunfold mvcc.muInvAt; simp only [named]; iframe HcmpM HcrevM HwcM; iframe #
           ipureintro; exact HcM
         isplitl [Hwr Hwr2]
         · iapply (mvcc.wDep_halves γ).2; iframe Hwr; iExactEq Hwr2; rfl
         iunfold mvcc.fieldShare; iexists p, o; iexact Hfs
       (try wp_auto)
       iapply HΦ
       iunfold mvcc.storeReaderC
       simp only [named]
       iframe HmuR HrevMuR
       isplitl [Htk]
       · iExactEq Htk; rfl
       iunfold mvcc.hashErrOk
       first
         | (iright; ileft; iexact HeC)
         | (iright; iright; iexact HeF))
    | -- the walk
      (-- `s.kvindex.Keep(rev)`, under the index slot
       ihave HcrevM : mvcc.crevUB (γ.withPhys p).idx sync.rfrac.half.half cm $$ [HcrevM]
       · rw [mvcc.crevUB_withPhys]; iexact HcrevM
       wp_apply (hKeep o.ti _ (.cert log) _ _ cm) $$ [$HtiR $HcrevM]
         as %keep ⟨HtiR, -, HcrevM, %K, Hkeep, -⟩
       · iframe #
         rw [mvcc.idxKnows_cert]
         iframe #
         isplitl []
         · rw [mvcc.idxCert_withPhys]; iexact Hcert
         ipureintro; exact HcM
       ihave HcrevM : mvcc.crevUB γ.idx sync.rfrac.half.half cm $$ [HcrevM]
       · iExactEq HcrevM; rfl
       (try wp_auto)
       -- `exactKeep := false; if len(keep) == 0 && compactRev > 0 { keep, exactKeep =
       -- s.kvindex.Keep(compactRev), true }` (the fork's 319645612, etcd-io/etcd PR #22515): the
       -- hashed map is either `Keep`'s (the map's contents are not stated)
       wp_apply (wp_map_len keep K (DFrac.own 1)) $$ [$Hkeep] as Hkeep
       (try wp_auto)
       all_goals (try wp_if_destruct)
       all_goals (try wp_auto)
       all_goals (try wp_if_destruct)
       all_goals (try wp_auto)
       -- (only the branch taken has the call)
       all_goals (try
         (iclear Hkeep
          ihave HcrevM : mvcc.crevUB (γ.withPhys p).idx sync.rfrac.half.half cm $$ [HcrevM]
          · rw [mvcc.crevUB_withPhys]; iexact HcrevM
          ihave HtiR : mvcc.idxReader o.ti (γ.withPhys p).idx $$ [HtiR]
          · iExactEq HtiR; rfl
          wp_apply (hKeep o.ti (γ.withPhys p).idx (.cert log) _ _ cm) $$ [$HtiR $HcrevM]
            as %keep2 ⟨HtiR, -, HcrevM, %K2, Hkeep, -⟩
          · iframe #
            rw [mvcc.idxKnows_cert]
            iframe #
            isplitl []
            · rw [mvcc.idxCert_withPhys]; iexact Hcert
            ipureintro; exact HcM
          ihave HcrevM : mvcc.crevUB γ.idx sync.rfrac.half.half cm $$ [HcrevM]
          · iExactEq HcrevM; rfl
          (try wp_auto)))
       all_goals (-- `s.b.ReadTx()`, the walking read transaction
         rw [Hbi]
         wp_apply HW as %rt #Hwalk
         (try wp_auto)
         iunfold mvcc.keyWalkTx at Hwalk
         -- `tx.RLock()`: the open share back at once
         wp_apply Hwalk $$ [$HrtR] as ⟨%Tok, %RD, Htok, Ho, #Hback, ⟨%es, %Hes, #Hfe⟩, #HRU⟩
         (try wp_auto)
         -- the slot left late (its index slot and the open share in the pool), then `s.mu.RUnlock()`
         ihave Hls : mvcc.lateSlot (γ.withPhys p) o $$ [HtiR Ho]
         · iunfold mvcc.lateSlot; iframe Ho; iExactEq HtiR; rfl
         ihave Htko : ownToks (γ.withPhys p).tko 1 $$ [Htko]
         · iExactEq Htko; rfl
         ihave #Hpool2 : mvcc.readerPool (γ.withPhys p) $$ []
         · rw [mvcc.readerPool_withPhys]; iexact Hpool
         imod mvcc.readerPool_detach (γ.withPhys p) _ o $$ Hlc1 Hpool2 Hcur Hls Htko
           with ⟨⟨%e, %g, Htkt⟩, Hwr2, Hcur⟩
         ihave Hfs : mvcc.fieldShareAt s (γ.withPhys p) sync.rfrac.half o $$ [Hcur Hfb Hfidx Hfsch Hfstop Hfrst]
         · iunfold mvcc.fieldShareAt
           simp only [named]
           withPhys_simp
           iframe Hcur Hfrst
           isplitl
           · iunfold mvcc.storeFields; simp only [named]; rw [Hbi]; iframe Hfb Hfidx Hfsch Hfstop
           iunfold mvcc.physOk
           iexists Ph, Dep
           simp only [named]
           withPhys_simp
           rw [Hbi]
           iframe #
           ipureintro; simpa using Hcmt
         wp_apply +noauto sync.RWMutex.wp_RUnlock $$ [$Hmul HcmpM HcrevM HwcM Hwr Hwr2 Hfs] as HmuR
         · inext
           iunfold mvcc.muInv
           iexists cm
           isplitl [HcmpM HcrevM HwcM]
           · iunfold mvcc.muInvAt; simp only [named]; iframe HcmpM HcrevM HwcM; iframe #
             ipureintro; exact HcM
           isplitl [Hwr Hwr2]
           · iapply (mvcc.wDep_halves γ).2; iframe Hwr; iExactEq Hwr2; rfl
           iunfold mvcc.fieldShare; iexists p, o; iexact Hfs
         (try wp_auto)
         -- `unsafeHashByRev(tx, compactRev, rev, keep, exactKeep)`: no error
         wp_apply (hUH (GoInterface.ok rt) Tok es _ _ _ _ (DFrac.own 1) _) $$ [$Hfe $Htok $Hkeep]
           as %h %err ⟨%Herr, Htok, -⟩
         · ipureintro; exact Hes
         (try wp_auto)
         -- `hashRevSec.Observe(time.Since(start).Seconds())`
         wp_apply (time.wp_Since _) $$ [$Hmclk] as %d -
         (try wp_auto)
         wp_apply hSeconds as %f -
         (try wp_auto)
         wp_apply HhrS
         (try wp_auto)
         -- the deferred `tx.RUnlock()`, then the late reader back
         wp_apply +noauto HRU $$ [$Htok] as Hrd
         imod mvcc.readerPool_lateIn γ p e g RD $$ Hlc2 Hpool Htkt Hrd Hback with Htk
         wp_auto
         iapply HΦ
         iunfold mvcc.storeReaderC
         simp only [named]
         iframe HmuR HrevMuR Htk
         iunfold mvcc.hashErrOk
         ileft; ipureintro; exact Herr))

end proof

end EtcdGrove
end Perennial

end
