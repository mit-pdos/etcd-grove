/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/EtcdServer__StorageVersion.lean` (`/version` Stage C).
Proves `(*EtcdServer).StorageVersion()` (`server.go:2259`) from the real Go code over
`schema.DetectSchemaVersion.spec`, `bk_metaReadTxAny`, `backend.rdTok_borrowL0`/`rdTok_giveBackL0`,
and `bemuP`'s live flag `γlv`. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__StorageVersion
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MetaReadAnyBackend
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.DetectSchemaVersion
public import Spec.go_etcd_io.etcd.server.v3.storage.backend.backend__ReadTx
public import Spec.go_uber_org.zap.Error
public import Spec.go_uber_org.zap.Logger__Warn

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

theorem EtcdServer.StorageVersion.wp_proof
    (hReadTx : backend.backend.ReadTx.spec (GF := GF) (hG := hG))
    (hrRL : backend.readTx.RLock.spec (GF := GF) (hG := hG))
    (hrRU : backend.readTx.RUnlock.spec (GF := GF) (hG := hG))
    (hUR : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (hDSV : schema.DetectSchemaVersion.spec (GF := GF) (hG := hG))
    (hZErr : zap.Error.spec (GF := GF) (hG := hG))
    (hZWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG)) :
    EtcdServer.StorageVersion.spec (GF := GF) (hG := hG) := by
  intro s lg γbe γlv r
  wp_start as ⟨#Hlga, #Hlgz, Hbr, Hlv, Htok0⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Hspkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  iunfold srvBemuReaderAt at Hbr
  wp_auto
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply sync.RWMutex.wp_RLock $$ [$Hbr] as ⟨Hlk, Hbm⟩
  iunfold bemuP at Hbm
  icases Hbm with ⟨%d, Hb, Hg, #Hro, Hop⟩
  icases Hop with (Hop | #HlvC)
  rotate_left
  · iexfalso
    ihave %Hf := dghostVar_agree γlv false (DFrac.own r) true DFrac.discard $$ Hlv HlvC
    cases Hf
  ihave #Hro' := Hro
  iunfold srvBeRO at Hro'
  icases Hro' with ⟨%gx, %Pk, %Pr, #HisB, #Hhv, #Hrdp, -, -, %Hci⟩
  -- Borrow a backend reader slot at level 0
  iapply fupd_wp
  imod (backend.rdTok_borrowL0 d.γB d.P d.be ⊤ (fun _ _ => CoPset.mem_full)) $$ [Hrdp Htok0]
    with ⟨Hrdt, Hloan⟩
  · iframe Htok0; iexact Hrdp
  imodintro
  wp_auto_lc 1
  imod lc_fupd_elim_later (E := ⊤) $$ Hlc1 Hrdt with Hrdt
  wp_apply (hReadTx d.γB d.P (mvcc.api.mvccW gx) Pk Pr d.be) $$ [] as %rt #Hrtf
  · iframe #
  ihave #Hmeta := bk_metaReadTxAny hrRL hrRU hUR hID hName hSafe d Hci.1 (mvcc.api.mvccW gx) Pk
    d.be rt (QpMul sync.rfrac backend.rdOpen) Pr $$ [Hbpkg Hspkg HisB Hrtf Hhv]
  · iframe #
  ihave HbkRT : mvcc.bkRT d.γB d.P d.be (QpMul sync.rfrac backend.rdOpen) $$ [Hrdt Hop]
  · iunfold mvcc.bkRT; iframe Hrdt Hop
  wp_apply (hDSV lg ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.readTx.ty, #rt⟩
      (mvcc.bkRT d.γB d.P d.be (QpMul sync.rfrac backend.rdOpen))) $$ [$HbkRT] as %ver %err HbkRT
  · iframe #
  iunfold mvcc.bkRT at HbkRT
  icases HbkRT with ⟨Hrdt, Hop⟩
  iapply fupd_wp
  imod (backend.rdTok_giveBackL0 d.γB d.P d.be ⊤ (fun _ _ => CoPset.mem_full)) $$ [Hloan Hrdt]
    with Htok0
  · iframe Hloan Hrdt
  imodintro
  cases err with
  | ok ei =>
    -- `err != nil`: warn and return `nil`
    wp_auto
    wp_apply (hZErr (GoInterface.ok ei)) as %zf -
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %fsl -
    wp_auto
    wp_apply (hZWarn lg _ _) $$ []
    · iframe #
    (try wp_auto)
    wp_apply sync.RWMutex.wp_RUnlock $$ [$Hlk Hb Hg Hop] as Hbr
    · inext; iunfold bemuP; iexists d; iframe Hb Hg Hro; ileft; iexact Hop
    iapply HΦ
    iunfold srvBemuReaderAt
    iframe Hbr Hlv Htok0
    ileft; ipureintro; rfl
  | nil =>
    -- `err == nil`: return `&v`
    ihave %Hvnn := typedPointsto_not_null (GF := GF) v_ptr ver (DFrac.own 1) $$ v
    iapply fupd_wp
    imod (typedPointsto_dfractional _ _).dfractional_persist (DFrac.own 1) $$ v with #Hv
    imodintro
    (try wp_auto)
    wp_apply sync.RWMutex.wp_RUnlock $$ [$Hlk Hb Hg Hop] as Hbr
    · inext; iunfold bemuP; iexists d; iframe Hb Hg Hro; ileft; iexact Hop
    iapply HΦ
    iunfold srvBemuReaderAt
    iframe Hbr Hlv Htok0
    iright
    isplitr
    · ipureintro; exact Hvnn
    iexists ver; iexact Hv

theorem EtcdServer.StorageVersion.wp_proofLend
    (hReadTx : backend.backend.ReadTx.spec (GF := GF) (hG := hG))
    (hrRL : backend.readTx.RLock.spec (GF := GF) (hG := hG))
    (hrRU : backend.readTx.RUnlock.spec (GF := GF) (hG := hG))
    (hUR : backend.readTx.UnsafeRange.spec (GF := GF) (hG := hG))
    (hID : schema.bucket.ID.spec (GF := GF) (hG := hG))
    (hName : schema.bucket.Name.spec (GF := GF) (hG := hG))
    (hSafe : schema.bucket.IsSafeRangeBucket.spec (GF := GF) (hG := hG))
    (hDSV : schema.DetectSchemaVersion.spec (GF := GF) (hG := hG))
    (hZErr : zap.Error.spec (GF := GF) (hG := hG))
    (hZWarn : zap.Logger.Warn.spec (GF := GF) (hG := hG)) :
    EtcdServer.StorageVersion.specLend (GF := GF) (hG := hG) := by
  intro s lg γbe γlv Tok
  wp_start as ⟨#Hlga, #Hlgz, #Hlend, Hbr, HT⟩
  ihave #Hpk : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hbpkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend $$ []
  · iPkgInit
  ihave #Hspkg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema $$ []
  · iPkgInit
  ihave #Hzpkg : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  iunfold srvBkLend at Hlend
  wp_auto_lc 1
  iunfold srvBemuReaderAt at Hbr
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply sync.RWMutex.wp_RLock $$ [$Hbr] as ⟨Hlk, Hbm⟩
  iunfold bemuP at Hbm
  icases Hbm with ⟨%d, Hb, Hg, #Hro, Hop⟩
  iapply fupd_wp
  ihave Hld := Hlend $$ %d HT Hlc1 Hg
  imod Hld with ⟨%d', %he, #Hbk', Hrt, Hback⟩
  imodintro
  have hbe : d.be = d'.be := congrArg Prod.snd he
  isimp only [hbe] at Hb
  have hγ : d.γB = d'.γB := congrArg Prod.fst he
  ihave #Hro1 := Hro
  iunfold srvBeRO at Hro1
  icases Hro1 with ⟨%gx0, %Pk0, %Pr0, -, #Hhv, -, -, -, -⟩
  isimp only [hγ] at Hhv
  iunfold srvWTBk at Hbk'
  icases Hbk' with ⟨⟨%W, %Pk, %Pr, #HisB⟩, %Hhas⟩
  iunfold apply.bkRT at Hrt
  icases Hrt with ⟨Hrdt, Ho⟩
  (try wp_auto)
  wp_apply (hReadTx d'.γB d'.P W Pk Pr d'.be) $$ [] as %rt #Hrtf
  · iframe #
  ihave #Hmeta := bk_metaReadTxAny hrRL hrRU hUR hID hName hSafe d' Hhas W Pk
    d'.be rt backend.rdOpen Pr $$ [Hbpkg Hspkg HisB Hrtf Hhv]
  · iframe #
  ihave HbkRT : mvcc.bkRT d'.γB d'.P d'.be backend.rdOpen $$ [Hrdt Ho]
  · iunfold mvcc.bkRT; iframe Hrdt Ho
  wp_apply (hDSV lg ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.readTx.ty, #rt⟩
      (mvcc.bkRT d'.γB d'.P d'.be backend.rdOpen)) $$ [$HbkRT] as %ver %err HbkRT
  · iframe #
  iunfold mvcc.bkRT at HbkRT
  icases HbkRT with ⟨Hrdt, Ho⟩
  iapply fupd_wp
  ihave Hbk := Hback $$ [Hrdt Ho]
  · iunfold apply.bkRT; iframe Hrdt Ho
  imod Hbk with ⟨HT, Hg⟩
  imodintro
  cases err with
  | ok ei =>
    -- `err != nil`: warn and return `nil`
    wp_auto
    wp_apply (hZErr (GoInterface.ok ei)) as %zf -
    wp_apply wp_slice_literal
    isplitr
    · ipureintro; rfl
    iintro %fsl -
    wp_auto
    wp_apply (hZWarn lg _ _) $$ []
    · iframe #
    (try wp_auto)
    wp_apply sync.RWMutex.wp_RUnlock $$ [$Hlk Hb Hg Hop] as Hbr
    · inext; iunfold bemuP; iexists d; isimp only [hbe]; iframe Hb Hg Hro Hop
    iapply HΦ
    iunfold srvBemuReaderAt
    iframe Hbr HT
    ileft; ipureintro; rfl
  | nil =>
    -- `err == nil`: return `&v`
    ihave %Hvnn := typedPointsto_not_null (GF := GF) v_ptr ver (DFrac.own 1) $$ v
    iapply fupd_wp
    imod (typedPointsto_dfractional _ _).dfractional_persist (DFrac.own 1) $$ v with #Hv
    imodintro
    (try wp_auto)
    wp_apply sync.RWMutex.wp_RUnlock $$ [$Hlk Hb Hg Hop] as Hbr
    · inext; iunfold bemuP; iexists d; isimp only [hbe]; iframe Hb Hg Hro Hop
    iapply HΦ
    iunfold srvBemuReaderAt
    iframe Hbr HT
    iright
    isplitr
    · ipureintro; exact Hvnn
    iexists ver; iexact Hv

end proof

end EtcdGrove
end Perennial
