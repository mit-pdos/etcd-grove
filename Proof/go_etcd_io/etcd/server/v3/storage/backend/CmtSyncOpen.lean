/- I-B. Resynchronize the committed database and update its payload while the
live batch writer is locked. The writer identifies the committed data even
when earlier versions have the same stored index. -/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBackend

@[expose] public section

set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace backend

open Iris Iris.BI Iris.ProofMode Fs

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
/-- I-B. Resync and update against the live batch writer before releasing its lock. -/
theorem cmtK_sync_update [Sx : ExtSemantics fsExt] [okx : FsSemOk] [hasx : HasExt fsExt] (nex : FsNoErrAll)
    (hfs : theFs GF = some ⟨Sx, okx, hasx, nex⟩)
    (γ : BNames) (P : BParams) (W Pk Pkh : IProp GF) (Pr : GMap GoString BktData → IProp GF) (Hk : Data → IProp GF)
    (i0 : Fs.Ino)
    (KB : Data → Data → IProp GF)
    (hKBt : ∀ Dl Dn, Timeless (KB Dl Dn)) (IC : Data → Data → IProp GF) (Out : Data → IProp GF)
    (gic gout : GName) (γt : GName) (tx : Loc) (D S : Data) (G : GoString → Nat)
    (q : Qp) (E : CoPset) (hE : (↑cmtN : CoPset) ⊆ E) (R Q : IProp GF)
    (hupd : ⊢ KB D D -∗ R ={E \ ↑cmtN}=∗ KB D D ∗ Q) :
    cmtInvKcH γ P W Pk Pkh Pr i0 KB IC Out gic gout γt Hk ∗ bOpen γ q ∗
        txLive tx nm 1 (wView D S G) ∗ R ∗ notCrashed ⊢
      |={E}=> bOpen γ q ∗ txLive tx nm 1 (wView D S G) ∗
        notCrashed ∗ Q := by
  iintro ⟨#Hinv, Hopn, Htx, HR, Hnc⟩
  iunfold cmtInvKcH at Hinv
  icases Hinv with ⟨-, #Hsync, -, -, -, -, #HlastInv⟩
  iunfold cmtInvLastR at HlastInv
  icases HlastInv with ⟨%Last, %htLast, -, #Hinv⟩
  imod inv_acc hE $$ Hinv with ⟨Hb, Hclose⟩
  imod notCrashed_or_crashed $$ [$Hnc $Hb] with ⟨Hnc, Hb⟩
  iunfold cmtBodyLast at Hb
  icases Hb with (⟨%Dc, %Dl, Hk, HK, Hlast, #Hfk0, Hregs, Hct⟩ | ⟨>#Hst, -⟩)
  rotate_left
  · iunfold bOpen at Hopn
    icases Hopn with ⟨Hopn, -⟩
    iunfold bStopped at Hst
    icombine Hopn Hst gives %Hcb
    exact absurd Hcb.2 (by decide)
  haveI := hKBt Dl Dc
  haveI := htLast Dc
  icases HK with >HK
  ihave Hk := later_mono (dbCrashKeep_take γ.db i0 Dl Dc) $$ Hk
  icases Hk with ⟨%ν, Hh, Hhole⟩
  isimp only [backend.dbHalfV, onFs_some hfs] at Hh
  icases Hh with >Hh
  isimp only [backend.txLive, onFs_some hfs] at Htx
  icases bbolt.boltTx_synced γ.db tx 1 (1 : Qp).half (wView D S G) rfl Dc ν $$ [$Htx $Hh] with
    ⟨Htx, Hh, %hD, #Hsy⟩
  have hD' : D = Dc := hD
  subst hD'
  ihave Hhole : ▷ dbCrashHole γ.db i0 D D ν $$ [Hhole]
  · isimp only [backend.dbCrashHole, onFs_some hfs] at Hhole
    isimp only [backend.dbCrashHole, onFs_some hfs]
    inext
    icases Hhole with ⟨Hhole, #Hi⟩
    iframe Hi
    iapply bbolt.boltCrashHole_synced γ.db i0 Dl D ν $$ [$Hhole $Hsy]
  iunfold kbSyncI at Hsync
  icases Hsync with #Hsync
  imod Hsync $$ %Dl %D HK with ⟨HK, #Hout⟩
  imod hupd $$ HK HR with ⟨HK, HQ⟩
  imod Hclose $$ [Hh Hhole HK Hlast Hregs Hct] with -
  · inext
    ileft
    iunfold cmtBodyLast
    ileft
    iexists D, D
    iframe HK Hlast Hregs Hct
    iframe #
    iapply dbCrashKeep_putSame γ.db i0 D D ν
    iframe Hhole
    isimp only [backend.dbHalfV, onFs_some hfs]
    iexact Hh
  imodintro
  iframe Hnc Hopn HQ
  isimp only [backend.txLive, onFs_some hfs]
  iexact Htx

theorem cmtK_sync_updateW (γ : BNames) (P : BParams) (W Pk : IProp GF) (i0 : Fs.Ino)
    (KB : Data → Data → IProp GF) [hKBt : ∀ Dl Dn, Timeless (KB Dl Dn)]
    (IC : Data → Data → IProp GF) (Out : Data → IProp GF)
    (gic gout γt : GName) (Hk : Data → IProp GF) (Pr : GMap GoString BktData → IProp GF)
    (tx : Loc) (D : Data) (q : Qp) (E : CoPset) (hE : (↑cmtN : CoPset) ⊆ E) (R Q : IProp GF)
    (hupd : ⊢ KB D D -∗ R ={E \ ↑cmtN}=∗ KB D D ∗ Q) :
    ⊢ cmtInvKc γ P W Pk i0 KB IC Out gic gout γt Hk Pr -∗ bOpen γ q -∗
        ownWTx tx nm D D -∗ notCrashed -∗ R ={E}=∗
      bOpen γ q ∗ ownWTx tx nm D D ∗ notCrashed ∗ Q := by
  rcases hfs : theFs GF with _ | ⟨Sx, okx, hasx, nex⟩
  · simp only [ownWTx, ownWTxG, txLive, onFs_none hfs]
    iintro - - ⟨%G, H, -⟩
    iexfalso; iexact H
  · simp only [ownWTx, ownWTxG]
    iintro #Hinv Ho ⟨%G, Hl, #Hw⟩ Hnc HR
    ihave #Hkh : cmtInvKcH γ P W Pk Pk Pr i0 KB IC Out gic gout γt Hk $$ []
    · iunfold cmtInvKc at Hinv; iunfold cmtInvKcH; iexact Hinv
    imod cmtK_sync_update nex hfs γ P W Pk Pk Pr Hk i0 KB hKBt IC Out gic gout γt tx D D G q E hE R Q hupd
      $$ [$Hkh $Ho $Hl $HR $Hnc] with ⟨Ho, Hl, Hnc, HQ⟩
    imodintro
    iframe Hnc Ho HQ
    iexists G; iframe Hl Hw
end proof
end backend
end EtcdGrove
end Perennial
