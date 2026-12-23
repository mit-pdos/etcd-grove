/- Exchange the live path for a checked-out writer while the backend mutex is held. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterIncomingInstallLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornPermit
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvDfSwap
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvStoreDir
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapApply

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend storage
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.raft.v3
open mvcc.api srvApi

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [go_etcd_io.raft.v3.Assumptions] [go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
variable [go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable [go_etcd_io.etcd.server.v3.storage.Assumptions]


variable [go.BasicIntoValInj]

theorem incomingDir_eq (dd : GoString) (J K : Ino) :
    SrvStore.snapDirPin (GF := GF) dd J ∗ SrvStore.snapDirPin dd K ⊢ |={⊤}=> ⌜K = J⌝ := by
  unfold SrvStore.snapDirPin
  iintro ⟨⟨%R, #Hs, #Hp⟩, %R', #Hs', #Hp'⟩
  imod osSharedInv_roots (L := hG.goose_localGS) R ⊤ (by simp) $$ Hs with #HR
  imod osSharedInv_roots (L := hG.goose_localGS) R' ⊤ (by simp) $$ Hs' with #HR'
  icases osRoots_agree (L := hG.goose_localGS) R R' $$ HR HR' with %hr
  subst R'
  imodintro
  iapply osPathS_agree (L := hG.goose_localGS) R (config.snapDirOf dd) .discard .discard K J $$ Hp' Hp

variable (T : IProp GF) (P : BNames → IProp GF)
    (s : Loc) (γbe γlv : GName) (dd : GoString) (J : Ino)

def liveSlot : IProp GF :=
  iprop(□ SrvStore.snapDirPin dd J ∗ ∃ γs : GName,
    srvDfCellQ s γbe γlv γs (config.backendPathOf dd) T P true)

instance liveSlot_persistent : Persistent (liveSlot T P s γbe γlv dd J) := by
  unfold liveSlot; infer_instance

def incomingPath (key : Option GName) (B : BNames) : IProp GF :=
  match key with
  | none => bPathQ B.db (config.backendPathOf dd) srvRowShare J
  | some _ => liveSlot T P s γbe γlv dd J

def incomingOff (γbe : GName) (key : Option GName) : IProp GF :=
  match key with
  | none => srvDfOff γbe
  | some _ => iprop(True)

instance incomingOff_persistent (key : Option GName) : Persistent (incomingOff (GF := GF) γbe key) := by
  cases key <;> simp only [incomingOff] <;> infer_instance

variable (E : apply.AEnv GF) (lw : GName) (d : mvcc.KBReal) (key : Option GName)

def incomingWriterHeld : IProp GF :=
  match key with
  | none =>
    iprop(srvDfOff E.γbe ∗ bemuP s E.γbe E.γlv 1 ∗
      (lendRead lw false -∗ unbumpWit lw -∗ srvBeOwnLent s E lw))
  | some _ =>
    iprop(∃ γs : GName, srvDfCellQ s E.γbe E.γlv γs (config.backendPathOf dd) T P true ∗ T ∗
      dghostVar γs (.own (1 : Qp).half) false ∗ dghostVar E.γbe (.own (1 : Qp).half) (bkKey d) ∗
      dghostVar E.γlv (.own (1 : Qp).half) false ∗ apply.bkRT d ∗ srvBeRO d ∗
      bkRPool d.γB d.P d.be ∗ bOpen d.γB rdOpen)

theorem incomingBegin (γf p : GName) (hSnap : backend.Snapshot.spec (GF := GF) (hG := hG))
    (ht : E.BkTie = srvBkTie d) (hdrop : ∀ k, key = some k → P d.γB ⊢ bornWriteB γf (some k)) :
    incomingPath T P s E.γbe E.γlv dd J key d.γB ∗ incomingOff E.γbe key ∗
      bemuP s E.γbe E.γlv 1 ∗ (SnapshotRow.guarded p hSnap).be s E lw ∗ £ 1 ⊢
      |={⊤}=> bPathQ d.γB.db (config.backendPathOf dd) srvRowShare J ∗ bornWriteB γf key ∗
        incomingBorrow p E lw d ∗ incomingWriterHeld T P s dd E lw d key := by
  iintro ⟨Hpath, #Hoff, Hbm, Hbo, Hlc⟩
  icases ((SnapshotRow.guarded p hSnap).view s E lw).1 $$ Hbo with
    ⟨Hbo, Hflag, %b, %hb, #Hsh, Hown⟩
  obtain rfl := srvBkTie_inj d b (ht.symm.trans hb)
  cases key with
  | none =>
    isimp only [incomingPath, incomingOff] at Hpath Hoff
    iunfold srvBeOwnLent at Hbo
    icases Hbo with ⟨%b, %h, Hbe, Hg, #Hro, Hpl, Hrt, Hlv, #Hsh', Hlh, Hub⟩
    imodintro
    simp only [incomingWriterHeld, bornWriteB, incomingBorrow]
    iframe Hpath Hbm Hoff Hflag Hown Hsh Hlh Hub
    iintro Hl Hu
    iunfold srvBeOwnLent
    iexists b; iframe Hbe Hg Hro Hpl Hrt Hlv Hsh' Hl Hu
    ipureintro; exact h
  | some k =>
    isimp only [incomingPath, liveSlot] at Hpath
    icases Hpath with ⟨#Hdir, %γs, #Hcell⟩
    imod srvDfCell_swapBegin (lw := lw) s E γs (config.backendPathOf dd) T P
      $$ [$Hcell $Hbm $Hbo $Hlc] with ⟨%b, %h, Hs, Hg, Hlv, Hrt, #Hro, Hpl, Hop, Hl, Hu, ⟨%K, Hpath⟩, HT, HP⟩
    obtain rfl := srvBkTie_inj d b (ht.symm.trans h)
    imod SrvStore.snapDirPin_of_path dd d.γB K $$ [Hpath] with ⟨Hpath, #Hdir'⟩
    · iExactEq Hpath; rfl
    imod incomingDir_eq dd J K $$ [$Hdir $Hdir'] with %he
    subst K
    ihave Hw := hdrop k rfl $$ HP
    imodintro
    simp only [incomingWriterHeld, incomingBorrow]
    iframe Hpath Hw Hl Hu Hflag Hsh Hown
    iexists γs
    iframe Hcell HT Hs Hg Hlv Hrt Hro Hpl Hop

/-- Return the new path to the same owner who lent the old one. The
caller has established the new writer ticket during installation. -/
theorem incomingEnd (γf : GName) (γp : WTNames) (d' : mvcc.KBReal)
    (Tk : IProp GF) (htie : E.BkTie = srvBkTie d)
    (hget : ∀ k, key = some k → ⊢ Tk ∗ bornWriteB γf (some k) -∗ |NC={⊤}=> Tk ∗ P d'.γB) :
    ⊢ incomingWriterHeld T P s dd E lw d key ∗
      lendRead lw false ∗ unbumpWit lw ∗
      withBornWriteB γf key Tk ∗ bPathQ d'.γB.db (config.backendPathOf dd) srvRowShare J ∗
      srvBeDf d' (config.backendPathOf dd) true ∗ srvWTPool E γp ∗
      srvBeRO d' ∗ srvWTStockInv γp.cnt d' ∗ apply.bkRT d' ∗ bOpen d'.γB rdOpen ∗ £ 1 ∗ £ 1 -∗
    |NC={⊤}=> Tk ∗ incomingPath T P s E.γbe E.γlv dd J key d'.γB ∗
      srvBeAddr s ↦ srvBeIface d.be ∗
        (∃ d2 : mvcc.KBReal, ⌜bkKey d2 = bkKey d⌝ ∗ apply.bkRT d2) ∗
        apply.bkRT d ∗ srvBeRO d ∗ bkRPool d.γB d.P d.be ∗ bOpen d.γB rdOpen ∗
        dghostVar E.γlv (DFrac.own (1 : Qp).half) false ∗ lendRead lw false ∗ unbumpWit lw ∗
        (srvBeAddr s ↦ srvBeIface d'.be -∗ bemuP s E.γbe E.γlv 1 ∗
          srvBeAddr s ↦{DFrac.own (1 : Qp).half} srvBeIface d'.be ∗
          dghostVar E.γbe (DFrac.own (1 : Qp).half.half) (bkKey d')) := by
  iintro ⟨Hhold, Hl, Hu, Htk, Hpath, #Hdf, #Hwt, #Hro', #Hs', Hrt', Ho', Hlc, Hlc2⟩ Hnc
  cases key with
  | none =>
    isimp only [incomingWriterHeld] at Hhold
    icases Hhold with ⟨#Hoff, Hbm, Hback⟩
    ihave Hbo := Hback $$ Hl Hu
    imod srv_be_swapRead (lw := lw) s E γp d' $$ Hwt Hoff Hbm Hbo Hro' Hs' Hrt' Ho' Hlc
      with ⟨%d0, %h0, Hbe, Hrt2, Hrt, #Hro, Hpl, Ho, Hlv, Hl, Hu, Hb⟩
    obtain rfl := srvBkTie_inj d d0 (htie.symm.trans h0)
    imodintro; iframe Hnc
    simp only [incomingPath]
    isplitl [Htk]; · iExactEq Htk; rfl
    iframe Hpath
    iframe Hbe Hrt2 Hrt Hro Hpl Ho Hlv Hl Hu Hb
  | some k =>
    isimp only [incomingWriterHeld] at Hhold
    icases Hhold with ⟨%γs, #Hcell, HT, Hs, Hg, Hlv, Hrt, #Hro, Hpl, Ho⟩
    imod hget k rfl $$ [Htk] Hnc with ⟨Hnc, Htk, HP⟩
    · iExactEq Htk; rfl
    imod SrvStore.snapDirPin_of_path dd d'.γB J $$ Hpath with ⟨Hpath, #Hdir⟩
    imod srvDfCell_swapEnd s E γs (config.backendPathOf dd) T P γp d d'
      $$ [$Hcell $Hwt $Hs $Hg $Hlv $Hdf $HT $HP $Hro' $Hs' $Hrt' $Ho' $Hlc $Hlc2 Hpath] with
        ⟨Hbe, Hrt2, Hlv, Hb⟩
    · iexists J; iExactEq Hpath; rfl
    imodintro; iframe Hnc Htk
    simp only [incomingPath, liveSlot]
    isplitr
    · iframe Hdir; iexists γs; iexact Hcell
    iframe Hbe Hrt2 Hrt Hro Hpl Ho Hlv Hl Hu Hb

end Perennial.EtcdGrove.etcd_dist.Skel
