/-
**B4-R R4 task 4: the `.recover` bundle in crash mode** (2026-12-05, `notes/etcd-crash-b4r-r4.md`, START HERE). What the
crash-mode restart arm's recovery wand gives `recoverSnapshot.specAtM` (and through it `RecoverSnapshotBackend.spec`):
`rsbRecPreM` at the mode family `srvRecMode` ((M1), coordinator-E #50 7447471832), the rows' share of the backend path's
claim (`srvRowShare`, `srvRowShare_fracRest`), its update and continuation from the slot's rows (`srvRecLent`). Lean-first.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.KBStep
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.recoverSnapshot
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrapBackendRestartAt

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace crashK

open Iris Iris.BI Iris.ProofMode Fs backend bkImage storage go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section recPre
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The snapshot backend's open mode, as a family over the renamed inode** ((M1)): the crash mode (hNS H7, N4 (b1):
without the inode, which the open's outcome names, the renamed file `is`, `srvOpen1Lent`), the payload `srvKBWF` at the floor `B.Dn` for the new generation `B.γr1`, the certificate `srvICF … B.γr1
B.Dn` saved at `gic`, the crashed-side token `B.γt1` (`srvRecLent`'s continuation's mode); (d6 (C), 2026-12-08) the
certificate relational (`fun Dn S`), the sync output the persisted-index floor's lower bound (until then `True`). -/
abbrev srvRecMode (γ : SrvRaft) (B : SrvRowsB GF) (gic gout : GName) : Fs.Ino → BModeF HasLC.hasLC GF :=
  fun _ => .crash (srvKBWF γ B.ρo B.γm B.γf B.γq B.γpf B.γr1 B.Dn) (fun Dn S => srvICF γ B.ρo B.γr1 B.γq B.Dn Dn S)
    (fun D => monoNatLbOwn B.γpf (uint.nat (metaIdxOf D))) gic gout B.γt1 B.γgq1 rfl (fun _ _ => inferInstance)

/-- Code's half of the backend path's claim and the rows' half make it whole (`RecoverSnapshotBackend.spec`'s
`fracRest c2 s2` at the keep slot's shares). -/
theorem srvRowShare_fracRest : fracRest srvRowShare (some srvRowShare) := by
  show srvRowShare + srvRowShare = 1
  unfold srvRowShare
  exact Qp.half_add_half 1

/-- **Code's half of the backend path's claim, as `rsbRecPreM` takes it** ((P1), 2026-12-06): the path side's half of
the generation's inode (the crash-mode open's output, `openOutM`'s `inoCur`; landing 1, 2026-12-18: until then the
persistent inode tag, which cannot give the fractional ghost variable; #92 landing 2b-1: code's quarter, the opener's
parked against the rows' token, `inoPark`) and code's half of the claim on the name, which `srvOpen0Lent`'s commit hands back in its
`Qc`, are `bPathQ` at the rows' share in the rows' directory. -/
theorem srvBPathQ_of_open0 (γd : VDB) (path : GoString) (i0 J : Fs.Ino) :
    inoCur (GF := GF) γd (1 : Qp).half.half i0 ∗ onFs (nameAtFQJ path srvRowShare i0 J) ⊢
      bPathQ γd path srvRowShare J := by
  rcases hfs : theFs GF with _ | ⟨S, ok, has, ne⟩
  · simp only [bPathQ, onFs_none hfs]
    iintro ⟨-, H⟩
    iexact H
  simp only [bPathQ, onFs_some hfs]
  iintro ⟨Hi, Hn⟩
  iexists i0
  iframe Hn
  rw [show srvRowShare = (1 : Qp).half from rfl]
  iexact Hi

open Classical in
/-- **`RecoverSnapshotBackend`'s bundle in crash mode** (task 4): the old backend's `Close` premises (opened in crash
mode at the image's file `B.i0`: its stop channels at the tag `some B.i0`, its commit invariant `cmtInvKc γo … B.i0`),
the snapshot's file held, code's half of the backend path's claim at the rows' directory `B.J` (as `srvOpen0Lent`'s commit
returns it, with the open's inode tag: `srvBPathQ_of_open0`, (P1) 2026-12-06), `openPre` at every
inode of the mode family, and what `srvRecLent` takes (the slot's rows, the snapshot's certificate, code's witness at
`⟨w, .stopped⟩`, the new generation's crashed-side token and certificate name) give `rsbRecPreM` at the rows' share,
the mode family `srvRecMode`, the frame `srvOpen1Qc` (`Wt ⟨w, .open1 j⟩` and code's half of the renamed name, (R7)) and the rename's output `Wt ⟨w, .renamed j⟩ ∗ srvSnapShot
B.γs is Ds`. The index premise is the recovery branch's (`metaIdxOf B.Dn` the old backend's stored index `c`, below the
snapshot's, which is `Ds`'s). `Wt ⟨w, .stopped⟩` comes from `srvStopLent`, which the caller runs before
`recoverSnapshot` on the recovery branch (the two phases' rows are the same text). -/
theorem srvRsbRecPreK (Nk : Namespace) (hNk : (↑Nk : CoPset) ⊆ osAuMask)
    (hcmt : (↑cmtN : CoPset) ⊆ osAuMask \ ↑Nk) (hino : (↑inoMN : CoPset) ⊆ osAuMask \ ↑Nk)
    (Wt : RowPh → IProp GF) (γ : SrvRaft) (id : w64) (dd : GoString) (B : SrvRowsB GF) (KT KP : IProp GF)
    (w : WalPh) (j : w64) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bo hk : Loc)
    (md : SnapshotMetadataM) (γo : BNames) (P0 : BParams) (W0 Pk0 X Y : IProp GF) (IC0 : Data → Data → IProp GF)
    (Out0 : Data → IProp GF) (gic0 gout0 : GName) (P : BParams) (Ds : Data) (W Pk K : BNames → IProp GF) (γd : VDB) (R' : IProp GF)
    (gic gout : GName) (dsn : GoString) (c : w64)
    {Pkh0 Sv0 : IProp GF}
    (hdst : config.backendPathOf cfg.DataDir' = child dsn go!"db")
    (hNk1 : (↑Nk : CoPset) ⊆
      (((⊤ : CoPset) \ ↑(dbNs (config.backendPathOf cfg.DataDir'))) \ ↑osN) \ ↑osShN)
    (hnf : cfg.UnsafeNoFsync' = false) (hc : metaIdxOf B.Dn = c) (hj : metaIdxOf Ds = md.Index')
    (hlt : uint.Z c < uint.Z md.Index') :
    srvFilesLent Nk Wt (srvRowsT id B KT (fun g => srvKBWF γ B.ρo B.γm B.γf B.γq B.γpf g B.Dn))
        (srvRowsP dd B KP (fun g => srvKBWF γ B.ρo B.γm B.γf B.γq B.γpf g B.Dn)) ∗
      cmtInvKc γo P0 W0 Pk0 (srvKBWF γ B.ρo B.γm B.γf B.γq B.γpf B.γr B.Dn) IC0 Out0 gic0 gout0 B.γt ∗
      inoPark γo.db B.i0 B.γgq ∗
      □ bkImgAny γ B.ρo Ds ∗ monoNatLbOwn B.γq (uint.nat (metaIdxOf Ds)) ∗ Wt ⟨w, .stopped⟩ ∗ token B.γt1 ∗
      token B.γgq1 ∗
      savedPredOwn gic DFrac.discard (fun p : Data × Data => srvICF γ B.ρo B.γr1 B.γq B.Dn p.1 p.2) ∗
      savedPredOwn gout DFrac.discard (fun D : Data => monoNatLbOwn B.γpf (uint.nat (metaIdxOf D))) ∗
      -- (D11 (b) layer 2) the old backend at the stop request's held resources `Pkh0 Sv0` (`rsbRecPreM`'s)
      isBackendS γo P0 W0 Pk0 Pkh0 Sv0 bo (fun _ => iprop(True)) ∗ isStopChansM γo P0 W0 Pk0 bo (some B.i0) ∗ bOpen γo 1 ∗ X ∗
      commitReq γo P0 Pk0 Pkh0 Sv0 bo X Y ∗
      snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') Ds R' ∗
      inoCur γd (1 : Qp).half.half B.i0 ∗ onFs (nameAtFQJ (config.backendPathOf cfg.DataDir') srvRowShare B.i0 B.J) ∗
      (∀ is : Fs.Ino, openPre cfg
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.BackendHooks.ty) #hk)
        P Ds W Pk K (srvRecMode γ B gic gout is)) ⊢
    rsbRecPreM cfg bo hk md γo P0 W0 Pk0 X Y (some B.i0) P Ds W Pk K γd R' srvRowShare (some srvRowShare)
      (srvRecMode γ B gic gout) (srvCodeQc Wt ⟨w, .open1 j⟩ B.J)
        (fun _ => srvOpen1Qc Wt B w j (config.backendPathOf cfg.DataDir'))
      (fun is => iprop(Wt ⟨w, .renamed j⟩ ∗ srvSnapShot B.γs is Ds)) := by
  iintro ⟨#Hlent, #Hinv, #Htag, #HI, #HqS, HW, Htok, Htq1, #Hsv, #Hso, #HB, HSC, Hopen, HX, Hreq, Hheld, Hino, Hname, Hopre⟩
  ihave Hpath := srvBPathQ_of_open0 γd (config.backendPathOf cfg.DataDir') B.i0 B.J $$ [Hino Hname]
  · iframe Hino Hname
  ihave ⟨Hst, Hkn⟩ := srvRecLent Nk hNk hcmt hino Wt γ id dd B KT KP w j γo P0 W0 Pk0 IC0 Out0 gic0 gout0 γd
      (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') (config.backendPathOf cfg.DataDir') dsn Ds c
      md.Index' cfg.UnsafeNoFsync' P W Pk gic gout hdst hNk1 hnf hc hj hlt $$ [HW Htok Htq1]
  · iframe HW Htok Htq1 Hlent Hinv Htag HI HqS Hsv Hso
  unfold rsbRecPreM
  iexists Pkh0, Sv0, (fun _ => iprop(True))
  iframe HB HSC Hopen HX Hreq Hheld Hopre
  iexists B.J
  iframe Hpath
  isplitl [Hst]
  · iintro #Hrc
    simp only [recClosedM]
    iapply Hst
    iexact Hrc
  · iexact Hkn

open Classical in
/-- **The `.recover` bundle closes end to end** ((P1), 2026-12-06): what the crash-mode open at the image's file `B.i0`
leaves (`OpenBackend`'s `openOutM … (.crash B.i0 …)` at the frame `srvOpen0Lent` passes it, `Wt ⟨w, .open0⟩` and code's
half of the claim on the backend path; the inode tag of its `newPostKM … (some B.i0)`), with the generation's
`notCrashed`, is, after `srvStopLent`, `srvRsbRecPreK`'s input: so `recoverSnapshot.specAtM`'s recovery wand at the
mode family `srvRecMode` is built from the open's output and the slot's rows alone (the old backend's names `γo`, its
database names `γo.db`). -/
theorem srvRecBundleK (Nk : Namespace) (hNk : (↑Nk : CoPset) ⊆ osAuMask)
    (hcmt : (↑cmtN : CoPset) ⊆ osAuMask \ ↑Nk) (hino : (↑inoMN : CoPset) ⊆ osAuMask \ ↑Nk)
    (Wt : RowPh → IProp GF) (γ : SrvRaft) (id : w64) (dd : GoString) (B : SrvRowsB GF) (KT KP : IProp GF)
    (w : WalPh) (j : w64) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bo hk : Loc)
    (md : SnapshotMetadataM) (γo : BNames) (P0 : BParams) (W0 Pk0 : BNames → IProp GF) (X Y : IProp GF)
    (IC0 : Data → Data → IProp GF) (Out0 : Data → IProp GF) (gic0 gout0 : GName) (P : BParams) (Ds : Data) (W Pk K : BNames → IProp GF) (R' : IProp GF)
    (gic gout : GName) (dsn : GoString) (c : w64) (nf : Bool) (E : CoPset) (hE : (↑Nk : CoPset) ⊆ E)
    {Pkh0 Sv0 : IProp GF}
    (hdst : config.backendPathOf cfg.DataDir' = child dsn go!"db")
    (hNk1 : (↑Nk : CoPset) ⊆
      (((⊤ : CoPset) \ ↑(dbNs (config.backendPathOf cfg.DataDir'))) \ ↑osN) \ ↑osShN)
    (hnf : cfg.UnsafeNoFsync' = false) (hc : metaIdxOf B.Dn = c) (hj : metaIdxOf Ds = md.Index')
    (hlt : uint.Z c < uint.Z md.Index') :
    srvFilesLent Nk Wt (srvRowsT id B KT (fun g => srvKBWF γ B.ρo B.γm B.γf B.γq B.γpf g B.Dn))
        (srvRowsP dd B KP (fun g => srvKBWF γ B.ρo B.γm B.γf B.γq B.γpf g B.Dn)) ∗
      openOutM (config.backendPathOf cfg.DataDir') γo P0 W0 Pk0 nf
        (fun _ => iprop(Wt ⟨w, .open0⟩ ∗ onFs (nameAtFQJ (config.backendPathOf cfg.DataDir') srvRowShare B.i0 B.J))) B.i0
        (.crash (srvKBWF γ B.ρo B.γm B.γf B.γq B.γpf B.γr B.Dn) IC0 Out0 gic0 gout0 B.γt B.γgq rfl (fun _ _ => inferInstance)) ∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
      □ bkImgAny γ B.ρo Ds ∗ monoNatLbOwn B.γq (uint.nat (metaIdxOf Ds)) ∗ token B.γt1 ∗ token B.γgq1 ∗ savedPredOwn gic DFrac.discard (fun p : Data × Data => srvICF γ B.ρo B.γr1 B.γq B.Dn p.1 p.2) ∗
      savedPredOwn gout DFrac.discard (fun D : Data => monoNatLbOwn B.γpf (uint.nat (metaIdxOf D))) ∗
      -- (D11 (b) layer 2) the old backend at the stop request's held resources `Pkh0 Sv0` (`rsbRecPreM`'s)
      isBackendS γo P0 (W0 γo) (Pk0 γo) Pkh0 Sv0 bo (fun _ => iprop(True)) ∗
      isStopChansM γo P0 (W0 γo) (Pk0 γo) bo (some B.i0) ∗ bOpen γo 1 ∗ X ∗
      commitReq γo P0 (Pk0 γo) Pkh0 Sv0 bo X Y ∗
      snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') Ds R' ∗
      (∀ is : Fs.Ino, openPre cfg
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.BackendHooks.ty) #hk)
        P Ds W Pk K (srvRecMode γ B gic gout is)) ⊢
    |={E}=> notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
      rsbRecPreM cfg bo hk md γo P0 (W0 γo) (Pk0 γo) X Y (some B.i0) P Ds W Pk K γo.db R' srvRowShare
        (some srvRowShare) (srvRecMode γ B gic gout) (srvCodeQc Wt ⟨w, .open1 j⟩ B.J)
        (fun _ => srvOpen1Qc Wt B w j (config.backendPathOf cfg.DataDir'))
        (fun is => iprop(Wt ⟨w, .renamed j⟩ ∗ srvSnapShot B.γs is Ds)) := by
  simp only [openOutM]
  iintro ⟨#Hlent, ⟨#Hinv, ⟨%_, HW, Hname⟩, -, Hino, #Htag⟩, Hnc, #HI, #HqS, Htok, Htq1, #Hsv, #Hso, #HB, HSC, Hopen, HX, Hreq, Hheld, Hopre⟩
  imod srvStopLent Nk Wt id dd B KT KP (fun g => srvKBWF γ B.ρo B.γm B.γf B.γq B.γpf g B.Dn) w E hE $$ [Hlent HW Hnc]
    with ⟨Hnc, HW⟩
  · iframe Hlent HW Hnc
  imodintro
  iframe Hnc
  iapply srvRsbRecPreK Nk hNk hcmt hino Wt γ id dd B KT KP w j cfg bo hk md γo P0 (W0 γo) (Pk0 γo) X Y IC0 Out0 gic0 gout0 P Ds W
    Pk K γo.db R' gic gout dsn c hdst hNk1 hnf hc hj hlt
  iframe Hlent Hinv Htag HI HqS HW Htok Htq1 Hsv Hso HB HSC Hopen HX Hreq Hheld Hino Hname Hopre

open Classical in
/-- (B4-R R7, task 3) **`bootstrapBackend.specRestartAtM`'s recovery law in crash mode**: at the crash-mode open over
the image's file `B.i0` (`md0 := .crash B.i0 (srvKBWF … B.γr B.Dn) IC0 Out0 gic0 gout0 B.γt …`, whose stopped frame `Qs` is
`Wt ⟨w, .stopped⟩` with code's half of the backend path's claim, `srvOpen0Lent`'s commit and `srvStopLent`), the
caller's resource `Kp := token B.γt1 ∗ token B.γgq1` (#92 landing 2b-2 stage 1: the snapshot open's tokens; the old
backend's parked quarter comes from the open's output, `inoPark`, no longer the law's tag premise) and the open's output
give `bkRecParts` at the rows' share, the mode family `srvRecMode`, the frame `srvOpen1Qc` and the rename's output
`Wt ⟨w, .renamed j⟩ ∗ srvSnapShot B.γs is Dj`, for the snapshot of index `j` over `Dj` (an image, `bkImgAny`), above
the old backend's stored index `c` (`metaIdxOf B.Dn`). The persistent parts (`srvFilesLent`, the image, the saved
certificate predicate) are fixed before the open; the law at the base pair and the take's are its instances. -/
theorem srvRecLawK (Nk : Namespace) (hNk : (↑Nk : CoPset) ⊆ osAuMask)
    (hcmt : (↑cmtN : CoPset) ⊆ osAuMask \ ↑Nk) (hino : (↑inoMN : CoPset) ⊆ osAuMask \ ↑Nk)
    (Wt : RowPh → IProp GF) (γ : SrvRaft) (id : w64) (dd : GoString) (B : SrvRowsB GF) (KT KP : IProp GF)
    (w : WalPh) (j : w64) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (γo : BNames) (P0 : BParams) (W0 Pk0 : BNames → IProp GF) (IC0 : Data → Data → IProp GF) (Out0 : Data → IProp GF) (gic0 gout0 : GName)
    (P : BParams) (Dj : Data) (W Pk : BNames → IProp GF) (gic gout : GName) (dsn : GoString) (c : w64)
    (hdst : config.backendPathOf cfg.DataDir' = child dsn go!"db")
    (hNk1 : (↑Nk : CoPset) ⊆
      (((⊤ : CoPset) \ ↑(dbNs (config.backendPathOf cfg.DataDir'))) \ ↑osN) \ ↑osShN)
    (hnf : cfg.UnsafeNoFsync' = false) (hc : metaIdxOf B.Dn = c) (hj : metaIdxOf Dj = j)
    (hlt : uint.Z c < uint.Z j) :
    srvFilesLent Nk Wt (srvRowsT id B KT (fun g => srvKBWF γ B.ρo B.γm B.γf B.γq B.γpf g B.Dn))
        (srvRowsP dd B KP (fun g => srvKBWF γ B.ρo B.γm B.γf B.γq B.γpf g B.Dn)) ∗
      □ bkImgAny γ B.ρo Dj ∗ monoNatLbOwn B.γq (uint.nat (metaIdxOf Dj)) ∗ savedPredOwn gic DFrac.discard (fun p : Data × Data => srvICF γ B.ρo B.γr1 B.γq B.Dn p.1 p.2) ∗
      savedPredOwn gout DFrac.discard (fun D : Data => monoNatLbOwn B.γpf (uint.nat (metaIdxOf D))) ∗
      token B.γt1 ∗ token B.γgq1 ∗
      openOutM (config.backendPathOf cfg.DataDir') γo P0 W0 Pk0 cfg.UnsafeNoFsync'
        (fun _ => iprop(Wt ⟨w, .stopped⟩ ∗ onFs (nameAtFQJ (config.backendPathOf cfg.DataDir') srvRowShare B.i0 B.J))) B.i0
        (.crash (srvKBWF γ B.ρo B.γm B.γf B.γq B.γpf B.γr B.Dn) IC0 Out0 gic0 gout0 B.γt B.γgq rfl (fun _ _ => inferInstance)) ⊢
    bkRecParts cfg j Dj γo (some B.i0) srvRowShare (some srvRowShare) (srvRecMode γ B gic gout)
      (srvCodeQc Wt ⟨w, .open1 j⟩ B.J)
        (fun _ => srvOpen1Qc Wt B w j (config.backendPathOf cfg.DataDir'))
      (fun is => iprop(Wt ⟨w, .renamed j⟩ ∗ srvSnapShot B.γs is Dj)) P W Pk := by
  simp only [openOutM]
  iintro ⟨#Hlent, #HI, #HqS, #Hsv, #Hso, Htok, Htq1, ⟨#Hinv, ⟨%_, HW, Hname⟩, -, Hino, #Htag⟩⟩
  ihave Hpath := srvBPathQ_of_open0 γo.db (config.backendPathOf cfg.DataDir') B.i0 B.J $$ [Hino Hname]
  · iframe Hino Hname
  ihave ⟨Hst, Hkn⟩ := srvRecLent Nk hNk hcmt hino Wt γ id dd B KT KP w j γo P0 (W0 γo) (Pk0 γo) IC0 Out0 gic0 gout0 γo.db
      (snap.snapDBPath (config.snapDirOf cfg.DataDir') j) (config.backendPathOf cfg.DataDir') dsn Dj c
      j cfg.UnsafeNoFsync' P W Pk gic gout hdst hNk1 hnf hc hj hlt $$ [HW Htok Htq1]
  · iframe HW Htok Htq1 Hlent Hinv Htag HI HqS Hsv Hso
  unfold bkRecParts bkRecPartsQ
  iintro %_
  iexists B.J
  iframe Hpath
  isplitl [Hst]
  · -- (T+B1) the update at the closed data; the tie unused here
    iintro %D0 #Hrc - %_
    simp only [recClosedAtM]
    iapply Hst
    iapply recClosed_of_at γo D0 $$ Hrc
  · iexact Hkn

end recPre

end crashK
end EtcdGrove
end Perennial
