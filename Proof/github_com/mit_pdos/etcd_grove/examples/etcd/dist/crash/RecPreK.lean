/-
**B4-R R4 task 4: the `.recover` bundle in crash mode** (2026-12-05, `notes/etcd-crash-b4r-r4.md`, START HERE). What the
crash-mode restart arm's recovery wand gives `recoverSnapshot.specAtM` (and through it `RecoverSnapshotBackend.spec`):
`rsbRecPreM` at the mode family `srvRecMode` ((M1), coordinator-E #50 7447471832), the rows' share of the backend path's
claim (`srvRowShare`, `srvRowShare_fracRest`), its update and continuation from the slot's rows (`srvRecLent`). Lean-first.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.KBStep
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.recoverSnapshot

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

/-- **The snapshot backend's open mode, as a family over the renamed inode** ((M1)): the crash mode at the renamed
file `is`, the payload `srvKBWF` at the floor `B.Dn` for the new generation `B.γr1`, the certificate `srvICF … B.γr1
B.Dn` saved at `gic`, the crashed-side token `B.γt1` (`srvRecLent`'s continuation's mode). -/
abbrev srvRecMode (γ : SrvRaft) (B : SrvRowsB GF) (gic : GName) : Fs.Ino → BMode HasLC.hasLC GF :=
  fun is => .crash is (srvKBWF γ B.ρo B.γm B.γf B.γr1 B.Dn) (srvICF γ B.ρo B.γr1 B.Dn) gic B.γt1 rfl
    (fun _ _ => inferInstance)

/-- Code's half of the backend path's claim and the rows' half make it whole (`RecoverSnapshotBackend.spec`'s
`fracRest c2 s2` at the keep slot's shares). -/
theorem srvRowShare_fracRest : fracRest srvRowShare (some srvRowShare) := by
  show srvRowShare + srvRowShare = 1
  unfold srvRowShare
  exact Qp.half_add_half 1

open Classical in
/-- **`RecoverSnapshotBackend`'s bundle in crash mode** (task 4): the old backend's `Close` premises (opened in crash
mode at the image's file `B.i0`: its stop channels at the tag `some B.i0`, its commit invariant `cmtInvKc γo … B.i0`),
the snapshot's file held, code's half of the backend path's claim at the rows' directory `B.J`, `openPre` at every
inode of the mode family, and what `srvRecLent` takes (the slot's rows, the snapshot's certificate, code's witness at
`⟨w, .stopped⟩`, the new generation's crashed-side token and certificate name) give `rsbRecPreM` at the rows' share,
the mode family `srvRecMode`, the frame `Wt ⟨w, .open1 j⟩` and the rename's output `Wt ⟨w, .renamed j⟩ ∗ srvSnapShot
B.γs is Ds`. The index premise is the recovery branch's (`metaIdxOf B.Dn` the old backend's stored index `c`, below the
snapshot's, which is `Ds`'s). `Wt ⟨w, .stopped⟩` comes from `srvStopLent`, which the caller runs before
`recoverSnapshot` on the recovery branch (the two phases' rows are the same text). -/
theorem srvRsbRecPreK (Nk : Namespace) (hNk : (↑Nk : CoPset) ⊆ osAuMask)
    (hcmt : (↑cmtN : CoPset) ⊆ osAuMask \ ↑Nk)
    (Wt : RowPh → IProp GF) (γ : SrvRaft) (id : w64) (dd : GoString) (B : SrvRowsB GF) (KT KP : IProp GF)
    (w : WalPh) (j : w64) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (bo hk : Loc)
    (md : SnapshotMetadataM) (γo : BNames) (P0 : BParams) (W0 Pk0 X Y : IProp GF) (IC0 : Data → IProp GF)
    (gic0 : GName) (P : BParams) (Ds : Data) (W Pk K : BNames → IProp GF) (γd : DBNames) (R' : IProp GF)
    (gic : GName) (dsn : GoString) (c : w64)
    (hdst : config.backendPathOf cfg.DataDir' = child dsn go!"db")
    (hNk1 : (↑Nk : CoPset) ⊆
      (((⊤ : CoPset) \ ↑(dbNs (config.backendPathOf cfg.DataDir'))) \ ↑osN) \ ↑osShN)
    (hnf : cfg.UnsafeNoFsync' = false) (hc : metaIdxOf B.Dn = c) (hj : metaIdxOf Ds = md.Index')
    (hlt : uint.Z c < uint.Z md.Index') :
    srvFilesLent Nk Wt (srvRowsT id B KT (fun g => srvKBWF γ B.ρo B.γm B.γf g B.Dn))
        (srvRowsP dd B KP (fun g => srvKBWF γ B.ρo B.γm B.γf g B.Dn)) ∗
      cmtInvKc γo P0 W0 Pk0 B.i0 (srvKBWF γ B.ρo B.γm B.γf B.γr B.Dn) IC0 gic0 B.γt ∗
      □ bkImgAny γ B.ρo Ds ∗ Wt ⟨w, .stopped⟩ ∗ token B.γt1 ∗
      savedPredOwn gic DFrac.discard (srvICF γ B.ρo B.γr1 B.Dn) ∗
      isBackend γo P0 W0 Pk0 bo ∗ isStopChansM γo P0 W0 Pk0 bo (some B.i0) ∗ bOpen γo 1 ∗ X ∗
      commitReq γo P0 Pk0 bo X Y ∗
      snapHeld (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') Ds R' ∗
      bPathQ γd (config.backendPathOf cfg.DataDir') srvRowShare B.J ∗
      (∀ is : Fs.Ino, openPre cfg
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.BackendHooks.ty) #hk)
        P Ds W Pk K (srvRecMode γ B gic is)) ⊢
    rsbRecPreM cfg bo hk md γo P0 W0 Pk0 X Y (some B.i0) P Ds W Pk K γd R' srvRowShare (some srvRowShare)
      (srvRecMode γ B gic) (Wt ⟨w, .open1 j⟩) (fun is => iprop(Wt ⟨w, .renamed j⟩ ∗ srvSnapShot B.γs is Ds)) := by
  iintro ⟨#Hlent, #Hinv, #HI, HW, Htok, #Hsv, #HB, HSC, Hopen, HX, Hreq, Hheld, Hpath, Hopre⟩
  ihave ⟨Hst, Hkn⟩ := srvRecLent Nk hNk hcmt Wt γ id dd B KT KP w j γo P0 W0 Pk0 IC0 gic0 γd
      (snap.snapDBPath (config.snapDirOf cfg.DataDir') md.Index') (config.backendPathOf cfg.DataDir') dsn Ds c
      md.Index' cfg.UnsafeNoFsync' P W Pk gic hdst hNk1 hnf hc hj hlt $$ [HW Htok]
  · iframe HW Htok Hlent Hinv HI Hsv
  unfold rsbRecPreM
  iframe HB HSC Hopen HX Hreq Hheld Hopre
  iexists B.J
  iframe Hpath
  isplitl [Hst]
  · iintro #Hrc
    simp only [recClosedM]
    iapply Hst
    iexact Hrc
  · iexact Hkn

end recPre

end crashK
end EtcdGrove
end Perennial
