/- Lean-first (no Rocq counterpart).

**The concrete stores' sides of the first start** (#92, the d4-hSC lead's plan of 2026-12-10; etcd-grove-d4 hSC
helper btfs): `btfDataC`, a `BtFData` at the real data store (`isDataStore`/`dataCodeF`, the mode `btfMf`), and
`btfWalC`, a `BtFWal` at the real WAL store (`BtFWalOps.lean`'s `walWt`/`walWu`/`walWh`), with the named laws of
`bootFirstS_holds` that are already proved for such sides, re-stated at the instances.

The fields not yet fixed (the touches' and the snapshot's frames, the open's rows and frames, the torn path's data
frames, the WAL side's torn-path states) are a parameter record (`BtFDataP`, `BtFWalP`) until their laws are proved:
every law here holds at every choice of them.

**The member's fact** `Pm := memberInvXs` is `memberInvX` with the member's snapshot location tied to the data store's
`dc.γd` (`Cm.γ.snapLoc id = some dc.γd`, `compDiskI`'s tie): the snapshot step's take of the snapshot map
(`compX_takeSnapMapG`, `BtFSnapMap.lean`) needs it, and `hSS`'s post names the map at `dc.γd` (#92 7608521397). The
laws proved over `memberInvX` hold over it (`memberInvXs_x`).

Defs tier: definitions and lemmas, no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BtFFxR
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BtFWalOps
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BtFWalDirty
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BtFSnapMap

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Iris.ProofMode backend storage go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- **The member's fact with its snapshot location** (`btfDataC`'s `Pm`): `memberInvX`, and the member's snapshot
location is the data store's `dc.γd` (the map `compX.unborn` holds is at `dc.γd`, so the snapshot step can hand it out
there, `compX_takeSnapMapG`'s `hd`). Persistent. -/
def memberInvXs (X : WalAbs → IProp GF) (C : CoupleCtx) (dc : DataN) (g : DataG) (γnm γhw γds : GName) : IProp GF :=
  iprop(∃ (Cm : MemberCl) (id : w64) (γwf γt γrl : GName),
    ⌜X = compWalLife γwf g.γbn g.γpn g.γwt ∧ Cm.γ.snapLoc id = some dc.γd⌝ ∗
      memberInvR (compX Cm id dc g γrl) C γwf dc.γf γt γnm γhw γds)

instance memberInvXs_persistent (X : WalAbs → IProp GF) (C : CoupleCtx) (dc : DataN) (g : DataG)
    (γnm γhw γds : GName) : Persistent (memberInvXs (GF := GF) X C dc g γnm γhw γds) := by
  unfold memberInvXs memberInvR; infer_instance

/-- `memberInvXs` forgets its tie. -/
theorem memberInvXs_x (X : WalAbs → IProp GF) (C : CoupleCtx) (dc : DataN) (g : DataG) (γnm γhw γds : GName) :
    memberInvXs (GF := GF) X C dc g γnm γhw γds ⊢ memberInvX X C dc g γnm γhw γds := by
  unfold memberInvXs memberInvX
  iintro ⟨%Cm, %id, %γwf, %γt, %γrl, %h, Hm⟩
  iexists Cm, id, γwf, γt, γrl
  iframe Hm
  ipureintro; exact h.1

/-- **The data side's fields not yet fixed** (a parameter of `btfDataC` until their laws are proved): code's rows after
the snapshot step `R0` and at the open's input `R`, and the `BtFData` fields of the same names. -/
structure BtFDataP (GF : BundledGFunctors) [hG : HeapGS HasLC.hasLC GF] where
  R0 : DataN → Fs.Ino × DirCl × DataSub × backend.Data → DataAbs → IProp GF
  R : DataN → Fs.Ino × DirCl × DataSub × backend.Data → DataAbs → IProp GF
  Fd : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → DataAbs → IProp GF
  Fsn : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → DataAbs → IProp GF
  Fr : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → IProp GF
  Qc0 : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → DataAbs →
    Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF
  Qo0 : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → DataAbs →
    Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF
  xb : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → DataAbs → Prop
  Qk : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → DataAbs → Fs.Ino →
    IProp GF
  Fxh : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → DataAbs → Loc → IProp GF
  Fxh2 : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → DataAbs → Loc → IProp GF

/-- **The data store's first-start side** (`BtFData` at the real store): the open's input `btfFxR P.R` (bopen's, `BtFOpenDefs.lean`), the backend
file's side after the snapshot `btfFx0 P.R0`, the open's data `btfD0`, the mode `btfMf` (`dataMdG`), the member's fact
`memberInvXs`; the rest `P`'s. -/
def btfDataC (P : BtFDataP GF) : BtFData GF where
  Fd := P.Fd
  Fsn := P.Fsn
  Fx0 := fun _ dc cl g γt d => btfFx0 P.R0 dc cl g γt d
  Fx := fun _ dc cl g γt d => btfFxR P.R dc cl g γt d
  Fr := P.Fr
  mf := btfMf
  D0 := fun _ _ _ _ _ d => btfD0 d
  Qc0 := P.Qc0
  Qo0 := P.Qo0
  xb := P.xb
  Qk := P.Qk
  Fxh := P.Fxh
  Fxh2 := P.Fxh2
  Pm := memberInvXs

/-- **The WAL side's torn-path states** (a parameter of `btfWalC` until `walTornF.law`/`walHaveErrF.law` are
proved). -/
structure BtFWalP (GF : BundledGFunctors) [hG : HeapGS HasLC.hasLC GF] where
  Wh1 : go_etcd_io.etcd.server.v3.config.ServerConfig → WalA GF → (WalAbs → IProp GF) → GName → GName → GName → GName →
    GName → GName → GName → Loc → IProp GF
  Wh2 : go_etcd_io.etcd.server.v3.config.ServerConfig → WalA GF → (WalAbs → IProp GF) → GName → GName → GName → GName →
    GName → GName → GName → Loc → IProp GF
  We1 : go_etcd_io.etcd.server.v3.config.ServerConfig → WalA GF → (WalAbs → IProp GF) → GName → GName → GName → GName →
    GName → GName → GName → Loc → IProp GF
  We2 : go_etcd_io.etcd.server.v3.config.ServerConfig → WalA GF → (WalAbs → IProp GF) → GName → GName → GName → GName →
    GName → GName → GName → Loc → IProp GF

end defs

section walC
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- **The WAL store's first-start side** (`BtFWal` at the real store): after `Exist`'s `true` `walWt`, after
`Unsaved`'s `(true, nil)` `walWu`, after its `(false, nil)` or error `walWh`; the torn path's states `Q`'s. -/
def btfWalC (Q : BtFWalP GF) : BtFWal GF where
  Wt := walWt
  Wu := walWu
  Wh := walWh
  Wh1 := Q.Wh1
  Wh2 := Q.Wh2
  We := walWh
  We1 := Q.We1
  We2 := Q.We2

/-- `walExistF.law` at `btfWalC`. -/
theorem btfWalC_exist (Q : BtFWalP GF) [go.BasicIntoValInj]
    (hEx : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.Exist.spec (GF := GF) walCodec walSrvMr) :
    walExistF.law (btfWalC Q) :=
  walExistF_holds hEx (btfWalC Q) (fun _ _ _ _ _ _ _ _ _ _ => rfl)

/-- `walUnsavedF.law` at `btfWalC`. -/
theorem btfWalC_unsaved (Q : BtFWalP GF) [go.BasicIntoValInj]
    (hUn : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.Unsaved.spec (GF := GF) walSrvMr) :
    walUnsavedF.law (btfWalC Q) :=
  walUnsavedF_holds hUn (btfWalC Q) (fun _ _ _ _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ => rfl)

/-- `walUnsavedLensF.law` at `btfWalC`. -/
theorem btfWalC_lens (Q : BtFWalP GF) : walUnsavedLensF.law (btfWalC Q) :=
  walUnsavedLensF_holds (btfWalC Q) (fun _ _ _ _ _ _ _ _ _ _ => rfl)

/-- `walDiscardF.law` at `btfWalC` (`Discard`'s updates at a content that is not clean: `walDiscDirtyF_holds`). -/
theorem btfWalC_discard (Q : BtFWalP GF) [go.BasicIntoValInj]
    (hDis : ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [WalFs.WalGS GF] [go.BasicIntoValInj],
      wal.Discard.spec (GF := GF) walSrvMr) :
    walDiscardF.law (btfWalC Q) :=
  walDiscardF_holds hDis walDiscDirtyF_holds (btfWalC Q) (fun _ _ _ _ _ _ _ _ _ _ => rfl)

end walC

section dataC
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

/-- `btfDataC` with `memberInvX` as its member's fact (the side the `_holds` lemmas of `BtFDataDefs` are stated at). -/
def btfDataCx (P : BtFDataP GF) : BtFData GF := { btfDataC P with Pm := memberInvX }

/-- **`dataCreateUpdF.law` at `btfDataC`**: `dataCreateUpdX` through `memberInvXs_x`. -/
theorem btfDataC_createUpd (P : BtFDataP GF) : dataCreateUpdF.law (btfDataC P) := by
  intro X C dc g γnm γhw γds
  refine (memberInvXs_x X C dc g γnm γhw γds).trans ?_
  exact dataCreateUpdF_holds (btfDataCx P) (fun _ _ _ _ _ _ _ => rfl) X C dc g γnm γhw γds

/-- **`dataDiscardUpdF.law` at `btfDataC`**: `dataDiscardUpdF_holds` through `memberInvXs_x`. -/
theorem btfDataC_discardUpd (P : BtFDataP GF) : dataDiscardUpdF.law (btfDataC P) := by
  intro cfg X dc cl g γt γnm γhw γds d hdd hdb
  refine (memberInvXs_x X cl.C dc g γnm γhw γds).trans ?_
  exact dataDiscardUpdF_holdsR (btfDataCx P) P.R (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
    cfg X dc cl g γt γnm γhw γds d hdd hdb

/-- `rmBackend.law` is antitone in its input. -/
theorem bootFirstG.rmBackend.mono (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (Fu Fu' Fv : IProp GF)
    (hle : Fu' ⊢ Fu) (h : bootFirstG.rmBackend.law cfg Fu Fv) : bootFirstG.rmBackend.law cfg Fu' Fv := by
  iintro %Φ ⟨Hp, Hz, Hu⟩ HΦ
  ihave Hu := hle $$ Hu
  wp_apply h $$ [Hp Hz Hu] as %err Hq
  · iframe Hp Hz Hu
  iapply HΦ
  iexact Hq

/-- **`dataRemoveF.law` at `btfDataC`**: `dataRemoveF_holds_nf` through `memberInvXs_x`, over code's removal rows
(`btfRmRowsR.law P.R0 P.R`), `Wu`'s lens, `removeBackendDurably.spec` and no file-system error. -/
theorem btfDataC_remove [go.BasicIntoValInj] (P : BtFDataP GF) (T : BtFWal GF)
    (hRm : btfRmRowsR.law P.R0 P.R) (hL : walUnsavedLensF.law T)
    (hspec : removeBackendDurably.spec (GF := GF) (hG := hG)) (hnf : backend.FsNoErrAll) :
    dataRemoveF.law (btfDataC P) T := by
  intro cfg a X hXt γw γk γhw γhw2 γnm γds γtw dc cl g γt d had hwd hdd
  have h := dataRemoveF_holds_nfR (btfDataCx P) T P.R0 P.R (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ => rfl) hRm hL hspec hnf cfg a X γw γk γhw γhw2 γnm γds γtw dc cl g γt d had hwd hdd
  simp only [btfDataCx, btfDataC] at h ⊢
  refine bootFirstG.rmBackend.mono cfg _ _ _ ?_ h
  iintro ⟨Hs, Hm, Hu, Hx⟩
  iframe Hs Hu Hx
  iapply memberInvXs_x
  iexact Hm

/-- **`hPm`** at `btfDataC`. -/
theorem btfDataC_hPm (P : BtFDataP GF) :
    ∀ X C dc g γnm γhw γds, Persistent ((btfDataC P).Pm X C dc g γnm γhw γds) :=
  fun X C dc g γnm γhw γds => memberInvXs_persistent X C dc g γnm γhw γds

/-- **`hPre`** at `btfDataC`. -/
theorem btfDataC_hPre (P : BtFDataP GF) :
    ∀ cfg dc cl g γt (d : DataAbs), dc.dd = cfg.DataDir' →
      (btfDataC P).Fx cfg dc cl g γt d ⊢ ⌜bkImage.bkPreImage ((btfDataC P).D0 cfg dc cl g γt d)⌝ :=
  fun _ dc cl g γt d _ => btfFxR_pre P.R dc cl g γt d

/-- **`hmd`** at `btfDataC`. -/
theorem btfDataC_hmd (P : BtFDataP GF) :
    ∀ cfg dc cl g γt (i : Fs.Ino), (((btfDataC P).mf cfg dc cl g γt).at i).tagOf = some i :=
  fun cfg dc cl g γt i => btfMf_tagOf cfg dc cl g γt i

/-- **`hNoWal`** at `btfDataC`, over code's rows with no removal (`btfKeepR.law P.R0 P.R`). -/
theorem btfDataC_noWal [go_etcd_io.etcd.server.v3.storage.wal.Assumptions] (P : BtFDataP GF)
    (hK : btfKeepR.law P.R0 P.R) :
    ∀ cfg dc cl g γt (a : WalA GF) (X : WalAbs → IProp GF) (γw γk γhw γhw2 γnm γds γtw : GName) (d : DataAbs)
      (w' : WalAbs) (i : Nat) (ic : w64 × w64), dc.dd = cfg.DataDir' → a.dir = srvWalDirOf cfg.DataDir' →
      (w' = .none ∨ ∃ md, w' = .made md [] 0) → ic.2 = W64 0 →
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) (token γtw) ∗
      (btfDataC P).Pm X cl.C dc g γnm γhw γds ∗
      (⌜d.db = none ∨ ∃ D, d.db = some D ∧ bkImage.bkPreImage D⌝ ∨
        iprop(∃ i : Nat, Perennial.EtcdGrove.Robust.walNamedMark γnm i)) ∗
      bootFs.walPartK cfg a ∗ walRWF γw γk γhw γhw2 w' (some (i, true, ic)) ∗ (btfDataC P).Fx0 cfg dc cl g γt d ⊢
      |NC={⊤}=> (bootFs.walPartK cfg a ∗ walRWF γw γk γhw γhw2 w' (some (i, true, ic)) ∗
        (btfDataC P).Fx cfg dc cl g γt d) := by
  intro cfg dc cl g γt a X γw γk γhw γhw2 γnm γds γtw d w' i ic hdd hdir hw' hic
  have h := hNoWal_noneR (btfDataCx P) P.R0 P.R (fun _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ _ => rfl) hK
    cfg dc cl g γt a X γw γk γhw γhw2 γnm γds γtw d w' i ic hdd hdir hw' hic
  simp only [btfDataCx, btfDataC] at h ⊢
  refine BIBase.Entails.trans ?_ h
  iintro ⟨Hs, Hm, Ht, Hp, Hw, Hx⟩
  iframe Hs Ht Hp Hw Hx
  iapply memberInvXs_x
  iexact Hm

end dataC

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
