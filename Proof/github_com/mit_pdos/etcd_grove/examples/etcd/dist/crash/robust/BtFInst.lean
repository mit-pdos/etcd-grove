/- Lean-first (no Rocq counterpart).

**The concrete stores' sides of the first start** (#92, the d4-hSC lead's plan of 2026-12-10; etcd-grove-d4 hSC
helper btfs): `btfDataC`, a `BtFData` at the real data store (`isDataStore`/`dataCodeF`, the mode `btfMf`), and
`btfWalC`, a `BtFWal` at the real WAL store (`BtFWalOps.lean`'s `walWt`/`walWu`/`walWh`), with the named laws of
`bootFirstS_holds` that are already proved for such sides, re-stated at the instances.

The fields not yet fixed (the touches' and the snapshot's frames, the open's rows, the torn path's data frames, the
WAL side's torn-path states) are a parameter record (`BtFDataP`, `BtFWalP`) until their laws are proved: every law
here holds at every choice of them. The open's frames are bopen's (`btfQc0R`, `btfQo0R`, `btfQkR`, `BtFOpenC.lean`),
and the backend file's sides `Fx0`/`Fx` carry, beside code's rows, the open's extra inputs `btfOpenE` (P14, P15, P20:
the open's token, credits, saved predicates and payload invariants, no `UnsafeNoFsync`, pre-images pre-`Create`),
which every law in between passes through (`btfDataCx` is the side without them, where `BtFFxR`'s laws are stated).

**The member's fact** `Pm := memberInvXs` is `memberInvX` with the member's snapshot location tied to the data store's
`dc.γd` (`Cm.γ.snapLoc id = some dc.γd`, `compDiskI`'s tie): the snapshot step's take of the snapshot map
(`compX_takeSnapMapG`, `BtFSnapMap.lean`) needs it, and `hSS`'s post names the map at `dc.γd` (#92 7608521397). The
laws proved over `memberInvX` hold over it (`memberInvXs_x`; both in `BtFDataDefs`).

Defs tier: definitions and lemmas, no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BtFFxR
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BtFOpenC
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BtFWalOps
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BtFWalDirty
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BtFSnapMap
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BtFRekey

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

/-- **The data side's fields not yet fixed** (a parameter of `btfDataC` until their laws are proved): code's rows after
the snapshot step `R0` and at the open's input `R`, and the `BtFData` fields of the same names. -/
structure BtFDataP (GF : BundledGFunctors) [hG : HeapGS HasLC.hasLC GF] where
  R0 : DataN → Fs.Ino × DirCl × DataSub × backend.Data → DataAbs → IProp GF
  R : DataN → Fs.Ino × DirCl × DataSub × backend.Data → DataAbs → IProp GF
  Fd : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → DataAbs → IProp GF
  Fd' : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → DataAbs → IProp GF
  Fsn : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → DataAbs → IProp GF
  Fr : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → IProp GF
  xb : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → DataAbs → Prop
  Fxh : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → DataAbs → Loc → IProp GF
  Fxh2 : go_etcd_io.etcd.server.v3.config.ServerConfig → DataN → DataCl GF → DataG → GName → DataAbs → Loc → IProp GF

/-- **The open's inputs beside code's rows** (P15, bopen's `btfOpenR` resources): the open's resources `btfOpenRes`
(its token, the payload's step law and its initial value). (#92 P15, E #92 7615595371) No `UnsafeNoFsync` fact and no
pre-image class: `hOpen` has them from `bootFirstS`'s premises; nor the credits and the sync law (`hOpen`'s `£ 3`, its
`kbSyncI` premise). (`cfg` unused, kept for the fields' shape.) -/
def btfOpenE (_cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (cl : DataCl GF) (g : DataG) : IProp GF :=
  btfOpenRes cl g

/-- **The data store's first-start side** (`BtFData` at the real store): the open's input `btfFxR P.R` (bopen's, `BtFOpenDefs.lean`), the backend
file's side after the snapshot `btfFx0 P.R0`, the open's data `btfD0`, the mode `btfMf` (`dataMdG`), the member's fact
`memberInvXs`; the rest `P`'s. -/
def btfDataC (P : BtFDataP GF) : BtFData GF where
  Fd := P.Fd
  Fd' := P.Fd'
  Fsn := P.Fsn
  -- (#92 P15 Rk0 route, the lead 2026-12-11; E #92 7616683280) code's first payload's input `cl.Rk0` beside the rows
  Fx0 := fun cfg dc cl g γt d => iprop((btfFx0 P.R0 dc cl g γt d ∗ cl.Rk0) ∗ btfOpenE cfg cl g)
  -- (#92 C6 (b2), E #92 7614541191) and the generation's mark shot at `wal.Exist`'s `false` (`btfRekeyNoWal`: the
  -- carried payload re-keyed) at non-empty data, or `cl.Rk0` at the data reading as `∅` (`btfRkOut`)
  Fx := fun cfg dc cl g γt d => iprop((btfFxR P.R dc cl g γt d ∗ btfRkOut cl g d) ∗ btfOpenE cfg cl g)
  Fr := P.Fr
  mf := btfMf
  D0 := fun _ _ _ _ _ d => btfD0 d
  Qc0 := btfQc0R
  Qo0 := btfQo0R
  xb := P.xb
  Qk := btfQkR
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
  We := walWe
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

/-- `btfDataC` with `memberInvX` as its member's fact and without the open's inputs `btfOpenE` (the side the `_holds`
lemmas of `BtFFxR` are stated at). -/
def btfDataCx (P : BtFDataP GF) : BtFData GF :=
  { btfDataC P with
    Pm := memberInvX
    Fx0 := fun _ dc cl g γt d => btfFx0 P.R0 dc cl g γt d
    Fx := fun _ dc cl g γt d => btfFxR P.R dc cl g γt d }

/-- (P15 Rk0 route) `btfDataC` less the open's inputs, with code's first payload's input: what the removal and
`wal.Discard`'s update are stated at (`dataRemoveF_holds_nfR`, `dataDiscardUpdF_holdsR`). -/
def btfDataCxR (P : BtFDataP GF) : BtFData GF :=
  { btfDataC P with
    Pm := memberInvX
    Fx0 := fun _ dc cl g γt d => iprop(btfFx0 P.R0 dc cl g γt d ∗ cl.Rk0)
    Fx := fun _ dc cl g γt d => iprop(btfFxR P.R dc cl g γt d ∗ btfRkOut cl g d) }

/-- **`dataCreateUpdF.law` at `btfDataC`**: `dataCreateUpdX` through `memberInvXs_x`. -/
theorem btfDataC_createUpd (P : BtFDataP GF) : dataCreateUpdF.law (btfDataC P) := by
  intro X dc cl g γnm γhw γds
  refine (memberInvXs_x X cl dc g γnm γhw γds).trans ?_
  exact dataCreateUpdF_holds (btfDataCx P) (fun _ _ _ _ _ _ _ => rfl) X dc cl g γnm γhw γds

/-- **`dataDiscardUpdF.law` at `btfDataC`**: `dataDiscardUpdF_holds` through `memberInvXs_x`. -/
theorem btfDataC_discardUpd (P : BtFDataP GF) : dataDiscardUpdF.law (btfDataC P) := by
  intro cfg X dc cl g γt γnm γhw γds d hdd hdb
  have h := dataDiscardUpdF_holdsR (btfDataCxR P) P.R (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
    cfg X dc cl g γt γnm γhw γds d hdd hdb
  simp only [btfDataCxR, btfDataC] at h ⊢
  refine (memberInvXs_x X cl dc g γnm γhw γds).trans (h.trans ?_)
  iintro Hu %md Hnc ⟨Hf, HE⟩ HX
  imod Hu $$ %md Hnc Hf HX with ⟨Hnc, Hf, HX⟩
  imodintro
  iframe Hnc Hf HE HX

/-- `rmBackend.law` frames. -/
theorem bootFirstG.rmBackend.frame (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (Fu Fv E : IProp GF)
    (h : bootFirstG.rmBackend.law cfg Fu Fv) : bootFirstG.rmBackend.law cfg iprop(Fu ∗ E) iprop(Fv ∗ E) := by
  iintro %Φ ⟨Hp, Hz, Hu, HE⟩ HΦ
  wp_apply h $$ [Hp Hz Hu] as %err Hq
  · iframe Hp Hz Hu
  iapply HΦ
  icases Hq with (⟨%he, Hf⟩ | ⟨%he, Hv⟩)
  · ileft; iframe Hf; ipureintro; exact he
  · iright; iframe Hv HE; ipureintro; exact he

/-- `rmBackend.law`'s output weakens. -/
theorem bootFirstG.rmBackend.post (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (Fu Fv Fv' : IProp GF)
    (hle : Fv ⊢ Fv') (h : bootFirstG.rmBackend.law cfg Fu Fv) : bootFirstG.rmBackend.law cfg Fu Fv' := by
  iintro %Φ ⟨Hp, Hz, Hu⟩ HΦ
  wp_apply h $$ [Hp Hz Hu] as %err Hq
  · iframe Hp Hz Hu
  iapply HΦ
  icases Hq with (⟨%he, Hf⟩ | ⟨%he, Hv⟩)
  · ileft; iframe Hf; ipureintro; exact he
  · iright; ihave Hv := hle $$ Hv; iframe Hv; ipureintro; exact he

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
  have h := dataRemoveF_holds_nfR (btfDataCxR P) T P.R0 P.R (fun _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ => rfl)
    (fun _ _ _ _ _ _ => rfl) hRm hL hspec hnf cfg a X γw γk γhw γhw2 γnm γds γtw dc cl g γt d had hwd hdd
  simp only [btfDataCxR, btfDataC] at h ⊢
  have h' := bootFirstG.rmBackend.frame cfg _ _ (btfOpenE cfg cl g) h
  refine bootFirstG.rmBackend.post cfg _ _ _ ?_ (bootFirstG.rmBackend.mono cfg _ _ _ ?_ h')
  · iintro ⟨⟨Hu, Hs, %d', %hd, Hx⟩, HE⟩
    iframe Hu Hs
    iexists d'
    isplitr; · ipureintro; exact hd
    iframe Hx HE
  · iintro ⟨Hs, Hm, Hu, Hx, HE⟩
    iframe Hs Hu Hx HE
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
  fun _ dc cl g γt d _ => by
    simp only [btfDataC]
    iintro ⟨⟨H, -⟩, -⟩
    iapply btfFxR_pre
    iexact H

/-- **`hmd`** at `btfDataC`. -/
theorem btfDataC_hmd (P : BtFDataP GF) :
    ∀ cfg dc cl g γt fo (i : Fs.Ino), (((btfDataC P).mf cfg dc cl g γt fo).at i).tagOf = some i :=
  fun cfg dc cl g γt fo i => btfMf_tagOf cfg dc cl g γt fo i

/-- **`hNoWal`** at `btfDataC`, over code's rows with no removal (`btfKeepR.law P.R0 P.R`). -/
theorem btfDataC_noWal [go_etcd_io.etcd.server.v3.storage.wal.Assumptions] (P : BtFDataP GF)
    (hK : btfKeepR.law P.R0 P.R) :
    ∀ cfg dc cl g γt (a : WalA GF) (X : WalAbs → IProp GF) (γw γk γhw γhw2 γnm γds γtw : GName) (d : DataAbs)
      (w' : WalAbs) (i : Nat) (ic : w64 × w64), dc.dd = cfg.DataDir' → a.dir = srvWalDirOf cfg.DataDir' →
      (w' = .none ∨ ∃ md, w' = .made md [] 0) → ic.2 = W64 0 →
    walStore (L := hG.goose_localGS) walStoreN γw (fun w => iprop(walRepR a γk γhw γhw2 γnm γds w ∗ X w)) (token γtw) ∗
      (btfDataC P).Pm X cl dc g γnm γhw γds ∗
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
  unfold ncfupd at h ⊢
  iintro ⟨#Hs, #Hm, Ht, Hp, Hw, ⟨Hx, HRk⟩, HE⟩ Hnc
  ihave #Hmx := memberInvXs_x $$ Hm
  imod h $$ [Ht Hp Hw Hx] Hnc with ⟨Hnc, Hp, Hw, Hx⟩
  · iframe Hs Hmx Ht Hp Hw Hx
  -- (#92 C6 (b2), E #92 7614541191) the carried payload re-keyed under the member invariant's `wal.Create` witness
  iunfold btfFxR at Hx
  icases Hx with ⟨#Hds, %x, Hc, %hpx, HR, HX, Hpin⟩
  iunfold dataCodeFoR at Hc
  icases Hc with ⟨Ha, %jd, %J, %i0, Hv, HpD, HcD, Hk, %hxj, Hdr⟩
  imod btfRekeyNoWal X cl dc g γt γnm γhw γds a γw γk γhw2 γtw w' i ic hw' hic d hpx.1 J i0 x
    $$ [Hw Ha Hv Hdr Hnc HRk] with ⟨Hnc, Hw, Ha, Hv, Hdr, Hor⟩
  · iframe Hmx Hs Hw Hds Ha Hv Hdr Hnc HRk
  imodintro
  iframe Hnc Hp Hw HE
  isplitr [Hor]
  · iunfold btfFxR
    iframe Hds
    iexists x
    iframe HR HX Hpin
    isplitl
    · iunfold dataCodeFoR
      iframe Ha
      iexists jd, J, i0
      iframe Hv HpD HcD Hk Hdr
      ipureintro; exact hxj
    · ipureintro; exact hpx
  · unfold btfRkOut btfD0; iexact Hor

/-- **`hOpen`** at `btfDataC`: bopen's `btfOpenR` at the open's rows (`hR`), with `btfOpenE`'s facts. -/
theorem btfDataC_hOpen [go.BasicIntoValInj] (P : BtFDataP GF) (hR : ∀ dc x d, P.R dc x d ⊢ btfRowsR dc x d) :
    ∀ cfg dc cl g γt (fo : DataFO GF), dc.dd = cfg.DataDir' → cfg.UnsafeNoFsync' = false →
    (∀ D, bkImage.bkPreImage D → cl.C.preCreate D) → (⊢ kbSyncI cl.KBc cl.Out) → fo.IC = cl.IC → fo.Out = cl.Out →
    ⊢ £ 3 -∗ dataFOIn g fo -∗ ∀ (d : DataAbs), (btfDataC P).Fx cfg dc cl g γt d -∗
      ∀ (P' : backend.BParams) (W Pk : backend.BNames → IProp GF),
      backend.newFileM (config.backendPathOf cfg.DataDir') cfg.UnsafeNoFsync' ((btfDataC P).D0 cfg dc cl g γt d)
        ((btfDataC P).Qc0 cfg dc cl g γt d) ((btfDataC P).Qo0 cfg dc cl g γt d) P' W Pk
        ((btfDataC P).mf cfg dc cl g γt fo) := by
  intro cfg dc cl g γt fo hdd hnf hpc hsy hI hO
  simp only [btfDataC]
  iintro Hlc #Hfo %d ⟨⟨Hx, Hrk⟩, Hres⟩
  iunfold btfOpenE at Hres
  iapply (btfOpenR P.R hR cfg dc cl g γt hdd hnf hpc hsy fo ⟨hI, hO⟩ d)
  iframe Hx Hrk Hres Hlc Hfo

/-- **`hPath`** at `btfDataC`: bopen's `btfPathR`. -/
theorem btfDataC_hPath [go.BasicIntoValInj] (P : BtFDataP GF) :
    ∀ cfg dc cl g γt fo, dc.dd = cfg.DataDir' →
      ⊢ ∀ (d : DataAbs) (i0 : Fs.Ino), bootPathLaw cfg ((btfDataC P).Qo0 cfg dc cl g γt d) i0
        ((btfDataC P).mf cfg dc cl g γt fo) ((btfDataC P).Qk cfg dc cl g γt d i0) := by
  intro cfg dc cl g γt fo hdd
  simp only [btfDataC]
  iintro %d %i0
  iapply (btfPathR cfg dc cl g γt fo d i0)

end dataC

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
