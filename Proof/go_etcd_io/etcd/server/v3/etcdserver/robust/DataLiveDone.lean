/- Lean-first (no Rocq counterpart).

**The live install's open done** (M6b-6, d4-hSC, 2026-12-11; #92): the restart's open-done step (`DataRestartOpen.lean`'s
`dataBody_ropen_run`, `dataKeptK`, `dataRunC`, `dataPostRun`, at the generation's open names `g.o`) at any open's names
`n`: a live install's new open (`dataLive_open`'s `ropen γo m`, `applySnapshot`'s `OpenSnapshotBackend` at
server.go:1080, fork 94728676f) moves to `run true` at `m` once its commit invariant is registered. The proofs are the
restart's with `g.o` replaced by `n`. And the live open's file input after the rename (`dataLiveRecOpen`, the restart's
`dataRecOpen` at the live install: the rename made durable inside the update's first opening, `dataLive_dur`, then the
live open's glue), its outputs framed with what the durable step gives code. Defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataLive

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProofMode Fs backend storage go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section done
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- **The store at `run true` after an open at the names `n`** (`dataRunC` at `n`). -/
def dataRunCL (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) (J i0 : Fs.Ino) (γo : GName)
    (n : DataO) : IProp GF :=
  iprop(isDataStore c cl g γt ∗ dataBorn c.γf ∗ ghostVar g.γa (1 : Qp).half d ∗ dataView g (.run true, J, i0) ∗
    dataPinK g.γpk (γo, i0, n) ∗ dataCurOwn g n)

/-- **The kept open at the names `n`** (`dataKeptK` at `n`): the witness of the open in flight and its commit
invariant as the registry's handle. -/
def dataKeptKL (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) (J i0 : Fs.Ino) (D : backend.Data)
    (γo : GName) (n : DataO) : IProp GF :=
  iprop(dataROpenW c cl g γt d J i0 D γo n ∗ bkHandle c cl g (γo, i0, n))

/-- **`dataBody_ropen_run` at the names `n`** (`ropen γo n` → `run true`). -/
theorem dataBody_ropen_runL (c : DataN) (cl : DataCl GF) (g : DataG) (d : DataAbs) (J i0 : Ino) (γo : GName)
    (n : DataO) :
    dataBodyAt c cl g d (.ropen γo n) ∗ iprop(dataPinK g.γpk (γo, i0, n) ∗ £ 1) ⊢
      ∃ v0 : DataView, dataView g v0 ∗ (⌜v0 = (DataPh.ropen γo n, J, i0)⌝ -∗ dataView g (DataPh.run true, J, i0) -∗
        dataBodyAt c cl g d (DataPh.run true, J, i0).1 ∗ dataCurOwn g n) := by
  simp only [dataBodyAt]
  iintro ⟨⟨%jd, %J', %i1, %Dl, %Dc, %x, %htie, Hborn, Hx, Hsp, Hdn, Hbk, Hγ, Hsn, Hlv⟩, #Hpin, Hlc⟩
  iunfold dataDbNameV at Hdn
  icases Hdn with ⟨Hdn, Hv⟩
  iunfold dataBkROpen at Hbk
  icases Hbk with ⟨%D0, -, Ht, -, -⟩
  iexists (DataPh.ropen γo n, J', i1)
  iframe Hv
  iintro %he Hv
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, rfl, rfl⟩ := he
  -- (P15 (b) (C)) the whole `γco` at the open split: code's half `dataCurOwn g n` (`dataBody_ropen_run`'s)
  icases Hlv with ⟨Hlv, Hco⟩
  icases (ghostVar_split_half g.γco (1 : Qp) n).1 $$ Hco with ⟨Hc1, Hc2⟩
  isplitr [Hc2]; rotate_left; · iunfold dataCurOwn; iexact Hc2
  ihave Hc1 : iprop(dataCoRun g true n) $$ [Hc1]
  · iunfold dataCoRun; iframe Hc1; ileft; ipureintro; rfl
  iexists jd, J', i1, Dl, Dc, x, n
  isplitr; · ipureintro; exact ⟨htie.1, htie.2.1, fun _ => htie.2.2.1, fun _ => htie.2.2.2.1, htie.2.2.2.2⟩
  iframe Hborn Hx Hsp Hγ Hsn Hlv Hc1
  isplitl [Hdn Hv]
  · iunfold dataDbNameV; iframe Hdn Hv
  simp only [dataBkRun, ↓reduceIte]
  iunfold dataBkOpen
  iexists γo
  iframe Hpin Ht Hlc

/-- **`dataPostRun` at the names `n`**: the kept open's witness and commit invariant, two credits and `notCrashed`
register the commit invariant and move the body `ropen γo n → run true`. -/
theorem dataPostRunL (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) (J i0 : Fs.Ino)
    (D : backend.Data) (γo : GName) (n : DataO) :
    ⊢ dataKeptKL c cl g γt d J i0 D γo n -∗ £ 2 -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) ={⊤}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ dataRunCL c cl g γt d J i0 γo n := by
  iintro HK ⟨Hl1, Hl2⟩ Hnc
  iunfold dataKeptKL at HK
  icases HK with ⟨HW, #Hbk⟩
  iunfold dataROpenW at HW
  icases HW with ⟨#Hs, #Hborn, Ha, Hv, -⟩
  ihave #HH : dataH c cl g $$ [Hs]
  · iunfold isDataStore at Hs
    icases Hs with ⟨-, HH⟩
    iexact HH
  imod dataPin_addPk c cl g (γo, i0, n) $$ Hl1 HH Hbk with #Hpin
  imod dataStore_viewStep c cl g γt d (DataPh.ropen γo n, J, i0) (DataPh.run true, J, i0)
    iprop(dataPinK g.γpk (γo, i0, n) ∗ £ 1) (dataCurOwn g n)
    (dataBody_ropen_runL c cl g d J i0 γo n) $$ Hs Hv Ha [Hl2] Hnc with ⟨Hnc, Hv, Ha, Hco⟩
  · iframe Hpin Hl2
  imodintro
  iframe Hnc
  iunfold dataRunCL
  iframe Hs Hborn Ha Hv Hpin Hco

/-- **A resource framed into an `osAUnc`'s result, at any mask** (coinduction; `WalFs.osAUnc_frameW` at the mask `M`). -/
theorem osAUnc_frameM {A : Type} (α : IProp GF) (β Q Q' : A → IProp GF) (Fr : IProp GF) (M : CoPset) :
    ⊢ □ (∀ o, Q o ∗ Fr -∗ Q' o) -∗ Fr -∗ Fs.osAUnc (L := hG.goose_localGS) α β Q M -∗
      Fs.osAUnc (L := hG.goose_localGS) α β Q' M := by
  iintro #HQ HF Hau
  ihave HP : iprop(Fr ∗ Fs.osAUnc (L := hG.goose_localGS) α β Q M) $$ [HF Hau]
  · isplitl [HF]
    · iexact HF
    · iexact Hau
  iapply Fs.osAUnc_coiter α β Q' iprop(Fr ∗ Fs.osAUnc (L := hG.goose_localGS) α β Q M) M $$ [] HP
  iintro !> ⟨HF, Hau⟩
  ihave Hp := Fs.osAUnc_unfold α β Q M $$ Hau
  unfold Fs.osAUncPre
  iintro Hnc
  imod Hp $$ Hnc with ⟨Hα, Hnc, Hcl⟩
  imodintro
  iframe Hα Hnc
  isplit
  · icases Hcl with ⟨Hcl, -⟩
    iintro Hα
    imod Hcl $$ Hα with Hau
    imodintro
    isplitl [HF]
    · iexact HF
    · iexact Hau
  · icases Hcl with ⟨-, Hcl⟩
    iintro %o Hb
    imod Hcl $$ %o Hb with HQo
    imodintro
    iapply HQ $$ [HQo HF]
    isplitl [HQo]
    · iexact HQo
    · iexact HF

/-- **What the live rename's durable step gives code** (`dataLive_dur`'s outputs beside the store's rows): the ticket
back free at the ceiling `j`, the removal counter's lower bound `j + 1`, the retired old open's backend and retirement. -/
def dataLDurX (c : DataN) (g : DataG) (j : w64) : IProp GF :=
  iprop(dataTakeFree g (uint.nat j) ∗ monoNatLbOwn c.γrm (uint.nat j + 1) ∗
    ∃ (i0 : Fs.Ino) (n : DataO), dataBkOpen g n i0 ∗ dataRetired n)

/-- **The live open's update output, after the durable rename** (`dataLQu0` at the recovered state and the reported
inode, with `dataLDurX`): fixed before the renamed inode is known. -/
def dataLQuJ (c : DataN) (cl : DataCl GF) (g : DataG) (γt : GName) (d : DataAbs) (J : Fs.Ino) (Ds : backend.Data)
    (γo : GName) (m : DataO) (j : w64) : Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF :=
  fun x => iprop(dataLQu0 c cl g γt (dataRecD d Ds) J x.2 Ds γo m x ∗ dataLDurX c g j)

/-- **The live open's frame, after the durable rename** (`dataLQc0` at the recovered state and the reported inode, with
`dataLDurX`). -/
def dataLQcJ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataN) (cl : DataCl GF) (g : DataG)
    (γt : GName) (d : DataAbs) (J : Fs.Ino) (Ds : backend.Data) (γo : GName) (m : DataO) (j : w64) :
    Option (Nat × Nat × Fs.Ino) × Fs.Ino → IProp GF :=
  fun x => iprop(dataLQc0 cfg c cl g γt (dataRecD d Ds) J x.2 Ds γo m ∗ dataLDurX c g j)

/-- **The live open's file input after the rename** (`dataRecOpen` at the live install): `OpenSnapshotBackend`'s
continuation (the renamed name durable at code's share, `fileAtID`, with the live rename's output `dataLQrM` at the
names `m`) and the new open's inputs (its token, three credits, the client's step and sync laws, the certificate and
output predicates saved) give `newFileM` in the mode `dataMdO m …`. The update's first opening makes the rename durable
in the store (`dataLive_dur`: `live j false m → live j true m` at the recovered state, with code's promise on the agreed
history), then is the live open's glue (`dataLiveOpenGlue`); `dataLive_dur`'s outputs for code are framed into the
update's and the open's outputs (`dataLQuJ`, `dataLQcJ`). -/
theorem dataLiveRecOpen (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (c : DataN) (cl : DataCl GF)
    (g : DataG) (γt : GName) (d : DataAbs) (J : Fs.Ino) (j : w64) (Ds : backend.Data) (x0 : Nat) (m o : DataO)
    (IC : backend.Data → backend.Data → IProp GF) (Out : backend.Data → IProp GF) (gic gout γo : GName)
    (dsn : GoString) (hnf : cfg.UnsafeNoFsync' = false) (hdst : dataBkPath cfg = child dsn go!"db") (is : Fs.Ino) :
    fileAtID (dataBkPath cfg) srvRowShare is J (dataLQrM c cl g γt d J j Ds x0 m) ∗ dataCurOwn g o ∗
      token γo ∗ £ 3 ∗ kbStepI cl.KBc IC ∗ kbSyncI cl.KBc Out ∗
      savedPredOwn gic DFrac.discard (fun p : backend.Data × backend.Data => dataICw m IC p.1 p.2) ∗
      savedPredOwn gout DFrac.discard (dataOutw m Out) ⊢
    ∀ (P : BParams) (W Pk : BNames → IProp GF),
      newFileM (dataBkPath cfg) cfg.UnsafeNoFsync' Ds (dataLQuJ c cl g γt d J Ds γo m j)
        (dataLQcJ cfg c cl g γt d J Ds γo m j) P W Pk (dataMdO m cl IC Out gic gout γo) := by
  rcases hfs : theFs GF with _ | cf
  · simp only [fileAtID, onFs_none hfs]
    iintro ⟨Hf, -⟩
    iexfalso; iexact Hf
  haveI hne : FsNoErrAll := by
    have hS : cf.S = (inferInstance : ExtSemantics fsExt) :=
      cf.has.sem_eq.symm.trans (inferInstance : HasExt fsExt).sem_eq
    have h1 := cf.ne
    rw [hS] at h1
    exact h1
  have hdbn : NameOk go!"db" := by unfold NameOk; decide
  have hrd : (dataRecD d Ds).db = some Ds := by simp [dataRecD_eq]
  iintro ⟨Hf, Hco, Ht, Hlc, Hst, Hsy, #Hsv, #Hso⟩
  ihave ⟨Hst, Hsy⟩ := dataKBStep_holds m cl IC Out $$ [Hst Hsy]
  · iframe Hst Hsy
  isimp only [fileAtID, onFs_eq] at Hf
  icases Hf with ⟨Hn, Hq⟩
  iunfold dataLQrM at Hq
  icases Hq with ⟨#Hs, #Hb, Ha, Htk, Hv⟩
  iunfold nameAtFQJD at Hn
  icases Hn with ⟨%R, %dr, %b, %dq, %qc, %h, %hp, #Hoi, #Hsh, Hp, Hc, Hn, #Hcr⟩
  have hbdb : b = go!"db" := by
    have h1 := congrArg baseOf (hp.1.symm.trans hdst)
    rwa [Fs.baseOf_child' _ _ hp.2.1, Fs.baseOf_child' _ _ hdbn] at h1
  subst hbdb
  unfold dataMdO
  iapply dataOpen0K cfg J is Ds (dataKB m cl) (fun Dl Dc => dataKB_timeless m cl Dl Dc) (dataICw m IC) (dataOutw m Out)
    gic gout γo dsn hnf hdst
    iprop(dataROpenW c cl g γt (dataRecD d Ds) J is Ds γo m ∗ dataLDurX c g j) _ _
    (fun x hx => by
      rcases x with ⟨o, i⟩
      simp only at hx
      subst hx
      unfold dataLQuJ dataLQu0
      iintro ⟨⟨HW, Hq⟩, HX⟩
      iframe Hq HW HX)
    (fun x hx => by
      rcases x with ⟨o, i⟩
      simp only at hx
      subst hx
      unfold dataLQcJ dataLQc0
      iintro ⟨⟨HW, HX⟩, Hn⟩
      iframe HW HX Hn)
    (fun h => nameCrash h J go!"db" (durNamed is))
  iframe Hst Hsy Hsv Hso
  isplitl [Hp Hc Hn]
  · isimp only [onFs_eq]
    iexists R, dr, go!"db", dq, qc, h
    iframe Hoi Hsh Hp Hc Hn
    isplitr
    · ipureintro; exact hp
    iexact Hcr
  simp only [dataOpenUpdG, onFs_eq]
  iintro %h' %P %W %Pk %hi #HPn Hq
  iapply osAUnc_preStep _ _ _ _ iprop(ghostVar g.γa (1 : Qp).half (dataRecD d Ds) ∗
      dataView g (.live j true m, J, is) ∗ Fs.osNames J (.only [go!"db"]) (DFrac.own Qp.quarter) h' ∗ dataLDurX c g j)
    $$ [Ha Hv Htk Hq Hco] [Ht Hlc]
  · iintro Hnc
    imod dataLive_dur c cl g γt d J is j m o Ds x0 Qp.quarter h' _ (dataN_sub_openMask _) $$ Hs Ha Hv Htk Hq HPn Hco Hnc
      with ⟨Hnc, Ha, Hv, Hq, Htf, #Hrm, HX⟩
    imodintro
    iframe Hnc Ha Hv Hq
    iunfold dataLDurX
    iframe Htf Hrm HX
  iintro ⟨Ha, Hv, Hq, HX⟩
  ihave Hupd := dataLiveOpenGlue cfg c cl g γt (dataRecD d Ds) j m J is Ds IC Out gic gout γo hrd ⟨cf, hfs⟩
    (fun x => dataLQu0 c cl g γt (dataRecD d Ds) J x.2 Ds γo m x)
    (fun x hx => by
      rcases x with ⟨o, i⟩
      simp only at hx
      subst hx
      exact .rfl)
    (fun h => nameCrash h J go!"db" (durNamed is)) $$ [Ha Hv Ht Hlc]
  · iframe Hs Ha Hb Hv Ht Hlc
  isimp only [dataOpenUpdG, onFs_eq] at Hupd
  ihave Hau := Hupd $$ %h' %P %W %Pk %hi HPn Hq
  iapply osAUnc_frameM _ _ _ _ (dataLDurX c g j) _ $$ [] HX Hau
  iintro !> %o ⟨HQ, HX⟩
  iunfold dataLQuJ
  iframe HQ HX

end done

end Robust
end EtcdGrove
end Perennial
