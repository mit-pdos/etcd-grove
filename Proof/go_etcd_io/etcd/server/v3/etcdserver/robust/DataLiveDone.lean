/- Lean-first (no Rocq counterpart).

**The live install's open done** (M6b-6, d4-hSC, 2026-12-11; #92): the restart's open-done step (`DataRestartOpen.lean`'s
`dataBody_ropen_run`, `dataKeptK`, `dataRunC`, `dataPostRun`, at the generation's open names `g.o`) at any open's names
`n`: a live install's new open (`dataLive_open`'s `ropen γo m`, `applySnapshot`'s `OpenSnapshotBackend` at
server.go:1080, fork 94728676f) moves to `run true` at `m` once its commit invariant is registered. The proofs are the
restart's with `g.o` replaced by `n`. Defs tier.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataRestartOpen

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
    dataPinK g.γpk (γo, i0, n))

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
        dataBodyAt c cl g d (DataPh.run true, J, i0).1 ∗ iprop(True)) := by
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
  isplitl; rotate_left; · itrivial
  iexists jd, J', i1, Dl, Dc, x, n
  isplitr; · ipureintro; exact htie
  iframe Hborn Hx Hsp Hγ Hsn Hlv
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
    iprop(dataPinK g.γpk (γo, i0, n) ∗ £ 1) iprop(True)
    (dataBody_ropen_runL c cl g d J i0 γo n) $$ Hs Hv Ha [Hl2] Hnc with ⟨Hnc, Hv, Ha, -⟩
  · iframe Hpin Hl2
  imodintro
  iframe Hnc
  iunfold dataRunCL
  iframe Hs Hborn Ha Hv Hpin

end done

end Robust
end EtcdGrove
end Perennial
