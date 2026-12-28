/- Lean-first (no Rocq counterpart).

# A fresh WAL area whose WAL name is free

(zp3-walcreate, 2026-12-28; ledger "`wal.Create.specSrv` was not provable".) `walAreaFreshFree a dir` is
`walAreaFreshAK a dir` with the program's part of the area as `WalFs.walAreaResFree a.jr "wal"`: the name `wal` is in
the program's claim, names nothing there and is not registered. `wal.Create` starts from it (`wal.Create.specNE`,
`wal.Create.specSrv`): without it `Create`'s `Exist(dir)` (`wal.go:104`) may answer `true`. A client has it from
`Exist`'s `false` (`wal.Exist.specFree`), or at a program step from the directory's absence
(`walAreaFreshAK_free`; the plain first start, `walAreaFreshA_free`).

`walCreatePaths`: the paths `Create`'s system calls name fit. Defs tier: definitions and lemmas only.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.WalAreaFresh
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.AreaFreeAbsent
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.OpenNames
public import GooseLang.Ext.Fs.PathFitsLemmas

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section paths
variable [GooseExts]

/-- **The paths `Create`'s system calls name fit** (`wal.Create.specNE`'s premises), at a WAL directory `r/wal` that
fits: `dir`, `dir.tmp`, `CreateDirAll`'s probe `dir.tmp/.touch`, the first segment, and the area `r`. -/
theorem walCreatePaths {r dir : GoString} (hin : WalFs.InArea r dir go!"wal") (hf : Fs.DirFits dir) :
    Fs.PathFits dir ∧ Fs.PathFits (dir ++ go!".tmp") ∧
      Fs.PathFits (Fs.child (dir ++ go!".tmp") go!".touch") ∧
      Fs.PathFits (Fs.child (dir ++ go!".tmp") (WalFs.walFileName 0 0)) ∧ Fs.PathFits r := by
  have hl := hf.1
  have e1 : dir = Fs.child r go!"wal" := by rw [hin.2]; simp [Fs.child]; rfl
  have e2 : dir ++ go!".tmp" = Fs.child r (go!"wal" ++ go!".tmp") := by rw [e1]; simp [Fs.child]
  have hw : Fs.WinOk r := fun q hq hl' =>
    hf.2 q (hq.trans (by rw [e1]; exact (List.prefix_append _ _).isInfix)) hl'
  have hb : (go!"wal" ++ go!".tmp").length = 7 := by rfl
  have hlr : r.length + 4 = dir.length := by
    have : dir = r ++ go!"/" ++ go!"wal" := hin.2
    rw [this]; simp
  have ht : Fs.PathFits (dir ++ go!".tmp") := by
    rw [e2]
    exact Fs.pathFits_child hw (by omega) (by omega)
  have htl : (dir ++ go!".tmp").length = dir.length + 4 := by simp
  refine ⟨⟨by omega, hf.2⟩, ht, ?_, ?_, ⟨by omega, hw⟩⟩
  · exact Fs.pathFits_child ht.2 (by decide) (by rw [htl]; have : (go!".touch").length = 6 := rfl; omega)
  · exact Fs.pathFits_child ht.2 (by rw [WalFs.walFileName_length]; omega)
      (by rw [htl, WalFs.walFileName_length]; omega)

end paths

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- **The fresh WAL area `a` with its WAL name free** (see the file header): `walAreaFreshAK`'s rows, the program's part
of the area `walAreaResFree a.jr "wal"`. -/
def walAreaFreshFree (a : WalA GF) (dir : GoString) : IProp GF :=
  iprop(⌜a.dir = dir ∧ WalFs.InArea a.r a.dir go!"wal" ∧ cleanAbsPath a.r ∧ a.Sio.path a.dir⌝ ∗
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
     iprop(WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r ∗ WalFs.dirDurable a.r ∗
      Fs.osPathS a.R a.r (DFrac.own 1) a.jr ∗ WalFs.walAreaResFree a.jr go!"wal" ∗
      Fs.osCallPerm (Fs.callKey a.R a.r) 1 ∗ WalFs.walUnlockedTok)))

/-- **The WAL name is free while the client holds the directory's absence**, at a program step
(`WalFs.walAreaRes_free_of_absentI`), at any mask holding the WAL's and the shared tree's invariants. -/
theorem walAreaFreshAK_free (a : WalA GF) (dir : GoString) (i : Nat) (E : CoPset) (hE : ↑WalFs.walN ⊆ E)
    (hE2 : ↑Fs.osShN ⊆ E \ ↑WalFs.walN) :
    ⊢ walAreaFreshAK a dir -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) -∗
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walAbsentI a.dir i) ={E}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗
        (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W; WalFs.walAbsentI a.dir i) ∗
        walAreaFreshFree a dir := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro Hak Hnc Hab
  iunfold walAreaFreshAK at Hak
  icases Hak with ⟨%hp, #Hao, #Hdd, Hpath, Hres, Hcp, Htok⟩
  ihave #Hao' := Hao
  iunfold WalFs.walAreaOk at Hao'
  icases Hao' with ⟨#Hinv, -, #Hosi, -⟩
  imod WalFs.walAreaRes_free_of_absentI walCodec walSrvMr a.R a.jr a.r a.dir go!"wal" i hp.2.1 E hE hE2
    $$ Hinv Hosi Hnc Hab Hres with ⟨Hnc, Hab, Hfree⟩
  imodintro
  iframe Hnc Hab
  iunfold walAreaFreshFree
  iframe Hpath Hfree Hcp Htok Hao Hdd
  ipureintro; exact hp

/-- **The plain first start's area with its WAL name free**, at a program step, its crash token and the directory's
absence beside it. -/
theorem walAreaFreshA_free (a : WalA GF) (dir : GoString) :
    ⊢ walAreaFreshA a dir -∗ notCrashed (hC := hG.goose_localGS.goose_crashGS) ={⊤}=∗
      notCrashed (hC := hG.goose_localGS.goose_crashGS) ∗ walAreaFreshFree a dir ∗
        (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
         iprop(WalFs.walCrashTok ∗ WalFs.walAbsent a.dir)) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro Ha Hnc
  icases (walAreaFreshA_iffK a dir).1 $$ Ha with ⟨Hk, Hct, Hab⟩
  iunfold WalFs.walAbsent at Hab
  iunfold WalFs.walDirIs at Hab
  icases Hab with ⟨%M, %I, HM, HI, %hM⟩
  have hsh : (↑Fs.osShN : CoPset) ⊆ (⊤ : CoPset) \ ↑WalFs.walN := by
    have h2 : (↑WalFs.walN : CoPset) ## ↑Fs.osShN := ndot_ne_disjoint nroot (by decide)
    intro q hq
    exact Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hn => h2 q ⟨hn, hq⟩⟩
  imod walAreaFreshAK_free a dir (WalFs.incOf I a.dir) ⊤ (fun _ _ => CoPset.mem_full) hsh $$ Hk Hnc [HM HI]
    with ⟨Hnc, Hab, Hf⟩
  · iunfold WalFs.walAbsentI
    iunfold WalFs.walDirIsI
    iexists M, I
    iframe HM HI
    ipureintro; exact ⟨hM, rfl⟩
  imodintro
  iframe Hnc Hf Hct
  iunfold WalFs.walAbsentI at Hab
  iunfold WalFs.walDirIsI at Hab
  icases Hab with ⟨%M', %I', HM, HI, %h1, -⟩
  iunfold WalFs.walAbsent
  iunfold WalFs.walDirIs
  iexists M', I'
  iframe HM HI
  ipureintro; exact h1

end defs

end EtcdGrove
end Perennial
