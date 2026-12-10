/-
**A fresh WAL area whose name `wal` is free** (#85 A6, coordinator-E #85 7591800106 (3a)): `walAreaFreshAK a dir` with
its program's part `walAreaRes a.jr` replaced by `walAreaResFree a.jr "wal"` (`wal` in the area's claim, absent, not
registered: what `wal.Exist(dir)` answering `false` leaves, the lock token held). `wal.Create.specSrv`'s pre, so that
`Create` runs at `free = true` (`wal.Create.spec`), every error witnessed. `walAreaFreshAK` itself is unchanged (its
lend producers, `robust/WalFreshOps.lean`, build it from an area with a WAL at `wal`, where the name is not free).
Holding `walAreaResFree` beside `walAreaFreshAK` would count the area's program part twice; it replaces it
(`walAreaFreshAK_swapFree`, for the client that asked `Exist`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.WalAreaFresh
public import Proof.go_etcd_io.etcd.server.v3.storage.wal.CreateFree

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- **The fresh WAL area `a` without its crash token and disk fragment, the name `wal` free** (see the file
header). -/
def walAreaFreshAKF (a : WalA GF) (dir : GoString) : IProp GF :=
  iprop(⌜a.dir = dir ∧ WalFs.InArea a.r a.dir go!"wal" ∧ cleanAbsPath a.r ∧ a.Sio.path a.dir⌝ ∗
    (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
     iprop(WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r ∗ WalFs.dirDurable a.r ∗
      Fs.osPathS a.R a.r (DFrac.own 1) a.jr ∗ WalFs.walAreaResFree a.jr go!"wal" ∗
      Fs.osCallPerm (Fs.callKey a.R a.r) 1 ∗ WalFs.walUnlockedTok)))

/-- `walAreaFreshAK`'s program part swapped for the free one (`wal.Exist(dir)`'s `false` gives it). -/
theorem walAreaFreshAK_swapFree (a : WalA GF) (dir : GoString) :
    walAreaFreshAK a dir ⊢
      (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
       iprop(WalFs.walAreaRes a.jr ∗ (WalFs.walAreaResFree a.jr go!"wal" -∗ walAreaFreshAKF a dir))) := by
  unfold walAreaFreshAK walAreaFreshAKF
  iintro ⟨%hp, Ho, Hd, Hp, Hr, Hc, Hu⟩
  iframe Hr
  iintro Hf
  iframe Ho Hd Hp Hf Hc Hu
  ipureintro; exact hp

/-- `walAreaFreshAKF` forgets that the name is free. -/
theorem walAreaFreshAKF_AK (a : WalA GF) (dir : GoString) :
    walAreaFreshAKF a dir ⊢ walAreaFreshAK a dir := by
  unfold walAreaFreshAK walAreaFreshAKF
  iintro ⟨%hp, Ho, Hd, Hp, Hr, Hc, Hu⟩
  ihave Hr := (letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
    WalFs.walAreaResFree_res (L := hG.goose_localGS) (W := a.W) a.jr go!"wal") $$ Hr
  iframe Ho Hd Hp Hr Hc Hu
  ipureintro; exact hp

/-- **Open law: the area covers every path** (#85 A6, coordinator-E 7591800106 (3b), parked): with `a.cov` (every
inode) and `a.sat`/`a.satL`, the file system does not fail (`FsNoErr` at the area's instances, `walAreaCovAll_noErr`).
True of every area the closed theorems build (`Sio := allIo`, `lib/etcdstart/WalAreas.lean`); `WalA` carries only
`covP`, the paths below its directory. A premise of `wal.Create.specSrv` until (3b) is decided. -/
def walAreaCovAll (a : WalA GF) : Prop := ∀ p, a.Sio.path p

/-- The area's coverage of every path makes its file system not fail. -/
theorem walAreaCovAll_noErr (a : WalA GF) (h : walAreaCovAll a) :
    (letI := a.ext; Fs.FsNoErr) :=
  letI := a.ext
  ⟨a.Sio, a.cov, a.sat, a.satL, h⟩

end defs

end EtcdGrove
end Perennial
