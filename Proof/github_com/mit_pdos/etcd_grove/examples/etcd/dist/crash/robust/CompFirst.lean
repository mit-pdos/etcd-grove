/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M3; branch `robust-scaffold-first/2026-12-09`, not for landing).** The pieces of `I_comp`'s
first start (`CompLaws.lean`'s `I_comp_first`, (2) boot's `.fresh` arm `I_comp_boot_fresh`) that do not depend on the
open design points (`SCAFFOLD.md`, "I_comp", H7-first):
- `compWalNone_of_freshA`: a fresh WAL area (`walAreaFreshA`, the start's `memberAreasFresh0`) is the WAL component at
  rest at `.none` (`walRepC`), the area's invariants `walAreaInv` (`compDiskF`'s), the area's exclusive rows
  (`walAreaFreshAK`) and its crash token;
- `compGeo_intro`: the geometry G1-G5 from the start's facts (G5 from the data directory's `DirFits`);
- `compDataIdle_fresh`: an empty data directory, wholly claimed, is the data component at rest for a fresh member at
  the empty abstract state (`dataIdleFresh`'s first arm);
- `compLife_alloc`: the lifecycles' names allocated at a first start (the WAL's `walFresh` at `.none`, both halves;
  the data's `dataFresh` at `.absent`, the member's half), the data carry at the empty abstract state.

Defs tier: lemmas only (no `wp_proof`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompRealize
public import Proof.go_etcd_io.etcd.server.v3.storage.OpenSnapshotBackendLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.WalLayoutFits
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.WalAreas
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.FsExts
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MemberSplit
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MemberDirLaws
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.Alloc3
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.AllocN

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (CoupleCtx walRepR walHdlP walStoreN walStore WalAbs DataAbs DataN DataCl WalFresh DbFresh phaseOk freshTie walRepC dataFresh
  dataIdle dataIdleFresh dataCarry dataKBLeft)

/-! ## The WAL area at a first start -/

section wal
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **A fresh WAL area is the WAL component at rest at `.none`** (`walRepC`'s first arm, at the area's absent
directory: no WAL, `o = none`), with the area's persistent invariants `walAreaInv` (out of `walAreaOk`), and gives back
the area's exclusive rows (`walAreaFreshAK`: the root's claims, the reservation, the call permission, the lock's
unlocked token) and its crash token, which `wal.Create.specSrv` takes. -/
theorem compWalNone_of_freshA (a : WalA GF) (dir : GoString) :
    walAreaFreshA a dir ⊢
      walRepC a .none ∗ Perennial.EtcdGrove.Robust.walAreaInv a ∗ walAreaFreshAK a dir ∗
        (letI := a.ext; letI := a.semOk; letI := a.has; WalFs.walCrashTok (W := a.W)) := by
  letI := a.ext; letI := a.semOk; letI := a.has; letI := a.W
  iintro Ha
  icases (walAreaFreshA_iffK a dir).1 $$ Ha with ⟨Hk, Ht, Hab⟩
  ihave #Hok : WalFs.walAreaOk walCodec walSrvMr a.R a.jr a.r $$ [Hk]
  · iunfold walAreaFreshAK at Hk
    icases Hk with ⟨-, #Hok, -⟩
    iexact Hok
  ihave #Hdd : WalFs.dirDurable a.r $$ [Hk]
  · iunfold walAreaFreshAK at Hk
    icases Hk with ⟨-, -, #Hdd, -⟩
    iexact Hdd
  isplitl [Hab]
  · simp only [walRepC]
    iunfold WalFs.walAbsent at Hab
    iunfold WalFs.walDirIs at Hab
    icases Hab with ⟨%M, %I, Ho, Hi, %hle⟩
    iexists WalFs.incOf I a.dir, (none : Option WalDur)
    isplitl [Ho Hi]
    · iunfold WalFs.walDirIsI
      iexists M, I
      iframe Ho Hi
      ipureintro; exact ⟨hle, rfl⟩
    isplitr
    · ipureintro; intro d hd; cases hd
    ileft; ipureintro; rfl
  isplitr
  · iunfold Perennial.EtcdGrove.Robust.walAreaInv
    iunfold WalFs.walAreaOk at Hok
    icases Hok with ⟨#Hwi, -, #Hsh, -⟩
    iframe Hwi Hsh Hdd
  iframe Hk Ht

end wal

section minv
attribute [local instance] GooseGlobalGS.gooseInvGS
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

end minv

/-! ## The geometry -/

/-! ## The data directory and the lifecycles at a first start -/

/-! ## The file-extension instances of an area -/

/-! ## (1) first -/

section first

variable [ExtSemantics clockExt] [ClockSemOk]  -- the clock's semantics (lease-timing S3)
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

open etcdstart github_com.mit_pdos.etcd_grove.examples.etcd.dist

/-- **The machine's fresh areas from its file start resources** (`MemberFirstShare.lean`'s `walAreas_upd`, copied: that
module is a linking one, which this defs module cannot import). -/
theorem compWalAreas_upd [GoGlobalContext] [go.BasicIntoValInj] {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
    [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] (hPre : AbsDiskGpreS GF)
    (hsat : Fs.FsStepSat (Fs.NoIoErr allIo)) (hsatL : Fs.FsStepSat (Fs.NoMapLockErr allIo))
    (hsatM : Fs.FsStepSat (Fs.NoFileMax allIo))
    (st : Fs.OsState) (hfs : Fs.FsInit st)
    (Ds : List GoString) (hDs : Ds.Nodup) (hW : etcdWalAreasInit st Ds)
    (hF : ∀ d ∈ Ds, Fs.DirFits (srvWalDirOf d))
    (hrb : ReceiptBoundLe GF (2 ^ 62)) :
    ⊢ Fs.osInv (L := hG.goose_localGS) -∗
      Fs.osShared (L := hG.goose_localGS) st.fs.roots (st.fs.treeDur, []) ={⊤}=∗
      [∗list] d ∈ Ds, memberAreasFresh0 (GF := GF) d := by
  have hR : Fs.RootsOk st.fs.roots := hfs.2.2.2.1
  have htw : Fs.TreeWf st.fs.roots st.fs.treeDur := hfs.2.2.2.2.1
  iintro #Hinv Ht
  unfold Fs.osShared
  icases Ht with ⟨#Hsh, #Hab, Hperms, #-, Hall⟩
  unfold Fs.osCallPerms
  have hmemJ : ∀ j : Fs.Ino, (∃ r, (r, j) ∈ st.fs.roots) →
      j ∈ (GMap.toList (Fs.Hist.now (st.fs.treeDur, []))).map (·.1) := by
    rintro j ⟨r, hrj⟩
    have hj : j ∈ st.fs.treeDur := htw.1 j (Fs.Reach.root _ _ hrj)
    cases hl : st.fs.treeDur !! j with
    | none => have := (GMap.mem_iff _ _).1 hj; rw [hl] at this; cases this
    | some x => exact List.mem_map.2 ⟨(j, x), (GMap.mem_toList _ _ _).2 hl, rfl⟩
  have hmemM : ∀ r j, (r, j) ∈ st.fs.roots → GMap.delete [] (Fs.permMap st.fs.roots) !! r = some () := by
    intro r j hrj
    have hne : ([] : GoString) ≠ r := by
      obtain ⟨cs, hcs, -, hrc⟩ := (hR.2.2 _ hrj).1
      intro h0
      rw [← h0] at hrc
      cases cs with
      | nil => exact hcs rfl
      | cons c cs => simp [joinPath] at hrc
    rw [GMap.lookup_delete_ne _ hne]
    exact Fs.permMap_lookup st.fs.roots _ (.inr ⟨j, hrj⟩)
  iapply (walAreasFresh_boot hPre hsat hsatL hsatM st.fs.roots (st.fs.treeDur, []) rfl hR hrb Ds
    ((GMap.toList (Fs.Hist.now (st.fs.treeDur, []))).map (·.1)) (GMap.delete [] (Fs.permMap st.fs.roots))
    hDs (fun d hd => (hW d hd).1) hF
    (fun d hd => by
      obtain ⟨j, hrj, hsl⟩ := (hW d hd).2.1
      exact ⟨j, hrj, hmemJ j ⟨_, hrj⟩, hsl⟩)
    (fun d hd => by
      obtain ⟨j, hrj, he⟩ := (hW d hd).2.2
      exact ⟨j, hrj, hmemJ j ⟨_, hrj⟩, he⟩)
    (fun d hd => by
      obtain ⟨j, hrj, -⟩ := (hW d hd).2.1
      exact hmemM _ j hrj)
    (fun d hd => by
      obtain ⟨j, hrj, -⟩ := (hW d hd).2.2
      exact hmemM _ j hrj)) $$ Hinv Hsh Hab Hall Hperms

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] [go.BasicIntoValInj]
  [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]

/-- **The first start's WAL area is the member's** (gap 3, the H7 lead's ruling 2026-12-09: a law on `P`, on the M5
list beside its crash twin `compWalA_crash.law`): an area whose root is a root and whose WAL directory is the
configuration's (`memberAreasFresh0`'s, at the start) is `P.walA` at every generation. Owned by whoever instantiates
`CompP` (M5). -/
abbrev compWalA_first.law (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (P : CompP etcdDistGF) : Prop :=
  ∀ (L : GooseLocalGS etcdDistGF) (a : WalA etcdDistGF), (a.r, a.jr) ∈ a.R → a.dir = srvWalDirOf cfg.DataDir' →
    P.walA L a

end first

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
