/- Lean-first (no Rocq counterpart).

**Milestone 1, the machine's files at a first start, split** (etcd-grove-d4 hSC, group "facade", 2026-12-11; row F3's
hand-off `facade_files.law`, `m1/FacadeRows.lean`). The machine's file start resources (`fsStartResG` of a machine with
`ServerStart`'s files: the member's data directory and its WAL area empty, `etcdWalAreasInit`) become the member's
fresh areas, `memberAreasFresh0` (`compWalAreas_upd`). Those split into:
* the WAL at rest at `none`, the WAL group's `RestW` (`m1/WalU.lean`): the area's exclusive rows `walAreaFreshAK`, its
  invariants and crash token, and the absent WAL directory (`compWalNone_of_freshA`);
* the empty data directory's part `RD0U`, the data group's (`m1/DataURestFirst.lean`): the root's names, its shared
  invariant, its path claim and call permission. These are at the area's file-extension instances, which are the
  program's (`HasExt.sem_eq`).
The route is `I_comp_first_X`'s (`robust/CompFirst.lean`).

Defs tier: a lemma; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FacadeRows
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalU
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataURestFirst
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompFirst

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open WalU (RestW walRestW walAreaRest walRestRep)

section bridge
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [Sf : ExtSemantics Fs.fsExt] [Of : Fs.FsSemOk] [Hf : HasExt Fs.fsExt]
variable {GF : BundledGFunctors}

/-- The data root's rows at a WAL area's file-extension instances are the rows at the program's (the same, by
`HasExt.sem_eq`; `osNames_walA`'s pattern). -/
theorem dataRows_walA [GoGlobalContext] [G : GooseGlobalGS HasLC.hasLC GF] (a : WalA GF) (h : a.ext = Sf)
    (L : GooseLocalGS GF) (dd : GoString) (jd : Fs.Ino) (hn : Fs.NamesH) :
    (letI := a.ext; letI := a.semOk; letI := a.has;
      iprop(Fs.osInv (L := L) ∗ Fs.osAboveInv (L := L) ∗
        Fs.osSharedInv (L := L) a.R ∗ Fs.osPathS (L := L) a.R dd (DFrac.own 1) jd ∗
        Fs.osCallPerm (L := L) (Fs.callKey a.R dd) 1 ∗ Fs.osNames (L := L) jd (.except []) (DFrac.own 1) hn)) ⊢
      Fs.osInv (L := L) ∗ Fs.osAboveInv (L := L) ∗
      Fs.osSharedInv (L := L) a.R ∗ Fs.osPathS (L := L) a.R dd (DFrac.own 1) jd ∗
        Fs.osCallPerm (L := L) (Fs.callKey a.R dd) 1 ∗ Fs.osNames (L := L) jd (.except []) (DFrac.own 1) hn := by
  cases a
  simp only at h
  subst h
  exact .rfl

/-- A member's data directory is not the root of its WAL directory's area (`/tmp/etcd-grove-data/...` against
`/tmp/etcd-grove-wal/...`: their 17th bytes differ; `config.go:300-352` with the examples' `DataBase`/`WALBase`,
`examples/lib/etcdstart`). `WalU.WalLoc.dd_ne` at the member's directories. -/
theorem memberDataDir_ne_walRoot (n : GoString) :
    ∀ r, WalFs.InArea r (srvWalDirOf (memberDataDir n)) go!"wal" → memberDataDir n ≠ r := by
  rintro r ⟨-, h⟩ e
  subst e
  rw [srvWalDirOf, walAreaOf_memberDataDir] at h
  unfold memberDataDir at h
  have := congrArg (List.take 17) h
  simp [List.append_assoc] at this

/-- **The member's WAL location** (I-W; `server/config/config.go:300-352`, `cfg.WALDir()` = `DedicatedWALDir`, the
examples' `WALBase + "/" + name + ".etcd/wal"`): the WAL directory of the member `n` and its data directory. -/
def memberWalLoc (n : GoString) : WalU.WalLoc :=
  ⟨srvWalDirOf (memberDataDir n), memberDataDir n, memberDataDir_ne_walRoot n⟩

end bridge

section files

variable [ExtSemantics clockExt] [ClockSemOk]  -- the clock's semantics (lease-timing S3)
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [go_etcd_io.etcd.server.v3.storage.wal.Assumptions] [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] [go.BasicIntoValInj]
  [G : GooseGlobalGS .hasLC etcdDistGF]

/-- **The machine's files at a first start, split** (`facade_files.law`'s content; see the file header): the WAL at rest
at `none` at the member's WAL directory, and the empty data directory's part `RD0U` at the member's data directory. -/
theorem facade_files_split (d : Deployment) (i : Nat) (Hd : d.WellFormed)
    (Hrb : receiptBound etcdDistGF ≤ etcdSteps) (c : DataNU)
    (hcdd : c.dd = memberDataDir (d.members.getD i ⟨go!"", go!"", go!"", false, go!"", W64 0⟩).name) (ℓ : WalU.WalLoc)
    (hℓ : ℓ.dir = srvWalDirOf c.dd ∧ ℓ.dd = c.dd) :
    ∀ (L : GooseLocalGS etcdDistGF) (m : Member) (σ : state),
      L.goose_go_local_context = lctx → d.members[i]? = some m → ServerStart m σ →
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      (⊢ Net.fsStartResG L (extLocal Fs.fsExt σ.world) ={⊤}=∗
        RestW ℓ (atCtx L) .none ∗ RD0U c L) := by
  intro L m σ hL hm Hσ
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  simp only at hL
  subst lc
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, ⟨fl, lctx, nh, gs, th, cr⟩⟩
  have hrb : ReceiptBoundLe etcdDistGF (2 ^ 62) := ⟨by unfold etcdSteps at Hrb; omega⟩
  obtain ⟨-, -, -, -, hnames⟩ := Hd.members
  have hnl : m.name.length ≤ 200 := by
    have := hnames m (List.mem_of_getElem? hm); unfold typed.maxNameLen at this; exact this
  have hgetD : d.members.getD i ⟨go!"", go!"", go!"", false, go!"", W64 0⟩ = m := by
    rw [List.getD_eq_getElem?_getD, hm]; rfl
  have hdd : c.dd = memberDataDir m.name := by rw [hcdd, hgetD]
  obtain ⟨hℓd, hℓdd⟩ := hℓ
  rw [hdd] at hℓd hℓdd
  unfold Net.fsStartResG
  iintro Hfs
  icases Hfs with ⟨#Hos, -, Htree⟩
  imod (Robust.compWalAreas_upd (hG := hG) ⟨etcdDistGF_allG⟩ etcdFsExts_sat etcdFsExts_satL etcdFsExts_satM
    (extLocal Fs.fsExt σ.world) Hσ.1 [memberDataDir m.name] (List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩)
    Hσ.2 (fun dd hdd => by
      rw [List.mem_singleton.1 hdd]
      exact dirFits_srvWalDirOf_memberDataDir m.name hnl) hrb) $$ Hos Htree with Hareas
  icases BigSepL.bigSepL_cons.1 $$ Hareas with ⟨Hwa, -⟩
  iunfold memberAreasFresh0 at Hwa
  icases Hwa with ⟨%a, %hrR, Hfa, %jd, %hn, %hp, Hdd⟩
  obtain ⟨hdR, hrne, hca, -, he, hs⟩ := hp
  icases walAreaFreshA_facts a _ $$ Hfa with ⟨%hfa, Hfa⟩
  obtain ⟨hdir, hin, hrcl, hsio⟩ := hfa
  icases Robust.compWalNone_of_freshA a _ $$ Hfa with ⟨Hrc, #Hai, Hak, Htok⟩
  have hext : a.ext = etcdFsSemStall := a.has.sem_eq.symm.trans etcdNetExtsC_hasFs.sem_eq
  icases Hdd with ⟨Hoi, Hsh, Hab, Hpath, Hcp, Hnm⟩
  ihave Hdr := dataRows_walA a hext _ (memberDataDir m.name) jd hn $$ [Hoi Hab Hsh Hpath Hcp Hnm]
  · iframe Hoi Hab Hsh Hpath Hcp Hnm
  icases Hdr with ⟨#Hoi, #Hab, #Hsh, Hpath, Hcp, Hnm⟩
  have hnoerr : (letI := a.ext; Fs.FsNoErr) := by
    rw [hext]
    exact @Fs.fsNoErr_of etcdFsSemStall allIo etcdFsExts_sat etcdFsExts_satL (fun _ _ => trivial) (fun _ => trivial)
  imodintro
  isplitl [Hrc Hak Htok]
  · iunfold RestW
    iunfold walRestW
    iexists a
    iunfold walAreaRest
    rw [hℓd]
    isplitr [Hrc]
    · iframe Hai Hak Htok
      ipureintro
      refine ⟨⟨?_, hrR, jd, ?_⟩, hnoerr⟩
      · rw [hℓd]; exact hdir
      · rw [hℓdd]; exact hdR
    · simp only [walRestRep]
      iapply WalU.walRepC_noneL
      iexact Hrc
  · iunfold RD0U
    iexists a.R, jd, hn
    rw [hdd]
    iframe Hnm Hoi Hab Hsh Hpath Hcp
    isplitr
    · ipureintro
      refine ⟨hdR, hs, ?_, he _⟩
      intro b hb
      simp [he b] at hb
    iunfold touchLeft
    ileft
    ipureintro
    exact he _

end files

end Skel
end etcd_dist
end EtcdGrove
end Perennial
