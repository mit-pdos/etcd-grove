/- Lean-first (no Rocq counterpart).

# A member machine's generation: the boot, the stopped keep and the stop (etcd_safe §5.2, S0 statements)

`plans/etcd-safe-restart-design.md` §4. **Statements only** (S0, 2026-11-26): definitions, `abbrev <name>.law : Prop`
statements of the laws the parallel tasks prove, and P6's theorem (proved 2026-12-01). Nothing
here is reached by a result. The deployment-specific statements (`memberDistFacts`, `memberPcD`,
`memberFirst_of_share.law`, `member_crash_boot`, `EtcdBootCAt`) are in `MemberCrashBoot.lean`.

* `memberClOk C`: the pure relations between a member's cluster names that `memberBoot_of_slice` takes (the
  start's `ClusterOk` at lease mode `.none`, no compaction, auth off).
* `memberGen_boot.law` (P3): a generation's `memberGen` gives `NewServer`'s ghost rows, of a first start
  (`memberBoot`, with the WAL area fresh) or of a restart (`memberRestartBoot` at the restarted names, with the
  image the crash left), both with the KV names' agreement with the cluster's (`kvCongr`, what `Serve_dist`/
  `Serve_distR` take).
* `memberKeepRK` (P5/P6's shared vocabulary): a restartable run's keep with the cluster's facts and the later
  credit, at a backend keep: the open one `KeepB` (running) or the closed one `KeepBc` (stopped). (K-2,
  2026-12-03: `memberKeepRc`, `memberKeepR` without the backend's open record, is `memberKeepR` at `KeepBc` since
  that record left `memberKeepR`.)
* `memberKeepS`: `memberKeep` (T7) or the stopped keep. `memberKeepInv`: the generation's keep slot, an invariant
  holding `memberKeepS` at every step of the run (design §4.3, "a slot allocated at boot"), which the crash
  obligation opens with its later credit.
* `memberStop.law` (P5): `HardStop` on a started server, with the stop's request, keeps the slot valid: the
  crash-aware stop (design §4.3, row P3′). Its post is `True`: under R-A the process exits after the stop and the
  image comes back through the crash (`memberGenS_crash_law_holds`).
* `memberKeepR_crash_law_holds`: the restart case of the crash law at any backend keep with T10's
  `memberBackend.law`; `memberGen_crash_law_holds` (T7, moved here from `MemberCrash.lean` by K-2) and
  `memberGenS_crash_law_holds` (P6) apply it at `KeepB` and at `KeepBc`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.BackendImage
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.TreeSplitK
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__HardStop

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

namespace memberCrash
/-- The namespace of a generation's generation slot (`memberGenSlot`, `MemberKeepSlot.lean`): here, as the boot
law's mask leaves it out. -/
def memberGenN : Namespace := nroot.@"memberGenSlot"
end memberCrash

namespace etcd_dist

open Iris Iris.BI go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

/-- The identifier cluster's namespace is inside the boot law's mask (B4 S8: moved here from `MemberBootHolds.lean`,
for the boot's `idKeyFact_pfxOk` in `MemberCrashBoot.lean`). -/
theorem idClusterN_sub_bootMask :
    (↑idClusterN : CoPset) ⊆ ⊤ \ ↑memberCrash.memberGenN := by
  unfold idClusterN memberCrash.memberGenN
  intro p hp
  rw [Iris.Std.LawfulSet.mem_diff]
  exact ⟨CoPset.mem_full, fun h' => ndot_ne_disjoint nroot
    (by decide : "idutil_cluster" ≠ "memberGenSlot") p ⟨hp, h'⟩⟩

/-! ## The boot (P3) -/

section boot
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

/-- **The pure relations a member's boot reads of its cluster's names** (`memberBoot_of_slice`'s hypotheses on
the names, at the start's `ClusterOk`, lease mode `.none`, auth off; the compaction mode is the names' own, `C.γk.cmp`, since
the `cmp` removal's A2, 2026-12-06): the KV names' request-id
names the cluster's, their start values, the peers, the modes, the prefixes' apartness, a cluster outside
raft's no-snapshot mode. -/
def memberClOk (C : MemberCl) : Prop :=
  C.γk.ids.issued = C.issued ∧ C.γk.ids.wn = C.wn ∧ C.γk.ids.fs = C.fs ∧ C.γk.ids.gen = C.gen ∧
    C.γk.c0 = W64 0 ∧ C.γk.ch0 = apply.alarmChain false false false ∧ C.γk.log0 = [[], []] ∧
    C.γ.vs = C.ps ∧ C.γk.lm = .none ∧ kvPfxOk C.γk ∧ ¬ clusterNoSnap C.γ.cl

/-- **P3: a generation's boot** (design §4.3, row "boot of any gen"; kvnet's `kvGen_boot` without the keep, which
the run fills: `memberKeepInv`). From the boot log's marshalling (`bootMarshal`, per heap: the program's package
initialization gives it) and the generation's `memberGen`, an update to `NewServer`'s ghost rows:
* a first start (`memberFirstL`): `memberBoot` at the member's raft names with its registry name `r`, auth off,
  at the names' compaction mode `C.γk.cmp` (until the `cmp` removal's A2: off), lease mode `.none`, and the member's areas with a first start's leftovers (`wal.bootResLeftD0 cfg`, settled, B4 S10;
  B4 S3, 2026-12-04: until then a first start's fresh areas, `wal.bootRes cfg`, at the prefix's first key);
* a restart (`memberRestart`): `memberRestartBoot` at the restarted names `ρ` (`restartNames ρo ρ`) of the
  incarnation `ρo` that wrote the files, and the image the crash left (`srvCrashImage`);
in both, the KV names agree with the cluster's (`kvCongr`), and (B4 S8, 2026-12-04) the ids' prefixes' map is the
cluster's (`memberNmOk`; a restart's writer's too, `ρo.ids.gen = ρ.ids.gen`), so that the boot records the prefix's
`idPfxInv` at the cluster's map in the generation slot.
To be proved from `memberBoot_of_sliceK` (`etcdstart/AllocN.lean`) and `memberRestartFacts_alloc`
(`etcdstart/Restart.lean:226`); proved as `memberGen_boot_law_holds` (`MemberBootHolds.lean`, P3-2). The restart
case's `kvCongr ρ.rd.kv C.γk` comes from `memberRestart`'s `⌜kvCongr ρo.rd.kv C.γk⌝` (`restartNames` keeps it),
which the crash laws give from the keeps' `kvCongr k.ρo.rd.kv C.γk` (`memberKeepR`), which the keep
slot's key gives (`memberKrOk`, recorded by the boot in the generation slot).
**Its mask** (P4-20, decided by etcd-grove-03): `⊤ \ ↑memberCrash.memberGenN`, so that the run updates with the
generation slot open (the slot holds `memberGen` until the keep slot is allocated, for a crash in between). Not
any mask: the restart's names open the identifier cluster's invariant (`memberRestartFacts_alloc`, at a mask
holding `idClusterN`). -/
abbrev memberGen_boot.law (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64) :
    Prop :=
  memberClOk C →
  ⊢ bootMarshal C.ps C.ctxs C.bl -∗ memberGen C cfg id ={⊤ \ ↑memberCrash.memberGenN}=∗
    (∃ (ρ : ReqNames) (E₀ : apply.AEnv GF) (Φs : w64 → w64 → List w8 → GName → IProp GF) (r : GName),
        ⌜memberNmOk C.γk ρ⌝ ∗
        etcdstart.memberBoot { C.γ with reg := r } C.ctxs ρ E₀ Φs id C.γk.cmp .none ∗ wal.bootResLeftD0 cfg) ∨
    (∃ (ρo ρ : ReqNames) (E₀ : apply.AEnv GF) (Φs : w64 → w64 → List w8 → GName → IProp GF)
        (γ' : SrvRaft),
        ⌜(∃ r : GName, γ' = { C.γ with reg := r }) ∧ restartNames ρo ρ ∧ memberNmOk C.γk ρ ∧
          ρo.ids.gen = ρ.ids.gen⌝ ∗
        etcdstart.memberRestartBoot γ' ρ E₀ Φs id ∗ srvCrashImageK γ' ρo id cfg.DataDir')

end boot

end etcd_dist

namespace memberCrash

open Iris Iris.BI Fs backend

/-! ## The stopped keep (P5, P6) -/

section keep
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

/-- **A restartable run's keep at the backend keep `KB`** (with the cluster's facts and the second later credit, as
`memberKeep`'s): `memberKeepR` at `KB L`, the open backend keep `KeepB` while the backend runs, the closed one `KeepBc`
once it is stopped (the stopped keep's intended closed instance, the lead's decision 2026-11-26: the durable file
`backend.fileHoldsMDur k.i0 k.Dn`, which the crash-mode `DB.Close` gives, bbolt-crash's atomic
`<<dbCrashKeep γ i0 Dl Dn>> db.Close() <<fileHoldsMDur i0 Dn>>`, with T10's image payload of `k.Dn` and the name's
crash promise; raft's durability, the WAL area and the snapshot directory are unchanged by the stop). -/
def memberKeepRK (C : etcd_dist.MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (KB : GooseLocalGS GF → SrvKN GF → IProp GF) (L : GooseLocalGS GF) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩
  iprop(memberClusterFacts C ∗ £ 1 ∗ memberKeepR C cfg id (KB L))

/-- **What the run of generation `L` keeps for its crash, the stopped case included**: T7's `memberKeep` (a first
generation's `KeepF L`, or a running restartable run's `memberKeepR` with the open backend keep `KeepB L`), or a
stopped run's (`memberKeepRK` at the closed backend keep `KeepBc`); or (P4-16, the pre-boot case) the generation's untouched
`memberGen` with the cluster's facts and no credit: a crash before the slot is allocated, whose crash law is B4's at
`memberKeepP` (B4 S6, 2026-12-04: until then a bare first keep `KeepF L`, which held the slot's phases too, whose
`n = true` case needs a second credit). -/
def memberKeepS (C : etcd_dist.MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (KeepF : GooseLocalGS GF → IProp GF) (KeepB KeepBc : GooseLocalGS GF → SrvKN GF → IProp GF)
    (L : GooseLocalGS GF) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩
  iprop(memberKeep C cfg id KeepF KeepB L ∨
    memberKeepRK C cfg id KeepBc L ∨
    (memberClusterFacts C ∗ ▷ etcd_dist.memberGen C cfg id))

/-- The namespace of a generation's keep slot. -/
def memberKeepN : Namespace := nroot.@"memberKeep"

/-- **The generation `L`'s keep slot** (persistent; design §4.3, "a slot allocated at boot"): an invariant that
holds `memberKeepS` at every step of the run. The run updates it in place (atomically, where a keep piece moves:
`NewServer`'s, the backend's commits and close); the crash obligation of `CrashBootWpGT` opens it with its credit
and passes `memberKeepS … L` to the crash law. -/
def memberKeepInv (C : etcd_dist.MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (KeepF : GooseLocalGS GF → IProp GF) (KeepB KeepBc : GooseLocalGS GF → SrvKN GF → IProp GF)
    (L : GooseLocalGS GF) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩
  inv memberKeepN (memberKeepS C cfg id KeepF KeepB KeepBc L)

/-- **P5: the crash-aware stop** (design §4.3, row P3′; `HardStop.specK`): in a generation `L` whose keep slot
holds `memberKeepS`, `s.HardStop()` with the right to stop `s` (`srvStopRight`, `Start`'s) and the stop's request
(`srvStopReq`: the boot evidence, the scope `srvStop.scope`, the data directory and the serving readers, which
`GracefulStop_dist` gives back) returns, and the slot stays valid at every step: the shutdown keeps raft's records
inside `rnDurInvK` (`InvWalCrash.lean:256`) and the WAL area's `walInv` across `WAL.Close`, and the backend's close
moves the slot from the open keep (`KeepB`) to the stopped one (`KeepBc`) at `DB.Close`'s commit point (bbolt-crash's
crash-mode `DB.Close`, `<<dbCrashKeep γ i0 Dl Dn>> db.Close() <<fileHoldsMDur i0 Dn>>`: before it the open record
and `dbCrash`, after it the durable file). To be proved over `StopApi`/`StopShutdown`/`StopImage`
(the in-process shutdown) with the crash-aware invariants. The post is `True`: the member's process exits after
the stop (R-A), and the next generation gets the image through the crash (`memberGenS_crash_law_holds`). -/
abbrev memberStop.law (C : etcd_dist.MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (KeepF : GooseLocalGS GF → IProp GF) (KeepB KeepBc : GooseLocalGS GF → SrvKN GF → IProp GF) : Prop :=
  ∀ (L : GooseLocalGS GF) (s : Loc) (E : apply.AEnv GF) (γ : SrvRaft) (ρ : ReqNames) (dd : GoString),
    L.goose_go_local_context = lctx →
    letI : HeapGS HasLC.hasLC GF := ⟨G, etcd_dist.atCtx L⟩;
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
        srvStopRight s E γ ρ id dd ∗ srvStopReq s E ρ dd ∗
        memberKeepInv C cfg id KeepF KeepB KeepBc L }}
      (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"HardStop")) (Val #()))
    {{ RET #(); True }}

end keep

section main
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [Hi : HasExt idIssueExt]

open go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

/-- **The restart case of the member's crash law, at any backend keep** (K-2, 2026-12-03): `memberGen_crash.law` at
`memberKeepRK … KB`, from the crash premise's W1 (`hQ`), bbolt's (`hA1`) and T10's `memberBackend.law` at `KB`
(`hB`): the old generation's tree, T10's first phase (the backend file taken, A1 inside), the WAL area's crash
(T5), the snapshot directory's (T6, its claims at the new generation), raft's durable state (T2), T10's second
phase (the image rows) and `bkImage.crashImage_ofR`. The running case (`KB = KeepB`, the open backend keep) and the
stopped case (`KB = KeepBc`) are this law. -/
theorem memberKeepR_crash_law_holds (C : etcd_dist.MemberCl)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (KB : GooseLocalGS GF → SrvKN GF → IProp GF) (Q : OsState → OsState → Prop)
    (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st')
    (hA1 : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
    (hB : bkImage.memberBackend.law cfg id KB) :
    etcd_dist.memberGen_crash.law C cfg id (memberKeepRK C cfg id KB) Q := by
  intro L L' V' hL hL'
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  obtain ⟨fl', lc', nh', gs', th', cr'⟩ := L'
  simp only at hL hL'
  subst hL hL'
  letI hG : HeapGS .hasLC GF := ⟨G, ⟨fl, lc', nh, gs, th, cr⟩⟩
  iintro Hk Hlc #Hcr Hrest Hic #Hosi
  iunfold memberKeepRK at Hk
  icases Hk with ⟨Hcf, Hlc2, HR⟩
  iunfold memberKeepR at HR
  icases HR with ⟨%k, ⟨%hk, %hkc⟩, #Hrf, Hdur, Hwal, Hsnap, #Hsp, HKB⟩
  obtain ⟨γ, ρo, ⟨⟨ext, semOk, has, W, Sio, sat, satL, cov, R, jr, r, dir, fits, covP⟩, inj, w, γw, md, γh⟩,
    νk, cid, γb, ki0, Dl, Dn, J, γd, γm, jd⟩ := k
  obtain ⟨⟨rr, hγ⟩, hdir, hmd, hsl, ⟨c, hfs⟩, hdR, hrR, hrne, hunder, hia, hca, hsd, hfit⟩ := hk
  have hS : ext = Sf := has.sem_eq.symm.trans Hf.sem_eq
  subst hS
  obtain ⟨Sc, okc, hasc, nec⟩ := c
  have hSc : Sc = ext := hasc.sem_eq.symm.trans Hf.sem_eq
  subst hSc
  haveI := inj
  -- the old generation's tree: the roots, the crashed tree well formed, the snapshot directory's spine
  iunfold srvWalKeep at Hwal
  icases Hwal with ⟨#Hwok, Hwt⟩
  ihave #Hsh := Hwok
  iunfold WalFs.walAreaOk at Hsh
  icases Hsh with ⟨-, -, #Hsh, -⟩
  imod osSharedInv_rootsOk (L := ⟨fl, lc', nh, gs, th, cr⟩) R (E := ⊤) (by simp) $$ Hsh with %hRok
  imod crashRest_treeWf' Q ⟨fl, lc', nh, gs, th, cr⟩ ⟨fl', lc', nh', gs', th', cr'⟩ [] false V' R ⊤ (by simp) $$ Hsh Hrest with ⟨%hwf, Hrest⟩
  imod osSpineDur_crash Q ⟨fl, lc', nh, gs, th, cr⟩ ⟨fl', lc', nh', gs', th', cr'⟩ [] false V' R ⊤ (by simp) [go!"member", go!"snap"] jd J $$ Hsh Hrest Hsp
    with ⟨%hw, Hrest⟩
  obtain ⟨jm, h1, h2⟩ := walk_two hw
  -- the backend file taken (T10's first phase, A1 inside)
  imod hB ⟨fl, lc', nh, gs, th, cr⟩ ⟨fl', lc', nh', gs', th', cr'⟩ V' ⟨γ, ρo, ⟨⟨Sc, semOk, has, W, Sio, sat, satL, cov, R, jr, r, dir, fits, covP⟩, inj, w, γw, md, γh⟩, νk, cid, γb, ki0, Dl, Dn, J, γd, γm, jd⟩ Q hA1 $$ HKB Hcr Hrest
    with ⟨%i0, %hdb, Hrest, Hcont⟩
  -- the WAL area (T5's crash)
  have hDw : ∀ i ∈ [i0], ¬ WalFs.InAreaDir V'.now jr i := by
    intro i hi
    simp only [List.mem_singleton] at hi
    subst hi
    exact notInArea hwf h1 h2 hrR hdb
  -- the tree split, with the WAL area kept (`treeSplitKW`: T5's crash, the new generation's tree, the area's crash
  -- boot, the snapshot directory's claims)
  imod crashK.treeSplitKW ⟨fl, lc', nh, gs, th, cr⟩ ⟨fl', lc', nh', gs', th', cr'⟩
      ⟨Sc, semOk, has, W, Sio, sat, satL, cov, R, jr, r, dir, fits, covP⟩ Q hQ V' [i0] hDw hrR cfg.DataDir'
      (config.snapDirOf cfg.DataDir') jd jm J hdR hrne.symm hsd h1 h2 hfit ⊤ (by simp) (by simp)
      $$ Hwok Hwt Hcr Hosi Hrest
    with ⟨%W', %Dw, Hcw, Hunl, Hct', #Hao', Hres', -, #Hsh1, Hcp, %htw, Hslots, ⟨%q', %qc', Hp', Hcs', Hex⟩, #Hspd',
      Hdbn, Hrest⟩
  obtain ⟨-, -, hV2, hwpD⟩ := htw
  -- the WAL directory's half call permission (the area root's: `r/wal` is under `r`)
  have hck : callKey R dir = callKey R r :=
    (Fs.callKey_eq (rj := (r, jr)) hRok hrR hunder).trans (Fs.callKey_eq (rj := (r, jr)) hRok hrR (.inl rfl)).symm
  icases osCallPerm_halve (hG := ⟨G, ⟨fl', lc', nh', gs', th', cr'⟩⟩) _ $$ Hcp with ⟨Hcr2, Hcw2⟩
  ihave Hcw2 : osCallPerm (L := ⟨fl', lc', nh', gs', th', cr'⟩) (callKey R dir) (1 : Qp).half $$ [Hcw2]
  · rw [hck]; iexact Hcw2
  -- the snapshot directory's claims at the new generation (D-T7-4)
  have hfs' := backend.theFs_eq GF (S := Sc) (ok := okc)
    (has := hasc) (ne := nec)
  -- (B4R-W9, route (3)) half the snapshot directory's path and call shares go to the image's directory side of the
  -- backend's path (`nameDirF`), the other half to `snapDirOwnRaw`
  have hps := osPathS_frac (L := ⟨fl', lc', nh', gs', th', cr'⟩) R (config.snapDirOf cfg.DataDir') q'.half q'.half J
  rw [Qp.half_add_half] at hps
  icases hps.1 $$ Hp' with ⟨Hp', Hpb⟩
  have hcs := osCallPerm_split (L := ⟨fl', lc', nh', gs', th', cr'⟩) (callKey R (config.snapDirOf cfg.DataDir'))
    qc'.half qc'.half
  rw [Qp.half_add_half] at hcs
  icases hcs.1 $$ Hcs' with ⟨Hcs', Hcb⟩
  ihave Hnd : backend.onFs (hG := ⟨G, ⟨fl', lc', nh', gs', th', cr'⟩⟩)
      (nameDirF (config.backendPathOf cfg.DataDir') J go!"db") $$ [Hpb Hcb]
  · rw [backend.onFs_some hfs']
    iunfold nameDirF
    iexists R, config.snapDirOf cfg.DataDir', DFrac.own q'.half, qc'.half
    isplitr
    · ipureintro
      exact ⟨bootSnap.backendPathOf_child _, by unfold NameOk; decide,
        bkImage.pathFits_backendPathOf_of_snapDB hfit⟩
    isplitr; · iexact Hosi
    isplitr; · iexact Hsh1
    iframe Hpb Hcb
  ihave Hown : snap.snapDirOwnRaw (hG := ⟨G, ⟨fl', lc', nh', gs', th', cr'⟩⟩) (config.snapDirOf cfg.DataDir') J V' $$
    [Hp' Hcs' Hex]
  · iunfold snap.snapDirOwnRaw
    rw [backend.onFs_some hfs']
    iexists R, q'.half, qc'.half
    isplitr; · iexact Hosi
    isplitr; · iexact Hsh1
    iframe Hp' Hcs' Hex
  -- the snapshot directory kept (T7's premise of T6), and the files taken not in it
  ihave #Hpd : osPathDur (hG := ⟨G, ⟨fl, lc', nh, gs, th, cr⟩⟩) R (config.snapDirOf cfg.DataDir') J $$ [Hsp]
  · iunfold osPathDur
    iexists cfg.DataDir', jd, [go!"member", go!"snap"]
    isplitr
    · ipureintro
      refine ⟨hRok, hdR, ?_, hsd⟩
      intro c hc
      simp only [List.mem_cons, List.not_mem_nil, _root_.or_false] at hc
      rcases hc with rfl | rfl
      · exact nameOk_member
      · exact bootSnap.nameOk_snap
    iexact Hsp
  imod osPathDur_lookup Q ⟨fl, lc', nh, gs, th, cr⟩ ⟨fl', lc', nh', gs', th', cr'⟩ (Dw ++ [i0]) true V' R ⊤ (by simp) _ J $$ Hsh Hrest Hpd
    with ⟨%hJ, Hrest⟩
  ihave #Hkr := snapDirKeptR_of ⟨fl, lc', nh, gs, th, cr⟩ R V' _ J hJ $$ Hpd
  ihave #Hkf : snapCrash.snapDirKeptF (hG := ⟨G, ⟨fl, lc', nh, gs, th, cr⟩⟩) R V' (config.snapDirOf cfg.DataDir') $$ []
  · iunfold snapCrash.snapDirKeptF; iunfold snapDirKeptR at Hkr; iexact Hkr
  have hD : ∀ x ∈ Dw ++ [i0], ∀ i, V'.now.entry J (snap.snapDBName i) ≠ some (.file x) := by
    intro x hx i hxi
    rcases List.mem_append.1 hx with hx | hx
    · exact notInArea hwf h1 h2 hrR hxi (hwpD x hx)
    · simp only [List.mem_singleton] at hx
      subst hx
      obtain ⟨-, hn⟩ := hwf.2.2.2.2 J _ J _ _ hxi hdb
      have hl := congrArg List.length hn
      rw [bootSnap.snapDBName_length] at hl
      simp at hl
  -- (F1 option 2, phase B) nor at the probe's name `.touch`
  have hDt : ∀ x ∈ Dw ++ [i0], V'.now.entry J go!".touch" ≠ some (.file x) := by
    intro x hx hxi
    rcases List.mem_append.1 hx with hx | hx
    · exact notInArea hwf h1 h2 hrR hxi (hwpD x hx)
    · simp only [List.mem_singleton] at hx
      subst hx
      obtain ⟨-, hn⟩ := hwf.2.2.2.2 J _ J _ _ hxi hdb
      have hl := congrArg List.length hn
      simp at hl
  have hlaw := snapCrash.snapDir_crash_law_holds (GF := GF) ⟨fl, lc', nh, gs, th, cr⟩ ⟨fl', lc', nh', gs', th', cr'⟩ _ _ Q true V' (Dw ++ [i0]) R J
    (config.snapDirOf cfg.DataDir') γd (srvImageM γ.authOn γ) (srvImageM (hG := ⟨G, ⟨fl', lc', nh', gs', th', cr'⟩⟩) γ.authOn γ)
    (fun j => monoNatLbOwn γm (uint.nat j + 1)) (fun j => monoNatLbOwn γm (uint.nat j + 1)) hfs hfs' hV2 hJ hD hDt
  have hslot : ∀ i, snapCrash.snapSlot (hG := ⟨G, ⟨fl', lc', nh', gs', th', cr'⟩⟩) (config.snapDirOf cfg.DataDir') J V' i =
      snapCrash.snapSlotF (hG := ⟨G, ⟨fl', lc', nh', gs', th', cr'⟩⟩) (config.snapDirOf cfg.DataDir') J V' i :=
    fun i => backend.onFs_some hfs' _
  have hkept : snapCrash.snapDirKept (hG := ⟨G, ⟨fl, lc', nh, gs, th, cr⟩⟩) R V' (config.snapDirOf cfg.DataDir') =
      snapCrash.snapDirKeptF (hG := ⟨G, ⟨fl, lc', nh, gs, th, cr⟩⟩) R V' (config.snapDirOf cfg.DataDir') :=
    backend.onFs_some hfs _
  simp only [hslot, hkept] at hlaw
  ihave #Hrm : iprop(□ ∀ j : w64, monoNatLbOwn γm (uint.nat j + 1) -∗ monoNatLbOwn γm (uint.nat j + 1)) $$ []
  · imodintro; iintro %j Hj; iexact Hj
  -- the image certificate at the new generation's ghost state (mvcc's `mvccImage_gen`, lifted)
  ihave #Himgg : iprop(□ ∀ (j : w64) (Dt : backend.Data), srvImageM γ.authOn γ j Dt -∗
      srvImageM (hG := ⟨G, ⟨fl', lc', nh', gs', th', cr'⟩⟩) γ.authOn γ j Dt) $$ []
  · imodintro; iintro %j %Dt Hj
    iapply (show srvImageM γ.authOn γ j Dt ⊢ srvImageM (hG := ⟨G, ⟨fl', lc', nh', gs', th', cr'⟩⟩) γ.authOn γ j Dt from
      srvImageM_gen G ⟨fl, lc', nh, gs, th, cr⟩ ⟨fl', lc', nh', gs', th', cr'⟩ γ.authOn γ j Dt)
    iexact Hj
  imod hlaw $$ Hlc2 Hsnap Hcr Hrm Himgg Hkf [Hrest] Hown Hslots with ⟨%Dk, Hsnap', Hspre, Hrest⟩
  · isplitr
    · iexact Hsh
    · iexact Hrest
  -- raft's durable state and the WAL's files (T2 + T5)
  ihave ⟨%hρ, #Hcl⟩ := memberRestartFacts_cluster γ ρo id $$ Hrf
  imod memberDur_crash (G := G) ⟨fl, lc', nh, gs, th, cr⟩ ⟨fl', lc', nh', gs', th', cr'⟩ γ id cid νk ⟨⟨Sc, semOk, has, W, Sio, sat, satL, cov, R, jr, r, dir, fits, covP⟩, inj, w, γw, md, γh⟩ W' hmd ⊤ CoPset.subseteq_top
    (fun x h => mask_ndot_ne' nroot "raft_commit" "rnDurK" (by decide) x (srvClusterN_sub x h))
    $$ Hdur Hcl Hlc Hcr [Hcw Hunl Hcw2] with ⟨%S, %σ, %l, %Hc, Hwf, Hwh, Hdg, Hdo⟩
  · iunfold memberWalCrash; iunfold memberWalCrashW; iframe Hcw Hunl Hcw2
  -- the backend's image (T10's second phase)
  imod osCommitLb_zero (L := ⟨fl', lc', nh', gs', th', cr'⟩) with #Hlb
  ihave Hnm := crashK.bkNameF_fresh (hG := ⟨G, ⟨fl', lc', nh', gs', th', cr'⟩⟩) R V' hV2 J $$ Hsh1 Hlb Hdbn %i0 %hdb
  ispecialize Hcont $$ %S %σ %l Hdo Hnm
  imod Hcont with ⟨%i, %A, %D, %m, Hdo, Himg⟩
  -- the WAL area's share at the new generation (the root's path claim, its reservation and other half call
  -- permission, `walAreaHeld_intro`)
  imod osPathS_root (L := ⟨fl', lc', nh', gs', th', cr'⟩) R r jr (DFrac.own 1) hrR (E := ⊤) (by simp) $$ Hsh1
    with Hpr
  -- the fresh registry (Q4) and the prefix generators' invariant (B6)
  imod ghost_map_alloc_empty (GF := GF) (K := Loc) (V := MemStorNamesRec) with ⟨%r', Hreg⟩
  ihave #Hpfo : idPfxInv ρo.ids.gen ρo.ids.pfx $$ []
  · iunfold etcdstart.memberRestartFacts at Hrf
    icases Hrf with ⟨-, -, -, -, #Hp, -⟩
    iexact Hp
  imod (idPfxInv_crash (Gg := G) ⟨fl, lc', nh, gs, th, cr⟩ ⟨fl', lc', nh', gs', th', cr'⟩
      (semL := sem) (semL' := sem) ρo.ids.gen ρo.ids.pfx)
    $$ Hpfo Hic with Hpfx
  ihave Hrf' := memberRestartFacts_gen (G := G) ⟨fl, lc', nh, gs, th, cr⟩ ⟨fl', lc', nh', gs', th', cr'⟩ γ ρo id $$ [Hpfx]
  · isplitr
    · iexact Hrf
    · iexact Hpfx
  ihave Hrf'' := memberRestartFacts_reg (hG := ⟨G, ⟨fl', lc', nh', gs', th', cr'⟩⟩) γ ρo id r' hρ.1 $$ Hrf'
  imodintro
  iunfold etcd_dist.memberGen
  isplitl [Hcf]
  · iunfold memberClusterFacts at Hcf; iexact Hcf
  iright
  iunfold etcd_dist.memberRestart
  iexists { ρo with rd := { ρo.rd with raft := ⟨{ γ with reg := r' }, [], W64 0⟩ } }, { γ with reg := r' }
  isplitr
  · ipureintro; exact ⟨⟨r', by subst hγ; rfl⟩, hkc⟩
  isplitl [Hrf'']
  · iexact Hrf''
  iunfold srvCrashImageK
  iexists S, σ, i, A, D, m, ∅
  iapply bkImage.crashImage_ofR (hG := ⟨G, ⟨fl', lc', nh', gs', th', cr'⟩⟩) ⟨γ, ρo, ⟨⟨Sc, semOk, has, W, Sio, sat, satL, cov, R, jr, r, dir, fits, covP⟩, inj, w, γw, md, γh⟩, νk, cid, γb, ki0, Dl, Dn, J, γd, γm, jd⟩ id cfg.DataDir' r' S σ l i0 i A D m
    ({ (⟨Sc, semOk, has, W, Sio, sat, satL, cov, R, jr, r, dir, fits, covP⟩ : WalA GF) with W := W' } : WalA GF) cid 0 Hc
    hρ.1 hρ.2 hdir rfl hsl
  isplitl [Hdo]
  · iapply (show memberDurOut (hG := ⟨G, etcd_dist.atCtx ⟨fl, lc', nh, gs, th, cr⟩⟩) γ id νk S σ l ⊢
      memberDurOut (hG := ⟨G, ⟨fl', lc', nh', gs', th', cr'⟩⟩) (⟨γ, ρo, ⟨⟨Sc, semOk, has, W, Sio, sat, satL, cov, R, jr, r, dir, fits, covP⟩, inj, w, γw, md, γh⟩, νk, cid, γb, ki0, Dl, Dn, J, γd, γm, jd⟩ : SrvKN GF).γ id (⟨γ, ρo, ⟨⟨Sc, semOk, has, W, Sio, sat, satL, cov, R, jr, r, dir, fits, covP⟩, inj, w, γw, md, γh⟩, νk, cid, γb, ki0, Dl, Dn, J, γd, γm, jd⟩ : SrvKN GF).νk S σ l from .rfl)
    iexact Hdo
  isplitl [Himg]; · iexact Himg
  isplitl [Hwf Hct']
  · iunfold walImgRow
    iunfold srvCrashRowsK
    iunfold srvSpineRow
    isplitl [Hwf]; · iexact Hwf
    isplitr; · iexact Hao'
    isplitl [Hct']; · iexact Hct'
    iexists jd
    isplitr; · ipureintro; exact ⟨hdR, hrR, hrne, hunder⟩
    iexact Hspd'
  isplitl [Hwh]; · iexact Hwh
  isplitl [Hcr2 Hpr Hres']
  · iexists (1 : Qp)
    iapply walAreaHeld_intro (hG := ⟨G, ⟨fl', lc', nh', gs', th', cr'⟩⟩)
      ({ (⟨Sc, semOk, has, W, Sio, sat, satL, cov, R, jr, r, dir, fits, covP⟩ : WalA GF) with W := W' } : WalA GF) 1 hia hca
    iframe Hao' Hpr Hres' Hcr2
  isplitl [Hdg]
  · iapply (show walDanglingValid (hG := ⟨G, etcd_dist.atCtx ⟨fl, lc', nh, gs, th, cr⟩⟩) γ.cl (γ.snapLoc id) Hc ⊢
      walDanglingValid (hG := ⟨G, ⟨fl', lc', nh', gs', th', cr'⟩⟩) γ.cl (γ.snapLoc id) Hc from .rfl)
    iexact Hdg
  isplitl [Hsnap']
  · iapply (show snapDirKeep (hG := ⟨G, ⟨fl', lc', nh', gs', th', cr'⟩⟩) (config.snapDirOf cfg.DataDir') γd
        (srvImageM (hG := ⟨G, ⟨fl', lc', nh', gs', th', cr'⟩⟩) γ.authOn γ) (fun j => monoNatLbOwn γm (uint.nat j + 1)) ⊢
      snapDirKeep (hG := ⟨G, ⟨fl', lc', nh', gs', th', cr'⟩⟩) (config.snapDirOf cfg.DataDir') (⟨γ, ρo, ⟨⟨Sc, semOk, has, W, Sio, sat, satL, cov, R, jr, r, dir, fits, covP⟩, inj, w, γw, md, γh⟩, νk, cid, γb, ki0, Dl, Dn, J, γd, γm, jd⟩ : SrvKN GF).γd (srvImageM (hG := ⟨G, ⟨fl', lc', nh', gs', th', cr'⟩⟩) (⟨γ, ρo, ⟨⟨Sc, semOk, has, W, Sio, sat, satL, cov, R, jr, r, dir, fits, covP⟩, inj, w, γw, md, γh⟩, νk, cid, γb, ki0, Dl, Dn, J, γd, γm, jd⟩ : SrvKN GF).γ.authOn (⟨γ, ρo, ⟨⟨Sc, semOk, has, W, Sio, sat, satL, cov, R, jr, r, dir, fits, covP⟩, inj, w, γw, md, γh⟩, νk, cid, γb, ki0, Dl, Dn, J, γd, γm, jd⟩ : SrvKN GF).γ)
        (fun j => monoNatLbOwn (⟨γ, ρo, ⟨⟨Sc, semOk, has, W, Sio, sat, satL, cov, R, jr, r, dir, fits, covP⟩, inj, w, γw, md, γh⟩, νk, cid, γb, ki0, Dl, Dn, J, γd, γm, jd⟩ : SrvKN GF).γm (uint.nat j + 1)) from .rfl)
    iexact Hsnap'
  isplitl [Hspre]
  · iapply (show snapDirPre (hG := ⟨G, ⟨fl', lc', nh', gs', th', cr'⟩⟩) (config.snapDirOf cfg.DataDir') γd
        (srvImageM (hG := ⟨G, ⟨fl', lc', nh', gs', th', cr'⟩⟩) γ.authOn γ) (fun j => monoNatLbOwn γm (uint.nat j + 1)) ⊢
      snapDirPre (hG := ⟨G, ⟨fl', lc', nh', gs', th', cr'⟩⟩) (config.snapDirOf cfg.DataDir') (⟨γ, ρo, ⟨⟨Sc, semOk, has, W, Sio, sat, satL, cov, R, jr, r, dir, fits, covP⟩, inj, w, γw, md, γh⟩, νk, cid, γb, ki0, Dl, Dn, J, γd, γm, jd⟩ : SrvKN GF).γd (srvImageM (hG := ⟨G, ⟨fl', lc', nh', gs', th', cr'⟩⟩) (⟨γ, ρo, ⟨⟨Sc, semOk, has, W, Sio, sat, satL, cov, R, jr, r, dir, fits, covP⟩, inj, w, γw, md, γh⟩, νk, cid, γb, ki0, Dl, Dn, J, γd, γm, jd⟩ : SrvKN GF).γ.authOn (⟨γ, ρo, ⟨⟨Sc, semOk, has, W, Sio, sat, satL, cov, R, jr, r, dir, fits, covP⟩, inj, w, γw, md, γh⟩, νk, cid, γb, ki0, Dl, Dn, J, γd, γm, jd⟩ : SrvKN GF).γ)
        (fun j => monoNatLbOwn (⟨γ, ρo, ⟨⟨Sc, semOk, has, W, Sio, sat, satL, cov, R, jr, r, dir, fits, covP⟩, inj, w, γw, md, γh⟩, νk, cid, γb, ki0, Dl, Dn, J, γd, γm, jd⟩ : SrvKN GF).γm (uint.nat j + 1)) from .rfl)
    iexact Hspre
  isplitl [Hreg]; · iexact Hreg
  iexact Hnd

/-- **The member's crash law** (T7; `memberGen_crash.law` at `memberKeep`), over the named hypotheses of the tasks
still open: the crash premise `Q`'s W1 (`hQ`: `etcdCQ`'s second conjunct) and bbolt's (`hA1`: `etcdCQ`'s `BoltCrashDb`, `dbCrash`'s premise), B4
(`hB4`) and T10's `memberBackend.law` at the open backend keep (`hB`; K-2, 2026-12-03: in place of B1's
`memberImage.law`, whose B2/B3 bounds were false in some runs, and `memberDbNamed.law`, with the backend's open
record out of `memberKeepR`). The restart case is `memberKeepR_crash_law_holds` at `KeepB`. -/
theorem memberGen_crash_law_holds (C : etcd_dist.MemberCl)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (KeepF : GooseLocalGS GF → IProp GF) (KeepB : GooseLocalGS GF → SrvKN GF → IProp GF)
    (Q : OsState → OsState → Prop)
    (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st')
    (hA1 : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
    (hB4 : memberFirstCrash.law C cfg id (memberKeepFC C KeepF) Q) (hB : bkImage.memberBackend.law cfg id KeepB) :
    etcd_dist.memberGen_crash.law C cfg id (memberKeep C cfg id KeepF KeepB) Q := by
  intro L L' V' hL hL'
  have hR := memberKeepR_crash_law_holds C cfg id KeepB Q hQ hA1 hB L L' V' hL hL'
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  obtain ⟨fl', lc', nh', gs', th', cr'⟩ := L'
  simp only at hL hL'
  subst hL hL'
  letI hG : HeapGS .hasLC GF := ⟨G, ⟨fl, lc', nh, gs, th, cr⟩⟩
  iintro Hk Hlc #Hcr Hrest Hic #Hosi
  iunfold memberKeep at Hk
  icases Hk with ⟨#Hcf, Hlc2, (HF | HR)⟩
  · imod hB4 ⟨fl, lc', nh, gs, th, cr⟩ ⟨fl', lc', nh', gs', th', cr'⟩ V' rfl rfl $$ [Hlc2 HF] Hlc Hcr Hrest Hic Hosi
      with Hm
    · iunfold memberKeepFC; iframe Hcf Hlc2 HF
    imodintro
    iunfold etcd_dist.memberGen
    isplitl [Hcf]
    · iunfold memberClusterFacts at Hcf; iexact Hcf
    iexact Hm
  ihave Hk : memberKeepRK C cfg id KeepB ⟨fl, lc', nh, gs, th, cr⟩ $$ [Hcf Hlc2 HR]
  · iunfold memberKeepRK; isplitl [Hcf]; · iexact Hcf
    isplitl [Hlc2]; · iexact Hlc2
    iexact HR
  iapply hR $$ Hk Hlc Hcr Hrest Hic Hosi

/-- **P6: T7's crash law with the stopped case**: `memberGen_crash.law` at `memberKeepS`, from
`memberGen_crash_law_holds`'s hypotheses (the crash premise's W1 `hQ` and bbolt's `hA1`, B4 `hB4`, B4's pre-boot law `hP`, T10's
`memberBackend.law` at the open backend keep `hB`) and the same law at the closed backend keep `KeepBc` (`hBc`: the
closed-backend case of design §4.4, to be proved at `KeepBc`'s instance through the proved `fileHoldsMDur_crash`,
`FileDur.lean:244`: no axiom). The running cases are `memberGen_crash_law_holds`, the stopped case
`memberKeepR_crash_law_holds` at `KeepBc`, the pre-boot case B4. -/
theorem memberGenS_crash_law_holds (C : etcd_dist.MemberCl)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (KeepF : GooseLocalGS GF → IProp GF) (KeepB KeepBc : GooseLocalGS GF → SrvKN GF → IProp GF)
    (Q : OsState → OsState → Prop)
    (hQ : ∀ st st', Q st st' → WalFs.W1 walCodec st st')
    (hA1 : ∀ st st', Q st st' → bbolt.BoltCrashDb st st')
    (hB4 : memberFirstCrash.law C cfg id (memberKeepFC C KeepF) Q) (hP : memberFirstCrash.law C cfg id (memberKeepP (GF := GF) C cfg id) Q)
    (hB : bkImage.memberBackend.law cfg id KeepB)
    (hBc : bkImage.memberBackend.law cfg id KeepBc) :
    etcd_dist.memberGen_crash.law C cfg id (memberKeepS C cfg id KeepF KeepB KeepBc) Q := by
  intro L L' V' hL hL'
  have hR := memberGen_crash_law_holds C cfg id KeepF KeepB Q hQ hA1 hB4 hB L L' V' hL hL'
  have hRc := memberKeepR_crash_law_holds C cfg id KeepBc Q hQ hA1 hBc L L' V' hL hL'
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  obtain ⟨fl', lc', nh', gs', th', cr'⟩ := L'
  simp only at hL hL'
  subst hL hL'
  letI hG : HeapGS .hasLC GF := ⟨G, ⟨fl, lc', nh, gs, th, cr⟩⟩
  iintro Hk Hlc #Hcr Hrest Hic #Hosi
  iunfold memberKeepS at Hk
  icases Hk with (Hk | Hk | ⟨#Hcf, HF⟩)
  · -- a running generation: T7's restart case and the first generation's
    iapply hR $$ Hk Hlc Hcr Hrest Hic Hosi
  · -- a stopped generation: the restart case at the closed backend keep
    iapply hRc $$ Hk Hlc Hcr Hrest Hic Hosi
  -- the pre-boot case (P4-16): B4's pre-boot law at the law's own credit
  imod hP ⟨fl, lc', nh, gs, th, cr⟩ ⟨fl', lc', nh', gs', th', cr'⟩ V' rfl rfl $$ [HF] Hlc Hcr Hrest Hic Hosi
    with Hm
  · iunfold memberKeepP; iframe Hcf HF
  imodintro
  iunfold etcd_dist.memberGen
  isplitl [Hcf]
  · iunfold memberClusterFacts at Hcf; iexact Hcf
  iexact Hm

end main

end memberCrash
end EtcdGrove
end Perennial
