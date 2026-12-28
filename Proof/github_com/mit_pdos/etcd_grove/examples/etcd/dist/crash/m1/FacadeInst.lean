/- Lean-first (no Rocq counterpart).

**Milestone 1, the realization instantiated** (etcd-grove-d4 hSC, group "facade", 2026-12-11; K3 integration). The
families of `ImgR.Parts` (`m1/FacadeRows.lean`) for member `i` of the deployment come from the stores' realizations:
* the WAL store's (`m1/WalU.lean`): `RestW`, `FW`, `PreW` at the member's WAL location `memberWalLoc n` (its WAL directory
  `srvWalDirOf dd` and its data directory `dd = memberDataDir n`; I-W, `server/config/config.go:300-352`, `WALDir()` is
  `DedicatedWALDir`);
* the data store's (`m1/DataU.lean`, `m1/DataURest.lean`): `RestD`, `FD`, `PreD` at the member's data names
  `memberDataNU` (the data directory, the WAL area's root outside it, the member's snapshot location in raft's names,
  the request-id prefix's names; I-B, I-S, I-N);
* `cfgOk`: the member's directories (`memberCfg`'s `DataDir'`/`DedicatedWALDir'`, `server/MemberDefs.lean:136-137`);
* `dataNamesOk`: the data store's run-level constants (the member's cluster, `NewServer`'s budget `2 ^ 48 - 1`, the
  network's image predicate, the member's snapshot location).
The families the stores do not give (raft's handover, the code's handles, the built row) are `MemberExtra`, still
abstract. Proved here: `FreshSpecs.crashU`/`crashR` at the boot-only realization (`facadeI_crashU`, `facadeI_crashR`:
`walData_crashU`/`walData_crashR`, the WAL helper's composition with the data core `dataU_crashCore`).

Defs tier: definitions and lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FacadeFiles
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalDataCrash
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataU
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FacadeRaft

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

/-! ## The member's names -/

/-- Member `i`'s name (`d.members[i].name`; the empty member past the end, never used: `FreshSpecs`' laws take
`d.members[i]? = some m`). -/
def memberNameD (d : Deployment) (i : Nat) : GoString := (d.members.getD i ⟨go!"", go!"", go!"", false, go!"", W64 0⟩).name

/-- **Member `i`'s data names** (I-B, I-S, I-N; `config.go:300-352`, `server.go:328`, `bootstrap.go:252`): its data
directory `memberDataDir n`, its WAL area's root `walAreaOf dd` (outside the data directory), its snapshot location in
raft's names (`snapLoc id`, defined at a first start: `memberRowsD`), and the request-id prefix's names (the cluster's
`gen`, the member id's prefix); the born payload's configuration (P3, ledger 2026-12-11) at boot-only's: `Conf := Unit`
(no born arm is reachable), the cluster's raft names; (I-S) its floor registry `c.fr id`. -/
def memberDataNU [GooseExts] (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat) : DataNU :=
  ⟨walAreaOf (memberDataDir (memberNameD d i)), memberDataDir (memberNameD d i),
    ((memberClD c d bl).γ.snapLoc (memberIdD d i)).getD 0, (memberClD c d bl).gen,
    idPfxOf (W16 (uint.Z (memberIdD d i))), Unit, fun _ => (), fun _ => (), (memberClD c d bl).γ,
    c.fr (memberIdD d i)⟩

section inst
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [go.BasicIntoValInj]

/-- **The realization's families the stores and raft's lender do not give** (the code's handles, G2; the image cases,
which `ImgR.bootOnly` replaces; `CodeR` at an image; the live WAL's records' certificates `SD`). -/
structure MemberExtra (GF : BundledGFunctors) where
  ProtoI : GooseLocalGS GF → Robust.DiskImage → IProp GF
  ProtoX : GooseLocalGS GF → Robust.WalAbs → IProp GF
  RecRel : Robust.MemberDur → Skel.Model.MemberDur skelP → Prop
  CodeW : GooseLocalGS GF → GName → GName → IProp GF
  CodeD : GooseLocalGS GF → GName → GName → IProp GF
  CodeR : GooseLocalGS GF → GName → Robust.MemberDur → IProp GF
  CodeWF : GooseLocalGS GF → GName → GName → Loc → IProp GF
  CodeDF : GooseLocalGS GF → GName → GName → Loc → IProp GF
  /-- The crash-aware built member's rows of a restart (`ImgR.BuiltR`; restart walk G3; I-R, I-W, I-B, I-S). -/
  BuiltR : GooseLocalGS GF → Loc → ReqNames → apply.AEnv GF → Loc → NetNames GF → w64 → lease.Mode → GName → IProp GF
  /-- The certificates of the live WAL's snapshot records (`ImgR.SD`; I-S, C10's ruling (B)): the live keeps' crash
  laws are stated at them, so they exist only after the handover at `Start`. -/
  SD : GooseLocalGS GF → GName → GName → Nat → IProp GF
  /-- The issuer's share of a running member's crash (`ImgR.CrI`; ruling (A)): `idIssueCrashStart` at the real
  realization (`real/WalExtra.lean`), whose instance this section does not have. -/
  CrI : GooseLocalGS GF → GooseLocalGS GF → IProp GF
  /-- The WAL's commit lower bounds and the at-rest WAL's boot pin (`ImgR.WLb`, `ImgR.WB`; I-W, G5). -/
  WLb : GooseLocalGS GF → GName → Nat → IProp GF
  WB : GooseLocalGS GF → GName → Robust.WalAbs → IProp GF
  /-- The right to set `WLb`'s slot (`ImgR.PinT`; I-W, D25). -/
  PinT : GooseLocalGS GF → GName → IProp GF
  /-- The generation's handed non-empty log through the slot (`ImgR.HN`; I-W, WAL lead 73). -/
  HN : GooseLocalGS GF → GName → IProp GF


/-- **The member's configuration** (`ImgR.cfgOk`; WAL r3's finding, 2026-12-11): its data directory and its dedicated
WAL directory are the member's (`config.go:300-352`; the stores serve them: `bootstrap.go:62-96`). Every other field is
free (the logger, the cluster map, the URLs and the feature gate vary per call, `cfgOk.law`). -/
def memberCfgOk (dd : GoString) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) : Prop :=
  cfg.DataDir' = dd ∧ cfg.DedicatedWALDir' = srvWalDirOf dd

/-- (I-S, I-W; WAL lead 17, ledger "W02's `hWh`: P1 fails …", A) **The member's lend hook at the floor `γf`**
(`codeR_lend.law`'s `SdL`): the snapshot certificates of the member's snapshot directory `γsd` at `γf`. -/
def memberSdL (γsd : GName) : GooseLocalGS GF → GName → w64 → IProp GF :=
  fun L γf => letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩; bkImage.srvSnapSd (GF := GF) γsd γf

/-- (I-W, I-S; WAL lead 17) **The member's lend receipt** (`codeR_lend.law`'s `Rc`): the WAL store `γw`'s fresh
records at the member's snapshot directory `γsd` and the floor `γf` (`WalU.freshRecU`, set at the lend's give).
Persistent. -/
def memberRc (γsd : GName) : GooseLocalGS GF → GName → GName → IProp GF :=
  fun L γw γf => letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩; iprop(∃ νk : WalNamesK GF, WalU.freshRecU (GF := GF) γw γsd γf νk)

instance memberRc_persistent (γsd : GName) (L : GooseLocalGS GF) (γw γf : GName) :
    Persistent (memberRc (G := G) γsd L γw γf) := by
  unfold memberRc; infer_instance

/-- (I-W, I-R; WAL lead 23, ledger "W02's `freshSeam.law`: the node's WAL rows carried from the give") **The member's
node rows** (`codeR_lend.law`'s `Rn`): at raft's deposit `νk` and the lent WAL `h`, the WAL store `γw`'s fresh records
at the member's snapshot directory `γsd` and the floor `γf` (as `memberRc`, at this `νk`), the area's persistent part
at `h` and raft's handed mark at `h`'s metadata (the lend's give sets all three). `seamQo`/`seamQs`'s node-specific
records. (WAL lead 26, ledger "W02's `hView`") And the lend record discarded at `νk`'s deposit names (the give's), which
identifies the started node's deposit to the handover's release (`lendRecP_view`). Persistent. -/
def memberRn (ℓ : WalU.WalLoc) (γsd : GName) : GooseLocalGS GF → GName → GName → WalNamesK GF → WalH GF → IProp GF :=
  fun L γw γf νk h => letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
    iprop(WalU.freshRecU (GF := GF) γw γsd γf νk ∗ WalU.walAreaKeepU ℓ h.toWalA ∗ walHandedK νk γw h.md ∗
      -- (I-W; WAL lead 84) the lend record at the deposit: names the started node's committed log (`depRecU_agree`)
      WalU.depRecU γw νk)

instance memberRn_persistent (ℓ : WalU.WalLoc) (γsd : GName) (L : GooseLocalGS GF) (γw γf : GName)
    (νk : WalNamesK GF) (h : WalH GF) :
    Persistent (memberRn (G := G) ℓ γsd L γw γf νk h) := by
  unfold memberRn; infer_instance

include sem package_sem in
/-- **Raft's handover mark at a first start** (`ImgR.RH`; I-R; `bootstrap.go:677-681` `newRaftNode`, raft `node.go:271`
`StartNode`): the lender invariant of raft's state (`raftLendInv`, `FacadeRaft.lean`; arm `A` raft's initial state with
the WAL store `γw`'s unlent evidence, arm `B` raft's durability's crash kit with the store's lent token), at some
`SrvRaft` of the member's cluster, with the node's crash token and the crash's token `γK` (`raftCrashPreR`).
(1b, ledger 2026-12-11, (c2)) Or **a restart's mark** (`walOpen`'s raft half, ledger K1; `bootstrap.go:646-675`
`bootstrapRaftFromWAL` → raft `RestartNode`): the WAL keep holds the crash token. The restart mark is the one-shot
token `γs` itself, which `walOpen` allocates; a first start's crash before `Start` (`FreshSpecs.crashRS`) holds the cell's token at `γs`, which
refutes it. (WAL lead 17, 2026-12-13) The lender's arm `B` records the WAL store's fresh records (`WalU.freshRecU`, at
the member's snapshot directory `γsd`) and the deposit's snapshot hook `srvSnapSd γsd γf` at the floor the lend named. (WAL lead 57) The lender's `SrvRaft` has its
snapshot location at `γsd` (the lend's `Hsloc`, `codeR_lend.law`), for the fresh crash's conversions. -/
def memberRH (ℓ : WalU.WalLoc) (cl : Cluster) (id : w64) (γsd : GName) (L : GooseLocalGS GF) (γw γs : GName) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  iprop((∃ (γ : SrvRaft) (γB γK : GName) (x : CrashNames), ⌜γ.cl = cl⌝ ∗ ⌜γ.snapLoc id = some γsd⌝ ∗
    raftLendInv (sem := sem) (package_sem := package_sem) γ id γB γK (WalU.walUnlentU (GF := GF)) (WalU.walLentR ℓ)
      (fun γw γf νk => WalU.freshRecU (GF := GF) γw γsd γf νk) (memberSdL (G := G) γsd L) γw x ∗
      nodeCrashTok γ.cl id x ∗
    token (GF := GF) γK) ∨
    token (GF := GF) γs)

include sem package_sem wal_sem in
/-- **The member's parts** (`ImgR.Parts`): the WAL store's and the data store's realizations at the member's names,
the configuration's and the data store's constants, and the rest (`X`). `img` is the network's image predicate, `p` and
`lim` the data store's backend parameters. -/
def memberParts (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
    (img : GooseLocalGS GF → w64 → backend.Data → IProp GF) (p : BackendPU GF) (lim : w64) (X : MemberExtra GF) : ImgR.Parts GF where
  RestW := WalU.RestW (memberWalLoc (memberNameD d i))
  RestD := fun L _ dd => RestDU (memberDataNU c d bl i) img L dd
  ProtoI := X.ProtoI
  ProtoX := X.ProtoX
  RecRel := X.RecRel
  RH := memberRH (memberWalLoc (memberNameD d i)) (memberClD c d bl).γ.cl (memberIdD d i) (memberDataNU c d bl i).γsd
  CodeW := X.CodeW
  CodeD := X.CodeD
  CodeR := fun L γw ds => match ds with
    | .fresh => iprop(True)
    | .image x => X.CodeR L γw (.image x)
  CodeWF := X.CodeWF
  CodeDF := X.CodeDF
  BuiltR := X.BuiltR
  FW := WalU.FW (memberWalLoc (memberNameD d i))
  FD := FDU (memberDataNU c d bl i) img p lim
  PreW := WalU.PreW
  PreD := PreDU
  PreR := fun _ _ => iprop(True)
  U := fun L γw => letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩; WalU.walUnlentU γw
  cfgOk := memberCfgOk (memberDataDir (memberNameD d i))
  dataNamesOk := fun L cl N img' γsd =>
    cl = (memberClD c d bl).γ.cl ∧ N = 2 ^ 48 - 1 ∧ img' = img L ∧ γsd = (memberDataNU c d bl i).γsd
  SD := X.SD
  CrW := fun L L' Q V' => iprop(Fs.crashRest Q (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' ∗
    Fs.osInv (L := L'))
  CrD := fun L L' Q V' => iprop(∃ Rd : Fs.Roots, WalU.dataIn L L' Q Rd (memberWalLoc (memberNameD d i)).dd V')
  CrI := X.CrI
  WLb := X.WLb
  WB := X.WB
  PinT := X.PinT
  HN := X.HN

end inst

/-! ## The WAL at rest has no history -/

section hist
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions]

/-- The WAL at rest with no `Save` (what the fresh store's crash leaves, `walData_crashU`) has no history in K1's
terms (`ImgR.bootOnly`'s `RestW`). -/
theorem walRestW_hist (cl : Cluster) {w : Robust.WalAbs} (hu : w = .none ∨ ∃ md, w = .made md [] 0) :
    Perennial.EtcdGrove.Skel.Model.hist ((skelK (GF := GF) cl).αw w) = [] := by
  rcases hu with rfl | ⟨md, rfl⟩ <;> rfl

end hist

/-! ## `FreshSpecs.crashU` and `crashR` -/

section crash

variable [ExtSemantics clockExt] [ClockSemOk]  -- the clock's semantics (lease-timing S3)
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [go_etcd_io.etcd.server.v3.storage.wal.Assumptions] [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] [go.BasicIntoValInj]
  [G : GooseGlobalGS .hasLC etcdDistGF]
  (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
  (img : GooseLocalGS etcdDistGF → w64 → backend.Data → IProp etcdDistGF) (p : BackendPU etcdDistGF) (lim : w64) (X : MemberExtra etcdDistGF)

theorem etcd_theFs : ∃ cx, backend.theFs etcdDistGF = some cx := ⟨_, backend.theFs_eq etcdDistGF (ne := etcdFsNoErr)⟩

/-- **`FreshSpecs.crashU`** (C6/D6; I-W, I-B, I-F; `wal.go:1521-1533`, `tx.go:615-624`) at the boot-only realization of
the member's parts: `walData_crashU` (the WAL's crash glue and the data core), the WAL at rest without history. -/
theorem facadeI_crashU (himg : ∀ L L' : GooseLocalGS etcdDistGF, ⊢ (□ (∀ i D, img L i D -∗ img L' i D) : IProp etcdDistGF)) :
    ∀ (L L' : GooseLocalGS etcdDistGF) (V' : Fs.Hist) (γw γd : GName) (q : Qp) (w : Robust.WalAbs) (dd : DA),
      L.goose_go_local_context = lctx → L'.goose_go_local_context = lctx →
      letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩;
      (⊢ ((ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i)).FW L).walInvU γw -∗
        ((ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i)).FD L).dataInvU γd -∗
        (ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i)).PreW L γw -∗
        (ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i)).PreD L γd -∗
        (ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i)).U L γw -∗
        ((ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i)).FD L).preFinU γd -∗ walAbsU γw (1 : Qp).half w -∗ dataAbsU γd q dd -∗ £ 4 -∗
        crashed (hC := L.goose_crashGS) -∗
        Fs.crashRest etcdCQ (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' -∗
        idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := L')) -∗
        Fs.osInv (L := L') ={⊤}=∗
        ∃ (w' : Robust.WalAbs) (d' : DA), ⌜Perennial.EtcdGrove.Robust.walAbsCrash w w' ∧
          dataCrashPU (ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i)).K dd d'⌝ ∗
          (ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i)).RestW L' w' ∗
          (ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i)).RestD L' w' d') := by
  intro L L' V' γw γd q w dd hL hL'
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  obtain ⟨fl', lc', nh', gs', th', cr'⟩ := L'
  simp only at hL hL'
  subst lc lc'
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, ⟨fl, lctx, nh, gs, th, cr⟩⟩
  simp only [ImgR.bootOnly, ImgR.ofParts, memberParts, WalU.FW, FDU, WalU.PreW, WalU.RestW]
  iintro Hwi Hdi Hpw Hpd HU Hpf Hw Hda Hlc #Hcr Hrest Hic #Hos
  ihave Hlc : £ (2 + 2) $$ Hlc
  icases lc_split.1 $$ Hlc with ⟨Hlc, -⟩
  ihave #Himg := himg ⟨fl, lctx, nh, gs, th, cr⟩ ⟨fl', lctx, nh', gs', th', cr'⟩
  imod walData_crashU (memberClD c d bl).γ.cl (memberWalLoc (memberNameD d i))
      (memberDataNU c d bl i) img rfl etcd_theFs ⟨fl, lctx, nh, gs, th, cr⟩ ⟨fl', lctx, nh', gs', th', cr'⟩ V' γw γd q w dd
      $$ Himg Hwi Hdi Hpw HU Hpd Hpf Hw Hda Hlc Hcr Hrest Hic Hos with ⟨%w', %d', %h, Hwr, Hdr⟩
  have hh := walRestW_hist (GF := etcdDistGF) (memberClD c d bl).γ.cl h.2.2
  imodintro
  iexists w', d'
  isplitr
  · ipureintro; exact ⟨h.1, h.2.1⟩
  isplitl [Hwr]
  · isplitr
    · ipureintro; exact hh
    · iexact Hwr
  · iexact Hdr

/-- **`FreshSpecs.crashR`** (C6/D6 after `Create`'s commit; `wal.go:181`, `wal.go:269-283`) at the boot-only realization
of the member's parts: `walData_crashR`. -/
theorem facadeI_crashR (himg : ∀ L L' : GooseLocalGS etcdDistGF, ⊢ (□ (∀ i D, img L i D -∗ img L' i D) : IProp etcdDistGF)) :
    ∀ (L L' : GooseLocalGS etcdDistGF) (V' : Fs.Hist) (γw γd : GName) (q : Qp) (dd : DA),
      L.goose_go_local_context = lctx → L'.goose_go_local_context = lctx →
      letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩;
      (⊢ ((ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i)).FW L).walInvU γw -∗
        ((ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i)).FD L).dataInvU γd -∗
        (ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i)).PreW L γw -∗
        (ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i)).PreD L γd -∗
        (ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i)).WH L γw -∗
        (ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i)).U L γw -∗
        dataAbsU γd q dd -∗ £ 4 -∗
        crashed (hC := L.goose_crashGS) -∗
        Fs.crashRest etcdCQ (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' -∗
        idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := L')) -∗
        Fs.osInv (L := L') ={⊤}=∗
        ∃ (md : Perennial.EtcdGrove.Robust.WalMeta) (d' : DA),
          ⌜dataCrashP (ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i)).K dd d'⌝ ∗
          (ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i)).RestW L' (.made md [] 0) ∗
          (ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i)).RestD L' (.made md [] 0) d') := by
  intro L L' V' γw γd q dd hL hL'
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  obtain ⟨fl', lc', nh', gs', th', cr'⟩ := L'
  simp only at hL hL'
  subst lc lc'
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, ⟨fl, lctx, nh, gs, th, cr⟩⟩
  simp only [ImgR.bootOnly, ImgR.ofParts, memberParts, WalU.FW, FDU, WalU.PreW, WalU.RestW]
  iintro Hwi Hdi Hpw Hpd Hwh HU Hda Hlc #Hcr Hrest Hic #Hos
  ihave Hlc : £ (2 + 2) $$ Hlc
  icases lc_split.1 $$ Hlc with ⟨Hlc, -⟩
  ihave #Himg := himg ⟨fl, lctx, nh, gs, th, cr⟩ ⟨fl', lctx, nh', gs', th', cr'⟩
  imod walData_crashR dataCrashCoreU_holds (memberClD c d bl).γ.cl (memberWalLoc (memberNameD d i))
      (memberDataNU c d bl i) img rfl etcd_theFs ⟨fl, lctx, nh, gs, th, cr⟩ ⟨fl', lctx, nh', gs', th', cr'⟩ V' γw γd q dd
      $$ Himg Hwi Hdi Hpw HU Hpd Hwh Hda Hlc Hcr Hrest Hic Hos with ⟨%md, %d', %h, Hwr, Hdr⟩
  imodintro
  iexists md, d'
  isplitr
  · ipureintro; exact h
  isplitl [Hwr]
  · isplitr
    · ipureintro; rfl
    · iexact Hwr
  · iexact Hdr

/-- **`FreshSpecs.crashRS`** (E9 with C6/D6; I-R, I-W, I-B, I-F; a crash after `StartNode`, `bootstrap.go:677-681`,
before `EtcdServer.Start`, `server.go:531`) at the boot-only realization of the member's parts. Raft's mark gives the
lender (`raftCrashPreR`, one credit: the vacancy, and arm `A` or `B`). Arm `A` (the lend not given yet): raft's initial
state and the WAL's unlent evidence; the stores crash by `walData_crashR` (two credits). Arm `B` (given): the
durability's crash kit and the WAL's lent token; `walData_crashL` (three credits) gives raft's initial state from its
one open of the durability (the hSC lead's credit decision (ii), 2026-12-11). Four credits in all. -/
theorem facadeI_crashRS (himg : ∀ L L' : GooseLocalGS etcdDistGF, ⊢ (□ (∀ i D, img L i D -∗ img L' i D) : IProp etcdDistGF)) :
    ∀ (L L' : GooseLocalGS etcdDistGF) (V' : Fs.Hist) (γw γd γs : GName) (q : Qp) (dd : DA),
      L.goose_go_local_context = lctx → L'.goose_go_local_context = lctx →
      letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩;
      (⊢ ((ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i)).FW L).walInvU γw -∗ ((ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i)).FD L).dataInvU γd -∗ (ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i)).PreW L γw -∗ (ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i)).PreD L γd -∗
        (ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i)).WH L γw -∗ dataAbsU γd q dd -∗ (ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i)).RH L γw γs -∗ (ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i)).PreR L γs -∗ token (GF := etcdDistGF) γs -∗
        isCluster (ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i)).cl srvClusterN -∗ £ 4 -∗
        crashed (hC := L.goose_crashGS) -∗
        Fs.crashRest etcdCQ (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' -∗
        idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := L')) -∗
        Fs.osInv (L := L') ={⊤}=∗
        ∃ (md : Perennial.EtcdGrove.Robust.WalMeta) (d' : DA), ⌜dataCrashP (ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i)).K dd d'⌝ ∗
          (ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i)).RestW L' (.made md [] 0) ∗ (ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i)).RestD L' (.made md [] 0) d' ∗
          raftState (ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i)).cl (ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i)).id RaftState.init ∗ nodeVacant (ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i)).cl (ImgR.bootOnly (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i)).id) := by
  intro L L' V' γw γd γs q dd hL hL'
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  obtain ⟨fl', lc', nh', gs', th', cr'⟩ := L'
  simp only at hL hL'
  subst lc lc'
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, ⟨fl, lctx, nh, gs, th, cr⟩⟩
  simp only [ImgR.bootOnly, ImgR.ofParts, memberParts, WalU.FW, FDU, WalU.PreW, WalU.RestW, memberRH]
  iintro Hwi Hdi Hpw Hpd Hwh Hda HRH - Hts #Hcl Hlc #Hcr Hrest Hic #Hos
  icases HRH with (⟨%γ, %γB, %γK, %x, %hcl, -, #Hinv, Htok, HK⟩ | Hts2)
  rotate_left
  · -- a restart's mark (`walOpen`'s raft half, ledger K1) holds its own one-shot token: the cell's `γs` refutes it
    -- (1b, (c2))
    iexfalso; iapply token_exclusive $$ Hts Hts2
  ihave #Himg := himg ⟨fl, lctx, nh, gs, th, cr⟩ ⟨fl', lctx, nh', gs', th', cr'⟩
  irevert Hcl
  rw [← hcl]
  iintro #Hcl
  ihave Hlc : £ (1 + 3) $$ Hlc
  icases lc_split.1 $$ Hlc with ⟨Hl1, Hl3⟩
  imod raftCrashPreR γ (memberIdD d i) γB γK (WalU.walUnlentU (GF := etcdDistGF))
      (WalU.walLentR (memberWalLoc (memberNameD d i))) _ _ γw x $$ Hcl Hcr Hinv Htok HK Hl1 with ⟨Hvac, Hr⟩
  icases Hr with (⟨Hrs, HU⟩ | ⟨%νk, %h, Hlr, #Hd⟩)
  · ihave Hl3 : £ (2 + 1) $$ Hl3
    icases lc_split.1 $$ Hl3 with ⟨Hl2, -⟩
    imod walData_crashR dataCrashCoreU_holds γ.cl (memberWalLoc (memberNameD d i))
        (memberDataNU c d bl i) img rfl etcd_theFs ⟨fl, lctx, nh, gs, th, cr⟩ ⟨fl', lctx, nh', gs', th', cr'⟩ V' γw γd q dd
        $$ Himg Hwi Hdi Hpw HU Hpd Hwh Hda Hl2 Hcr Hrest Hic Hos with ⟨%md, %d', %hd, Hwr, Hdr⟩
    imodintro
    iexists md, d'
    iframe Hdr Hrs Hvac
    isplitr
    · ipureintro; exact hd
    isplitr
    · ipureintro; rfl
    · iexact Hwr
  · imod walData_crashL dataCrashCoreU_holds γ.cl (memberWalLoc (memberNameD d i))
        (memberDataNU c d bl i) img rfl etcd_theFs ⟨fl, lctx, nh, gs, th, cr⟩ ⟨fl', lctx, nh', gs', th', cr'⟩ V' γw γd q dd
        γ (memberIdD d i) νk h
        $$ Himg Hdi Hpw Hpd Hlr Hd Hda Hl3 Hcr Hrest Hic Hos with ⟨%md, %d', %hd, Hwr, Hdr, Hrs⟩
    imodintro
    iexists md, d'
    iframe Hdr Hrs Hvac
    isplitr
    · ipureintro; exact hd
    isplitr
    · ipureintro; rfl
    · iexact Hwr

end crash

end Skel
end etcd_dist
end EtcdGrove
end Perennial
