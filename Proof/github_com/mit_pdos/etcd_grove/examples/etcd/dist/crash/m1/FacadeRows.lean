/- Lean-first (no Rocq counterpart).

**Milestone 1, the facade's own families** (etcd-grove-d4 hSC, group "facade", 2026-12-11;
`notes/crash-dev/obligations.md`, rows E1, E2, E4, F1, F2, F4). The skeleton's realization `ImgR`
(`skel/FacadeImage.lean`) takes its families from several groups: the maps `K` (Params, `αw`, `αd`, `Clb`);
the WAL group's `RestW`, `FW` and `PreW`; the data group's `RestD`, `FD` and `PreD`; and the raft handover's
`RH`, `ProtoX` and `Code*`. Those come in here as an `ImgR.Parts`. This module fixes the facade's own families:
* `cl`, `id`: member `i`'s raft names (F1; `server/config/config.go:300-352`: the member's id and cluster are
  fixed by its configuration and the cluster's bootstrap);
* `rows`: the member's kept rows (F2), persistent and independent of the generation (`memberRowsD`);
* `ProtoP` at `.fresh` (E1): raft's initial state, the id's vacancy and the rows;
* `WH`: the unborn WAL store's mark `walHandedU` (F4).
Proved against the skeleton's exact statements, at the boot-only realization `ImgR.bootOnly (ImgR.ofParts …)`:
`FreshSpecs`'s `rowsP`, `relFresh`, `clEq`, `idEq`, `whEq`, `protoOut` and `protoIn` (E2), and `BootRest`'s
`protoRest` (E4).

Defs tier: definitions and lemmas; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.FacadeBootOnly
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Maps

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open Perennial.EtcdGrove.Robust (WalAbs MemberDur DiskImage)
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section rows
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
attribute [local instance] GooseGlobalGS.gooseInvGS

/-- **The request-id row, its global part** (F2; DECISIONS.md item 4 and the lead's choice R1 of 2026-12-11;
`server.go:328`, `idutil.NewGenerator(uint16(nodeID), time.Now())`). The facts of member `id`'s first id key
(`idKeyFactAt`) and its prefix's names in `gen` (`p ↪[gen]□ γip`). Both are global ghost state, so they are the
same in every generation. The developer fact behind them is that a generator's ids are unique per generation
(time-seeded). The heap-level part, the prefix's invariant `idPfxInv` at generation `L`, is not a row. It rides
the data store's at-rest representation, and `idPfxInv_crash` moves it with the issue record's crash rest. -/
def reqIdRowG (fs gen : GName) (p : w64) (x : GName) : IProp GF :=
  iprop(idKeyFactAt fs (p, 0) x ∗ ∃ γip : GName, p ↪[gen]□ γip)

instance reqIdRowG_persistent (fs gen : GName) (p : w64) (x : GName) :
    Persistent (reqIdRowG (GF := GF) fs gen p x) := by
  unfold reqIdRowG; infer_instance

/-- **Member `i`'s kept rows** (F2; the facade rows review, `skel-boot-handoff.md`). All of them are persistent
and independent of the generation:
* raft's boot fact `nodeBootG` (I-R): the member's raft bootstrap log is the cluster's bootstrap configuration,
  fixed per member (raft `bootstrap.go:77`; etcd `bootstrapRaftFromCluster`);
* the member's snapshot directory's name (I-S): `snapLoc id` is defined (`config.go:309`, fixed per member);
* the request-id row's global part (`reqIdRowG`), and its prefix good (`idPfxOk`: the member id's 16 low bits are
  not `0`, `Deployment.WellFormed`'s `idsLow`), for each generation's fresh key (`runAlloc`).
The member's directories are fixed functions of `cfg.DataDir` (`config.go:300-352`), read off the deployment, so
they need no row. -/
def memberRowsD (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat) : IProp GF :=
  iprop(nodeBootG (memberClD c d bl).γ.cl srvClusterN (memberClD c d bl).ps (memberClD c d bl).ctxs
      (memberIdD d i) (memberClD c d bl).bl ∗
    ⌜(∃ γd, (memberClD c d bl).γ.snapLoc (memberIdD d i) = some γd) ∧
      idPfxOk (idPfxOf (W16 (uint.Z (memberIdD d i))))⌝ ∗
    reqIdRowG (memberClD c d bl).fs (memberClD c d bl).gen (idPfxOf (W16 (uint.Z (memberIdD d i))))
      (xsOf d.ids c.idx (idPfxOf (W16 (uint.Z (memberIdD d i))))))

instance memberRowsD_persistent (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat) :
    Persistent (memberRowsD (GF := GF) c d bl i) := by
  unfold memberRowsD; infer_instance

/-- **The protocol state at a first start** (E1; I-R): raft's initial state of member `id` and the id's vacancy
(raft node.go:271 `StartNode` takes both; before it, nothing in raft runs), with the member's rows. -/
def protoFresh (cl : Cluster) (id : w64) (rows : IProp GF) : IProp GF :=
  iprop(raftState cl id RaftState.init ∗ nodeVacant cl id ∗ rows)

/-- **The generation's per-run parts** (`ImgR.Run`, realization constraint C2; I-N; `server.go:328`
`idutil.NewGenerator`, time-seeded: request ids unique per generation; `mvcc.New`'s fresh store log): a fresh request-id
key `(pfx, inc)` of the member's prefix at the cluster's maps (its empty entry, its wait token, its key fact at the
store log `slog`) and the store log's authority at the empty log. -/
def runPartsD [hG : HeapGS HasLC.hasLC GF] (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat) :
    IProp GF :=
  iprop(∃ (inc : Nat) (slog : GName),
    (idPfxOf (W16 (uint.Z (memberIdD d i))), inc) ↪[(memberClD c d bl).cnt]
      ((([] : List w64), (none : Option Loc)) : IdKeyEntry) ∗
    idWaitTokAt (memberClD c d bl).wn (idPfxOf (W16 (uint.Z (memberIdD d i))), inc) ∗
    idKeyFactAt (memberClD c d bl).fs (idPfxOf (W16 (uint.Z (memberIdD d i))), inc) slog ∗
    monoListAuthOwn slog 1 ([[], []] : mvcc.Log))

end rows

section parts
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- **The families `ImgR` takes from the other groups** (the integration point; the maps' `K` is fixed,
`skelK` of the member's cluster, `skel/Maps.lean`): the WAL's `RestW`,
`FW`, `PreW`; the data's `RestD`, `FD`, `PreD`; raft's handover `RH`, `ProtoX`; the code's `Code*`; `RecRel`; the
protocol state at an image `ProtoI`; the WAL's snapshot records' certificates `SD` (I-S). (`ImgR.bootOnly` replaces
`RecRel`, `ProtoX`, `SD` and the image cases.) -/
structure ImgR.Parts (GF : BundledGFunctors) where
  RestW : GooseLocalGS GF → WalAbs → IProp GF
  RestD : GooseLocalGS GF → WalAbs → DA → IProp GF
  ProtoI : GooseLocalGS GF → DiskImage → IProp GF
  ProtoX : GooseLocalGS GF → WalAbs → IProp GF
  RecRel : MemberDur → Skel.Model.MemberDur skelP → Prop
  RH : GooseLocalGS GF → GName → GName → IProp GF
  CodeW : GooseLocalGS GF → GName → GName → IProp GF
  CodeD : GooseLocalGS GF → GName → GName → IProp GF
  CodeR : GooseLocalGS GF → GName → MemberDur → IProp GF
  CodeWF : GooseLocalGS GF → GName → GName → Loc → IProp GF
  CodeDF : GooseLocalGS GF → GName → GName → Loc → IProp GF
  FW : GooseLocalGS GF → WalUI GF
  FD : GooseLocalGS GF → DataUI GF
  PreW : GooseLocalGS GF → GName → IProp GF
  PreD : GooseLocalGS GF → GName → IProp GF
  PreR : GooseLocalGS GF → GName → IProp GF
  U : GooseLocalGS GF → GName → IProp GF
  /-- The crash-aware built member's rows of a restart (`ImgR.BuiltR`; restart walk G3; I-R, I-W, I-B, I-S). -/
  BuiltR : GooseLocalGS GF → Loc → ReqNames → apply.AEnv GF → Loc → NetNames GF → w64 → lease.Mode → GName → IProp GF
  cfgOk : go_etcd_io.etcd.server.v3.config.ServerConfig → Prop
  dataNamesOk : GooseLocalGS GF → Cluster → Nat → (w64 → backend.Data → IProp GF) → GName → Prop
  /-- The certificates of the WAL's snapshot records (`ImgR.SD`; I-S, C10's ruling (B)). -/
  SD : GooseLocalGS GF → GName → GName → Nat → IProp GF
  /-- The crash's input to the running WAL's crash law, and the data directory's share it hands back (`ImgR.CrW`,
  `ImgR.CrD`; R1). -/
  CrW : GooseLocalGS GF → GooseLocalGS GF → (Fs.OsState → Fs.OsState → Prop) → Fs.Hist → IProp GF
  CrD : GooseLocalGS GF → GooseLocalGS GF → (Fs.OsState → Fs.OsState → Prop) → Fs.Hist → IProp GF
  /-- The issuer's share of the crash (`ImgR.CrI`; ruling (A)). -/
  CrI : GooseLocalGS GF → GooseLocalGS GF → IProp GF
  /-- The WAL's commit lower bounds and the at-rest WAL's boot pin (`ImgR.WLb`, `ImgR.WB`; I-W, G5). -/
  WLb : GooseLocalGS GF → GName → Nat → IProp GF
  WB : GooseLocalGS GF → GName → Robust.WalAbs → IProp GF
  /-- The right to set `WLb`'s slot (`ImgR.PinT`; I-W, D25). -/
  PinT : GooseLocalGS GF → GName → IProp GF
  /-- The generation's handed non-empty log through the slot (`ImgR.HN`; I-W, WAL lead 73). -/
  HN : GooseLocalGS GF → GName → IProp GF

/-- **The realization from the parts, with the facade's own families** for member `i` (F1: `cl`, `id`; F2:
`rows`; E1: `ProtoP` at `.fresh`; F4: `WH`). -/
def ImgR.ofParts (Q : ImgR.Parts GF) (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat) :
    ImgR GF where
  K := skelK (memberClD c d bl).γ.cl
  cl := (memberClD c d bl).γ.cl
  id := memberIdD d i
  RestW := Q.RestW
  RestD := Q.RestD
  ProtoP := fun L ds => match ds with
    | .fresh => protoFresh (memberClD c d bl).γ.cl (memberIdD d i) (memberRowsD c d bl i)
    | .image x => Q.ProtoI L x
  ProtoX := Q.ProtoX
  RecRel := Q.RecRel
  WH := fun L γw => (Q.FW L).walHandedU γw
  RH := Q.RH
  CodeW := Q.CodeW
  CodeD := Q.CodeD
  CodeR := Q.CodeR
  CodeWF := Q.CodeWF
  CodeDF := Q.CodeDF
  FW := Q.FW
  FD := Q.FD
  PreW := Q.PreW
  PreD := Q.PreD
  PreR := Q.PreR
  U := Q.U
  BuiltR := Q.BuiltR
  cfgOk := Q.cfgOk
  dataNamesOk := Q.dataNamesOk
  SD := Q.SD
  CrW := Q.CrW
  CrD := Q.CrD
  CrI := Q.CrI
  WLb := Q.WLb
  WB := Q.WB
  PinT := Q.PinT
  -- (I-S; ledger "T3 restart consumer") the WAL's non-return witness: none until WAL lead 41's (`wal-nonret`) lands
  NR := fun _ _ => iprop(False)
  HN := Q.HN
  Run := fun L => runPartsD (hG := ⟨G, L⟩) c d bl i
  rows := fun _ => memberRowsD c d bl i

end parts

/-! ## The facade's rows of `FreshSpecs` and `BootRest` -/

section laws

variable [ExtSemantics clockExt] [ClockSemOk]  -- the clock's semantics (lease-timing S3)
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]
  (Q : ImgR.Parts etcdDistGF) (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)

/-- `FreshSpecs.rowsP` (F2). -/
theorem facade_rowsP : ∀ L, Persistent ((ImgR.bootOnly (ImgR.ofParts Q c d bl i)).rows L) := by
  intro L
  show Persistent (memberRowsD c d bl i)
  infer_instance

/-- `FreshSpecs.relFresh` (B11 at the boot-only realization). -/
theorem facade_relFresh :
    ∀ m, (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).RecRel .fresh m ↔ m = .fresh :=
  bootOnly_relFresh _

/-- `FreshSpecs.clEq` (F1). -/
theorem facade_clEq : (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).cl = (memberClD c d bl).γ.cl := rfl

/-- `FreshSpecs.idEq` (F1). -/
theorem facade_idEq : (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).id = memberIdD d i := rfl

/-- `FreshSpecs.whEq` (F4). -/
theorem facade_whEq : ∀ L γw, ((ImgR.bootOnly (ImgR.ofParts Q c d bl i)).FW L).walHandedU γw =
    (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).WH L γw := fun _ _ => rfl

/-- `FreshSpecs.protoOut` (E2; I-R): the protocol state at `.fresh` opens into raft's initial state, the vacancy,
a fresh storage registry (allocated here: `NewServer`'s per-run names) and the rows. -/
theorem facade_protoOut : ∀ (L : GooseLocalGS etcdDistGF) (E : CoPset),
    letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩;
    (⊢ (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).ProtoP L .fresh ={E}=∗
      raftState (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).cl (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).id
        RaftState.init ∗
      nodeVacant (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).cl (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).id ∗
      (∃ γr : GName, ghostMapAuth γr 1 (∅ : GMap Loc MemStorNamesRec)) ∗
      (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).rows L) := by
  intro L E
  letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩
  show ⊢ protoFresh (memberClD c d bl).γ.cl (memberIdD d i) (memberRowsD c d bl i) ={E}=∗
    raftState (memberClD c d bl).γ.cl (memberIdD d i) RaftState.init ∗
      nodeVacant (memberClD c d bl).γ.cl (memberIdD d i) ∗
      (∃ γr : GName, ghostMapAuth γr 1 (∅ : GMap Loc MemStorNamesRec)) ∗ memberRowsD c d bl i
  iintro Hp
  iunfold protoFresh at Hp
  icases Hp with ⟨Hrs, Hv, Hrows⟩
  imod (ghost_map_alloc_empty (GF := etcdDistGF) (K := Loc) (V := MemStorNamesRec)) with ⟨%γr, Hreg⟩
  imodintro
  iframe Hrs Hv Hrows
  iexists γr
  iexact Hreg

/-- `FreshSpecs.protoIn` (E2; I-R): the rows, raft's initial state and the vacancy make the protocol state at
`.fresh` (of any generation: none of it is the generation's). -/
theorem facade_protoIn : ∀ (L L' : GooseLocalGS etcdDistGF),
    letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩;
    (⊢ (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).rows L -∗
      raftState (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).cl (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).id
        RaftState.init -∗
      nodeVacant (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).cl (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).id ={⊤}=∗
      (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).ProtoP L' .fresh) := by
  intro L L'
  letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩
  show ⊢ memberRowsD c d bl i -∗ raftState (memberClD c d bl).γ.cl (memberIdD d i) RaftState.init -∗
    nodeVacant (memberClD c d bl).γ.cl (memberIdD d i) ={⊤}=∗
    protoFresh (memberClD c d bl).γ.cl (memberIdD d i) (memberRowsD c d bl i)
  iintro Hrows Hrs Hv
  imodintro
  iunfold protoFresh
  iframe Hrs Hv Hrows

/-- `BootRest.protoRest` (E4; I-R): the protocol state at `.fresh` crosses a crash at rest unchanged (raft's
initial state, the vacancy and the rows are global ghost state, not the generation's). -/
theorem facade_protoRest : ∀ (L0 L L' : GooseLocalGS etcdDistGF),
    letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, L⟩;
    ⊢ (ImgR.ofParts Q c d bl i).ProtoP L0 .fresh -∗ crashed (hC := L.goose_crashGS) ={⊤}=∗
      (ImgR.ofParts Q c d bl i).ProtoP L' .fresh := by
  intro L0 L L'
  letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, L⟩
  show ⊢ protoFresh (memberClD c d bl).γ.cl (memberIdD d i) (memberRowsD c d bl i) -∗
    crashed (hC := L.goose_crashGS) ={⊤}=∗
    protoFresh (memberClD c d bl).γ.cl (memberIdD d i) (memberRowsD c d bl i)
  iintro Hp -
  imodintro
  iexact Hp

theorem idClusterN_robustMask : (↑idClusterN : CoPset) ⊆ ⊤ \ ↑Robust.memberRobustN := by
  unfold idClusterN Robust.memberRobustN
  intro p hp
  rw [Iris.Std.LawfulSet.mem_diff]
  exact ⟨CoPset.mem_full, fun h' => ndot_ne_disjoint nroot
    (show "idutil_cluster" ≠ "etcdMemberRobust" by decide) p ⟨hp, h'⟩⟩

/-- `FreshSpecs.runAlloc` (C2; I-N; `server.go:328`): each generation's per-run parts, from the cluster's id claims
(`clusterFacts`' `idClusterInv`) and the rows' good prefix: a fresh store log (`mono_list_own_alloc`) and a fresh key of
the member's prefix above every key the cluster has (`idIncarnation_alloc`), its facts at the store log. -/
theorem facade_runAlloc : ∀ (L : GooseLocalGS etcdDistGF),
    letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩;
    (⊢ etcdstart.clusterFacts (memberClD c d bl).γ (memberClD c d bl).γk (memberClD c d bl).issued
        (memberClD c d bl).cnt (memberClD c d bl).wn (memberClD c d bl).fs (memberClD c d bl).gen -∗
      (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).rows L ={⊤ \ ↑Robust.memberRobustN}=∗
      (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).Run L) := by
  intro L
  letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩
  show ⊢ etcdstart.clusterFacts (memberClD c d bl).γ (memberClD c d bl).γk (memberClD c d bl).issued
        (memberClD c d bl).cnt (memberClD c d bl).wn (memberClD c d bl).fs (memberClD c d bl).gen -∗
      memberRowsD c d bl i ={⊤ \ ↑Robust.memberRobustN}=∗ runPartsD c d bl i
  iintro #Hcf #Hrows
  iunfold etcdstart.clusterFacts at Hcf
  icases Hcf with ⟨-, #Hidc, -⟩
  iunfold memberRowsD at Hrows
  icases Hrows with ⟨-, %hr, -⟩
  imod (mono_list_own_alloc (GF := etcdDistGF) ([[], []] : mvcc.Log)) with ⟨%slog, Hsl, -⟩
  imod (idIncarnation_alloc (GF := etcdDistGF) _ _ _ _ _ srvFloorFacts (idPfxOf (W16 (uint.Z (memberIdD d i)))) slog
      (⊤ \ ↑Robust.memberRobustN) idClusterN_robustMask hr.2) $$ Hidc with ⟨%inc, Hent, Hwt, Hkf⟩
  imodintro
  iunfold runPartsD
  iexists inc, slog
  iframe Hent Hwt Hkf Hsl

/-- (K3, the stores' groups: C1/D1 at a first start; F3's hand-off) **The machine's files at a first start, split**
(I-W, I-B, I-F; `etcdmain` start, `bootstrap.go:63-70`): the machine's file start resources (`fsStartResG` of a machine
with `ServerStart`'s files: the data directory and the WAL area empty) give the WAL at rest at `none` and the empty data
directory's part `RD0` (the input of the skeleton's `facade_restFirst.law`). Proved in a linking module
(`walAreas_upd` is a linking module's) from the WAL's and the data's representations. -/
abbrev facade_files.law (Q : ImgR.Parts etcdDistGF) (RD0 : GooseLocalGS etcdDistGF → IProp etcdDistGF) : Prop :=
  ∀ (L : GooseLocalGS etcdDistGF) (m : Member) (σ : state),
    L.goose_go_local_context = lctx → d.members[i]? = some m → ServerStart m σ →
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    (⊢ Net.fsStartResG L (extLocal Fs.fsExt σ.world) ={⊤}=∗ Q.RestW (atCtx L) .none ∗ RD0 L)

/-- The crash protocol carries the unrestricted workload pin in every generation.
With auth enabled the member share omits the pin, but the cluster's KV invariant
still stores it and requires the unrestricted workload. -/
private theorem facade_clusterFacts [π : NetProtoGS] (on : Bool) (hau : c.γk.au = on) :
    ⊢ clusterFactsOf (G := G) c on ={⊤}=∗ clusterFactsOf (G := G) c := by
  cases on with
  | false => iintro H; imodintro; iexact H
  | true =>
    iintro #Hcf
    iunfold clusterFactsOf at Hcf
    iunfold etcdstart.clusterFacts at Hcf
    icases Hcf with ⟨#Hsrl, #Hid, #H0, #Hpm, #Hrc, #Hkv, -, %Hla⟩
    ihave #Hi := Hkv
    iunfold kvInv at Hi
    icases Hi with ⟨#Hi, -⟩
    iinv Hi with >H Hclose
    icases H with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG⟩
    imod Hclose $$ [HL Hσ Hh HG] with -
    · inext; iexists L; iframe HL Hσ Hh Hw HG; ipureintro; exact Hok
    iunfold kvWork at Hw
    icases Hw with ⟨-, -, %wl, #Hpin, %Hwl⟩
    obtain rfl := Hwl.2 hau
    imodintro
    iunfold clusterFactsOf
    iunfold etcdstart.clusterFacts
    rw [kvWlIsM_false]
    iframe Hsrl Hid H0 Hpm Hrc Hkv Hpin
    ipureintro; exact Hla

/-- `FreshSpecs.first` (F3; I-R, I-W, I-B; `memberFirst_of_share_law_holds`'s shape, crash/MemberFirstShare.lean):
member `i`'s share of the start gives:
* the cluster's facts with the unrestricted pin;
* the address facts, and raft's boot fact out of the slice;
* the stores' first representation at rest (`hFiles`, then the data's `hRest`, the stores' groups);
* the empty committed log's bound (`skelClb_nil`, the maps' `Clb`);
* the protocol state at `.fresh`: raft's initial state, the vacancy and the rows.
The WAL at rest is unsaved (B7: `walOf none = none`). The slice's per-run exclusive names are dropped, as the
facade rows review decided ("DROP: allocate per run"): key 0's entry and wait token, the store's fresh names, the
`cok`/`rev`/`reg` maps. (WAL lead 81) With the member's torn flag's authority, clear (`memberShareD`'s last
conjunct), which the member's realization keeps in its at-rest WAL (`walRestWM`); `facade_first` drops it. -/
theorem facade_firstT [π : NetProtoGS] (Hd : d.WellFormed)
    (RD0 : GooseLocalGS etcdDistGF → IProp etcdDistGF) (hFiles : facade_files.law (Q := Q) (d := d) (i := i) RD0)
    (hRest : facade_restFirst.law (ImgR.bootOnly (ImgR.ofParts Q c d bl i)) c d bl i RD0) (lm : lease.Mode := .none) :
    ∀ (Addr : IProp etcdDistGF) (L : GooseLocalGS etcdDistGF) (m : Member) (σ : state),
      L.goose_go_local_context = lctx → d.members[i]? = some m → ServerStart m σ →
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      (⊢ memberShareD c lm d (distPs d) (distCtxs d) bl i Addr -∗
        Net.fsStartResG L (extLocal Fs.fsExt σ.world) ={⊤}=∗
        etcdstart.clusterFacts (memberClD c d bl).γ (memberClD c d bl).γk (memberClD c d bl).issued
          (memberClD c d bl).cnt (memberClD c d bl).wn (memberClD c d bl).fs (memberClD c d bl).gen ∗
        (memberNamesShare (c.ls (memberIdD d i)) (c.au (memberIdD d i)) ∗ spRight c.γk (memberIdD d i)) ∗
        memberDistFacts c d bl i Addr ∗ (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).RestW (atCtx L) .none ∗
        (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).RestD (atCtx L) .none DA.fresh ∗
        (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).K.Clb [] ∗
        (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).ProtoP (atCtx L) .fresh ∗
        monoNatAuthOwn (c.tornF (memberIdD d i)) 1 0) := by
  intro Addr L m σ hL hm Hσ
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  show ⊢ memberShareD c lm d (distPs d) (distCtxs d) bl i Addr -∗
      Net.fsStartResG L (extLocal Fs.fsExt σ.world) ={⊤}=∗
      etcdstart.clusterFacts (memberClD c d bl).γ (memberClD c d bl).γk (memberClD c d bl).issued
        (memberClD c d bl).cnt (memberClD c d bl).wn (memberClD c d bl).fs (memberClD c d bl).gen ∗
      (memberNamesShare (c.ls (memberIdD d i)) (c.au (memberIdD d i)) ∗ spRight c.γk (memberIdD d i)) ∗
        memberDistFacts c d bl i Addr ∗ iprop(⌜Perennial.EtcdGrove.Skel.Model.hist
          ((skelK (GF := etcdDistGF) (memberClD c d bl).γ.cl).αw .none) = []⌝ ∗
        Q.RestW (atCtx L) .none) ∗
      Q.RestD (atCtx L) .none DA.fresh ∗ (skelK (GF := etcdDistGF) (memberClD c d bl).γ.cl).Clb [] ∗
      protoFresh (memberClD c d bl).γ.cl (memberIdD d i) (memberRowsD c d bl i) ∗
      monoNatAuthOwn (c.tornF (memberIdD d i)) 1 0
  unfold memberShareD memberDistFacts memberSliceOf
  iintro Hshare Hfs
  icases Hshare with ⟨%cret, %Hok, #Hcf, #Hpeers, Hslice, Haddr, Hnames, Hfr, Hfa⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hau, -⟩ := Hok.1
  imod (facade_clusterFacts c d.cfg.auth hau) $$ Hcf with #Hcf
  -- Keep the registration right beside the client names across restarts.
  icases Hslice with ⟨Hslice, Hsp⟩
  iunfold etcdstart.memberSlice at Hslice
  icases Hslice with ⟨⟨-, #Hkf, ⟨#Hnbg, Hrs, Hv⟩, Hsd⟩, -, -, Ht⟩
  icases Hsd with ⟨%γd, %hsl, Hsa⟩
  ihave Hsd : (∃ γsd : GName, ⌜c.γ.snapLoc (memberIdD d i) = some γsd⌝ ∗
      ghostMapAuth γsd 1 (∅ : GMap w64 Unit)) $$ [Hsa]
  · iexists γd; iframe Hsa; ipureintro; exact hsl
  iunfold idPfxTok at Ht
  icases Ht with ⟨%γip, #Hgp, Hga⟩
  ihave Ht : idPfxTok (GF := etcdDistGF) c.gen (idPfxOf (W16 (uint.Z (memberIdD d i)))) $$ [Hga]
  · iunfold idPfxTok; iexists γip; iframe Hgp Hga
  imod hFiles L m σ hL hm Hσ $$ Hfs with ⟨Hw, H0⟩
  have hR := hRest L
  simp only [memberClD, memberClOf, ImgR.bootOnly, ImgR.ofParts] at hR
  imod hR $$ H0 Ht Hsd Hfr with HdR
  -- the member's prefix is good (`Deployment.WellFormed`'s `idsLow`)
  have hpok : idPfxOk (idPfxOf (W16 (uint.Z (memberIdD d i)))) := by
    have hidmem : d.ids.getD i (W64 0) ∈ d.ids := by
      rw [ids_getD d i m hm]; exact List.mem_of_getElem? (ids_getElem? d i m hm)
    obtain ⟨-, hok, -⟩ := idPfxsOf_ok d.ids Hd.idsLow.1 Hd.idsLow.2
    exact hok _ (by unfold idPfxsOf; exact List.mem_map_of_mem hidmem)
  ihave #HC := skelClb_nil (GF := etcdDistGF) (memberClD c d bl).γ.cl
  imodintro
  simp only [memberClD, memberClOf, memberIdD]
  iframe Hnames Hsp Hcf Hpeers Haddr Hnbg Hw HdR HC Hfa
  isplitr
  · ipureintro; rfl
  iunfold protoFresh
  iframe Hrs Hv
  iunfold memberRowsD
  simp only [memberClD, memberClOf, memberIdD]
  isplitl
  · iexact Hnbg
  isplitl
  · ipureintro; exact ⟨⟨γd, hsl⟩, hpok⟩
  iunfold reqIdRowG
  iframe Hkf
  iexists γip
  iexact Hgp

/-- `FreshSpecs.first` at the boot-only realization: `facade_firstT` without the member's clear torn flag. -/
theorem facade_first [π : NetProtoGS] (Hd : d.WellFormed) (Hauth : d.cfg.auth = false)
    (RD0 : GooseLocalGS etcdDistGF → IProp etcdDistGF) (hFiles : facade_files.law (Q := Q) (d := d) (i := i) RD0)
    (hRest : facade_restFirst.law (ImgR.bootOnly (ImgR.ofParts Q c d bl i)) c d bl i RD0) :
    ∀ (Addr : IProp etcdDistGF) (L : GooseLocalGS etcdDistGF) (m : Member) (σ : state),
      L.goose_go_local_context = lctx → d.members[i]? = some m → ServerStart m σ →
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      (⊢ memberShareD c .none d (distPs d) (distCtxs d) bl i Addr -∗
        Net.fsStartResG L (extLocal Fs.fsExt σ.world) ={⊤}=∗
        etcdstart.clusterFacts (memberClD c d bl).γ (memberClD c d bl).γk (memberClD c d bl).issued
          (memberClD c d bl).cnt (memberClD c d bl).wn (memberClD c d bl).fs (memberClD c d bl).gen ∗
        (memberNamesShare (c.ls (memberIdD d i)) (c.au (memberIdD d i)) ∗ spRight c.γk (memberIdD d i)) ∗
        memberDistFacts c d bl i Addr ∗ (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).RestW (atCtx L) .none ∗
        (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).RestD (atCtx L) .none DA.fresh ∗
        (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).K.Clb [] ∗
        (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).ProtoP (atCtx L) .fresh) := by
  intro Addr L m σ hL hm Hσ
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro Hs Hf
  imod facade_firstT Q c d bl i Hd RD0 hFiles hRest .none Addr L m σ hL hm Hσ $$ Hs Hf with ⟨H1, Hn, H2, H3, H4, H5, H6, -⟩
  imodintro
  iframe H1 Hn H2 H3 H4 H5 H6

/-- **The fresh path's hypotheses, assembled** (`FreshSpecs` at the boot-only realization over
`ImgR.ofParts Q c d bl i`; the integration point). Discharged here: `rowsP`, `relFresh`, `clEq`, `idEq`, `whEq`,
`protoOut` and `protoIn` (E2), `first` (F3, `facade_first`) and `runAlloc` (C2, `facade_runAlloc`). The rest are hypotheses, each owed by a group:
* the maps' laws (A1-A3): `hIfFirst`, `hIfCrashU`, `hIfCrashR`;
* the WAL and data groups (C1, C6, C7, C13, D1, D6, D7, F3's hand-off): `hFiles` (the split, a linking module),
  `hRest` (the data's), `hAlloc`, `hPreT`, `hCrashU`, `hCrashR`;
* raft's and the stores' together (E9 with C6/D6, `crashRS`, being composed): `hPreRT`, `hCrashRS`;
* the class (theorem A's, auth off; the premise of the retired boot-only `ImgOpenLaws` after the F3 fix): `Hauth`. -/
theorem facade_freshSpecs [π : NetProtoGS] (Hd : d.WellFormed) (Hauth : d.cfg.auth = false)
    (RD0 : GooseLocalGS etcdDistGF → IProp etcdDistGF) (hFiles : facade_files.law (Q := Q) (d := d) (i := i) RD0)
    (hRest : facade_restFirst.law (ImgR.bootOnly (ImgR.ofParts Q c d bl i)) c d bl i RD0)
    (hIfFirst : (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).K.armU [] .none DA.fresh)
    (hAlloc : ∀ (L : GooseLocalGS etcdDistGF) (w : WalAbs) (dd : DA) (E : CoPset), (↑Fs.osShN : CoPset) ⊆ E →
      letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩;
      (⊢ (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).RestW L w -∗ (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).RestD L w dd ={E}=∗
        ∃ γw γd : GName, walAbsU γw (1 : Qp).half w ∗ ((ImgR.bootOnly (ImgR.ofParts Q c d bl i)).FW L).walProbeU γw ∗ ((ImgR.bootOnly (ImgR.ofParts Q c d bl i)).FW L).walInvU γw ∗
          dataAbsU γd (1 : Qp).half dd ∗ ((ImgR.bootOnly (ImgR.ofParts Q c d bl i)).FD L).isDataStoreU γd ∗ ((ImgR.bootOnly (ImgR.ofParts Q c d bl i)).FD L).dataInvU γd ∗
          (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).PreW L γw ∗ (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).PreD L γd ∗
          (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).U L γw ∗ ((ImgR.bootOnly (ImgR.ofParts Q c d bl i)).FD L).preFinU γd))
    (hPreT : ∀ L γw γd, Timeless ((ImgR.bootOnly (ImgR.ofParts Q c d bl i)).PreW L γw) ∧ Timeless ((ImgR.bootOnly (ImgR.ofParts Q c d bl i)).PreD L γd))
    (hCrashU : ∀ (L L' : GooseLocalGS etcdDistGF) (V' : Fs.Hist) (γw γd : GName) (q : Qp) (w : WalAbs) (dd : DA),
      L.goose_go_local_context = lctx → L'.goose_go_local_context = lctx →
      letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩;
      (⊢ ((ImgR.bootOnly (ImgR.ofParts Q c d bl i)).FW L).walInvU γw -∗ ((ImgR.bootOnly (ImgR.ofParts Q c d bl i)).FD L).dataInvU γd -∗ (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).PreW L γw -∗ (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).PreD L γd -∗
        (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).U L γw -∗ ((ImgR.bootOnly (ImgR.ofParts Q c d bl i)).FD L).preFinU γd -∗ walAbsU γw (1 : Qp).half w -∗ dataAbsU γd q dd -∗ £ 4 -∗
        crashed (hC := L.goose_crashGS) -∗
        Fs.crashRest etcdCQ (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' -∗
        idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := L')) -∗
        Fs.osInv (L := L') ={⊤}=∗
        ∃ (w' : WalAbs) (d' : DA), ⌜Perennial.EtcdGrove.Robust.walAbsCrash w w' ∧ dataCrashPU (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).K dd d'⌝ ∗
          (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).RestW L' w' ∗ (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).RestD L' w' d'))
    (hCrashR : ∀ (L L' : GooseLocalGS etcdDistGF) (V' : Fs.Hist) (γw γd : GName) (q : Qp) (dd : DA),
      L.goose_go_local_context = lctx → L'.goose_go_local_context = lctx →
      letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩;
      (⊢ ((ImgR.bootOnly (ImgR.ofParts Q c d bl i)).FW L).walInvU γw -∗ ((ImgR.bootOnly (ImgR.ofParts Q c d bl i)).FD L).dataInvU γd -∗ (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).PreW L γw -∗ (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).PreD L γd -∗ (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).WH L γw -∗ (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).U L γw -∗
        dataAbsU γd q dd -∗ £ 4 -∗
        crashed (hC := L.goose_crashGS) -∗
        Fs.crashRest etcdCQ (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' -∗
        idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := L')) -∗
        Fs.osInv (L := L') ={⊤}=∗
        ∃ (md : Perennial.EtcdGrove.Robust.WalMeta) (d' : DA), ⌜dataCrashP (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).K dd d'⌝ ∗
          (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).RestW L' (.made md [] 0) ∗ (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).RestD L' (.made md [] 0) d'))
    (hIfCrashU : IF_crashU.law (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).K) (hIfCrashR : IF_crashR.law (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).K)
    (hPreRT : ∀ L γs, Timeless ((ImgR.bootOnly (ImgR.ofParts Q c d bl i)).PreR L γs))
    (hCrashRS : ∀ (L L' : GooseLocalGS etcdDistGF) (V' : Fs.Hist) (γw γd γs : GName) (q : Qp) (dd : DA),
      L.goose_go_local_context = lctx → L'.goose_go_local_context = lctx →
      letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩;
      (⊢ ((ImgR.bootOnly (ImgR.ofParts Q c d bl i)).FW L).walInvU γw -∗ ((ImgR.bootOnly (ImgR.ofParts Q c d bl i)).FD L).dataInvU γd -∗ (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).PreW L γw -∗ (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).PreD L γd -∗ (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).WH L γw -∗
        dataAbsU γd q dd -∗ (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).RH L γw γs -∗ (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).PreR L γs -∗ token (GF := etcdDistGF) γs -∗ isCluster (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).cl srvClusterN -∗ £ 4 -∗
        crashed (hC := L.goose_crashGS) -∗
        Fs.crashRest etcdCQ (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' -∗
        idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := L')) -∗
        Fs.osInv (L := L') ={⊤}=∗
        ∃ (md : Perennial.EtcdGrove.Robust.WalMeta) (d' : DA), ⌜dataCrashP (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).K dd d'⌝ ∗
          (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).RestW L' (.made md [] 0) ∗ (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).RestD L' (.made md [] 0) d' ∗
          raftState (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).cl (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).id RaftState.init ∗ nodeVacant (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).cl (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).id)) :
    FreshSpecs (ImgR.bootOnly (ImgR.ofParts Q c d bl i)) c d bl i where
  rowsP := facade_rowsP Q c d bl i
  relFresh := facade_relFresh Q c d bl i
  nrBlank := fun _ _ => by show _ ∗ iprop(False) ⊢ _; iintro ⟨-, %hF⟩; exact hF.elim
  clEq := facade_clEq Q c d bl i
  idEq := facade_idEq Q c d bl i
  whEq := facade_whEq Q c d bl i
  first := facade_first Q c d bl i Hd Hauth RD0 hFiles hRest
  ifFirst := hIfFirst
  protoOut := facade_protoOut Q c d bl i
  protoIn := facade_protoIn Q c d bl i
  alloc := fun L w dd E hE _ _ => by
    letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩
    iintro _ Hw Hd
    iapply hAlloc L w dd E hE $$ Hw Hd
  preT := hPreT
  crashU := fun L L' V' γw γd q w dd hL hL' C hU => by
    letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩
    iintro #HC H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13
    imod hCrashU L L' V' γw γd q w dd hL hL' $$ H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 with ⟨%w', %d', %hc, Hw, Hd⟩
    imodintro
    iexists w', d', C
    iframe HC Hw Hd
    ipureintro; exact hIfCrashU C w w' dd d' hU hc.1 hc.2
  crashR := fun L L' V' γw γd q dd C A hL hL' hM => by
    letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩
    iintro #HC H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
    imod hCrashR L L' V' γw γd q dd hL hL' $$ H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 with ⟨%md, %d', %hp, Hw, Hd⟩
    imodintro
    iexists md, d', C
    iframe HC Hw Hd
    ipureintro; exact hIfCrashR C A dd d' md hM hp
  ifCrashU := hIfCrashU
  ifCrashR := hIfCrashR
  preRT := hPreRT
  crashRS := fun L L' V' γw γd γs q dd C A hL hL' hM => by
    letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩
    iintro #HC H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15
    imod hCrashRS L L' V' γw γd γs q dd hL hL' $$ H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15
      with ⟨%md, %d', %hp, Hw, Hd, Hrs, Hvac⟩
    imodintro
    iexists md, d', C
    iframe HC Hw Hd Hrs Hvac
    ipureintro; exact hIfCrashR C A dd d' md hM hp
  runAlloc := facade_runAlloc Q c d bl i

/-- **The boot-only hypotheses, assembled** (`ImgR.BootHyps` over `ImgR.ofParts Q c d bl i`): the fresh path's
(`facade_freshSpecs`'s output, `hfr`), the at-rest crash (`BootRest`: `restTransfer` from the WAL and data groups,
C8/D8; `protoRest` discharged here, E4) and law (4) (`newServer`, G1/G2). -/
theorem facade_bootHyps [π : NetProtoGS]
    (hRT : ∀ (L0 L L' : GooseLocalGS etcdDistGF) (Qc : Fs.OsState → Fs.OsState → Prop) (V' : Fs.Hist) w dd,
      L0 = atCtx L → L'.goose_go_local_context = lctx → (∀ st st', Qc st st' → WalFs.W1 walCodec st st') →
      Perennial.EtcdGrove.Skel.Model.hist ((ImgR.ofParts Q c d bl i).K.αw w) = [] →
      letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, L⟩;
      ⊢ (ImgR.ofParts Q c d bl i).RestW L0 w -∗ (ImgR.ofParts Q c d bl i).RestD L0 w dd -∗
        crashed (hC := L.goose_crashGS) -∗ Fs.crashRest Qc (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' -∗
        idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := L')) -∗ Fs.osInv (L := L') ={⊤}=∗
        (ImgR.ofParts Q c d bl i).RestW L' w ∗ (ImgR.ofParts Q c d bl i).RestD L' w dd)
    (hfr : FreshSpecs (ImgR.bootOnly (ImgR.ofParts Q c d bl i)) c d bl i)
    (hNS : Robust.MemberDiskI.newServer0.law (ImgR.IB (ImgR.bootOnly (ImgR.ofParts Q c d bl i))) c d bl i) :
    ImgR.BootHyps (ImgR.ofParts Q c d bl i) c d bl i where
  rest := { restTransfer := hRT, protoRest := facade_protoRest Q c d bl i }
  fr := hfr
  newServer0 := hNS

end laws

end Skel
end etcd_dist
end EtcdGrove
end Perennial

