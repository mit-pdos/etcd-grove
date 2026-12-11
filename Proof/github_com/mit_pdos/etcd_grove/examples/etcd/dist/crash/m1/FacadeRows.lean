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
* the request-id row's global part (`reqIdRowG`).
The member's directories are fixed functions of `cfg.DataDir` (`config.go:300-352`), read off the deployment, so
they need no row. -/
def memberRowsD (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat) : IProp GF :=
  iprop(nodeBootG (memberClD c d bl).γ.cl srvClusterN (memberClD c d bl).ps (memberClD c d bl).ctxs
      (memberIdD d i) (memberClD c d bl).bl ∗
    ⌜∃ γd, (memberClD c d bl).γ.snapLoc (memberIdD d i) = some γd⌝ ∗
    reqIdRowG (memberClD c d bl).fs (memberClD c d bl).gen (idPfxOf (W16 (uint.Z (memberIdD d i))))
      (xsOf d.ids c.idx (idPfxOf (W16 (uint.Z (memberIdD d i))))))

instance memberRowsD_persistent (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat) :
    Persistent (memberRowsD (GF := GF) c d bl i) := by
  unfold memberRowsD; infer_instance

/-- **The protocol state at a first start** (E1; I-R): raft's initial state of member `id` and the id's vacancy
(raft node.go:271 `StartNode` takes both; before it, nothing in raft runs), with the member's rows. -/
def protoFresh (cl : Cluster) (id : w64) (rows : IProp GF) : IProp GF :=
  iprop(raftState cl id RaftState.init ∗ nodeVacant cl id ∗ rows)

end rows

section parts
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- **The families `ImgR` takes from the other groups** (the integration point; the maps' `K` is fixed,
`skelK` of the member's cluster, `skel/Maps.lean`): the WAL's `RestW`,
`FW`, `PreW`; the data's `RestD`, `FD`, `PreD`; raft's handover `RH`, `ProtoX`; the code's `Code*`; `RecRel`; the
protocol state at an image `ProtoI`. (`ImgR.bootOnly` replaces `RecRel`, `ProtoX` and the image cases.) -/
structure ImgR.Parts (GF : BundledGFunctors) where
  RestW : GooseLocalGS GF → WalAbs → IProp GF
  RestD : GooseLocalGS GF → DA → IProp GF
  ProtoI : GooseLocalGS GF → DiskImage → IProp GF
  ProtoX : GooseLocalGS GF → WalAbs → IProp GF
  RecRel : MemberDur → Skel.Model.MemberDur skelP → Prop
  RH : GooseLocalGS GF → IProp GF
  CodeW : GooseLocalGS GF → GName → IProp GF
  CodeD : GooseLocalGS GF → GName → IProp GF
  CodeR : GooseLocalGS GF → MemberDur → IProp GF
  FW : GooseLocalGS GF → WalUI GF
  FD : GooseLocalGS GF → DataUI GF
  PreW : GooseLocalGS GF → GName → IProp GF
  PreD : GooseLocalGS GF → GName → IProp GF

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
  FW := Q.FW
  FD := Q.FD
  PreW := Q.PreW
  PreD := Q.PreD
  rows := fun _ => memberRowsD c d bl i

end parts

/-! ## The facade's rows of `FreshSpecs` and `BootRest` -/

section laws

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasReflect etcdNetExts_hasClock etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall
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

/-- (K3, the stores' groups: C1/D1 at a first start; F3's hand-off) **The stores' first representation at rest**
(I-W, I-B, I-F; `etcdmain` start, `bootstrap.go:63-70`): the machine's file start resources (`fsStartResG` of a
machine with `ServerStart`'s files: the data directory and the WAL area empty), the member's snapshot directory's
map (`snapLoc`, I-S) and its request-id prefix's fresh names (`idPfxTok`, which the data store's at-rest
representation turns into `idPfxInv` at the generation: the lead's R1) give the WAL at rest at `none` and the data
directory at rest at `DA.fresh`. -/
abbrev facade_restFirst.law (Q : ImgR.Parts etcdDistGF) (c : ClusterNames) (d : Deployment) (bl : List LogEntry)
    (i : Nat) : Prop :=
  ∀ (L : GooseLocalGS etcdDistGF) (m : Member) (σ : state),
    L.goose_go_local_context = lctx → d.members[i]? = some m → ServerStart m σ →
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    (⊢ Net.fsStartResG L (extLocal Fs.fsExt σ.world) -∗
      (∃ γd : GName, ⌜c.γ.snapLoc (memberIdD d i) = some γd⌝ ∗ ghostMapAuth γd 1 (∅ : GMap w64 Unit)) -∗
      idPfxTok c.gen (idPfxOf (W16 (uint.Z (memberIdD d i)))) ={⊤}=∗
      Q.RestW (atCtx L) .none ∗ Q.RestD (atCtx L) DA.fresh)

/-- `FreshSpecs.first` (F3; I-R, I-W, I-B; `memberFirst_of_share_law_holds`'s shape, crash/MemberFirstShare.lean):
member `i`'s share of the start gives:
* the cluster's facts (auth off: `Hauth`);
* the address facts, and raft's boot fact out of the slice;
* the stores' first representation at rest (`hRest`, the stores' groups);
* the empty committed log's bound (`skelClb_nil`, the maps' `Clb`);
* the protocol state at `.fresh`: raft's initial state, the vacancy and the rows.
The WAL at rest is unsaved (B7: `walOf none = none`). The slice's per-run exclusive names are dropped, as the
facade rows review decided ("DROP: allocate per run"): key 0's entry and wait token, the store's fresh names, the
`cok`/`rev`/`reg` maps. -/
theorem facade_first [π : NetProtoGS] (Hauth : d.cfg.auth = false) (hRest : facade_restFirst.law Q c d bl i) :
    ∀ (L : GooseLocalGS etcdDistGF) (m : Member) (σ : state),
      L.goose_go_local_context = lctx → d.members[i]? = some m → ServerStart m σ →
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      (⊢ memberShareD c .none d (distPs d) (distCtxs d) bl i -∗
        Net.fsStartResG L (extLocal Fs.fsExt σ.world) ={⊤}=∗
        etcdstart.clusterFacts (memberClD c d bl).γ (memberClD c d bl).γk (memberClD c d bl).issued
          (memberClD c d bl).cnt (memberClD c d bl).wn (memberClD c d bl).fs (memberClD c d bl).gen ∗
        memberDistFacts c d bl i ∗ (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).RestW (atCtx L) .none ∗
        (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).RestD (atCtx L) DA.fresh ∗
        (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).K.Clb [] ∗
        (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).ProtoP (atCtx L) .fresh) := by
  intro L m σ hL hm Hσ
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  show ⊢ memberShareD c .none d (distPs d) (distCtxs d) bl i -∗
      Net.fsStartResG L (extLocal Fs.fsExt σ.world) ={⊤}=∗
      etcdstart.clusterFacts (memberClD c d bl).γ (memberClD c d bl).γk (memberClD c d bl).issued
        (memberClD c d bl).cnt (memberClD c d bl).wn (memberClD c d bl).fs (memberClD c d bl).gen ∗
      memberDistFacts c d bl i ∗ iprop(⌜Perennial.EtcdGrove.Skel.Model.hist
          ((skelK (GF := etcdDistGF) (memberClD c d bl).γ.cl).αw .none) = []⌝ ∗
        Q.RestW (atCtx L) .none) ∗
      Q.RestD (atCtx L) DA.fresh ∗ (skelK (GF := etcdDistGF) (memberClD c d bl).γ.cl).Clb [] ∗
      protoFresh (memberClD c d bl).γ.cl (memberIdD d i) (memberRowsD c d bl i)
  unfold memberShareD memberDistFacts memberSliceOf
  rw [Hauth]
  iintro Hshare Hfs
  icases Hshare with ⟨%cret, %-, #Hcf, #Hpeers, Hslice, #Haddr, -⟩
  iunfold etcdstart.memberSlice at Hslice
  icases Hslice with ⟨⟨-, #Hkf, ⟨#Hnbg, Hrs, Hv⟩, Hsd⟩, -, -, Ht⟩
  icases Hsd with ⟨%γd, %hsl, Hsa⟩
  ihave Hsd : (∃ γd : GName, ⌜c.γ.snapLoc (memberIdD d i) = some γd⌝ ∗
      ghostMapAuth γd 1 (∅ : GMap w64 Unit)) $$ [Hsa]
  · iexists γd; iframe Hsa; ipureintro; exact hsl
  iunfold idPfxTok at Ht
  icases Ht with ⟨%γip, #Hgp, Hga⟩
  ihave Ht : idPfxTok (GF := etcdDistGF) c.gen (idPfxOf (W16 (uint.Z (memberIdD d i)))) $$ [Hga]
  · iunfold idPfxTok; iexists γip; iframe Hgp Hga
  imod hRest L m σ hL hm Hσ $$ Hfs Hsd Ht with ⟨Hw, Hd⟩
  ihave #HC := skelClb_nil (GF := etcdDistGF) (memberClD c d bl).γ.cl
  imodintro
  simp only [memberClD, memberClOf, memberIdD]
  iframe Hcf Hpeers Haddr Hnbg Hw Hd HC
  isplitr
  · ipureintro; rfl
  iunfold protoFresh
  iframe Hrs Hv
  iunfold memberRowsD
  simp only [memberClD, memberClOf, memberIdD]
  isplitl
  · iexact Hnbg
  isplitl
  · ipureintro; exact ⟨γd, hsl⟩
  iunfold reqIdRowG
  iframe Hkf
  iexists γip
  iexact Hgp

/-- **The fresh path's hypotheses, assembled** (`FreshSpecs` at the boot-only realization over
`ImgR.ofParts Q c d bl i`; the integration point). Discharged here: `rowsP`, `relFresh`, `clEq`, `idEq`, `whEq`,
`protoOut` and `protoIn` (E2), and `first` (F3, `facade_first`). The rest are hypotheses, each owed by a group:
* the maps' laws (A1-A3): `hIfFirst`, `hIfCrashU`, `hIfCrashR`;
* the WAL and data groups (C1, C6, C7, C13, D1, D6, D7, F3's hand-off): `hRest`, `hAlloc`, `hPreT`, `hCrashU`,
  `hCrashR`;
* the class (`ImgOpenLaws`' premise after the F3 fix): `Hauth`. -/
theorem facade_freshSpecs [π : NetProtoGS] (Hauth : d.cfg.auth = false)
    (hRest : facade_restFirst.law Q c d bl i)
    (hIfFirst : (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).K.armU [] .none DA.fresh)
    (hAlloc : ∀ (L : GooseLocalGS etcdDistGF) (w : WalAbs) (dd : DA) (E : CoPset),
      letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩;
      (⊢ (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).RestW L w -∗ (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).RestD L dd ={E}=∗
        ∃ γw γd : GName, walAbsU γw (1 : Qp).half w ∗ ((ImgR.bootOnly (ImgR.ofParts Q c d bl i)).FW L).isWalStoreU γw ∗ ((ImgR.bootOnly (ImgR.ofParts Q c d bl i)).FW L).walInvU γw ∗
          dataAbsU γd (1 : Qp).half dd ∗ ((ImgR.bootOnly (ImgR.ofParts Q c d bl i)).FD L).isDataStoreU γd ∗ ((ImgR.bootOnly (ImgR.ofParts Q c d bl i)).FD L).dataInvU γd ∗
          (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).PreW L γw ∗ (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).PreD L γd))
    (hPreT : ∀ L γw γd, Timeless ((ImgR.bootOnly (ImgR.ofParts Q c d bl i)).PreW L γw) ∧ Timeless ((ImgR.bootOnly (ImgR.ofParts Q c d bl i)).PreD L γd))
    (hCrashU : ∀ (L L' : GooseLocalGS etcdDistGF) (V' : Fs.Hist) (γw γd : GName) (q : Qp) (w : WalAbs) (dd : DA),
      L.goose_go_local_context = lctx → L'.goose_go_local_context = lctx →
      letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩;
      (⊢ ((ImgR.bootOnly (ImgR.ofParts Q c d bl i)).FW L).walInvU γw -∗ ((ImgR.bootOnly (ImgR.ofParts Q c d bl i)).FD L).dataInvU γd -∗ (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).PreW L γw -∗ (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).PreD L γd -∗
        walAbsU γw (1 : Qp).half w -∗ dataAbsU γd q dd -∗ £ 4 -∗
        crashed (hC := L.goose_crashGS) -∗
        Fs.crashRest etcdCQ (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' -∗
        idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := L')) -∗
        Fs.osInv (L := L') ={⊤}=∗
        ∃ (w' : WalAbs) (d' : DA), ⌜Perennial.EtcdGrove.Robust.walAbsCrash w w' ∧ dataCrashP (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).K dd d'⌝ ∗
          (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).RestW L' w' ∗ (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).RestD L' d'))
    (hCrashR : ∀ (L L' : GooseLocalGS etcdDistGF) (V' : Fs.Hist) (γw γd : GName) (q : Qp) (dd : DA),
      L.goose_go_local_context = lctx → L'.goose_go_local_context = lctx →
      letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩;
      (⊢ ((ImgR.bootOnly (ImgR.ofParts Q c d bl i)).FW L).walInvU γw -∗ ((ImgR.bootOnly (ImgR.ofParts Q c d bl i)).FD L).dataInvU γd -∗ (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).PreW L γw -∗ (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).PreD L γd -∗ (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).WH L γw -∗
        dataAbsU γd q dd -∗ £ 4 -∗
        crashed (hC := L.goose_crashGS) -∗
        Fs.crashRest etcdCQ (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' -∗
        idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := L')) -∗
        Fs.osInv (L := L') ={⊤}=∗
        ∃ (md : Perennial.EtcdGrove.Robust.WalMeta) (d' : DA), ⌜dataCrashP (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).K dd d'⌝ ∗
          (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).RestW L' (.made md [] 0) ∗ (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).RestD L' d'))
    (hIfCrashU : IF_crashU.law (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).K) (hIfCrashR : IF_crashR.law (ImgR.bootOnly (ImgR.ofParts Q c d bl i)).K) :
    FreshSpecs (ImgR.bootOnly (ImgR.ofParts Q c d bl i)) c d bl i where
  rowsP := facade_rowsP Q c d bl i
  relFresh := facade_relFresh Q c d bl i
  clEq := facade_clEq Q c d bl i
  idEq := facade_idEq Q c d bl i
  whEq := facade_whEq Q c d bl i
  first := facade_first Q c d bl i Hauth hRest
  ifFirst := hIfFirst
  protoOut := facade_protoOut Q c d bl i
  protoIn := facade_protoIn Q c d bl i
  alloc := hAlloc
  preT := hPreT
  crashU := hCrashU
  crashR := hCrashR
  ifCrashU := hIfCrashU
  ifCrashR := hIfCrashR

/-- **The boot-only hypotheses, assembled** (`ImgR.BootHyps` over `ImgR.ofParts Q c d bl i`): the fresh path's
(`facade_freshSpecs`'s output, `hfr`), the at-rest crash (`BootRest`: `restTransfer` from the WAL and data groups,
C8/D8; `protoRest` discharged here, E4) and law (4) (`newServer`, G1/G2). -/
theorem facade_bootHyps [π : NetProtoGS]
    (hRT : ∀ (L0 L L' : GooseLocalGS etcdDistGF) (Qc : Fs.OsState → Fs.OsState → Prop) (V' : Fs.Hist) w dd,
      Perennial.EtcdGrove.Skel.Model.hist ((ImgR.ofParts Q c d bl i).K.αw w) = [] →
      letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, L⟩;
      ⊢ (ImgR.ofParts Q c d bl i).RestW L0 w -∗ (ImgR.ofParts Q c d bl i).RestD L0 dd -∗
        Fs.crashRest Qc (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' -∗
        idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := L')) -∗ Fs.osInv (L := L') ={⊤}=∗
        (ImgR.ofParts Q c d bl i).RestW L' w ∗ (ImgR.ofParts Q c d bl i).RestD L' dd)
    (hfr : FreshSpecs (ImgR.bootOnly (ImgR.ofParts Q c d bl i)) c d bl i)
    (hNS : Robust.MemberDiskI.newServer.law (ImgR.I (ImgR.bootOnly (ImgR.ofParts Q c d bl i))) c d bl i) :
    ImgR.BootHyps (ImgR.ofParts Q c d bl i) c d bl i where
  rest := { restTransfer := hRT, protoRest := facade_protoRest Q c d bl i }
  fr := hfr
  newServer := hNS

end laws

end Skel
end etcd_dist
end EtcdGrove
end Perennial

