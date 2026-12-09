/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, M3 skeleton; branch `robust-scaffold-icomp/2026-12-09`, not for landing).** The member-disk
interface (`Facade.lean`, `NewServerFacade.lean`) realized over the components: `I_comp`, over the WAL store
(`robust/WalStore*.lean`, n4b), the data store (`robust/DataRep.lean`) and the member invariant (`MemberInv.lean`'s
`memberInvR`). Today's `I_slot` (`SlotRealize.lean`) is C3's evidence that the facade is realizable; `I_comp` is the
realization M3 moves theorem A' to. Statements only: its five laws are `sorry` (owners in `SCAFFOLD.md`, "I_comp").

* `disk γm L ds`, by the abstract state's case:
  - `.fresh`: the components at rest at a first-start state (`absOf … = .fresh`): the WAL's closed representation
    (`walRepC`, at the generation's WAL area), the data directory at rest for a fresh member (`dataIdle … false`) and its
    carry (`dataCarry … false`: the lifecycle's component half, the index floor, the images' data), the member's halves
    of the two lifecycles at a `phaseOk` phase (no pending birth at rest), and today's non-area rows of a first start
    (`compRestF`: `slotDiskF` less `wal.bootResLeftD0`, which the two components replace);
  - `.image w`: the components at rest at an image `absOf w.S … = .image w` (`walRepC`'s saved arm, `dataIdle … true`,
    `dataCarry … true`), the birth's persistent exports (`walSaved`, `dataBorn`), and today's non-area rows of an image
    (`compRestI`: `slotDiskI` less its file and snapshot-directory rows).
* `proto`: as `I_slot`'s (R1-slot (a)): raft's durable state at `init` / `w.S`, the vacancy, the snapshot map at
  `.fresh`, the registry at `γm` (`compProto`, a copy of `slotProto`: this module does not import the linking
  `SlotRealize`).
* `keep γm L`: the cluster's facts, the running generation's stores (`isDataStore`, `walStore` over `walRep`) with their
  crash tokens, the member invariant `memberInvR` (`compX`) with its crash token, and raft's arm crash token.
* `code γm L ds`: `slotCode`'s shape at the component handles: the two stores, and the data directory's custody over
  them (`CompP.dirC`: a new `SrvCustody` mode, M3/M4, a parameter until it exists), raft's log invariant, the request
  ids and the KV member, at request names agreeing with the cluster's.

Parameters (`CompP`): the client's data payload and certificates (`DataCl`), which WAL area is the member's at a
generation (`walA`), and the custody `dirC`. Provisional points are listed in `SCAFFOLD.md`, "I_comp".

Defs tier: definitions and `sorry`'d laws (no `wp_proof`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.NewServerFacade
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.MemberInv
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataRep
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalStoreCrash

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (MemberDur DiskImage WalAbs DataAbs WalFresh DbFresh CoupleCtx phaseOk absOf
  DataN DataCl DataG walRepC walRep walStore walStoreN walSaved dataFresh dataBorn dataBornCertsAt
  dataIdle dataCarry isDataStore)

/-! ## The components' names and the member's parameters -/

section params
variable [GooseExts] [GooseSemantics] [GooseInterp]

/-- **The components' names fixed for the member's life** (across generations): the data component's (`DataN`) and
the WAL's lifecycle (`walFresh`/`walSaved`). The stores' per-generation names (the WAL store's abstract state, the data
store's pins `DataG`, the crash tokens) are the boot's. -/
structure CompN where
  c : DataN
  γwf : GName

/-- **The member's parameters of the components**: the data component's client (its payload on the backend's data,
the received images' certificate, the removal fact, the consistent index, the lifecycle context), the WAL area of a
generation (which `WalA` is the member's at `L`: its directory and roots), and the data directory's custody over the
stores that `NewServer` takes (a new `SrvCustody` mode, M3/M4). -/
structure CompP (GF : BundledGFunctors) where
  cl : DataCl GF
  walA : GooseLocalGS GF → WalA GF → Prop
  dirC : GooseLocalGS GF → CompN → ReqNames → DirState → IProp GF

end params

section split
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **A first start's non-area rows** (`slotDiskF` less `wal.bootResLeftD0`, the areas' leftovers, which the two
components' rest replaces): the incarnation key's claims entry and key fact, the node's boot token, the wait token, the
store's fresh names, the certificate and revisions' maps, the prefix's token or invariant. -/
def compRestF (C : MemberCl) (id : w64) : IProp GF :=
  iprop(∃ (n : Nat) (x : GName) (γs : srvApi.KVSNames) (cok rev : GName), ⌜x = γs.slog⌝ ∗
    ((idPfxOf (W16 (uint.Z id)), n) ↪[C.cnt] ((([] : List w64), (none : Option Loc)) : IdKeyEntry) ∗
      idKeyFactAt C.fs (idPfxOf (W16 (uint.Z id)), n) x ∗
      nodeBootG C.γ.cl srvClusterN C.ps C.ctxs id C.bl) ∗
    idWaitTokAt C.wn (idPfxOf (W16 (uint.Z id)), n) ∗
    (srvApi.newServerStoreFreshA (GF := GF) γs ∗ ghostMapAuth cok 1 (∅ : GMap w64 mvcc.Log) ∗
      ghostMapAuth rev 1 (∅ : GMap w64 Unit)) ∗
    (idPfxTok C.gen (idPfxOf (W16 (uint.Z id))) ∨ idPfxInv C.gen (idPfxOf (W16 (uint.Z id)))))

/-- **An image's non-area rows** (`slotImgRest` less the files row `srvFilesCH` with `walDanglingValid`, and the
snapshot directory's rows `snapRowB2`/`snapDirKeep`/`snapDirPre` with the removal counter, which the two components'
rest replaces): the restart's facts, raft's log lower bound, the image's KV facts, the consistent index's pair, the
configuration's rows, the WAL's crash image against raft's durable state. Provisional (`SCAFFOLD.md`, "I_comp"):
`walDanglingValid` read the files row's history, so it moves to the WAL component's rest. -/
def compRestI (C : MemberCl) (id : w64) (γm : GName) (σ : StorContents) (D : backend.Data) (S : RaftState) :
    IProp GF :=
  iprop(∃ ρo : ReqNames, ⌜memberNmOk C.γk ρo⌝ ∗ etcdstart.memberRestartFacts { C.γ with reg := γm } ρo id ∗
    ∃ (i : w64) (A : List EntryModel) (m : Membership),
      ⌜ρo.rd.raft.raft = { C.γ with reg := γm } ∧ ρo.rd.kv.c0 = W64 0⌝ ∗ srvRLogLb ρo.rd.raft A ∗
      ⌜uint.Z i = uint.Z ρo.rd.raft.ai0 + A.length ∧
        (imageRestAt ρo.rd.kv C.γ.boot i (ρo.rd.raft.pre ++ A) D ∨
          (i = W64 0 ∧ D.lookup go!"alarm" = none ∧
            imageRestAt ρo.rd.kv C.γ.boot i (ρo.rd.raft.pre ++ A) (D.insert go!"alarm" ∅))) ∧
        imageStOk (kvModel ρo.rd.kv A) (crevOf ρo.rd.kv A)⌝ ∗
      (∃ u : Bool, mvcc.api.mvccImage D (kvModel ρo.rd.kv A) (crevOf ρo.rd.kv A) u) ∗
      (⌜i = W64 0⌝ ∨ srvCIPair C.γ.cl i (metaTermOf D)) ∗
      confAt C.γ.cl (uint.nat i) m ∗ confRowW C.γ.cl i D m ∗
      wal.crashImageR C.γ.cl S σ)

/-- **The protocol state** (`slotProto`'s, R1-slot (a)): at `.fresh` raft's initial durable state, the vacancy, the
snapshot map (empty) and the registry (empty, at `γm`); at `.image w` raft's durable state `w.S`, the vacancy and the
registry (the snapshot map at an image is in `snapDirKeep`'s invariant, inside the data component's rest). -/
def compProto (C : MemberCl) (id : w64) (γm : GName) : MemberDur → IProp GF
  | .fresh => iprop(raftState C.γ.cl id RaftState.init ∗ nodeVacant C.γ.cl id ∗
      (∃ γd : GName, ⌜C.γ.snapLoc id = some γd⌝ ∗ ghostMapAuth γd 1 (∅ : GMap w64 Unit)) ∗
      ghostMapAuth γm 1 (∅ : GMap Loc MemStorNamesRec))
  | .image w =>
      letI : MemStorReg GF := ⟨γm⟩
      iprop(raftState C.γ.cl id w.S ∗ nodeVacant C.γ.cl id ∗ ∃ M : GMap Loc MemStorNamesRec, memStorRegAuth M)

/-- **The components' exports to the member invariant** (`CompExports`, coupling revision §§3.1-3.2): the WAL's
lifecycle (`walFresh`, `walSaved`), the data's (`dataFresh`, `dataBorn`), the born state's data-side certificates
(`dataBornCertsAt` at some snapshot index: provisional, the WAL side is to supply the index the first `Save`'s records
name), and raft's initial durable state for a member not born. -/
def compX (C : MemberCl) (id : w64) (c : DataN) : CompExports GF where
  walFresh γ q k := Perennial.EtcdGrove.Robust.walFresh γ q k
  walSaved γ md := walSaved γ md
  dataFresh γ q b := dataFresh γ q b
  dataBorn γ := dataBorn γ
  bornCerts _ _ := iprop(∃ j : w64, dataBornCertsAt c.γd c.γix j)
  unborn := raftState C.γ.cl id RaftState.init

end split

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [package_sem_b : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- **The disk at a first-start state**: the components at rest with `absOf … = .fresh` (the WAL `none` or a WAL with
nothing saved: `absOf` is `.fresh` at every raft state then), the member's halves of the two lifecycles at a `phaseOk`
phase, not a pending birth (a crash resolves it, `walAbsCrash_pending`), and the first start's non-area rows. -/
def compDiskF (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64) (P : CompP GF)
    (L : GooseLocalGS GF) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  iprop(∃ (N : CompN) (a : WalA GF) (w : WalAbs) (d : DataAbs) (k : WalFresh) (b : DbFresh),
    ⌜N.c.dd = cfg.DataDir' ∧ P.walA L a ∧ absOf RaftState.init w d = .fresh ∧ w.fresh? = some k ∧
      (∀ md, k ≠ .pending md) ∧ phaseOk P.cl.C k b⌝ ∗
    walRepC a w ∗ Perennial.EtcdGrove.Robust.walFresh N.γwf (1 : Qp).half k ∗
      Perennial.EtcdGrove.Robust.walFresh N.γwf (1 : Qp).half k ∗
    dataIdle L N.c P.cl false d ∗ dataCarry L N.c P.cl false d ∗ dataFresh N.c.γf (1 : Qp).half b ∗
    compRestF C id)

/-- **The disk at an image `ws`**: the components at rest with `absOf ws.S … = .image ws` (the WAL's saved arm, the
data at rest for a born member), the birth's persistent exports, and the image's non-area rows at `ws`. -/
def compDiskI (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64) (P : CompP GF)
    (γm : GName) (L : GooseLocalGS GF) (ws : DiskImage) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  iprop(∃ (N : CompN) (a : WalA GF) (w : WalAbs) (d : DataAbs) (md : List w8),
    ⌜N.c.dd = cfg.DataDir' ∧ P.walA L a ∧ absOf ws.S w d = .image ws⌝ ∗
    walRepC a w ∗ dataIdle L N.c P.cl true d ∗ dataCarry L N.c P.cl true d ∗
    walSaved N.γwf md ∗ dataBorn N.c.γf ∗
    compRestI C id γm ws.σ ws.D ws.S)

/-- The disk, by the abstract state's case. -/
def compDisk (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64) (P : CompP GF)
    (γm : GName) (L : GooseLocalGS GF) : MemberDur → IProp GF
  | .fresh => compDiskF C cfg id P L
  | .image ws => compDiskI C cfg id P γm L ws

/-- **The keep**: the cluster's facts, and the running generation's stores with their crash tokens (the data store
`isDataStore` at the generation's pins `g`, the WAL store `walStore` over the open WAL `h`'s representation), the member
invariant with its crash token, and raft's arm crash token (a crash gives the vacancy back, `nodeCrash`).
Provisional: `keep` and `code` name the stores separately (both `∃`); M3 ties them (a pin at `γm`). -/
def compKeep (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64) (P : CompP GF)
    (γm : GName) (L : GooseLocalGS GF) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  iprop(memberCrash.memberClusterFacts C ∗
    ∃ (N : CompN) (g : DataG) (h : WalH GF) (γwa γt γtw γtm : GName) (x : CrashNames),
      ⌜N.c.dd = cfg.DataDir' ∧ P.walA L h.toWalA⌝ ∗
      isDataStore N.c P.cl g γt ∗ token (GF := GF) γt ∗
      walStore (L := atCtx L) walStoreN γwa (walRep h) (token (GF := GF) γtw) ∗ token (GF := GF) γtw ∗
      memberInvR (compX C id N.c) P.cl.C N.γwf N.c.γf γtm ∗ token (GF := GF) γtm ∗
      nodeCrashTok C.γ.cl id x)

/-- The directory state `NewServer` sees at an abstract state (`slotDirOf`'s). -/
def compDirOf (ctxs : List (List w8)) : MemberDur → DirState → Prop
  | .fresh, .fresh cs => cs = ctxs
  | .image _, .crashed _ => True
  | _, _ => False

/-- **The boot program's side** (`slotCode`'s shape at the component handles): the two stores, the data directory's
custody over them (`P.dirC`), raft's log invariant, the request ids and the KV member, at request names whose KV names
agree with the cluster's, raft's names the member's (at the registry `r`), auth off, the directory state's mode. -/
def compCode (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64) (P : CompP GF)
    (γm : GName) (L : GooseLocalGS GF) (ds : MemberDur) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩
  iprop(∃ (N : CompN) (g : DataG) (h : WalH GF) (γwa γt γtw r : GName) (dsd : DirState) (ρ : ReqNames)
      (E₀ : apply.AEnv GF),
    ⌜N.c.dd = cfg.DataDir' ∧ compDirOf C.ctxs ds dsd ∧ memberNmOk C.γk ρ ∧ srvModeOk dsd ρ.rd.kv ∧
      ρ.rd.raft = ⟨{ C.γ with reg := r }, [], W64 0⟩ ∧ ρ.rd.kv.au = false⌝ ∗
    isDataStore N.c P.cl g γt ∗ walStore (L := atCtx L) walStoreN γwa (walRep h) (token (GF := GF) γtw) ∗
    P.dirC L N ρ dsd ∗
    srvRaftLogInv ρ.rd.raft ∗ srvReqIds ρ E₀ id ∗ MemberDir.kvMember ρ E₀)

/-- **The components as a member-disk interface.** -/
abbrev I_comp (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64) (P : CompP GF) :
    MemberDiskI GF where
  disk γm L ds := compDisk C cfg id P γm L ds
  proto γm L ds := compProto (hG := ⟨G, atCtx L⟩) C id γm ds
  keep := compKeep C cfg id P
  code := compCode C cfg id P

end defs

/-! ## Its laws (`sorry`: owners in `SCAFFOLD.md`, "I_comp") -/

section laws

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasReflect etcdNetExts_hasClock etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] [go.BasicIntoValInj]
  [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]

/-- `I_comp` at member `i` of a deployment, at the start's names and bootstrap log. -/
abbrev I_compD (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat) (P : CompP etcdDistGF) :
    MemberDiskI etcdDistGF :=
  I_comp (memberClD c d boot) (memberCfgD d i) (memberIdD d i) P

/-- **(1) first** (`sorry`): the start's share and the machine's file start give the components at rest at
`.fresh` (no WAL, no data directory: `walRepC`'s `none`, `dataIdleFresh`'s `member`-less arm), the lifecycles
allocated at `(.none, .absent)`, the first start's non-area rows and `compProto .fresh`. -/
theorem I_comp_first (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat) (P : CompP etcdDistGF) :
    MemberDiskI.first.law (I_compD c d boot i P) c d boot i := by
  sorry

/-- (2) boot's `.fresh` arm (`sorry`): allocate the stores over the rest (the WAL store at `walRepC`'s fresh arms
opened, `isDataStore` at `first`), `memberInvR` at the not-born arm, raft's arm; the code's custody. -/
theorem I_comp_boot_fresh (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (P : CompP etcdDistGF) (L : GooseLocalGS etcdDistGF) (γm : GName) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    (⊢ isPkgInit (PROP := IProp etcdDistGF) pkg_id.google_golang_org.protobuf.proto -∗
      etcdstart.clusterFacts C.γ C.γk C.issued C.cnt C.wn C.fs C.gen -∗
      nodeBootG C.γ.cl srvClusterN C.ps C.ctxs id C.bl -∗
      (I_comp C cfg id P).disk γm L .fresh -∗ (I_comp C cfg id P).proto γm L .fresh -∗ £ 4 -∗
      notCrashed (hC := L.goose_crashGS) ={⊤ \ ↑memberRobustN}=∗
      notCrashed (hC := L.goose_crashGS) ∗ (I_comp C cfg id P).code γm L .fresh ∗ (I_comp C cfg id P).keep γm L) := by
  sorry

/-- (2) boot's `.image w` arm (`sorry`; proving-2, from `RestartLaws.lean`): the stores at the image, `memberInvR` at
the born arm, the restart's facts. -/
theorem I_comp_boot_image (C : MemberCl) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (id : w64)
    (P : CompP etcdDistGF) (w : DiskImage) (L : GooseLocalGS etcdDistGF) (γm : GName) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    (⊢ isPkgInit (PROP := IProp etcdDistGF) pkg_id.google_golang_org.protobuf.proto -∗
      etcdstart.clusterFacts C.γ C.γk C.issued C.cnt C.wn C.fs C.gen -∗
      nodeBootG C.γ.cl srvClusterN C.ps C.ctxs id C.bl -∗
      (I_comp C cfg id P).disk γm L (.image w) -∗ (I_comp C cfg id P).proto γm L (.image w) -∗ £ 4 -∗
      notCrashed (hC := L.goose_crashGS) ={⊤ \ ↑memberRobustN}=∗
      notCrashed (hC := L.goose_crashGS) ∗ (I_comp C cfg id P).code γm L (.image w) ∗
        (I_comp C cfg id P).keep γm L) := by
  sorry

/-- **(2) boot**, by the abstract state's case (the two arms above). -/
theorem I_comp_boot (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat) (P : CompP etcdDistGF) :
    MemberDiskI.boot.law (I_compD c d boot i P) (memberClD c d boot) (memberIdD d i) := by
  intro L γm ds
  cases ds with
  | fresh => exact I_comp_boot_fresh _ _ _ P L γm
  | image w => exact I_comp_boot_image _ _ _ P w L γm

/-- **(3) crash** (`sorry`): the stores' crash laws (`walRep_crash`, `dataBody_crash`) under the keep's tokens, the
member invariant's crash (its not-born arm's halves, or the birth's persistent exports), raft's (`nodeCrash`), at the
abstract state the components' outcomes give (`absOf`). -/
theorem I_comp_crash (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat) (P : CompP etcdDistGF) :
    MemberDiskI.crash.law (I_compD c d boot i P) etcdCQ := by
  sorry

/-- **(5) restCrash** (`sorry`): the components at rest cross a crash (`walRepC`, `dataIdle`'s rows; the one credit
strips the later). -/
theorem I_comp_restCrash (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat) (P : CompP etcdDistGF) :
    MemberDiskI.restCrash.law (I_compD c d boot i P) (memberClD c d boot) etcdCQ := by
  sorry

/-- (4) newServer's `.fresh` arm (`sorry`; `NewServer`'s first-start arm at the component custody). -/
theorem I_comp_newServer_fresh (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat)
    (P : CompP etcdDistGF) (L : GooseLocalGS etcdDistGF) (γm : GName)
    (cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config) (lg : Loc)
    (hL : L.goose_go_local_context = lctx)
    (hT : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads) :
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    EtcdVerifyOff (GF := etcdDistGF) →
    (⊢ isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server -∗
      zapLoggerOk lg -∗ configRepr cv d i -∗
      memberDistFacts c d boot i -∗
      etcdstart.clusterFacts (memberClD c d boot).γ (memberClD c d boot).γk (memberClD c d boot).issued
        (memberClD c d boot).cnt (memberClD c d boot).wn (memberClD c d boot).fs (memberClD c d boot).gen -∗
      (I_compD c d boot i P).code γm L .fresh -∗
      server.MainLogger.nsStepC true (fun _ => True) cv lg (d.members.map peerOf)
        (memberNet c.net (dirD d) c.γ) (memberIdD d i) .none (c.view false)) := by
  sorry

/-- (4) newServer's `.image w` arm (`sorry`; proving-2, `NewServer`'s crashed arm at the component custody, from
`RestartLaws.lean`). -/
theorem I_comp_newServer_image (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat)
    (P : CompP etcdDistGF) (w : DiskImage) (L : GooseLocalGS etcdDistGF) (γm : GName)
    (cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config) (lg : Loc)
    (hL : L.goose_go_local_context = lctx)
    (hT : @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads) :
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    EtcdVerifyOff (GF := etcdDistGF) →
    (⊢ isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server -∗
      zapLoggerOk lg -∗ configRepr cv d i -∗
      memberDistFacts c d boot i -∗
      etcdstart.clusterFacts (memberClD c d boot).γ (memberClD c d boot).γk (memberClD c d boot).issued
        (memberClD c d boot).cnt (memberClD c d boot).wn (memberClD c d boot).fs (memberClD c d boot).gen -∗
      (I_compD c d boot i P).code γm L (.image w) -∗
      server.MainLogger.nsStepC true (fun _ => True) cv lg (d.members.map peerOf)
        (memberNet c.net (dirD d) c.γ) (memberIdD d i) .none (c.view false)) := by
  sorry

/-- **(4) newServer**, by the abstract state's case (the two arms above). -/
theorem I_comp_newServer (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat) (P : CompP etcdDistGF) :
    MemberDiskI.newServer.law (I_compD c d boot i P) c d boot i := by
  intro L γm ds cv lg hL hT
  cases ds with
  | fresh => exact I_comp_newServer_fresh c d boot i P L γm cv lg hL hT
  | image w => exact I_comp_newServer_image c d boot i P w L γm cv lg hL hT

/-- **`I_comp`'s laws** (from the `sorry`'d lemmas above). -/
theorem I_comp_laws (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat) (P : CompP etcdDistGF) :
    MemberDiskI.Laws (I_compD c d boot i P) c d boot i where
  first := I_comp_first c d boot i P
  boot := I_comp_boot c d boot i P
  crash := I_comp_crash c d boot i P
  restCrash := I_comp_restCrash c d boot i P
  newServer := I_comp_newServer c d boot i P

end laws

end Robust
end etcd_dist
end EtcdGrove
end Perennial

end
