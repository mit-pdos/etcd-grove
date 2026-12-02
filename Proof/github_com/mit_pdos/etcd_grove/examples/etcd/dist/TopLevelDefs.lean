/- Lean-first (no Rocq counterpart).

# `etcd/dist`: the definitions its top-level statement is written in

The statements' definitions (the Spec file imports this module): the deployment as the programs receive
it (a Go value: `Deployment`, `deploymentLit`), the machines and their boot programs (`servers`,
`clients`, `nodeMachines`), the machines' start states (`ServerStart`, `ClientStart`), the peers and contexts
`bootstrap` computes from the deployment (`distPs`, `distCtxs`) and its bootstrap log (`BootFacts`), the environment premises not yet discharged (`EtcdEnv`) and the two bounds (`etcdThreads`,
`etcdSteps`). What a placeholder is is marked `PLACEHOLDER`, with the stage of `notes/etcd-dist-plan.md`
that replaces it. (KC-5, 2026-12-01: `Deployment`, its records, the programs and the bounds moved verbatim
to `Spec/.../examples/etcd/dist/Deployment.lean`, imported here.) No premise is on the deployment: every program checks it (Go's `deployment.WellFormed`)
and returns if it fails.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.Deployment
public import Robustness.Statement
public import Iris.Instances.Lib.NaInvariants
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.MemberId
public import GooseLang.Ext.Net.Impl
public import GooseLang.Ext.Fs.Impl
public import GooseLang.Ext.IdIssue.Impl
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.FsExts
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvRaftLog
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.WalAreasInit
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvBoot
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootValues
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Contracts
public import Proof.google_golang_org.grpc.InvGrpcServer
public import Proof.go_etcd_io.etcd.server.v3.storage.InvOpen
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseRead
public import Proof.go_etcd_io.etcd.server.v3.lease.LessorBackend
public import Perennial.GooseLang.InitAdequacy
public import GooseLang.Ext.Net.Ghost
public import GooseLang.Ext.IdIssue.Specs
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.etcdstart.NetExts
public import GeneratedProof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server
public import GeneratedProof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open go_etcd_io.raft.v3

/-! ## The deployment's derived vocabulary

The deployment's structures, its programs and the bounds are in
`Spec/.../examples/etcd/dist/Deployment.lean` (moved verbatim, KC-5, 2026-12-01). -/

/-- Every client machine of the deployment (Go's `Deployment.Node`): its workload, its index among the
workload's client machines, its address (in the workloads' order, then the index's). -/
def Deployment.nodeList (d : Deployment) : List (Workload × Nat × GoString) :=
  (d.workloads.zip d.nodes).flatMap (fun p => p.2.zipIdx.map (fun q => (p.1, q.2, q.1)))

/-- A workload whose proof needs that no lease expires (`AuthLease`, `LeaseCatchup`). -/
def Workload.needsNoExpiry (w : Workload) : Bool :=
  decide (w.kind = W64 6 ∨ w.kind = W64 8)

/-- **etcd's member id** of the member whose one peer URL is `peerURL`, in the cluster `token`: the Lean
model of `computeMemberID`, single URL, no time (`membership.memberIdOf`: the first 8 bytes, big-endian,
of the SHA-1 of the URL followed by the token), the definition `membership.NewMember`'s proved one-URL spec (`specOne`)
gives. -/
def memberId (peerURL : GoString) (token : GoString) : w64 := membership.memberIdOf peerURL token

/-- The members' ids, in the members' order. -/
def Deployment.ids (d : Deployment) : List w64 :=
  d.members.map (fun m => memberId (go!"http://" ++ m.peer) d.token)

/-! ## Bootstrap's results -/

section boot
variable [GooseExts]

/-- A URL `http://<host>` (`url.URL{Scheme: "http", Host: host}`): a member's one peer URL, as
`server.serverConfig` builds it from the member's peer address. -/
def peerURL (host : GoString) : _root_.Perennial.net.url.URL :=
  { Scheme' := go!"http", Opaque' := [], User' := null, Host' := host, Path' := [], Fragment' := [],
    RawQuery' := [], RawPath' := [], RawFragment' := [], ForceQuery' := false, OmitHost' := false }

/-- **The deployment's initial cluster, as `bootstrap` reads it** (`BootURLs`): each member's name to its
one peer URL `http://peer` (of the first member of that name), the map `server.serverConfig` builds from the
deployment's members. `bootGo.ps` and `bootGo.ctxs` read only the map's keys and the URLs by name, not the
map's slices or the configuration's own peer and client URLs, which are left empty. -/
def distURLs (d : Deployment) : BootURLs where
  peer := []
  client := []
  initMap := GMap.ofList (d.members.map (fun m => (m.name, slice.nil)))
  initURLs := fun n => match d.members.find? (fun m => decide (m.name = n)) with
    | some m => [peerURL m.peer]
    | none => []

/-- **The peers, as Go computes them** (`bootGo.ps` at the deployment's initial cluster and token:
`NewClusterFromURLsMap`'s members' ids, in `MemberIDs()`' order, sorted). -/
def distPs (d : Deployment) : List w64 := bootGo.ps (distURLs d) d.token

/-- **The peers' contexts, as Go computes them** (`bootGo.ctxs`: `json.Marshal` of each member, in
`distPs`' order). -/
def distCtxs (d : Deployment) : List (List w8) := bootGo.ctxs (distURLs d) d.token

/-- **`bootstrap`'s bootstrap log, as Go computes it** (every example's `BootFacts`, for the one
cluster): `boot` is the node API's bootstrap log of Go's peers and contexts (`distPs d`, `distCtxs d`),
with `BootCore`'s facts of it. (2026-11-25: until then the peers `ps` and contexts `ctxs` were
quantified, with `ps` a permutation of the members' ids; `BootGoD.of_wf` derives that of a well-formed
deployment.) -/
abbrev BootFacts (d : Deployment) (boot : List LogEntry) : Prop :=
  BootCore (distPs d) (distCtxs d) boot

end boot

/-! ## The machines' start states -/

section start
variable [GooseExts] [ElemExt Net.netExt] [ElemExt Fs.fsExt]

/-- **A member's machine at the start** (`Robust` states the fresh Go process itself, and the
extensions' initial states: for the net extension no listener on any machine and no connection,
`initLocal`/`initGlobal`): its files as on disk (`FsInit`: a premise until `fsSemWithS` gets the
file extension's `initLocal`, D4a); the member's data directory and WAL area roots of its file
system, empty of what a member creates (`etcdWalAreasInit`, one directory). -/
def ServerStart (m : Member) (σ : state) : Prop :=
  Fs.FsInit (extLocal Fs.fsExt σ.world) ∧
  etcdWalAreasInit (extLocal Fs.fsExt σ.world) [memberDataDir m.name]

/-- A client's machine at the start: its files as on disk (review F11: the workloads' packages reach
`fileutil`, whose initializer probes the file system; a premise until D4a, as `ServerStart`'s). -/
def ClientStart (σ : state) : Prop :=
  Fs.FsInit (extLocal Fs.fsExt σ.world)

end start

/-! ## What is not decidable yet: the environment premises carried over -/

section env
variable [GooseExts]

/-- **The environment and workload premises `etcd_safe` takes that this draft keeps**, opaque,
each to be discharged or turned into a decidable fact of `WellFormed` (the plan, "What is still not
decidable"): with auth on, the auth store's records fit bbolt's value bound; every backend under
its quota; every gRPC reply below the transport's maximum; the disk cooperates (bbolt's and the
snapshots' opens); no lease expires, when a workload needs it. (KC-8, 2026-12-02: `leasePeersOk`
dropped, no axiom of the closure takes it; `authRecordsFit` at auth on only; KC-9: `grpcRepliesFit` too.) -/
structure EtcdEnv (d : Deployment) : Prop where
  /-- (KC-8, 2026-12-02) with auth on only: `NewServer_dist` takes it at auth on. -/
  authRecords : d.cfg.auth = true → authRecordsFit
  underQuota : apply.backendUnderQuota
  /-- (KC-9, 2026-12-02) with auth on only: `Serve_dist` takes it at auth on. -/
  repliesFit : d.cfg.auth = true → grpcRepliesFit
  disk : storage.diskOk
  noExpiry : (∃ w ∈ d.workloads, w.needsNoExpiry = true) → lease.leasesNoExpiry
  /-- PLACEHOLDER (review F8): `addrsUnclaimed`'s part (b) without its world assumption: etcd's
  names-only peer requests (the prober, the version monitor, bootstrap's `GET /members`,
  leasehttp's forwards) reach only the raft handler's mux, until those clients are translated over
  the net extension (phase 7 S5). -/
  peerRequests : True

end env

/-! ## The ghost state the statements' Iris premise is stated at -/

attribute [local instance] etcdNetExts etcdNetExtsSemantics etcdNetExtsInterp

open Iris Iris.BI Iris.ProgramLogic Iris.Std in
/-- **The functors** the proofs' ghost state is over (until 2026-11-25 also the statements' Iris premise
`HEnvTok`, now the pure `EtcdVerifyOff`): `putgetGF`'s layout (the
universal camera `AllG` at slot 0, invariants, later credits, GooseLang's heap, prophecies and package
state, a ghost variable at slot 7, and, since 2026-11-26, iris-lean's non-atomic invariants at slot 8
(`etcdDistGF_naInvG`, the instance porcupine's results take: the kv orchestrator's `kvremote.Orch`, M1); every
other slot the unit functor). -/
def etcdDistGF : BundledGFunctors := fun i =>
  match i with
  | 0 => ⟨AllURF, inferInstance⟩
  | 1 => ⟨InvMapF, inferInstance⟩
  | 2 => ⟨constOF CoPsetDisjL, inferInstance⟩
  | 3 => ⟨constOF (DisjointLeibnizSet PosSet), inferInstance⟩
  | 4 => ⟨Auth.AuthURF (constOF Credit), inferInstance⟩
  | 5 => ⟨constOF (NaHeapUR Loc val), inferInstance⟩
  | 6 => ⟨constOF (HeapView proph_id (Agree (DiscreteO (List val))) (GMap proph_id)),
          inferInstance⟩
  | 7 => ⟨GhostVarF (GMap GoString Bool), inferInstance⟩
  | 8 => ⟨NaInvF, inferInstance⟩
  | _ => ⟨constOF Unit, inferInstance⟩

open Iris Iris.BI Iris.ProgramLogic Iris.Std in
/-- iris-lean's camera of non-atomic invariants, at slot 8: the instance porcupine's results take (the kv
orchestrator's `kvremote.Orch`, M1). -/
instance etcdDistGF_naInvG : NaInvG etcdDistGF := ⟨⟨8, rfl⟩⟩

open Iris Iris.BI Iris.ProgramLogic Iris.Std in
/-- The universal camera at slot 0. -/
@[instance_reducible] def etcdDistGF_allG : AllG etcdDistGF := ⟨⟨0, rfl⟩⟩

open Iris Iris.BI Iris.ProgramLogic Iris.Std in
/-- The ghost state of GooseLang over `etcdNetExts` (each extension's at the universal camera). -/
instance etcdDistGF_gooseGpreS : GooseGpreS etcdDistGF where
  goose_preG_iris := ⟨⟨⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩⟩, ⟨⟨4, rfl⟩⟩⟩
  goose_preG_heap := ⟨⟨5, rfl⟩⟩
  goose_preG_proph := ⟨⟨⟨6, rfl⟩⟩⟩
  goosePreGExts := (⟨etcdDistGF_allG⟩, ⟨etcdDistGF_allG⟩, ⟨etcdDistGF_allG⟩, (), PUnit.unit)
  goose_preG_go_state := ⟨@GhostVarG.mk _ _ ⟨7, rfl⟩⟩
  goosePreGAllG := etcdDistGF_allG

end etcd_dist
end EtcdGrove
end Perennial

end
