/-
Lean-first (no Rocq counterpart).

# The traced deployment's server machines' vocabulary (#68 H2b, helper sv, 2026-11-30)

What the traced server program (`server.go`: `Server`, `server`) is specified with: the kit's server
(`hraftnet/ServerShare.lean`, `hraftnet/server.lean`) with every raft step reported to the collector (package
`tracer`), over the run's one protocol (the configuration fixed, every server a bootstrap voter).

* `SrvT GF`: the start's choices the servers share: the kit's names `K` (its world `K.W`, its draw `K.γc`,
  the FSMs' frontier), the report protocol's context `ac` (its raft protocol `ac.γg`, the kit's protocol of
  the whole cluster), raft's hooks `hk` (the tracer's, `Proto/Hooks.lean`'s `tracerHooks`), the wire's
  annotations `wa` of the servers' transports (raft's and the copy tickets, `cpAnn`), and per server its
  tracer's ghost state: the sink's report state `R`, the role last reported `roleR`, the request in flight
  `flightR`;
* `antSS T`: the world's services at the servers' addresses: `RaftRPC` is the traced transport's
  (`raftSvc` over `wa`), `API` the kit's (`apiSvcK`), nothing else; it gives the clients' `clusterAPI`;
* `srvLaws T i` (persistent): **the hypotheses on the start's choices** the server program relies on,
  for every raft context `rc` of server `i` with the hooks `hk`, no snapshot, the kit's snapshots' `snapP`:
  raft's response and role laws (`respLaw`, `roleLaw`, `NewRaft`'s premises), and the tracer's caller laws
  at its context `tcOf T i rc` (`syncLaw`, `obsLaw`, `bootLaw`, `applyLaw`, `txLaws`, `rxLaws`,
  `stWriteLaw`, `logWriteLaw`, `logDelLaw`; `tracer/*Defs.lean`), and raft's image law (`imgLaw`);
* `srvArm T i`: the arm of server `i`'s first generation (`core.raft_arm_at`), from its vacant state after
  the bootstrap (`freshDur … sstBoot`) and the generation's crash-state names: raft's image hook needs the
  client's quarter of the image, which the report protocol's invariant holds (the σ link), so the start
  makes the arm (one-shot) where that invariant is known;
* `srvPiece T i`, `srvPs T`: server `i`'s piece of the draw (raft's `alloc_init` bundle with raft's
  quarter of the image, the arm, the tracer's ghost state at its start, raft's role mirror at
  `Follower`), and what every server learns of it (raft's invariant, the kit's draw at the whole
  cluster, the FSMs' frontier invariant and law);
* **`antSrvShare T D j`**: server machine `j`'s share of the start.
-/
module

public import Hraft.Proof.github_com.hashicorp.raft.examples.hraftnet.ServerShare
public import Hraft.Proof.github_com.hashicorp.raft.examples.antithesis.DrawDefs
public import Hraft.Proof.github_com.hashicorp.raft.examples.antithesis.CollDefs
public import Hraft.Proof.github_com.hashicorp.raft.examples.antithesis.Proto.Defs
public import Hraft.Proof.github_com.hashicorp.raft.examples.antithesis.tracer.StoreDefs
public import Hraft.Proof.github_com.hashicorp.raft.examples.antithesis.tracer.RxDefs
public import Hraft.Proof.github_com.hashicorp.raft.examples.antithesis.tracer.SnapStore
public import Hraft.Proof.github_com.hashicorp.raft.core.Crash
public import Hraft.Proof.github_com.hashicorp.raft.NewRaftRec

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net

namespace github_com.hashicorp.raft.examples.antithesis

open EtcdGrove EtcdGrove.HraftTrace EtcdGrove.HraftAnt
open github_com.hashicorp.raft github_com.hashicorp.raft.gprot github_com.hashicorp.raft.proto
open github_com.hashicorp.raft.examples.hraftnet (HCluster clusterSS clusterAPI apiSvcK sidOf sidsUpTo bootSrvs chosen)
open github_com.hashicorp.raft.examples.hraftnet.rpctransport (raftSvc svcName)

/-- **The start's choices the traced servers share**: the kit's names, the report protocol's context, raft's
hooks, the wire's annotations, and per server its tracer's ghost state (the sink's report state, the role last
reported, the request in flight). -/
structure SrvT (GF : BundledGFunctors) [GooseExts] where
  K : HCluster GF
  ac : AntCtx GF
  hk : RaftHooks GF
  wa : SID → ChanAnn GF
  R : SID → Nat → IProp GF
  roleR : SID → GoString → IProp GF
  flightR : SID → Loc → IProp GF
  /-- (helper rxd) per server, the tracer's null cell's token (`TracerCtx.cellR`) -/
  cellR : SID → Option SpscNames → IProp GF
  /-- (helper tp) what the start's laws' prover keeps of its choices, persistent (`srvLawsP`'s premise). -/
  ext : IProp GF := iprop(True)
  /-- (helper lw) per server, what the laws' prover allocates its per-raft-context state from (one-shot, in the
  server's piece: helper rp's role invariant `roleSI` names raft's context, which the server makes). -/
  rcInit : SID → IProp GF := fun _ => iprop(True)

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [π : NetProtoGS] [package_sem : github_com.hashicorp.raft.Assumptions]
variable [tsem : github_com.hashicorp.raft.examples.antithesis.tracer.Assumptions]

/-- The run's raft protocol (the kit's of the whole cluster). -/
abbrev SrvT.γ (T : SrvT GF) : GNames := T.ac.γg

/-- The FSMs' context of the run (the kit's, of its protocol of the whole cluster). -/
abbrev SrvT.fc (T : SrvT GF) : hraftnet.service.FCtx GF := T.K.fcs T.K.D.ns

/-- The FSMs' snapshots (the kit's store's; the traced servers make none). -/
abbrev SrvT.snapP (T : SrvT GF) : Nat → List w8 → IProp GF := hraftnet.service.snapP T.γ T.fc

/-- The traced transport's service at server `j`'s address. -/
def raftSvcT (T : SrvT GF) (j : Nat) : net.rpc.MethodSpec GF :=
  raftSvc T.γ T.snapP T.wa (sidOf (W64 (j : Int)))

/-- **The world's services at the servers' addresses**: `RaftRPC` the traced transport's, `API` the
kit's; nothing else; raw net/rpc. -/
def antSS (T : SrvT GF) : Prop :=
  ∀ (j : Nat) (svc : GoString), 1 ≤ j → j ≤ T.K.D.ns →
    T.K.W.SS (T.K.D.srvA.getD (j - 1) go!"") svc =
      (if svc = svcName then some (raftSvcT T j)
       else if svc = go!"API" then some (apiSvcK T.K) else none)

/-- The clients see the kit's API at the servers' addresses. -/
theorem antSS_api (T : SrvT GF) (h : antSS T) : clusterAPI T.K := by
  intro j h1 h2
  rw [h j go!"API" h1 h2, if_neg (by decide), if_pos rfl]

/-- The run's protocol (`Start.lean`'s `RunNames`, and the kit's protocol of the whole cluster). -/
def runOk (T : SrvT GF) : Prop :=
  T.γ = T.K.γs T.K.D.ns ∧ T.γ.srvs = sidsUpTo T.K.D.ns ∧ T.γ.g = genesisOf (bootSrvs T.K.D.ns) ∧
    T.γ.cv = cfgDec (sidsUpTo T.K.D.ns) ∧ T.γ.cfgFixed = true

/-- Server `j`'s sink (node `j`, named `"raft" + sidOf j`, generation 1, the report protocol of `ac`). -/
def sinkOf (T : SrvT GF) (j : w64) : SinkCtx GF :=
  ⟨antProto T.ac, j, nameV (sidOf j), W64 1, T.R (sidOf j)⟩

/-- Server `j`'s tracer's context, at raft's context `rc`. -/
def tcOf (T : SrvT GF) (j : w64) (rc : RCtx GF) : TracerCtx GF :=
  ⟨sinkOf T j, T.γ, rc, sidOf j, T.roleR (sidOf j), T.flightR (sidOf j), T.cellR (sidOf j)⟩

/-- The stable store after the bootstrap (from an empty one): the current term 1. -/
def sstBoot : StableAbs :=
  { (⟨∅, ∅⟩ : StableAbs) with ints := (∅ : GMap (List w8) w64).insert (go!"CurrentTerm" : List w8) (W64 1) }

/-- (helper bt) **What the deployment's boot reports**: the bootstrapped stores (the log the configuration entry
`g` at index `1`, the stable store `sstBoot`) and the first index `1` (`bootLaw`'s premise). -/
def bootP (g : proto.Entry) (A : LogAbs) (B : StableAbs) (fi : w64) : Prop :=
  A = LogAbs.empty.store 1 [g] ∧ B = sstBoot ∧ fi = W64 1

/-- **The laws at raft's context `rc`** (persistent): raft's response and role laws and the tracer's caller laws
but the boot's (`bootLaw`); (helper fa) the apply's over the FSM position `appH` (the traced FSM's state carries
its half beside the store's, `server.lean`'s `rcOf`); (#68 H2b, helper hk: X1) the TimeoutNow token unused yet
(`True`: `NewRaft`'s caller gives it from nothing; the client's grant comes with the tracer fixes, notes §12.3). -/
def rcLaws (T : SrvT GF) (j : w64) (rc : RCtx GF) : IProp GF :=
  iprop(⌜respLaw T.γ rc (sidOf j)⌝ ∗ roleLaw T.γ rc (sidOf j) ∗
      syncLaw (tcOf T j rc) ∗ obsLaw (tcOf T j rc) ∗
      applyLaw (tcOf T j rc) (appH T.ac.γ (sidOf j)) ∗ txLaws (tcOf T j rc) T.wa ∗ rxLaws (tcOf T j rc) T.wa ∗
      stWriteLaw (tcOf T j rc) (W64 1) (stWin T.γ rc (sidOf j)) (stWinB T.γ rc (sidOf j)) (fun op => rc.hk.img.ar (sidOf j) op.w)
        (fun op => rc.hk.img.cl (sidOf j) op.w) ∗
      logWriteLaw (tcOf T j rc) (logWin T.γ rc (sidOf j)) (logWin T.γ rc (sidOf j)) (fun op => rc.hk.img.ar (sidOf j) op.w)
        (fun op => rc.hk.img.cl (sidOf j) op.w) ∗
      logDelLaw (tcOf T j rc) (logWin T.γ rc (sidOf j)) (logWin T.γ rc (sidOf j)) (fun op => rc.hk.img.ar (sidOf j) op.w)
        (fun op => rc.hk.img.cl (sidOf j) op.w) ∗
      □ rc.hk.net.tie (sidOf j) rc.dur.pw ∗ □ rc.hk.net.tieC (sidOf j) rc.dur.ci)

instance rcLaws_persistent (T : SrvT GF) (j : w64) (rc : RCtx GF) : Persistent (rcLaws T j rc) := by
  unfold rcLaws; infer_instance

/-- **The hypotheses on the start's choices** (persistent), at server `j`: raft's image law, and for every raft
context with the hooks `hk`, no snapshot and the kit's snapshots' `snapP`, (helper lw) **the per-raft-context
step**: the boot's law (`bootLaw`, which takes the server's one-shot `rcInit` (helper bt: with the deployment's boot
ticket) and gives some `Qb` back: the deployment's node's readiness), and from `Qb` and raft's crash token of the
generation (`srvArm`'s), (helper sl) and raft's crash invariant (`srvArm`'s, read by the store laws), the other laws (`rcLaws`),
after an update (the laws' prover allocates its per-`rc` state there: the role invariant, the crash token's). -/
def srvLaws (T : SrvT GF) (j : w64) : IProp GF :=
  iprop(imgLaw T.γ T.hk tracer.noSnapsOwn (sidOf j) ∗
    □ ∀ rc : RCtx GF, ⌜rc.hk = T.hk ∧ rc.ownSS = tracer.noSnapsOwn ∧ rc.snapP = T.snapP ∧ rc.pvd = !T.ac.cfg.preVote⌝ -∗
      ∃ Qb : IProp GF, bootLaw (tcOf T j rc) (bootP T.γ.g) (T.rcInit (sidOf j)) Qb ∗
        (Qb -∗ srvCrashTok rc -∗ srvDurInvRaw T.γ rc (sidOf j) -∗ |={⊤}=> rcLaws T j rc ∗
          rc.hk.elect.pvSt (sidOf j) none ∗ rc.hk.elect.tnSt (sidOf j) false))

instance srvLaws_persistent (T : SrvT GF) (j : w64) : Persistent (srvLaws T j) := by
  unfold srvLaws; infer_instance

/-- What `core.raft_arm` gives a generation (but the client's quarter of the image), at raft's context
`rc` armed with the crash-state names of `rc.dur`. -/
def armedRes (γ : GNames) (rc : RCtx GF) (i : SID) (X : SrvDur) : IProp GF :=
  iprop(srvDurInvRaw γ rc i ∗ srvVP rc X.s X.tp X.dp ∗ stVS rc X.D X.A.staged ∗
    termV rc X.s.term ∗ cidxV rc X.s.cidx ∗
    monoNatAuthOwn rc.dur.applied (1 : Qp).half 0 ∗
    (monoNatAuthOwn rc.dur.applied (1 : Qp).half 0 ∨ ⌜∃ d, X.dp = some d⌝) ∗
    monoNatAuthOwn rc.dur.comp (1 : Qp).half X.c ∗
    ghostVar rc.dur.pend (1 : Qp).half (none : Option (Nat × Nat × GoString)) ∗
    (ghostVar rc.dur.pw 1 (none : Option Pend) ∗ ghostVar rc.dur.role (1 : Qp).half stFollower ∗ ghostVar rc.dur.role (1 : Qp).half.half stFollower ∗ monoNatAuthOwn rc.dur.ci 1 0 ∗ monoNatAuthOwn rc.dur.reg 1 0) ∗
    dghostVar rc.dur.boot (DFrac.own (1 : Qp).half) (some (X.A, X.lat)))

/-- **Server `j`'s first generation's arm** (one-shot; `core.raft_arm_at`): from its vacant state after the
bootstrap (`freshDur … sstBoot`, at a raft context with the hooks `hk`; raft's quarter of its image still the
bootstrapped one, `img0`: `srvVacantI`) and the generation's crash-state
names `dn` (allocated by the server, `core.durNames_alloc`: its tracer's raft context names them before the
arm), the armed generation (`armedRes`). Raft's image hook moves the client's quarter of the image, which the
report protocol's invariant holds (the σ link): the start makes the arm where that invariant is known (for a
bootstrap voter, the stores' term and vote set the image to what it was: `img0`). (helper lw) Also the
generation's crash token (nothing crashes: the laws' prover keeps it in an invariant, `srvLaws`). -/
def srvArm (T : SrvT GF) (j : w64) : IProp GF :=
  iprop(∀ (rc0 : RCtx GF) (dn : DurNames), ⌜rc0.hk = T.hk⌝ -∗
    srvVacantI T.γ rc0 (sidOf j) (freshDur T.γ.cv T.γ.g (sidOf j) sstBoot) (img0 T.γ.cv T.γ.g (sidOf j)) -∗
    durNamesOwn dn -∗
    |={⊤}=> armedRes T.γ { rc0 with dur := dn } (sidOf j) (freshDur T.γ.cv T.γ.g (sidOf j) sstBoot) ∗
      srvCrashTok { rc0 with dur := dn })

/-- **Server `j`'s piece of the draw**: raft's (`gprot.alloc_init`'s bundle, with raft's quarter of its
image), the arm, its tracer's ghost state at its start (no report, the role `"follower"` last reported, no
request in flight), raft's role mirror at `Follower`, (helper fa) the traced FSM's half of its FSM position at `0`
(`appH`). -/
def srvPiece (T : SrvT GF) (j : w64) : IProp GF :=
  iprop(isSrv T.γ (sidOf j) ∗ srvOwn T.γ (sidOf j) (initSrv T.γ.cv T.γ.g (sidOf j)) ∗
    durView T.γ (sidOf j) (1 : Qp).half 0 ∗
    termCouple T.γ (sidOf j) (initSrv T.γ.cv T.γ.g (sidOf j)).term ∗
    logCouple T.γ (sidOf j) (initSrv T.γ.cv T.γ.g (sidOf j)).log ∗ cidxCouple T.γ (sidOf j) 0 ∗
    imgQ T.γ (sidOf j) (img0 T.γ.cv T.γ.g (sidOf j)) ∗
    T.R (sidOf j) 0 ∗ T.roleR (sidOf j) go!"follower" ∗ (T.flightR (sidOf j) null ∗ T.cellR (sidOf j) none) ∗
    T.hk.elect.role (sidOf j) stFollower ∗ T.hk.elect.ready (sidOf j) ∗ T.rcInit (sidOf j) ∗ appH T.ac.γ (sidOf j) 0)

/-- What every server learns of the draw: raft's invariant, the kit's draw at the whole cluster, the
FSMs' frontier invariant and law. -/
def srvPs (T : SrvT GF) : IProp GF :=
  iprop(Inv T.γ ∗ chosen T.K.γc T.K.D.ns ∗ hraftnet.service.frInv T.γ T.fc ∗ hraftnet.service.linStep T.γ T.fc ∗
    EtcdGrove.HraftAnt.antInv T.ac ∗ T.ext)

/-- (helper tp) A machine's heap with the global ghost state and the Go local context of `hG`, and the given
local ghost state and process environment (env80: the environment is quantified too, since a WP depends on it; the
start's shares are made at the start's heap; what mentions the heap is stated at every
such heap instead of converted). -/
abbrev heapAt (Lexts : Exts.LocalGS _ GooseInterp.interps GF) (Lenv : GoString → GoString) (Lheap : NaHeapGS Loc val GF) (Lgs : GoStateGS GF)
    (Lthr : ThreadGS GF) (Lcr : CrashGS GF) : HeapGS HasLC.hasLC GF :=
  ⟨hG.goose_globalGS, ⟨Lexts, hG.goose_localGS.goose_go_local_context, Lenv, Lheap, Lgs, Lthr, Lcr⟩⟩

/-- (helper tp) **The arm, at every heap** (`srvArm` from raft's invariant and the report protocol's): pure, so the
start's share holds it at any machine's heap (the arm's resources are heap-local, so it cannot be converted). -/
def srvArmP (T : SrvT GF) (j : w64) : Prop :=
  ∀ (Lexts : Exts.LocalGS _ GooseInterp.interps GF) (Lenv : GoString → GoString) (Lheap : NaHeapGS Loc val GF) (Lgs : GoStateGS GF)
    (Lthr : ThreadGS GF) (Lcr : CrashGS GF),
    (EtcdGrove.HraftAnt.antInv (hG := heapAt Lexts Lenv Lheap Lgs Lthr Lcr) T.ac ∗
      Inv (hG := heapAt Lexts Lenv Lheap Lgs Lthr Lcr) T.γ ⊢ srvArm (hG := heapAt Lexts Lenv Lheap Lgs Lthr Lcr) T j)

/-- (helper tp) **The laws, at every heap** (`srvLaws` from raft's invariant, the report protocol's and the start's
`ext`): pure, as `srvArmP` (the laws mention the heap: request points-to in the receive laws). -/
def srvLawsP (T : SrvT GF) (j : w64) : Prop :=
  ∀ (Lexts : Exts.LocalGS _ GooseInterp.interps GF) (Lenv : GoString → GoString) (Lheap : NaHeapGS Loc val GF) (Lgs : GoStateGS GF)
    (Lthr : ThreadGS GF) (Lcr : CrashGS GF),
    (EtcdGrove.HraftAnt.antInv (hG := heapAt Lexts Lenv Lheap Lgs Lthr Lcr) T.ac ∗
      Inv (hG := heapAt Lexts Lenv Lheap Lgs Lthr Lcr) T.γ ∗ □ T.ext ⊢
      srvLaws (hG := heapAt Lexts Lenv Lheap Lgs Lthr Lcr) T j)

/-- **Server machine `j`'s share of the start** (`1 ≤ j ≤ n`), in the deployment `D` (its kit `T.K.D`):
the world's services (`antSS`), the run's protocol (`runOk`), the collector's address serving the report
protocol; the server addresses' and the collector's address's net/rpc protocols, net/rpc's listening protocol
at `j`'s address; (helper fa) the hooks' `noSnap` (the traced FSM's position needs no restore); and its claim on the draw (`drawClaim`: two credits and two receipts give what it learns
of the draw, its piece, and the hypotheses on the start's choices, `srvLaws`, which hold of the drawn report
protocol: helper tp). -/
def antSrvShare (T : SrvT GF) (D : hraft_ant.Deployment) (j : Nat) : IProp GF :=
  iprop(⌜antSS T ∧ runOk T ∧ D.cluster = T.K.D ∧ collSS (antProto T.ac) T.K.W D.collector ∧
      srvArmP T (W64 (j : Int)) ∧ srvLawsP T (W64 (j : Int)) ∧ T.ac.cfg.preVote = D.preVote ∧
      (∀ k m γc, ⊢ (T.wa k).ch m γc) ∧ (∀ k m γc, ⊢ (T.wa k).back m γc) ∧ T.hk.noSnap = true⌝ ∗
    ([∗list] a ∈ T.K.D.srvA, net.rpc.rpcAddr (Gg := hG.goose_globalGS) T.K.W a) ∗
    net.rpc.rpcAddr (Gg := hG.goose_globalGS) T.K.W D.collector ∗
    net.rpc.rpcLisP (Gg := hG.goose_globalGS) T.K.W (T.K.D.srvA.getD (j - 1) go!"") [] [] ∗
    drawClaim iprop(□ srvPs T ∗ srvPiece T (W64 (j : Int))))

end defs

end github_com.hashicorp.raft.examples.antithesis
end Perennial
