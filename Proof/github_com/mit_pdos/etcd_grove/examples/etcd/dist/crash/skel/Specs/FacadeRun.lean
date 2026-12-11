/- Lean-first (no Rocq counterpart).

**What law (4) at a first start needs of the realization's per-run and persistent families** (G2, d4 hSC M1,
2026-12-11; the facade's realization proves them, as the stores' `serverRows` laws are the stores'). `codeFresh` carries
`R.Run L` (the generation's exclusive request-id parts, allocated at law (2)) and `R.rows L` (the member's persistent
rows); `NewServer`'s first start (`NewServer.specFresh`, `Specs/NewServerFresh.lean`) takes them at its request names.
Each law names the developer invariant it is (rows of `notes/crash-dev/obligations.md`, K3, owner: the facade):
* `facadeRun.law` (R1, I-N's request-id side; `server.go:328` `idutil.NewGenerator(uint16(memberID), time.Now())`): the
  generation's key at the member's prefix, fresh in the cluster's keys' map, its wait token, its claims' facts at the
  store's committed-log name `slog`, and that log's authority at the empty log (`newServerStoreFreshA`'s `slog`): the
  developer fact "request ids are unique per generation" (DECISIONS.md item 4);
* `facadeRows.law` (I-R, I-N, I-S; the cluster's start, `etcdmain`'s boot, persistent): at the generation's storage
  registry `γr` (`codeFresh`'s, at `∅`), the cluster's raft-log invariant at the server's raft names, the request-id
  cluster invariant and its facts, the proposal mint and the read contexts' invariant, the KV invariant at the
  cluster's KV names, the member's prefix invariant (R1: the data store's at-rest representation carries it), and the
  member's snapshot location `γsd`.
Defs tier. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Specs.NewServerFresh

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust (WalMeta)
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

/-- The server's raft names at a generation's storage registry `γr` (the cluster's raft names `γ`, no pre-log, applied
index `0`: a first start's). -/
def srvRaftAt [GooseExts] (γ : SrvRaft) (γr : GName) : ServerRaftNames := ⟨{ γ with reg := γr }, [], W64 0⟩

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable (R : ImgR GF)

/-- (K3, facade; R1, DECISIONS.md item 4; `server.go:328`) **The generation's request-id parts** (`R.Run L`, exclusive,
allocated at law (2)): at the cluster's keys' map `cnt`, wait names `wn` and facts' map `fs`, some incarnation `inc` of
the member's prefix `pfx` whose key is fresh (`([], none)`: no id issued, no generator), its wait token, its claims'
facts at some store-log name `slog`, and that log's authority at the empty log. -/
abbrev facadeRun.law (cnt wn fs : GName) (pfx : w64) : Prop :=
  ∀ L : GooseLocalGS GF,
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩;
    letI : GooseLocalGS GF := atCtx L;
    R.Run L ⊢ ∃ (inc : Nat) (slog : GName),
      ((pfx, inc) : IdKey) ↪[cnt] ((([] : List w64), (none : Option Loc)) : IdKeyEntry) ∗
      idWaitTokAt wn (pfx, inc) ∗ idKeyFactAt fs (pfx, inc) slog ∗
      monoListAuthOwn slog 1 ([[], []] : mvcc.Log)

/-- (K3, facade; I-S; row G2b, reduced 2026-12-11 with the lead's approval; from the rows, facade finding) **The member's snapshot location** (raft's
names place member `id`'s saved snapshots at `γsd`; the deployment's cluster allocation, `etcdstart.memberSlice`'s
`γ.snapLoc id = some γd`). The cluster's other rows the first start needs (`srvRaftLogInv`, `idClusterInv`, the zero
id, `srvPropMint`, `srvRdCtxInv`, `kvInv`) are law (4)'s own `etcdstart.clusterFacts`; the prefix's invariant is the
data store's (`dataPfx.law`, decision R1). -/
abbrev facadeRows.law (γ : SrvRaft) (id : w64) (γsd : GName) : Prop :=
  ∀ L : GooseLocalGS GF,
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩;
    letI : GooseLocalGS GF := atCtx L;
    R.rows L ⊢ ⌜γ.snapLoc id = some γsd⌝

/-- (K3, facade; R1, row G2f; `server.go:328` `idutil.NewGenerator(uint16(memberID), time.Now())`) **The member's
prefix invariant from the data store's handle** (decision R1: the generation's `idPfxInv` lives with the data store,
crossing a crash only through `idPfxInv_crash`, `idutil/PfxCrash.lean:34`): `codeFresh`'s `isDataStoreU` gives it
(persistent) before `bootstrap` consumes the handle. -/
abbrev dataPfx.law [go.Semantics] (gen : GName) (pfx : w64) : Prop :=
  ∀ (L : GooseLocalGS GF) (γd : GName),
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩;
    letI : GooseLocalGS GF := atCtx L;
    (R.FD L).isDataStoreU γd ⊢ idPfxInv gen pfx

/-- (K3, facade; row G2h; skel 0f8a26171e: `DataUI.cl`, the store's apply cluster, `bootstrap.go:63-70`) **The data
store's apply cluster is the member's** (`bootstrap.specFresh`'s `(R.FD L).cl = γ.cl`): the facade's `FDU` sets it to
`memberCl.γ.cl`. -/
abbrev dataCl.law (cl : Cluster) : Prop := ∀ L : GooseLocalGS GF, (R.FD L).cl = cl

/-- (K3, facade; row F1) **The realization's member** is the deployment's member `i` (its cluster, its id). -/
abbrev clId.law (cl : Cluster) (id : w64) : Prop := R.cl = cl ∧ R.id = id

/-- (K3, facade; L8, the lead's ruling) **`R.BuiltC` is `builtCF`** (`Specs/NewServerFreshBuilt.lean`: what
`NewServer`'s constructors build at a crash-aware first start, `etcdserver/server.go` `NewServer`) at the generation's
heap `⟨G, atCtx L⟩`. -/
abbrev builtC.law [go.Semantics] [go_etcd_io.etcd.server.v3.etcdserver.Assumptions] : Prop :=
  ∀ (L : GooseLocalGS GF) srv ρ E₀ lg γn idm lm γl,
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtx L⟩;
    builtCF srv ρ E₀ lg γn idm lm γl ⊢ R.BuiltC L srv ρ E₀ lg γn idm lm γl

/-- (K1/B9, maps; I-R) **The empty committed log is a lower bound** (`skelClb_nil`, `Maps.lean:244`): the Start kit's
`Clb C` at `C = []` (`Create`'s WAL has no entry, `wal.go:181`). -/
abbrev clbNil.law : Prop := ⊢ R.K.Clb []

/-- (K1/B7, maps; `wal.go:181` `Create`'s index-0 snapshot record, no `Save`) **The created, unsaved WAL is born and
K1's slice at any committed bound** (the Start kit's `⌜αw w ≠ none ∧ WOk C (αw w) [0]⌝`, `builtI`): proved at the
skeleton's maps (`walOf`, `NewServerFreshMaps.lean`). -/
abbrev αwMadeNil.law : Prop :=
  ∀ (md : WalMeta) (C : List R.K.P.Ent) (A : List Nat),
    R.K.αw (.made md [] 0) ≠ .none ∧ Skel.Model.WOk C (R.K.αw (.made md [] 0)) A

/-- (K3, facade; the WAL helper's r3 finding: the stores serve one member's directories) **The member's configuration
meets the realization's `cfgOk`** (`R.cfgOk`, which `bootstrap.specFresh` and the stores' specs assume): the
configuration `NewServer` is called at (`MainLogger.nsStepB`'s `memberCfg` of member `i`'s `configOf`, any logger,
cluster map, URL slices and feature gate). -/
abbrev cfgOk.law (d : Deployment) (i : Nat) : Prop :=
  ∀ (m : Member) (cl : GoSlice) (lg cluster : Loc) (pu cu : GoSlice) (fg : GoInterface),
    d.members[i]? = some m → R.cfgOk (memberCfg (configOf d m cl) lg cluster pu cu fg)

/-- (K3, facade; row G2e) **The data store's realization constants are the server's** (`R.dataNamesOk`, which
`dataU.serverRows.law` assumes): member `i`'s cluster, the open's write-back budget `2 ^ 48 - 1` (`NewServer`'s
lifetime bound), the network's received-image predicate and the member's snapshot location, at generation `L` (the
image is the generation's: `srvImageM` reads its heap; lead 2026-12-11). -/
abbrev dataNamesOk.law (L : GooseLocalGS GF) (cl : Cluster) (img : w64 → backend.Data → IProp GF) (γsd : GName) : Prop :=
  R.dataNamesOk L cl (2 ^ 48 - 1) img γsd

end laws

end Skel
end etcd_dist
end EtcdGrove
end Perennial
