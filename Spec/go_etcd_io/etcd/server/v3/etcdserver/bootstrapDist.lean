/-
**`bootstrap(cfg)` at a first start of a member of `etcd_safe`'s deployment** (the interim axiom
`bootstrap.wp_proof_dist`'s statement, 2026-11-25; `notes/etcd-dist-plan.md` §16.3). Lean-first.

`bootstrap.spec` (claim #34's, `bootstrap.lean` beside this file) at the shape `etcd_safe`'s members boot in
(`examples/etcd/dist`, `examples/lib/etcdstart`), with the other members' peer URLs on other machines:
* every initial-cluster entry has one peer URL (`http://addr`), at most `etcd_dist.typed.maxMembers` (1000)
  entries (until 2026-11-27, 64: the bound is the deployment's `MaxMembers`, `notes/axiom-review/bootstrap-dist.md`);
* this member's advertised peer URLs are its entry's (`advertiseMatchesCluster` compares equal strings and
  resolves nothing), and it has one client URL;
* a new cluster with no discovery (`bootCfgFresh`, in the precondition: `InitialClusterState=new`), a fresh WAL
  area or one holding a blank WAL, and the data directory's first-start leftovers (`wal.bootResLeftD`,
  `BootLeft.lean`; B4 S1 widening, 2026-12-04, **interim**: retired by #85's proof of the first-start path over
  `bootResLeftD`; F12 (D1), 2026-12-10, coordinator-E #84 7580423727: also the blank WAL whose first `Save` may be torn,
  `memberAreasLeft`'s case (D), `walAreaTornA`, where Go discards the WAL, returns an error or `Fatal`s before
  `catchUpWithBackend`; F12 (D1) dfix, coordinator-E #84 7594476060: in (D) the data directory's `db` absent or a
  durable database whose meta keys are well formed with a pair `0` or committed at `γ.cl`, `bootLeft.dataAreaLeftAD`,
  as Go's `bootstrapBackend(cfg, true)` reads it without panicking), so the first-start branch: the restart branch is not covered (`ForceNewCluster` is read
  only there); no proof of `etcd_safe`'s line takes `bootstrap`'s restart or crash contract
  (`CrashInterim.lean`'s laws are statements no proof uses);
* the precondition gains the round-tripper contract `etcd_dist.bootRTOk` (`S5Interim.lean`): every other
  member's peer address set to etcd's peer protocols of the cluster `γ`, and no HTTP proxy.

Otherwise its premises, precondition and post are `bootstrap.spec`'s, word for word (but `wal.bootResLeftD` in
place of `wal.bootRes`, of which `wal.bootRes` is an instance, `wal.bootRes_bootResLeftD`): the post names the values
Go computes (`bootGo.id`, `bootGo.ctxs`, `bootGo.dir`, the peers `bootGo.ps` as `γ.vs`), and a failure is a
returned error (`err ≠ nil`), never excluded. Until the B4 widening (2026-12-04) `bootstrap.specDist_of_spec`
(`dist/BootDist.lean`) derived this from `bootstrap.spec`; with the leftovers it no longer does (`bootstrap.spec`
asks fresh areas), and it was dropped: the axiom retires by #85's proof of the first-start path over
`bootResLeftD` (and #34's restated spec with the round-tripper contract).

Why the restriction (the ledger, 2026-11-24; `notes/bootstrap-proof-plan.md`, B4): with two or more peer URLs
in this member's entry `advertiseMatchesCluster` (`config.go:251`) sorts the map's own slice in place, which
`bootCfgRO` says is never written; with other members, `isMemberBootstrapped` (`cluster_util.go:41-55`) sends
`GET <peer>/members` through the round tripper (`getClusterFromRemotePeers`, `:69-121`), which
`bootstrap.spec`'s precondition gives no right to. Here each entry has one URL (`Sort` of one element swaps
nothing) and the GETs go to addresses `bootRTOk` names.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrap
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootFsCtx
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.S5Interim
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.MaxMembers
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootLeft
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootHttpQ

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Net go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [MemStorReg GF]

/-- **`bootstrap.spec` at `etcd_safe`'s deployment shape** (see the file header): one peer URL per
initial-cluster entry, at most `etcd_dist.typed.maxMembers` entries, this member's peer URLs its entry's, one client URL, and the
round-tripper contract `bootRTOk` for the other members' peer URLs, and (B4, interim) a first start's leftovers
`wal.bootResLeftD` in place of `wal.bootRes`; otherwise `bootstrap.spec`'s premises, precondition and post, its
last conjunct `∃ H, bootNetOk H cfg U` included (hNS H7 (n), 2026-12-09, the ledger's entry of that date: N5 had added
it to `bootstrap.spec` only; the dist callers derive it from `bootRTOk`, `etcd_dist.bootNetOk_of_bootRTOk`). (#85, 2026-12-10) First premise, `bootFs.fsCtx.law`: the program has the file
extension's instances with `FsNoErrAll`, which the success arm's `bootOk` (through `backend.onFs`) states. -/
abbrev bootstrap.specDist [π : Net.NetProtoGS] (Prt : GoInterface → IProp GF := transport.peerRtOk) : Prop :=
  -- (#85 fsCtx, 2026-12-10, the ledger's entry of that date) the program has the file extension's instances with
  -- `FsNoErrAll` (the deployment's environment fact): the success arm's `bootOk` reaches `backend.onFs`
  bootFs.fsCtx.law (GF := GF) →
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft) (N : Nat)
    (Lk : TLink GF) (Ir : backend.BNames → IProp GF) (rd : Bool),
  -- the restriction: `etcd_safe`'s shape
  (∀ k, (U.initMap.lookup k).isSome → (U.initURLs k).length = 1) → GMap.size U.initMap ≤ etcd_dist.typed.maxMembers →
  U.peer = U.initURLs cfg.Name' → U.client.length = 1 →
  -- `bootstrap.spec`'s premises
  cfg.UnsafeNoFsync' = false → bootGo.idRaftOk cfg U → bootGo.urlsNe U →
  bootGo.bootURLsPlain U →
  crypto.fips140.GodebugFips140Off → bootGo.initMapOk U cfg.InitialClusterToken' →
  γ.vs = bootGo.ps U cfg.InitialClusterToken' →
  (∃ bl : List LogEntry, BootLog (bootGo.ps U cfg.InitialClusterToken')
    (bootGo.ctxs U cfg.InitialClusterToken') bl ∧ γ.boot = LogEntry.toEntries bl 0) →
  memBoot γ.boot = bootGo.memMap U cfg.InitialClusterToken' →
  {{ -- the round-tripper contract (the other members' peer URLs)
      etcd_dist.bootRTOk (hG := hG) γ (bootGo.id cfg U) (bootGo.dir U cfg.InitialClusterToken') ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      ⌜bootCfgOk cfg ∧ bootCfgFresh cfg U ∧ N + 7 + bootWB ≤ backend.wbInit ∧ storage.dbOpensOk⌝ ∗
      zapLoggerOk cfg.Logger' ∗
      (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗ bootCfgRO cfg U ∗ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗
      -- (B4 S1, 2026-12-04) a first start's leftovers: the WAL area fresh or holding Create's blank WAL, the data
      -- directory holding what a crash inside an earlier first start left (`BootLeft.lean`); (F12 (D1) dfix,
      -- 2026-12-10) in case (D) a `db` absent or well formed at the cluster `γ.cl` (`bootLeft.dbWF`)
      wal.bootResLeftD cfg γ.cl ∗
      -- (keepfix (c), 2026-11-28) a committed entry of the cluster has a non-zero term (`srvTermPos`, from
      -- raft's `isCommittedLogLb_term_pos` at the caller's `isCluster`): what the backend hooks `bootstrap`
      -- builds need to keep the batch lock's resource `metaTMR γ.cl` across a save
      srvTermPos γ.cl ∗
      -- (d6 §13.10, 2026-12-05) the caller's link (its boot part) and row (at every backend's names):
      -- `bootstrap` puts the link into the apply protocol's invariant and the row into the boot backend's
      -- batch-lock resource
      Lk.B ∗ (∀ γB : backend.BNames, Ir γB) ∗
      -- (hNS H7, N5, 2026-12-08, the ledger's entry of that date) the other members' peer addresses set up on some
      -- network (`bootNetOk`), to which `isMemberBootstrapped` sends `GET /members` (`bootstrapCluster.spec`'s
      -- first-start arm); vacuous for a one-member cluster (`bootNetOk_lone`)
      (∃ H : http.HttpNet GF, bootNetOk H cfg U) }}
    (App (Val (@! bootstrap)) (Val #cfg))
  {{ (b : Loc) (err : GoInterface), RET (PairV #b #err);
      ⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
        bootOk cfg γ (bootGo.id cfg U) (bootGo.ctxs U cfg.InitialClusterToken') N
          (bootGo.dir U cfg.InitialClusterToken') b (Lk := Lk) (rd := rd) (Ir := Ir) (Prt := Prt) }}

/-- **`bootstrap.specDist` for every reading of the HTTP boundary's predicates** (etcd-grove#94 pinH, interp-reach,
2026-12-16; ledger of that date, "bootstrap axioms over `Q`"; `bootstrap.specOneQ`'s docstring): at every `Q` with
`bootstrap.rtQ Q` and `bootstrap.peerGetQ Q` (`isMemberBootstrapped`'s `GET /members` to the other members, through
`getClusterFromRemotePeers`'s HTTP client calls), `bootstrap.specDist` with the round tripper's `transport.peerRtOkP Q`.
The interim axiom `bootstrap.wp_proof_dist`'s statement; at `Q := httpPredsLit` it is `bootstrap.specDist`
(`bootstrap.wp_proof_dist_lit`, `BootstrapLitLinked.lean`).
(#94 pin32 G3, 2026-12-17) The `Prt` slot is marked `callerSupplied`, as in `bootstrap.specOneQ`: the hypothesis
`bootstrap.rtQ Q`'s round-tripper fact, passed through unchanged. -/
abbrev bootstrap.specDistQ [π : Net.NetProtoGS] : Prop :=
  ∀ Q : http.HttpPreds GF, bootstrap.rtQ (GF := GF) (hG := hG) Q → bootstrap.peerGetQ (GF := GF) (hG := hG) Q →
    bootstrap.specDist (GF := GF) (hG := hG) (Prt := fun rt => callerSupplied (transport.peerRtOkP Q rt))

end spec

end EtcdGrove
end Perennial
