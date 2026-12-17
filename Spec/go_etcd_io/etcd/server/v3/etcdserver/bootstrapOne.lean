/-
**`bootstrap(cfg)` at a one-member initial cluster of one peer URL** (the interim bootstrap axiom's
statement, 2026-11-24; `notes/decisions.md`, "The interim bootstrap axiom at one member"). Lean-first.

`bootstrap.spec` (claim #34's, `bootstrap.lean` beside this file) restricted to the initial clusters
the one-member examples start (`etcdstart.urls1`): the initial cluster's map has the one entry
`cfg.Name`, and that entry one peer URL. The body is `bootstrap.spec`'s, word for word, under these two
more premises, so `bootstrap.spec` implies it (`bootstrap.specOne_of_spec`,
`Proof/.../etcdserver/BootOneDefs.lean`): when #34 proves `bootstrap.spec` the interim axiom
`bootstrap.wp_proofOne` becomes that theorem applied to `bootstrap.wp_proof`'s linked result.

Why the restriction (found 2026-11-24, `notes/specs-only/ledger.md`): at a wider initial cluster
`bootstrap` does what `bootstrap.spec` does not allow. With two or more peer URLs in this member's entry,
`advertiseMatchesCluster` (`config.go:249-251`, through `VerifyBootstrap`) sorts the map's own slice in
place (`urls.Sort()`, `URLs.Sort` is `sort.Sort(us)`, `client/pkg/types/urls.go:72`), which
`bootCfgRO`'s persistent `sl ↦*□ U.initURLs k` says is never written; with another member,
`isMemberBootstrapped` (`cluster_util.go:41-42`) sends `GET <peer>/members` through the round tripper
(`getClusterFromRemotePeers`, `:80-82`), a request no protocol of the peer's was asked to accept. At
one member with one URL neither happens: `Sort` of one element swaps nothing, and
`getRemotePeerURLs` (`:131-141`) returns no URL, so `getClusterFromRemotePeers` sends nothing.

(2026-11-25, `notes/axiom-review/transport-emptycn.md`) Peer TLS with no certificate: `bootCfgOk`, in the
precondition, now carries `transport.tlsEmpty cfg.PeerTLSInfo'` (Go's `PeerTLSInfo.Empty()`), inherited
from `bootstrap.spec`. `bootstrap`'s round tripper (`bootstrap.go:72`, `rafthttp.NewRoundTripper(cfg.PeerTLSInfo,
...)`) is `transport.NewTimeoutTransport`'s, whose `ClientConfig` can panic with `EmptyCN` and a
certificate (`issues/etcd-transport-emptycn-cert-reread-panic.md`); until then this axiom covered that
case. `etcdstart/common.go` leaves `PeerTLSInfo` zero, so the member's configuration meets it.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrap
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootFsCtx
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootHttpQ

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [MemStorReg GF]

/-- **`bootstrap.spec` at a one-member initial cluster of one peer URL** (see the file header): the
initial cluster's map is the one entry `cfg.Name` (some slice), whose URLs are one URL; otherwise
`bootstrap.spec`'s premises, precondition and post, unchanged. (#85, 2026-12-10) First premise, `bootFs.fsCtx.law`: the program has the file
extension's instances with `FsNoErrAll`, which the success arm's `bootOk` (through `backend.onFs`) states. -/
abbrev bootstrap.specOne (Prt : GoInterface → IProp GF := transport.peerRtOk) : Prop :=
  -- (#85 fsCtx, 2026-12-10, the ledger's entry of that date) the program has the file extension's instances with
  -- `FsNoErrAll` (the deployment's environment fact): the success arm's `bootOk` reaches `backend.onFs`
  bootFs.fsCtx.law (GF := GF) →
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft) (N : Nat)
    (Lk : TLink GF) (Ir : backend.BNames → IProp GF) (rd : Bool),
  -- the restriction: one member, one peer URL
  (∃ sl : GoSlice, U.initMap = GMap.insert cfg.Name' sl ∅) → (U.initURLs cfg.Name').length = 1 →
  cfg.UnsafeNoFsync' = false → bootGo.idRaftOk cfg U → bootGo.urlsNe U →
  bootGo.bootURLsPlain U →
  crypto.fips140.GodebugFips140Off → bootGo.initMapOk U cfg.InitialClusterToken' →
  γ.vs = bootGo.ps U cfg.InitialClusterToken' →
  (∃ bl : List LogEntry, BootLog (bootGo.ps U cfg.InitialClusterToken')
    (bootGo.ctxs U cfg.InitialClusterToken') bl ∧ γ.boot = LogEntry.toEntries bl 0) →
  memBoot γ.boot = bootGo.memMap U cfg.InitialClusterToken' →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      ⌜bootCfgOk cfg ∧ bootCfgFresh cfg U ∧ N + 7 + bootWB ≤ backend.wbInit ∧ storage.dbOpensOk⌝ ∗
      zapLoggerOk cfg.Logger' ∗
      (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗ bootCfgRO cfg U ∗ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗
      wal.bootRes cfg ∗
      -- (keepfix (c), 2026-11-28) a committed entry of the cluster has a non-zero term (`srvTermPos`, from
      -- raft's `isCommittedLogLb_term_pos` at the caller's `isCluster`): what the backend hooks `bootstrap`
      -- builds need to keep the batch lock's resource `metaTMR γ.cl` across a save
      srvTermPos γ.cl ∗
      -- (d6 §13.10, 2026-12-05) the caller's link (its boot part) and row (at every backend's names):
      -- `bootstrap` puts the link into the apply protocol's invariant and the row into the boot backend's
      -- batch-lock resource
      Lk.B ∗ (∀ γB : backend.BNames, Ir γB) }}
    (App (Val (@! bootstrap)) (Val #cfg))
  {{ (b : Loc) (err : GoInterface), RET (PairV #b #err);
      ⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
        bootOk cfg γ (bootGo.id cfg U) (bootGo.ctxs U cfg.InitialClusterToken') N
          (bootGo.dir U cfg.InitialClusterToken') b (Lk := Lk) (rd := rd) (Ir := Ir) (Prt := Prt) }}

/-- **`bootstrap.specOne` for every reading of the HTTP boundary's predicates** (etcd-grove#94 pinH, interp-reach,
2026-12-16; ledger of that date, "bootstrap axioms over `Q`"): for every `Q : http.HttpPreds GF` at which
`transport.NewTimeoutTransport`'s body meets its spec (`transport.NewTimeoutTransport.implSpecP`, the net/http axiom
`transport.NewTimeoutTransport.implOk`'s statement at `Q`), `bootstrap.specOne` with the bootstrapped round tripper's
`transport.peerRtOkP Q` in place of `transport.peerRtOk`. The interim axiom `bootstrap.wp_proofOne`'s statement: it names
none of the sealed opaques and reaches none through its definitions (pin gate G-6), and at `Q := httpPredsLit` with
`implOk` it is `bootstrap.specOne` (`bootstrap.wp_proofOne_lit`, `BootstrapLitLinked.lean`). True of Go for every such
`Q`: at one member `bootstrap` sends nothing on its round tripper (`getRemotePeerURLs` returns no URL), so all it knows
of `prt` is what `NewTimeoutTransport` returned, and it only stores it (`bootstrappedServer.prt`).
(#94 pin32 G3, 2026-12-17, ledger) The `Prt` slot is marked `callerSupplied` (`callerSupplied P := P`, meaning unchanged):
`transport.peerRtOkP Q` of the returned round tripper is the hypothesis `bootstrap.rtQ Q`'s fact about the transport
`NewTimeoutTransport` returns (`bootstrap.go:71-72`), passed through unchanged, so its claims about the round tripper's
errors (`Error`/`Is`/`Unwrap`, `errStrOk`) are that hypothesis's (`transport.NewTimeoutTransport.implOk`, witnessed in
`Proof/net/http/WitTransport.lean`), not this axiom's; the pin gate reports them `cs`. -/
abbrev bootstrap.specOneQ : Prop :=
  ∀ Q : http.HttpPreds GF, bootstrap.rtQ (GF := GF) (hG := hG) Q →
    bootstrap.specOne (GF := GF) (hG := hG) (Prt := fun rt => callerSupplied (transport.peerRtOkP Q rt))

end spec

end EtcdGrove
end Perennial
