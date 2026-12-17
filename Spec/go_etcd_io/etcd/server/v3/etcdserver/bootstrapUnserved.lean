/-
**`bootstrap(cfg)` at a first start of a member of a cluster in one process, no other member's peer address served**
(the interim axiom `bootstrap.wp_proofUnserved`'s statement, 2026-11-27). Lean-first.

`bootstrap.spec` (claim #34's, `bootstrap.lean` beside this file) at `bootstrap.specDist`'s shape (one peer URL per
initial-cluster entry, this member's peer URLs its entry's, one client URL), where the other members run in the same
process and none of them serves its peer address yet (restartN's first boots: `examples/etcd/restartN`'s
`startMembers` builds every member before it serves any):
* the hosts of the other members' peer URLs are among `addrs`, numeric loopback literals (`netAddrLit`);
* the precondition lends `bootstrap` the right to listen at each address of `addrs`, reserved for HTTP
  (`http.httpAddrFree a`, `Proof/net/http/AddrNet.lean`: the claim `addrClaim a` and `a`'s net protocols net/http's),
  and the post gives it back, on an error too.

Otherwise its premises, precondition and post are `bootstrap.spec`'s, word for word.

Why the restriction (`bootstrap.specDist`'s header; the ledger, 2026-11-24): with other members, `isMemberBootstrapped`
(`cluster_util.go:41-55`) sends `GET <peer>/members` to each other member's peer URL (`getClusterFromRemotePeers`,
`:69-121`); an answer that decodes to a member list with a `null` element panics `bootstrap`
(`nonissues/etcd-bootstrap-members-null-panic.md`). With the addresses' rights held for the call, no HTTP server is
registered at them (`http.register` takes the listener's `addrClaim`) and no raw listener at them can write (their
net protocols are net/http's opaque ones), so every GET fails and `isMemberBootstrapped` answers `false`, as at one
member (`bootstrap.specOne`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrap
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootFsCtx
public import Proof.net.http.AddrNet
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

/-- **`bootstrap.spec` with every other member's peer address not served** (see the file header): one peer URL per
initial-cluster entry, this member's peer URLs its entry's, one client URL, the other entries' hosts among `addrs` (numeric loopback literals), and
the rights `http.httpAddrFree a` (`a ∈ addrs`) lent for the call; otherwise `bootstrap.spec`'s premises, precondition
and post. (#85, 2026-12-10) First premise, `bootFs.fsCtx.law`: the program has the file
extension's instances with `FsNoErrAll`, which the success arm's `bootOk` (through `backend.onFs`) states. -/
abbrev bootstrap.specUnserved (Prt : GoInterface → IProp GF := transport.peerRtOk) : Prop :=
  -- (#85 fsCtx, 2026-12-10, the ledger's entry of that date) the program has the file extension's instances with
  -- `FsNoErrAll` (the deployment's environment fact): the success arm's `bootOk` reaches `backend.onFs`
  bootFs.fsCtx.law (GF := GF) →
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)] (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft) (N : Nat)
    (Lk : TLink GF) (Ir : backend.BNames → IProp GF) (rd : Bool)
    (addrs : List GoString),
  -- the restriction: one peer URL per entry, this member's its entry's, one client URL, the others' hosts in `addrs`
  (∀ k, (U.initMap.lookup k).isSome → (U.initURLs k).length = 1) →
  U.peer = U.initURLs cfg.Name' → U.client.length = 1 →
  (∀ k, (U.initMap.lookup k).isSome → k ≠ cfg.Name' → ∀ u ∈ U.initURLs k, u.Host' ∈ addrs) →
  -- (review R1, 2026-11-28) the addresses numeric loopback literals: no proxy (`http.ProxyFromEnvironment`)
  (∀ a ∈ addrs, netAddrLit a = true) →
  -- `bootstrap.spec`'s premises
  cfg.UnsafeNoFsync' = false → bootGo.idRaftOk cfg U → bootGo.urlsNe U →
  bootGo.bootURLsPlain U →
  crypto.fips140.GodebugFips140Off → bootGo.initMapOk U cfg.InitialClusterToken' →
  γ.vs = bootGo.ps U cfg.InitialClusterToken' →
  (∃ bl : List LogEntry, BootLog (bootGo.ps U cfg.InitialClusterToken')
    (bootGo.ctxs U cfg.InitialClusterToken') bl ∧ γ.boot = LogEntry.toEntries bl 0) →
  memBoot γ.boot = bootGo.memMap U cfg.InitialClusterToken' →
  {{ -- the other members' peer addresses, not served (lent for the call)
      ([∗list] a ∈ addrs, http.httpAddrFree (hG := hG) a) ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      ⌜bootCfgOk cfg ∧ bootCfgFresh cfg U ∧ N + 7 + bootWB ≤ backend.wbInit ∧ storage.dbOpensOk⌝ ∗
      zapLoggerOk cfg.Logger' ∗
      (⌜cfg.ServerFeatureGate' = GoInterface.nil⌝ ∨ isFeatureGate cfg.ServerFeatureGate') ∗
      ⌜EtcdVerifyOff (GF := GF)⌝ ∗ bootCfgRO cfg U ∗ memStorRegAuth (∅ : GMap Loc MemStorNamesRec) ∗
      wal.bootRes cfg ∗
      -- (d6 §13.10, 2026-12-05) the caller's link (its boot part) and row (at every backend's names):
      -- `bootstrap` puts the link into the apply protocol's invariant and the row into the boot backend's
      -- batch-lock resource
      Lk.B ∗ (∀ γB : backend.BNames, Ir γB) }}
    (App (Val (@! bootstrap)) (Val #cfg))
  {{ (b : Loc) (err : GoInterface), RET (PairV #b #err);
      ([∗list] a ∈ addrs, http.httpAddrFree (hG := hG) a) ∗
      (⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
        bootOk cfg γ (bootGo.id cfg U) (bootGo.ctxs U cfg.InitialClusterToken') N
          (bootGo.dir U cfg.InitialClusterToken') b (Lk := Lk) (rd := rd) (Ir := Ir) (Prt := Prt)) }}

/-- **`bootstrap.specUnserved` for every reading of the HTTP boundary's predicates** (etcd-grove#94 pinH, interp-reach,
2026-12-16; ledger of that date, "bootstrap axioms over `Q`"; `bootstrap.specOneQ`'s docstring): at every `Q` with
`bootstrap.rtQ Q` and `bootstrap.peerGetQ Q` (the HTTP client calls of `isMemberBootstrapped`'s GETs, which this
cluster's other members make `bootstrap` send), `bootstrap.specUnserved` with the round tripper's
`transport.peerRtOkP Q`. The interim axiom `bootstrap.wp_proofUnserved`'s statement; at `Q := httpPredsLit` it is
`bootstrap.specUnserved` (`bootstrap.wp_proofUnserved_lit`). As before, the GETs' failure at unserved addresses has no
spec yet (the axiom's header): the proof that retires this axiom adds that spec, at `Q`, to these premises.
(#94 pin32 G3, 2026-12-17) The `Prt` slot is marked `callerSupplied`, as in `bootstrap.specOneQ`: the hypothesis
`bootstrap.rtQ Q`'s round-tripper fact, passed through unchanged. -/
abbrev bootstrap.specUnservedQ : Prop :=
  ∀ Q : http.HttpPreds GF, bootstrap.rtQ (GF := GF) (hG := hG) Q → bootstrap.peerGetQ (GF := GF) (hG := hG) Q →
    bootstrap.specUnserved (GF := GF) (hG := hG) (Prt := fun rt => callerSupplied (transport.peerRtOkP Q rt))

end spec

end EtcdGrove
end Perennial
