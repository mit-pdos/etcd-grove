/-
`bootstrapNewClusterNoWAL(cfg, prt)` (`bootstrap.go:379-414` at the etcd pin; claim #34, stage 2,
2026-11-25: translated with its body, `bootstrapCluster`'s callee). Lean-first. Its vocabulary:
`BootParts.lean` (`clusterBuilt`) and `BootValues.lean` (`bootGo`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootSrc
public import Spec.errors.ErrOf
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootNet

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`bootstrapNewClusterNoWAL(cfg, prt)` at a first start of a new cluster**: `bootstrapCluster`'s
spec (`bootstrapCluster.spec`, whose case `bwal == nil && cfg.NewCluster` this is). (hNS H7, N5, the ledger's entry
of 2026-12-08) The round tripper is `rafthttp.NewRoundTripper`'s (`transport.peerRtOk`: an `*http.Transport`), and the
other members' peer addresses are set up on some network `H` (`bootNetOk`), to which `isMemberBootstrapped`
(`isMemberBootstrapped.spec`, over `getClusterFromRemotePeers`) sends `GET /members`; until N5 a bare
`http.roundTripperOk H prt`, which gave no right to those GETs. -/
abbrev bootstrapNewClusterNoWAL.spec : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (H : http.HttpNet GF)
    (prt : GoInterface),
  bootCfgFresh cfg U → bootGo.bootURLsPlain U → crypto.fips140.GodebugFips140Off →
  bootGo.initMapOk U cfg.InitialClusterToken' →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      zapLoggerOk cfg.Logger' ∗ bootCfgRO cfg U ∗ transport.peerRtOk prt ∗ bootNetOk H cfg U }}
    (App (App (Val (@! bootstrapNewClusterNoWAL)) (Val #cfg)) (Val #prt))
  {{ (c : Loc) (err : GoInterface), RET (PairV #c #err);
      ⌜err ≠ GoInterface.nil⌝ ∨ ⌜err = GoInterface.nil⌝ ∗
      ∃ bc : bootstrappedCluster, c ↦ bc ∗
        ⌜bc.nodeID' = bootGo.id cfg U ∧ bc.remotes' = slice.nil ∧ bootGo.membersOk cfg U⌝ ∗
        clusterBuilt bc.cl' U cfg }}

/-- `spec` with `Er` of the error in the place of `err ≠ nil` (`Spec/errors/ErrOf.lean`; p2-su-err): at `errNe` it is
`spec`, at `errReadable` its error is one a program can read. -/
abbrev bootstrapNewClusterNoWAL.specErr (Er : GoInterface → IProp GF) : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (H : http.HttpNet GF)
    (prt : GoInterface),
  bootCfgFresh cfg U → bootGo.bootURLsPlain U → crypto.fips140.GodebugFips140Off →
  bootGo.initMapOk U cfg.InitialClusterToken' →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      zapLoggerOk cfg.Logger' ∗ bootCfgRO cfg U ∗ transport.peerRtOk prt ∗ bootNetOk H cfg U }}
    (App (App (Val (@! bootstrapNewClusterNoWAL)) (Val #cfg)) (Val #prt))
  {{ (c : Loc) (err : GoInterface), RET (PairV #c #err);
      Er err ∨ ⌜err = GoInterface.nil⌝ ∗
      ∃ bc : bootstrappedCluster, c ↦ bc ∗
        ⌜bc.nodeID' = bootGo.id cfg U ∧ bc.remotes' = slice.nil ∧ bootGo.membersOk cfg U⌝ ∗
        clusterBuilt bc.cl' U cfg }}

/-- **`bootstrapNewClusterNoWAL(cfg, prt)` with the members given or discovered**: at the configuration's own initial cluster
`U0`, and the cluster `U` of `bootSrc cfg U0 U`, which is lent. The checks and the question to the other members are at
`U0` (with discovery, this member alone: no question); the cluster it makes is `U`'s. `specErr` is the case `U0 = U` with no
endpoints. `Er` is of the error; `D` says whether discovery is covered (`Er` of a discovery error is not proved for every
`Er`). -/
abbrev bootstrapNewClusterNoWAL.specSrcErr (Er : GoInterface → IProp GF) (D : Prop) : Prop :=
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U0 U : BootURLs) (H : http.HttpNet GF)
    (prt : GoInterface),
  bootCfgNew cfg U0 → (cfg.DiscoveryCfg'.ConfigSpec'.Endpoints'.len ≠ W64 0 → D) → bootGo.bootURLsPlain U0 →
  crypto.fips140.GodebugFips140Off → bootGo.initMapOk U0 cfg.InitialClusterToken' →
  bootGo.initMapOk U cfg.InitialClusterToken' →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      zapLoggerOk cfg.Logger' ∗ bootCfgRO cfg U0 ∗ transport.peerRtOk prt ∗ bootNetOk H cfg U0 ∗ bootSrc cfg U0 U }}
    (App (App (Val (@! bootstrapNewClusterNoWAL)) (Val #cfg)) (Val #prt))
  {{ (c : Loc) (err : GoInterface), RET (PairV #c #err); bootSrc cfg U0 U ∗
      (Er err ∨ ⌜err = GoInterface.nil⌝ ∗
      ∃ bc : bootstrappedCluster, c ↦ bc ∗
        ⌜bc.nodeID' = bootGo.id cfg U ∧ bc.remotes' = slice.nil ∧ bootGo.membersOk cfg U⌝ ∗
        clusterBuilt bc.cl' U cfg) }}

end spec

end EtcdGrove
end Perennial
