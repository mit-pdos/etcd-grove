/- Lean-first (no Rocq counterpart).

# `bootstrap`'s first start in crash mode over the keep slot: `bootstrap.specFirstK` (hNS H7)

(hNS H7, 2026-12-09; decided by coordinator-E #84 7547097146, ledger "H7 specFirstK".) The spec H7 proves
(`bootstrap.wp_proofFirstK`) and dist uses to discharge theorem A's open law `bootstrap.firstK.law`
(`dist/BootFirstK.lean`): `bootstrapContractK` (`FirstContractK.lean`, frame `emp`) at every keep slot, from the
package's initialization and the peers' network `bootNetOk` (N5), at `bootstrap.spec`'s premises (but
`cfg.UnsafeNoFsync' = false`, which the contract's `bootCfgOk` gives), for the slot's file extension `X` when no
file-system step fails (`backend.FsNoErrAll`, ledger "hNS H7 composition: F3"). As `bootstrap.specCrashContract`
(`bootstrapRestartBranch.lean`): `isPkgInit ⊢ contract`. `bootNetOk` is a wand argument (persistent, so usable
under the contract's `□`); its `∃ H` stays in the logic, where the dist caller gets it from `bootRTOk`
(`etcd_dist.bootNetOk_of_bootRTOk`).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrap
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.FirstContractK
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootNet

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

/-- (hNS H7) **`bootstrap`'s first start in crash mode, over the keep slot**: at `bootstrap.spec`'s premises (but
`cfg.UnsafeNoFsync' = false`, which the contract's `bootCfgOk` gives), for the file extension `X` of the slot when
no file-system step fails (`backend.FsNoErrAll`, ledger "hNS H7 composition: F3"), from the package's
initialization and the peers' network `bootNetOk` (N5), `bootstrapContractK` (frame `emp`) at every keep slot. -/
abbrev bootstrap.specFirstK : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs) (γ : SrvRaft) (N : Nat)
    (X : SrvKeepCtx) (L : GooseLocalGS GF) (γph γt : GName) (kr : SrvKeepKey GF)
    (KbL KbcL : GooseLocalGS GF → SrvKN GF → IProp GF),
  (letI := X.ext; backend.FsNoErrAll) →
  -- `bootstrap.spec`'s premises
  bootGo.idRaftOk cfg U → bootGo.urlsNe U → bootGo.bootURLsPlain U →
  crypto.fips140.GodebugFips140Off → bootGo.initMapOk U cfg.InitialClusterToken' →
  γ.vs = bootGo.ps U cfg.InitialClusterToken' →
  (∃ bl : List LogEntry, BootLog (bootGo.ps U cfg.InitialClusterToken')
    (bootGo.ctxs U cfg.InitialClusterToken') bl ∧ γ.boot = LogEntry.toEntries bl 0) →
  memBoot γ.boot = bootGo.memMap U cfg.InitialClusterToken' →
  ⊢ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver -∗
    (∃ H : http.HttpNet GF, bootNetOk H cfg U) -∗
    bootstrapContractK (GF := GF) iprop(emp) cfg U γ (bootGo.id cfg U) (bootGo.ctxs U cfg.InitialClusterToken') N
      (bootGo.dir U cfg.InitialClusterToken') X L γph γt kr KbL KbcL

end spec

end EtcdGrove
end Perennial
