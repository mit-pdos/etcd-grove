/-
**`bootstrap`'s first-start contract with the members given or discovered**: what `NewServer.specGAtA` takes at
`Fr := bootCfgNew`, from `bootstrap.specSrcRd`. The configuration's own cluster is `U0`; the id, contexts and directory are
those of the cluster `U` that `bootSrc cfg U0 U`, in the frame, gives. Lean-first (discovery, 2026-12-28).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootContractMode
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootstrap

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3 go_uber_org

section contract
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [MemStorReg GF]

/-- See the file header. -/
theorem bootstrapContractFAt_src (D : Prop) (rd : Bool) (h : bootstrap.specSrcRd D rd (GF := GF) (hG := hG))
    [ThreadBoundLe GF (2 ^ 29)] [ReceiptBoundLe GF (2 ^ 60)]
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U0 U : BootURLs) (γ : SrvRaft) (N : Nat)
    (hnf : cfg.UnsafeNoFsync' = false) (hidr : bootGo.idRaftOk cfg U) (hune : bootGo.urlsNe U)
    (hD : cfg.DiscoveryCfg'.ConfigSpec'.Endpoints'.len ≠ W64 0 → D) (hU0 : bootGo.bootURLsPlain U0)
    (hfips : crypto.fips140.GodebugFips140Off) (hi0 : bootGo.initMapOk U0 cfg.InitialClusterToken')
    (hi : bootGo.initMapOk U cfg.InitialClusterToken') (hvs : γ.vs = bootGo.ps U cfg.InitialClusterToken')
    (hlog : ∃ bl : List LogEntry, BootLog (bootGo.ps U cfg.InitialClusterToken')
      (bootGo.ctxs U cfg.InitialClusterToken') bl ∧ γ.boot = LogEntry.toEntries bl 0)
    (hmem : memBoot γ.boot = bootGo.memMap U cfg.InitialClusterToken') :
    ⊢ bootstrapContractFAt (GF := GF) rd iprop(bootSrc cfg U0 U ∗ ∃ H : http.HttpNet GF, bootNetOk H cfg U0) cfg U0 γ
      (bootGo.id cfg U) (bootGo.ctxs U cfg.InitialClusterToken') N (bootGo.dir U cfg.InitialClusterToken') bootCfgNew := by
  iunfold bootstrapContractFAt
  imodintro
  iintro %Lk %Ir %Φ !> ⟨⟨Hsrc, #Hnet⟩, #Hpkg, %Hp, #Hz, Hfg, #Hv, #Hro, Hau, Hres, #Htp, HLB, HIr⟩ HΦ
  iapply (h cfg U0 U γ N Lk Ir hnf hidr hune hD hU0 hfips hi0 hi hvs hlog hmem) $$ [Hsrc Hfg Hau Hres HLB HIr]
  · iframe Hpkg Hz Hfg Hv Hro Hau Hres Htp HLB HIr Hnet Hsrc
    ipureintro; exact Hp
  inext
  iintro %b %err ⟨Hsrc, Hb⟩
  iapply HΦ
  iframe Hsrc Hnet Hb

end contract

end EtcdGrove
end Perennial
