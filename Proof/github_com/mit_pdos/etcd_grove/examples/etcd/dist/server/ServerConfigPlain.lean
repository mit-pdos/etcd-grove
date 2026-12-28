/- Lean-first (no Rocq counterpart).

# `serverConfig` without a discovery service

`serverConfig.specPlain`: `serverConfig.spec` at a configuration whose `Discovery` is nil, in the form the members' starts use.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.serverConfig

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace server

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section plain
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]

/-- **`serverConfig(cv, lg)` without a discovery service**: the member's configuration is `memberCfg`, its initial cluster
all of `pl`. -/
abbrev serverConfig.specPlain : Prop :=
  ∀ (cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config)
    (pl : List github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Peer) (lg : Loc),
  (pl.map (·.Name')).Nodup → cv.Discovery' = slice.nil →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
      cv.Cluster' ↦*□ pl ∗ zapLoggerOk lg }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.serverConfig)) (Val #cv))
      (Val #lg))
  {{ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig), RET #cfg;
      ∃ (cluster : Loc) (M : GMap GoString GoSlice) (pu cu : GoSlice) (fgp : Loc),
      ⌜cfg = memberCfg cv lg cluster pu cu (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp) ∧ fgp ≠ null ∧
        ∀ n, (M.lookup n).isSome ↔ n ∈ pl.map (·.Name')⌝ ∗
      cluster ↦$□ M ∗ ([∗map] n ↦ sl ∈ M, sl ↦*□ iuP pl n) ∗
      pu ↦*□ [httpURL cv.Peer'] ∗ cu ↦*□ [httpURL cv.Client'] ∗
      isFeatureGate (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp) ∗
      -- (#99 boot, 2026-12-19) the corruption checks' features as `cv` sets them (`featureGate`)
      featureIs (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp)
        go!"InitialCorruptCheck" cv.InitialCorruptCheck' ∗
      featureIs (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp)
        go!"CompactHashCheck" (decide (0 < sint.Z cv.CompactHashCheckTime')) ∗
      featureIs (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp) go!"LeaseCheckpoint" false ∗
      featureIs (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp) go!"NonBlockingDefrag" (!cv.BlockingDefrag') }}

theorem serverConfig.plain (h : serverConfig.spec (GF := GF) (hG := hG)) :
    serverConfig.specPlain (GF := GF) (hG := hG) := by
  intro cv pl lg hnd hnil
  iintro %Φ ⟨#Hp, #Hcl, #Hlg⟩ HΦ
  iapply (h cv pl lg [] hnd) $$ []
  · iframe #
    rw [hnil]
    iapply ownSlice_nil
  iintro !> %cfg ⟨%cluster, %M, %pu, %cu, %fgp, %sec, %au, %Hc, H1, H2, H3, H4, H5, H6, H7, H8, H9, -⟩
  iapply HΦ
  iexists cluster, M, pu, cu, fgp
  iframe
  ipureintro
  refine ⟨Hc.1.trans ?_, Hc.2.1, ?_⟩
  · simp only [discoveryCfgOf, ↓reduceIte]; rfl
  · simpa only [clusterKept, ↓reduceIte] using Hc.2.2

end plain

end server
end etcd_dist
end EtcdGrove
end Perennial
