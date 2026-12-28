/-
**`GetDNSClusterNames` linked** (discovery through DNS SRV records, 2026-12-28): its proof with its callees' results, over the two
laws of `net` (`net.LookupSRV.spec`, `net.ResolveTCPAddr.spec`: hypotheses, no axiom), which is why it is not in the generated
`Link.lean`. Written by hand. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.embed.Link
public import Proof.go_etcd_io.etcd.server.v3.embed.Config__GetDNSClusterNames
public import Proof.go_etcd_io.etcd.client.pkg.v3.srv.Results
public import Proof.go_uber_org.zap.String
public import Proof.go_uber_org.zap.Strings
public import Proof.errors.Join

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt Net.netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.embed.Assumptions]

theorem embed.Config.GetDNSClusterNames.wp_linked (hLookup : net.LookupSRV.spec (GF := GF) (hG := hG))
    (hResolve : net.ResolveTCPAddr.spec (GF := GF) (hG := hG)) :
    embed.Config.GetDNSClusterNames.spec (GF := GF) (hG := hG) :=
  embed.Config.GetDNSClusterNames.wp_proof embed.Config.GetLogger.wp_proof (srv.wp_GetCluster hLookup hResolve)
    (embed.Config.getAdvertisePeerURLs.wp_proof http.wp_URLStringPlain) zap.String.wp_proof zap.Strings.wp_proof
    zap.Error.wp_proof (zap.Logger.Info.wp_proof zap.Logger.check.wp_proof
      (zapcore.CheckedEntry.Write.wp_proof zap.internal.pool.Pool.Put.wp_proof)) errors.Join.wp_proof

end linked

#print axioms embed.Config.GetDNSClusterNames.wp_linked

end EtcdGrove
end Perennial
