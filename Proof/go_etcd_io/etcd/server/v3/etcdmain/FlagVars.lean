/-
The package variables that hold the values of the flags of `etcd gateway start` and `etcd grpc-proxy start`: what `etcdmain`'s two
`init` functions hand to pflag, which writes each flag's default to its variable and keeps the pointer.
-/
module

public import Proof.github_com.spf13.cobra.Defs
public import GeneratedProof.go_etcd_io.etcd.server.v3.etcdmain

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.Std map

namespace etcdmain
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.Assumptions]
variable [cobra_sem : _root_.Perennial.github_com.spf13.cobra.Assumptions]
variable [pflag_sem : _root_.Perennial.github_com.spf13.pflag.Assumptions]

/-- The variables of the flags of `newGatewayStartCommand`, with some values. -/
def gatewayVars : IProp GF :=
  iprop((∃ v : GoString, globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.gatewayListenAddr ↦ v) ∗
    (∃ v : GoString, globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.gatewayDNSCluster ↦ v) ∗
    (∃ v : GoString, globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.gatewayDNSClusterServiceName ↦ v) ∗
    (∃ v : Bool, globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.gatewayInsecureDiscovery ↦ v) ∗
    (∃ v : GoString, globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.gatewayCA ↦ v) ∗
    (∃ v : GoSlice, globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.gatewayEndpoints ↦ v) ∗
    (∃ v : _root_.Perennial.time.Duration, globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.gatewayRetryDelay ↦ v))

/-- The variables of the flags of `newGRPCProxyStartCommand`, with some values; `grpcProxyListenCipherSuites`, whose value before is the
flag's default, is still nil. -/
def proxyVars : IProp GF :=
  iprop((∃ v : GoString, globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.grpcProxyListenAddr ↦ v) ∗
    (∃ v : GoString, globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.grpcProxyDNSCluster ↦ v) ∗
    (∃ v : GoString, globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.grpcProxyDNSClusterServiceName ↦ v) ∗
    (∃ v : GoString, globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.grpcProxyMetricsListenAddr ↦ v) ∗
    (∃ v : Bool, globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.grpcProxyInsecureDiscovery ↦ v) ∗
    (∃ v : GoSlice, globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.grpcProxyEndpoints ↦ v) ∗
    (∃ v : _root_.Perennial.time.Duration, globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.grpcProxyEndpointsAutoSyncInterval ↦ v) ∗
    (∃ v : _root_.Perennial.time.Duration, globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.grpcProxyDialKeepAliveTime ↦ v) ∗
    (∃ v : _root_.Perennial.time.Duration, globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.grpcProxyDialKeepAliveTimeout ↦ v) ∗
    (∃ v : Bool, globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.grpcProxyPermitWithoutStream ↦ v) ∗
    (∃ v : GoString, globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.grpcProxyAdvertiseClientURL ↦ v) ∗
    (∃ v : GoString, globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.grpcProxyResolverPrefix ↦ v) ∗
    (∃ v : w64, globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.grpcProxyResolverTTL ↦ v) ∗
    (∃ v : GoString, globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.grpcProxyNamespace ↦ v) ∗
    (∃ v : Bool, globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.grpcProxyEnablePprof ↦ v) ∗
    (∃ v : GoString, globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.grpcProxyDataDir ↦ v) ∗
    (∃ v : w64, globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.grpcMaxCallSendMsgSize ↦ v) ∗
    (∃ v : w64, globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.grpcMaxCallRecvMsgSize ↦ v) ∗
    (∃ v : _root_.Perennial.time.Duration, globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.grpcKeepAliveMinTime ↦ v) ∗
    (∃ v : _root_.Perennial.time.Duration, globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.grpcKeepAliveInterval ↦ v) ∗
    (∃ v : _root_.Perennial.time.Duration, globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.grpcKeepAliveTimeout ↦ v) ∗
    (∃ v : GoString, globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.grpcProxyCert ↦ v) ∗
    (∃ v : GoString, globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.grpcProxyKey ↦ v) ∗
    (∃ v : GoString, globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.grpcProxyCA ↦ v) ∗
    (∃ v : Bool, globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.grpcProxyInsecureSkipTLSVerify ↦ v) ∗
    (∃ v : GoString, globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.grpcProxyListenCert ↦ v) ∗
    (∃ v : GoString, globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.grpcProxyListenKey ↦ v) ∗
    (∃ v : GoString, globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.grpcProxyListenCA ↦ v) ∗
    globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.grpcProxyListenCipherSuites ↦ slice.nil ∗
    (∃ v : Bool, globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.grpcProxyListenAutoTLS ↦ v) ∗
    (∃ v : GoString, globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.grpcProxyListenCRL ↦ v) ∗
    (∃ v : w64, globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.selfSignedCertValidity ↦ v) ∗
    (∃ v : GoString, globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.grpcProxyListenTLSMinVersion ↦ v) ∗
    (∃ v : GoString, globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.grpcProxyListenTLSMaxVersion ↦ v) ∗
    (∃ v : Bool, globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.grpcProxyEnableOrdering ↦ v) ∗
    (∃ v : GoString, globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.grpcProxyLeasing ↦ v) ∗
    (∃ v : Bool, globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.grpcProxyEnableLogging ↦ v) ∗
    (∃ v : Bool, globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.grpcProxyDebug ↦ v) ∗
    (∃ v : w32, globalAddr _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.maxConcurrentStreams ↦ v))

end etcdmain

end EtcdGrove
end Perennial
