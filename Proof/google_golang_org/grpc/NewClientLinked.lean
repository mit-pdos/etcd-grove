/-
`grpc.NewClient` linked over its callees' proofs (#81 nc2, 2026-12-03): the theorem `grpc.wp_NewClient`,
which the linking modules of `NewClient`'s clients (`client/v3`'s and grpcdriver's `Link`, QuePaxa's
`Replica/Results`) pass in place of the former axiom `grpc.NewClient.wp_proof`. A linking module
(`*Linked`). Lean-first (no Rocq counterpart).
-/
module

public import Proof.google_golang_org.grpc.NewClient
public import Proof.google_golang_org.grpc.ExitIdleModeLinked
public import Proof.google_golang_org.grpc.defaultDialOptions
public import Proof.google_golang_org.grpc.ClientConn__initParsedTargetAndResolverBuilder
public import Proof.google_golang_org.grpc.parseTarget
public import Proof.google_golang_org.grpc.ClientConn__getResolver
public import Proof.google_golang_org.grpc.resolver.Get
public import Proof.google_golang_org.grpc.chainUnaryClientInterceptors
public import Proof.google_golang_org.grpc.chainStreamClientInterceptors
public import Proof.google_golang_org.grpc.ClientConn__validateTransportCredentials
public import Proof.google_golang_org.grpc.ClientConn__initAuthority
public import Proof.google_golang_org.grpc.encodeAuthority
public import Proof.google_golang_org.grpc.newConnectivityStateManager
public import Proof.net.url.Results

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.Assumptions]
variable [resolver_sem : google_golang_org.grpc.resolver.Assumptions]
variable [attributes_sem : google_golang_org.grpc.attributes.Assumptions]
variable [passthrough_sem : google_golang_org.grpc.internal.resolver.passthrough.Assumptions]
variable [grpclog_sem : google_golang_org.grpc.grpclog.Assumptions]
variable [context_sem : context.Assumptions]
variable [url_sem : net.url.Assumptions]
variable [strings_sem : _root_.Perennial.strings.Assumptions]
variable [errors_sem : _root_.Perennial.errors.Assumptions]
variable [fmt_sem : _root_.Perennial.fmt.Assumptions]

/-- `grpc.NewClient` linked over its callees' proofs. -/
theorem grpc.wp_NewClient : grpc.NewClient.spec (GF := GF) (hG := hG) :=
  grpc.NewClient.wp_proof grpc.defaultDialOptions.wp_proof
    (grpc.ClientConn.initParsedTargetAndResolverBuilder.wp_proof
      (grpc.parseTarget.wp_proof _root_.Perennial.net.url.Parse.wp)
      (grpc.ClientConn.getResolver.wp_proof resolver.Get.wp_proof))
    grpc.chainUnaryClientInterceptors.wp_proof grpc.chainStreamClientInterceptors.wp_proof
    grpc.ClientConn.validateTransportCredentials.wp_proof
    (grpc.ClientConn.initAuthority.wp_proof resolver.Target.wp_Endpoint
      _root_.Perennial.strings.wp_HasPrefix grpc.encodeAuthority.wp_proof)
    grpc.newConnectivityStateManager.wp_proof
    (grpc.internal.resolver.passthrough.passthroughBuilder.Build.wp_proof resolver.Target.wp_Endpoint
      (grpc.internal.resolver.passthrough.passthroughResolver.start.wp_proof resolver.Target.wp_Endpoint)
      grpc.internal.resolver.passthrough.passthroughResolver.ResolveNow.wp_proof
      grpc.internal.resolver.passthrough.passthroughResolver.Close.wp_proof
      _root_.Perennial.errors.wp_New)

end linked

end EtcdGrove
end Perennial
