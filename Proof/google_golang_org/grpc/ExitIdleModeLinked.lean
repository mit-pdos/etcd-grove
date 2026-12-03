/-
`(*ClientConn).exitIdleMode()` linked over its callees' proofs (#81 group D stage 2, 2026-12-03): the
theorem `grpc.ClientConn.wp_exitIdleMode`, which `QuePaxa/Proof/raxos/Replica/Results.lean` passes to
`DialContext`'s proof (in place of the former axiom). A linking module (`*Linked`). Lean-first (no Rocq
counterpart).
-/
module

public import Proof.google_golang_org.grpc.ClientConn__exitIdleMode
public import Proof.google_golang_org.grpc.connectivityStateManager__updateState
public import Proof.google_golang_org.grpc.newCCResolverWrapper
public import Proof.google_golang_org.grpc.ccResolverWrapper__update
public import Proof.google_golang_org.grpc.ccResolverWrapper__UpdateState
public import Proof.google_golang_org.grpc.ccResolverWrapper__ParseServiceConfig
public import Proof.google_golang_org.grpc.parseServiceConfig
public import Proof.google_golang_org.grpc.resolver.Address__Equal
public import Proof.google_golang_org.grpc.resolver.Target__Endpoint
public import Proof.google_golang_org.grpc.attributes.Attributes__Equal
public import Proof.google_golang_org.grpc.internal.resolver.passthrough.passthroughBuilder__Build
public import Proof.google_golang_org.grpc.internal.resolver.passthrough.passthroughResolver__start
public import Proof.google_golang_org.grpc.internal.resolver.passthrough.passthroughResolver__ResolveNow
public import Proof.google_golang_org.grpc.internal.resolver.passthrough.passthroughResolver__Close
public import Perennial.Proof.sync.Link
public import Perennial.Proof.errors.Link
public import Perennial.Proof.strings.Link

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

/-- `(*resolver.Target).Endpoint` linked. -/
theorem resolver.Target.wp_Endpoint : resolver.Target.Endpoint.spec (GF := GF) (hG := hG) :=
  resolver.Target.Endpoint.wp_proof _root_.Perennial.strings.wp_TrimPrefix

/-- `(*ccResolverWrapper).update` linked. -/
theorem grpc.ccResolverWrapper.wp_update : grpc.ccResolverWrapper.update.spec (GF := GF) (hG := hG) :=
  grpc.ccResolverWrapper.update.wp_proof _root_.Perennial.sync.Mutex.wp_Lock
    _root_.Perennial.sync.Mutex.wp_Unlock
    (resolver.Address.Equal.wp_proof attributes.Attributes.Equal.wp_proof)

/-- `(*ClientConn).exitIdleMode` linked over its callees' proofs. -/
theorem grpc.ClientConn.wp_exitIdleMode :
    grpc.ClientConn.exitIdleMode.spec (GF := GF) (hG := hG) :=
  grpc.ClientConn.exitIdleMode.wp_proof _root_.Perennial.sync.Mutex.wp_Lock
    _root_.Perennial.sync.Mutex.wp_Unlock _root_.Perennial.sync.rwmutex.RWMutex.wp_Lock
    _root_.Perennial.sync.rwmutex.RWMutex.wp_Unlock
    (grpc.connectivityStateManager.updateState.wp_proof _root_.Perennial.sync.Mutex.wp_Lock
      _root_.Perennial.sync.Mutex.wp_Unlock)
    grpc.newCCResolverWrapper.wp_proof
    grpc.ccResolverWrapper.wp_update
    (grpc.ccResolverWrapper.UpdateState.wp_proof grpc.ccResolverWrapper.wp_update
      _root_.Perennial.errors.wp_New)
    (grpc.ccResolverWrapper.ParseServiceConfig.wp_proof
      (grpc.parseServiceConfig.wp_proof _root_.Perennial.strings.wp_Fields _root_.Perennial.strings.wp_Join))
    (grpc.internal.resolver.passthrough.passthroughBuilder.Build.wp_proof resolver.Target.wp_Endpoint
      (grpc.internal.resolver.passthrough.passthroughResolver.start.wp_proof resolver.Target.wp_Endpoint)
      grpc.internal.resolver.passthrough.passthroughResolver.ResolveNow.wp_proof
      grpc.internal.resolver.passthrough.passthroughResolver.Close.wp_proof
      _root_.Perennial.errors.wp_New)
    _root_.Perennial.errors.wp_New

end linked

end EtcdGrove
end Perennial
