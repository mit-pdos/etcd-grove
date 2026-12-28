/-
**The axiom of `(*ServerMetrics).InitializeMetrics` before and after `EnableTracing`'s new rule** (#102, "A1", 2026-12-25; Lean-first, no Rocq counterpart): a check for the
reviewers of the axiom (`grpc_prometheus.ServerMetrics.InitializeMetrics.implOk`, `ImplOk.lean`), used by no proof.

Its text did not change, but the server being built, `grpcSrvNew`, has `tracingOff` as one more conjunct, in the precondition and in the postcondition. `tracingOff` is persistent, so the new
statement follows from the old one by framing (`grpc_prometheus.ServerMetrics.InitializeMetrics.implSpec_of_old`), for any body.
-/
module

public import Proof.github_com.grpc_ecosystem.go_grpc_middleware.providers.prometheus.ImplOk

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section old
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `grpcSrvNew`, its old text. -/
def grpcSrvNewOld (gs : Loc) (ics sics : List GoFunc) (svcs : List GoString)
    (regs sregs : List (GoString × GoFunc × GoInterface)) : IProp GF :=
  iprop(∃ (so : google_golang_org.grpc.serverOptions) (sh : GoInterface) (lis conns svm cv q d : Loc)
      (rs : List GrpcSrvReg) (ils : List Loc) (M : GMap GoString Loc),
    structFieldRef google_golang_org.grpc.Server go!"opts" gs ↦ so ∗ srvOptsIs so sh ics sics ∗
    structFieldRef google_golang_org.grpc.Server go!"statsHandler" gs ↦ sh ∗
    (∃ γm, sync.isMutex γm (structFieldRef google_golang_org.grpc.Server go!"mu" gs) (BI.pure True : IProp GF)) ∗
    structFieldRef google_golang_org.grpc.Server go!"lis" gs ↦ lis ∗
    ownMap lis (DFrac.own 1) (∅ : GMap GoInterface Bool) ∗
    structFieldRef google_golang_org.grpc.Server go!"conns" gs ↦ conns ∗
    ownMap conns (DFrac.own 1) (∅ : GMap GoString Loc) ∗
    structFieldRef google_golang_org.grpc.Server go!"serve" gs ↦ false ∗
    structFieldRef google_golang_org.grpc.Server go!"drain" gs ↦ false ∗
    structFieldRef google_golang_org.grpc.Server go!"cv" gs ↦ cv ∗
    sync.isCond cv (interface.mk (go.GoType.PointerType _root_.Perennial.sync.Mutex.ty)
      #(structFieldRef google_golang_org.grpc.Server go!"mu" gs)) ∗
    structFieldRef google_golang_org.grpc.Server go!"services" gs ↦ svm ∗
    ownMap svm (DFrac.own 1) M ∗
    structFieldRef google_golang_org.grpc.Server go!"events" gs ↦ GoInterface.nil ∗
    structFieldRef google_golang_org.grpc.Server go!"quit" gs ↦ q ∗
    srvEventIs q ∗
    structFieldRef google_golang_org.grpc.Server go!"done" gs ↦ d ∗
    srvEventIs d ∗
    structFieldRef google_golang_org.grpc.Server go!"serveWG" gs ↦ (zero_val _root_.Perennial.sync.WaitGroup) ∗
    structFieldRef google_golang_org.grpc.Server go!"handlersWG" gs ↦ (zero_val _root_.Perennial.sync.WaitGroup) ∗
    ⌜svcs = rs.map (·.sn) ∧ svcs.Nodup ∧ ils.length = rs.length ∧
      (∀ n : GoString, M !! n = map.lookupL n (svcs.zip ils)) ∧
      regs = rs.flatMap (fun r => descRegs r.sn r.mds r.ss) ∧
      sregs = rs.flatMap (fun r => descSRegs r.sn r.sds r.ss) ∧
      ∀ r ∈ rs, ∀ sd ∈ r.sds, sd.ClientStreams' = true ∨ sd.ServerStreams' = true⌝ ∗
    [∗list] r; il ∈ rs; ils, srvRegIs gs r il)

/-- The new text is the old one and `tracingOff`. -/
theorem grpcSrvNew_eq (gs : Loc) (ics sics : List GoFunc) (svcs : List GoString) (regs sregs : List (GoString × GoFunc × GoInterface)) :
    grpcSrvNew (GF := GF) gs ics sics svcs regs sregs = iprop(tracingOff ∗ grpcSrvNewOld gs ics sics svcs regs sregs) := rfl

/-- `grpc_prometheus.ServerMetrics.InitializeMetrics.implSpec` over the old `grpcSrvNew`. -/
abbrev grpc_prometheus.ServerMetrics.InitializeMetrics.implSpecOld (impl : val) : Prop :=
  ∀ (m gs : Loc) (ics sics : List GoFunc) (svcs : List GoString)
    (regs sregs : List (GoString × GoFunc × GoInterface)),
  {{ promSrvMetrics (GF := GF) m ∗ grpcSrvNewOld gs ics sics svcs regs sregs }}
    (App (App (Val impl) (Val #m))
      (Val #(interface.mkOk (go.GoType.PointerType google_golang_org.grpc.Server.ty) #gs : GoInterface)))
  {{ RET #(); grpcSrvNewOld gs ics sics svcs regs sregs }}

/-- **The axiom's statement follows from the old one.** -/
theorem grpc_prometheus.ServerMetrics.InitializeMetrics.implSpec_of_old (impl : val)
    (h : grpc_prometheus.ServerMetrics.InitializeMetrics.implSpecOld (GF := GF) (hG := hG) impl) :
    grpc_prometheus.ServerMetrics.InitializeMetrics.implSpec (GF := GF) (hG := hG) impl := by
  intro m gs ics sics svcs regs sregs
  rw [grpcSrvNew_eq]
  iintro %Φ ⟨Hm, #Ht, Hs⟩ HΦ
  iapply (h m gs ics sics svcs regs sregs) $$ [Hm Hs]
  · iframe
  inext
  iintro Hs
  iapply HΦ
  iframe Hs Ht

end old

end EtcdGrove
end Perennial
