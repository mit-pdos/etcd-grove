/-
The comparable side of each interface comparison an axiom's translated body can reach
(`../translated-bodies.md`, "Interface `==`"): `CheckComparable`, which `==` runs when both dynamic
types are equal, steps at it. And two preconditions that exclude the comparisons of two unknown
interfaces. Not a module of the tree: `lake env lean FILE`, after building its imports.
-/
import Proof.google_golang_org.grpc.InvDial
import Proof.google_golang_org.grpc.InvGrpcRun
import Proof.context.WithValue
import GeneratedProof.syscall

namespace Perennial
namespace EtcdGrove
open Iris Iris.BI

section types
variable [GooseExts] [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions] [go.Semantics]

-- the keys `context.WithValue.wp_core` admits
example [go_etcd_io.etcd.server.v3.auth.Assumptions] :
    ⟦CheckComparable go_etcd_io.etcd.server.v3.auth.AuthenticateParamIndex.ty, #()⟧ ⤳ #() := by infer_instance
example [go_etcd_io.etcd.server.v3.auth.Assumptions] :
    ⟦CheckComparable go_etcd_io.etcd.server.v3.auth.AuthenticateParamSimpleTokenPrefix.ty, #()⟧ ⤳ #() := by infer_instance
example [go_etcd_io.etcd.pkg.v3.traceutil.Assumptions] :
    ⟦CheckComparable go_etcd_io.etcd.pkg.v3.traceutil.StartTimeKey.ty, #()⟧ ⤳ #() := by infer_instance
example [go_etcd_io.etcd.pkg.v3.traceutil.Assumptions] :
    ⟦CheckComparable go_etcd_io.etcd.pkg.v3.traceutil.TraceKey.ty, #()⟧ ⤳ #() := by infer_instance
example [go_etcd_io.etcd.client.v3.Assumptions] :
    ⟦CheckComparable go_etcd_io.etcd.client.v3.keepAliveCtxKey.ty, #()⟧ ⤳ #() := by infer_instance
-- any pointer: `&cancelCtxKey`, a `*TCPListener`, an `errors.New` value, a type token
example (t : go.GoType) : ⟦CheckComparable (go.GoType.PointerType t), #()⟧ ⤳ #() := by infer_instance
-- `context.DeadlineExceeded`, `syscall.Errno`
example [_root_.Perennial.context.Assumptions] :
    ⟦CheckComparable _root_.Perennial.context.deadlineExceededError.ty, #()⟧ ⤳ #() := by infer_instance
example [_root_.Perennial.syscall.Assumptions] :
    ⟦CheckComparable _root_.Perennial.syscall.Errno.ty, #()⟧ ⤳ #() := by infer_instance
end types

section pre
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]

/-- `Serve`'s listener, the key of its map, is a pointer in the first two forms of the right to serve. (Since 2026-12-24 there
is a third, `grpcServeTokLis`, of a listener of any type: its `lisServe` holds that the listener compares with itself.) -/
theorem serve_listener_ptr (gs : Loc) (lis : GoInterface) (a : GoString) (Svc : GrpcSvc GF) :
    grpcServeTokAt (GF := GF) gs lis a Svc ∨ grpcServeTokOn (GF := GF) gs lis a Svc ⊢
      ⌜∃ t : Loc, lis = interface.mkOk (go.GoType.PointerType _root_.Perennial.net.TCPListener.ty) #t⌝ := by
  unfold grpcServeTokAt grpcServeTokOn netListenerOpen netListenerOpenOn
  iintro (⟨%c, %svcs, -, ⟨%hx, %t, %lv, %x, %h, -⟩, -⟩ | ⟨%c, %svcs, -, ⟨%hx, %t, %lv, %x, %h, -⟩, -⟩)
  · ipureintro; exact ⟨t, h⟩
  · ipureintro; exact ⟨t, h⟩

/-- An address a resolver may report has no `Metadata` and no attributes, the operands `Address.Equal` compares. -/
example (addrs : List GoString) (a : google_golang_org.grpc.resolver.Address) (h : grpcAddrIn addrs a) :
    a.Attributes' = null ∧ a.BalancerAttributes' = null ∧ a.Metadata' = GoInterface.nil := h.2
end pre

#print axioms serve_listener_ptr
end EtcdGrove
end Perennial
