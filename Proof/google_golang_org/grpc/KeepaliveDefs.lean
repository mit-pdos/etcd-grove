/-
What `grpc.KeepaliveParams` reads of grpc's `internal` package, and the option it returns. (real start-up P11, 2026-12-25)
-/
module

public import Proof.google_golang_org.grpc.InvGrpcServer
public import GeneratedProof.google_golang_org.grpc.keepalive

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`internal.KeepaliveMinServerPingTime` holds `v`, for good** (persistent). Go's initializer sets it to one second and no code of grpc's or etcd's writes
it again (only grpc's own tests do). `internal`'s package fact gives it (`grpc.keepaliveMinIs_of_init`). -/
def grpc.keepaliveMinIs (v : _root_.Perennial.time.Duration) : IProp GF :=
  iprop(globalAddr _root_.Perennial.google_golang_org.grpc.internal.KeepaliveMinServerPingTime ↦□ v)

/-- `internal`'s package fact has the value. -/
theorem grpc.keepaliveMinIs_of_init :
    isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.internal ⊢ grpc.keepaliveMinIs (hG := hG) (W64 1000000000) := by
  iintro #Hp
  ihave #Hi : (_root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.internal.internalInit (hG := hG) : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hp
  iunfold _root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.internal.internalInit at Hi
  icases Hi with ⟨-, -, -, -, #Hk, -⟩
  iunfold grpc.keepaliveMinIs
  iexact Hk

instance grpc.keepaliveMinIs_persistent (v : _root_.Perennial.time.Duration) : Persistent (grpc.keepaliveMinIs (GF := GF) (hG := hG) v) := by
  unfold grpc.keepaliveMinIs; infer_instance

/-- The parameters `grpc.KeepaliveParams` sets for `kp`: a ping time above zero is at least the minimum `v`. -/
def grpc.keepaliveSet (v : _root_.Perennial.time.Duration) (kp : google_golang_org.grpc.keepalive.ServerParameters) :
    google_golang_org.grpc.keepalive.ServerParameters :=
  if 0 < sint.Z kp.Time' ∧ sint.Z kp.Time' < sint.Z v then { kp with Time' := v } else kp

/-- **The `grpc.ServerOption` `o` sets the server's keepalive parameters to `kp`**, and nothing else (persistent): the shape of `grpcSrvOpt`.

`grpc.NewServer.spec` takes it for `srvKeepalive2h` only (`grpcSrvOpt_keepalive`): some values make a connection's goroutine panic
(a `MaxConnectionAge` that is negative or 1 to 9 ns). -/
def grpc.keepaliveOpt (o : GoInterface) (kp : google_golang_org.grpc.keepalive.ServerParameters) : IProp GF :=
  iprop(∃ (l : Loc) (f : GoFunc),
    ⌜o = interface.mkOk (go.GoType.PointerType google_golang_org.grpc.funcServerOption.ty) #l⌝ ∗
    l ↦□ google_golang_org.grpc.funcServerOption.mk f ∗
    □ ∀ (p : Loc) (so : google_golang_org.grpc.serverOptions) (Φ : val → IProp GF),
      p ↦ so -∗ ▷ (p ↦ { so with keepaliveParams' := kp } -∗ Φ #()) -∗ WP (App (Val #f) (Val #p)) {{ Φ }})

instance grpc.keepaliveOpt_persistent (o : GoInterface) (kp : google_golang_org.grpc.keepalive.ServerParameters) :
    Persistent (grpc.keepaliveOpt (GF := GF) (hG := hG) o kp) := by
  unfold grpc.keepaliveOpt; infer_instance

/-- At 2 hours and 20 seconds it is an option `grpc.NewServer` takes. -/
theorem grpcSrvOpt_keepalive (o : GoInterface) :
    grpc.keepaliveOpt (GF := GF) (hG := hG) o srvKeepalive2h ⊢ grpcSrvOpt o .keepalive := by
  unfold grpc.keepaliveOpt grpcSrvOpt srvOptFnOk
  exact .rfl

/-- etcd's parameters are above the minimum ping time, so `grpc.KeepaliveParams` keeps them. -/
theorem grpc.keepaliveSet_2h : grpc.keepaliveSet (W64 1000000000) srvKeepalive2h = srvKeepalive2h := by
  unfold grpc.keepaliveSet
  rw [ite_eq_right]
  intro h
  exact absurd h.2 (show ¬ sint.Z (W64 7200000000000) < sint.Z (W64 1000000000) by decide)

end defs

end EtcdGrove
end Perennial
