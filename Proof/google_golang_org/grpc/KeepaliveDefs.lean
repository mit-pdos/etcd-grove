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
it again (only grpc's own tests do). `internal`'s package fact (`internalInit`) does not say so: the proof of its initializer drops the cell. -/
def grpc.keepaliveMinIs (v : _root_.Perennial.time.Duration) : IProp GF :=
  iprop(globalAddr _root_.Perennial.google_golang_org.grpc.internal.KeepaliveMinServerPingTime ↦□ v)

instance grpc.keepaliveMinIs_persistent (v : _root_.Perennial.time.Duration) : Persistent (grpc.keepaliveMinIs (GF := GF) (hG := hG) v) := by
  unfold grpc.keepaliveMinIs; infer_instance

/-- The parameters `grpc.KeepaliveParams` sets for `kp`: a ping time above zero is at least the minimum `v`. -/
def grpc.keepaliveSet (v : _root_.Perennial.time.Duration) (kp : google_golang_org.grpc.keepalive.ServerParameters) :
    google_golang_org.grpc.keepalive.ServerParameters :=
  if 0 < sint.Z kp.Time' ∧ sint.Z kp.Time' < sint.Z v then { kp with Time' := v } else kp

/-- **The `grpc.ServerOption` `o` sets the server's keepalive parameters to `kp`**, and nothing else (persistent): the shape of `grpcSrvOpt`.

It is not one of `grpcSrvOpt`'s kinds, and not `.neutral`: `srvOptsSameBut` fixes the keepalive parameters, as some of their values make a connection's
goroutine panic (a `MaxConnectionAge` that is negative or 1 to 9 ns). So `grpc.NewServer.spec` does not take this option. -/
def grpc.keepaliveOpt (o : GoInterface) (kp : google_golang_org.grpc.keepalive.ServerParameters) : IProp GF :=
  iprop(∃ (l : Loc) (f : GoFunc),
    ⌜o = interface.mkOk (go.GoType.PointerType google_golang_org.grpc.funcServerOption.ty) #l⌝ ∗
    l ↦□ google_golang_org.grpc.funcServerOption.mk f ∗
    □ ∀ (p : Loc) (so : google_golang_org.grpc.serverOptions) (Φ : val → IProp GF),
      p ↦ so -∗ ▷ (p ↦ { so with keepaliveParams' := kp } -∗ Φ #()) -∗ WP (App (Val #f) (Val #p)) {{ Φ }})

instance grpc.keepaliveOpt_persistent (o : GoInterface) (kp : google_golang_org.grpc.keepalive.ServerParameters) :
    Persistent (grpc.keepaliveOpt (GF := GF) (hG := hG) o kp) := by
  unfold grpc.keepaliveOpt; infer_instance

end defs

end EtcdGrove
end Perennial
