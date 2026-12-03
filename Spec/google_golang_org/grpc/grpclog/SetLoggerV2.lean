/-
`grpclog.SetLoggerV2(l)` (`google.golang.org/grpc/grpclog`, `loggerv2.go`, translated with its body): it
sets grpc's logger (a package variable of grpc's); the spec says it returns, for a logger whose dynamic
type is not grpc's `*componentData`. `etcd3`'s `init` (`logger.go`) calls it with a `klogWrapper`. Until
2026-12-02 the trust boundary: an axiom. Lean-first (no Rocq
counterpart).

(prove-grpcsmall, 2026-11-20) Its premise was `True`, which is false: grpc v1.84.0's `SetLoggerV2`
(`grpclog/loggerv2.go:35-41`) panics ("cannot use component logger as grpclog logger") when `l` is a
`*componentData`, which the exported `grpclog.Component(name)` returns. The premise now excludes that
dynamic type (a nil `l` returns: the type assertions are comma-ok); `notes/axiom-review/setloggerv2.md`,
`notes/specs-only/ledger.md`.

(#81 D6, 2026-12-02) Proved over its body (`Proof/google_golang_org/grpc/grpclog/SetLoggerV2.lean`), which
stores `l` in `grpclog/internal`'s package variables `LoggerV2Impl` and `DepthLoggerV2Impl`; those are
hook cells in an init-time invariant (`grpclog/internal`'s fact), which a holder of a package
initializer's state opens for the stores. So the pre takes `isPkgInit grpclog` and a package
initializer's state (`EtcdGrove.ownInitLb g σ0`), which the post gives back (as SpecPlan's
`isPkgInit grpclog`); the ledger's "`grpclog.SetLoggerV2`'s pre names the logger cells (#81 D6)". Not
mutex-protected, as grpc says: "should be called before any gRPC functions"; its one caller is k8s
`etcd3`'s `init`.
-/
module

public import GeneratedProof.google_golang_org.grpc.grpclog
public import Proof.go_etcd_io.etcd.cache.v3.Base
public import Proof.runtime.PkgInit

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev grpclog.SetLoggerV2.spec : Prop :=
  ∀ (l : GoInterface) (g : GoString → IProp GF) (σ0 : GMap GoString Bool),
  (∀ v : val, l ≠ interface.mkOk
    (go.GoType.PointerType google_golang_org.grpc.grpclog.componentData.ty) v) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.grpclog ∗ EtcdGrove.ownInitLb g σ0 }}
    (App (Val (@! google_golang_org.grpc.grpclog.SetLoggerV2)) (Val #l))
  {{ RET #(); EtcdGrove.ownInitLb g σ0 }}

end spec

end EtcdGrove
end Perennial
