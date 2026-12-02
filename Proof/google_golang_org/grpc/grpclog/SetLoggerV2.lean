/-
The proof of `Spec/google_golang_org/grpc/grpclog/SetLoggerV2.lean` over grpc's translated body
(`loggerv2.go:35`; until 2026-12-02 a trust-boundary axiom, #81 D6):

```go
func SetLoggerV2(l LoggerV2) {
	if _, ok := l.(*componentData); ok {
		panic("cannot use component logger as grpclog logger")
	}
	internal.LoggerV2Impl = l
	internal.DepthLoggerV2Impl, _ = l.(internal.DepthLoggerV2)
}
```

The premise excludes the panic's dynamic type; the two stores are in `grpclog/internal`'s hook cells
(its fact, `grpclogInternalInit`), opened through the package initializer's state (`ownInitLb`).
-/
module

public import Spec.google_golang_org.grpc.grpclog.SetLoggerV2
public import Proof.runtime.InitInv

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : google_golang_org.grpc.grpclog.Assumptions]

theorem grpclog.SetLoggerV2.wp_proof : grpclog.SetLoggerV2.spec (GF := GF) (hG := hG) := by
  intro l g σ0 hl
  wp_start as Hown
  ihave #Hpi : isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.grpc.grpclog.internal $$ []
  · iPkgInit
  ihave #Hf : (_root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.grpclog.internal.grpclogInternalInit
      (hG := hG) : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpi
  unfold _root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.grpclog.internal.grpclogInternalInit
    _root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.grpclog.internal.loggerCells at *
  simp only [_root_.Perennial.go_etcd_io.etcd.cache.v3.google_golang_org.grpc.internal.hookCells]
  icases Hf with ⟨#Hc1, #Hc2, -⟩
  wp_auto
  -- the type assertion `l.(*componentData)` fails (the premise)
  have hne : ∀ ii : GoInterfaceOk, l = GoInterface.ok ii →
      ii.ty ≠ go.GoType.PointerType google_golang_org.grpc.grpclog.componentData.ty := by
    intro ii hii hty
    obtain ⟨t, v⟩ := ii
    simp only at hty
    subst hty
    exact hl v (by rw [hii]; try rfl)
  cases l with
  | nil =>
    try wp_auto
    wp_apply (grpcInternal.wp_store_hook (V := GoInterface) _ _ g σ0) $$ [Hc1 Hown] as Hown
    · iframe Hc1 Hown
    try wp_auto
    wp_apply (grpcInternal.wp_store_hook (V := GoInterface) _ _ g σ0) $$ [Hc2 Hown] as Hown
    · iframe Hc2 Hown
    try wp_auto
    iapply HΦ; iexact Hown
  | ok ii =>
    have hty := hne ii rfl
    try wp_auto
    simp only [hty, ↓reduceIte, decide_false]
    try wp_auto
    wp_apply (grpcInternal.wp_store_hook (V := GoInterface) _ _ g σ0) $$ [Hc1 Hown] as Hown
    · iframe Hc1 Hown
    try wp_auto
    -- `l.(internal.DepthLoggerV2)`: `l` or `nil`, as `l`'s type implements it or not
    rcases Bool.eq_false_or_eq_true
        (go.typeSetContains ii.ty google_golang_org.grpc.grpclog.internal.DepthLoggerV2.ty) with hts | hts <;>
      simp only [hts, ↓reduceIte, Bool.false_eq_true] <;>
      wp_apply (grpcInternal.wp_store_hook (V := GoInterface) _ _ g σ0) $$ [Hc2 Hown] as Hown <;>
      (try (iframe Hc2 Hown; done)) <;>
      (try wp_auto) <;>
      (iapply HΦ; iexact Hown)

end proof

end EtcdGrove
end Perennial
