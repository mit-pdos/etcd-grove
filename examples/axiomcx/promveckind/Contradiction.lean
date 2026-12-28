/-
**The metric-vector axioms refute Go's converted vector** (found 2026-12-28; kept for the record and not built: the
axioms' statements it uses are gone). Over the texts of `lean` at 0a6097cf698: `NewHistogramVec` makes a vector of the
label `a`, Go converts the pointer to `*CounterVec` (the two types have one underlying struct), and
`WithLabelValues("x")` is called on it. The axioms prove that the program returns; in Go it panics, because the vector
makes a `*histogram`, which is not a `Counter` (`promveckind_test.go`). Checked with `lake env lean` in a tree that has
those axioms: `convertedVec_returns` depends on `prometheus.NewHistogramVec.implOk`,
`prometheus.CounterVec.WithLabelValues.implOk` and Lean's own axioms only.
-/
module

public import Proof.github_com.prometheus.client_golang.prometheus.NewHistogramVec
public import Proof.github_com.prometheus.client_golang.prometheus.CounterVec__WithLabelValues

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode
open _root_.Perennial.github_com.prometheus.client_golang.prometheus

variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [_root_.Perennial.github_com.prometheus.client_golang.prometheus.Assumptions]

/-- `hv := prometheus.NewHistogramVec(o, s); (*prometheus.CounterVec)(hv).WithLabelValues(lvs...)`, as goose writes it. -/
def convertedVec (o : HistogramOpts) (s lvs : GoSlice) : Expr :=
  (Let "hv" (App (App (App (Val (GoInstruction (FuncResolve NewHistogramVec []))) (Val #())) (Val #o)) (Val #s))
  (Let "cv" (App (Val (GoInstruction (Convert (go.GoType.PointerType HistogramVec.ty) (go.GoType.PointerType CounterVec.ty)))) (Var "hv"))
  (App (App (Val (GoInstruction (MethodResolve (go.GoType.PointerType CounterVec.ty) go!"WithLabelValues"))) (Var "cv")) (Val #lvs))))

omit [GooseSemantics] in
/-- The two vector types have one underlying struct, so the model converts their pointers as Go does. -/
theorem histVec_underlying :
    go.IsUnderlying HistogramVec.ty CounterVec.underlying := by
  have h : HistogramVec.underlying = CounterVec.underlying := by
    unfold HistogramVec.underlying CounterVec.underlying HistogramVec.fields CounterVec.fields; rfl
  exact h ▸ (inferInstance : go.IsUnderlying HistogramVec.ty HistogramVec.underlying)

/-- It has a triple: it does not panic. -/
theorem convertedVec_returns (o : HistogramOpts) (ns sub name help : GoString) (bk s lvs : GoSlice) (bs : List w64)
    (ho : prometheus.histOpts o ns sub name help bk) (hn : prometheus.nameOk (prometheus.fqName ns sub name))
    (hb : prometheus.bucketsOk bs) :
    {{ isPkgInitSome (PROP := IProp GF) pkg_id.github_com.prometheus.client_golang.prometheus ∗
        s ↦* [go!"a"] ∗ bk ↦* bs ∗ lvs ↦* [go!"x"] }}
      (convertedVec o s lvs)
    {{ (c : GoInterface), RET #c; True }} := by
  iintro %Φ ⟨#Hpkg, Hs, Hb, Hl⟩ HΦ
  unfold convertedVec
  haveI := histVec_underlying (GF := GF)
  wp_apply (prometheus.NewHistogramVec.wp_proof o ns sub name help bk bs [go!"a"] s _ _ ho hn (by decide) hb (by decide))
    $$ [$Hs $Hb] as %v ⟨%Hv, -⟩
  wp_apply (prometheus.CounterVec.WithLabelValues.wp_proof v lvs [go!"a"] [go!"x"] _) $$ [$Hpkg $Hl] as %c -
  · ipureintro; refine ⟨Hv, rfl, fun w hw => ?_⟩; rw [List.mem_singleton.1 hw]; decide
  iapply HΦ
  itrivial

end EtcdGrove
end Perennial
