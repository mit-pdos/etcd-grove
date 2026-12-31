/-
**A metric vector as a package fact states it** (etcd-grove#94 interp9, 2026-12-18). A package whose
initializer stores a `prometheus.New<Kind>Vec(opts, ls)` in a global states, of the vector `v` it
holds, what its code then does with it: call `v.WithLabelValues(lvs...)` (a gauge vector also
`v.With(labels)`) with label values for the names `ls`. `counterVecOk v ls`, `gaugeVecOk v ls`,
`histVecOk v ls` are those methods' triples at `v` with the names `ls` fixed: the premise
`labelValuesOk ls vs` (`labelMapOk ls M`) and the post of the method's spec
(`Spec/github_com/prometheus/client_golang/prometheus/{CounterVec,GaugeVec,HistogramVec}__WithLabelValues.lean`,
`GaugeVec__With.lean`). Pure (`Prop`, a triple), so a fact `⌜counterVecOk v ls⌝` is destructured as
`⌜vecLabels v ls⌝` was.

Until then the facts stated `⌜prometheus.vecLabels v ls⌝`, the sealed opaque the methods' specs take,
which the pin gate's G-6 interprets for the constructors' witnesses; every axiom taking such a fact
(`isPkgInit` of the server's packages: `bootstrap`, `storage.NewBackendQuota`) then reached it through
definitions without a witness (`interp-reach`, #94 7776002453 ruling 1). These facts name no opaque
but the methods' table entries (pinned by prometheus's `Assumptions` to their trusted bodies, whose
axioms are the specs' `implOk`). The laws `*VecOk_of` give them from `vecLabels` and the methods' specs:
the initializers' proofs (`etc/gen-init.py`, `promvec`) apply them to the constructors' posts.
-/
module

public import Spec.github_com.prometheus.client_golang.prometheus.CounterVec__WithLabelValues
public import Spec.github_com.prometheus.client_golang.prometheus.GaugeVec__WithLabelValues
public import Spec.github_com.prometheus.client_golang.prometheus.GaugeVec__With
public import Spec.github_com.prometheus.client_golang.prometheus.HistogramVec__WithLabelValues

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode
open github_com.prometheus.client_golang.prometheus

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The counter vector `cv`, of the label names `ls`**: `cv.WithLabelValues(lvs...)`, with one
valid UTF-8 value per name (`labelValuesOk ls vs`), returns a counter (`counterSpec`), the values
kept (`CounterVec.WithLabelValues.spec` at `cv` and `ls`). -/
def prometheus.counterVecOk (cv : Loc) (ls : List GoString) : Prop :=
  ∀ (lvs : GoSlice) (vs : List GoString) (dq : DFrac),
  {{ isPkgInitSome (PROP := IProp GF) pkg_id.github_com.prometheus.client_golang.prometheus ∗
      ⌜prometheus.labelValuesOk ls vs⌝ ∗ lvs ↦*{dq} vs }}
    (App (Val (cv @!! go.GoType.PointerType CounterVec.ty @!! go!"WithLabelValues")) (Val #lvs))
  {{ (c : GoInterface), RET #c; ∃ ci : GoInterfaceOk, ⌜c = GoInterface.ok ci⌝ ∗
      prometheus.counterSpec ci ∗ lvs ↦*{dq} vs }}

/-- **The gauge vector `gv`, of the label names `ls`**: `gv.WithLabelValues(lvs...)`, with one valid
UTF-8 value per name, returns a gauge (`gaugeSpec`, `isGauge`), and `gv.With(labels)`, with one valid
UTF-8 value for each name (`labelMapOk ls M`), a gauge whose `Set` returns
(`GaugeVec.WithLabelValues.spec`, `GaugeVec.With.spec` at `gv` and `ls`). -/
def prometheus.gaugeVecOk (gv : Loc) (ls : List GoString) : Prop :=
  (∀ (lvs : GoSlice) (vs : List GoString) (dq : DFrac),
    {{ isPkgInitSome (PROP := IProp GF) pkg_id.github_com.prometheus.client_golang.prometheus ∗
        ⌜prometheus.labelValuesOk ls vs⌝ ∗ lvs ↦*{dq} vs }}
      (App (Val (gv @!! go.GoType.PointerType GaugeVec.ty @!! go!"WithLabelValues")) (Val #lvs))
    {{ (g : GoInterface), RET #g; ∃ gi : GoInterfaceOk, ⌜g = GoInterface.ok gi⌝ ∗
        prometheus.metric.gaugeSpec gi ∗ prometheus.metric.isGauge gi ∗ lvs ↦*{dq} vs }}) ∧
  (∀ (labels : Loc) (M : GMap GoString GoString) (dq : DFrac),
    {{ isPkgInitSome (PROP := IProp GF) pkg_id.github_com.prometheus.client_golang.prometheus ∗
        ⌜prometheus.labelMapOk ls M⌝ ∗ labels ↦${dq} M }}
      (App (Val (gv @!! go.GoType.PointerType GaugeVec.ty @!! go!"With")) (Val #labels))
    {{ (g : GoInterface), RET #g; ∃ gi : GoInterfaceOk, ⌜g = GoInterface.ok gi⌝ ∗
        □ (∀ x : w64, {{ True }} (App (Val #(methods gi.ty go!"Set" gi.v)) (Val #x)) {{ RET #(); True }}) ∗
        labels ↦${dq} M }})

/-- **The histogram vector `hv`, of the label names `ls`**: `hv.WithLabelValues(lvs...)`, with one
valid UTF-8 value per name, returns an observer whose `Observe` returns (`observerSpec`), the values
kept (`HistogramVec.WithLabelValues.spec` at `hv` and `ls`). -/
def prometheus.histVecOk (hv : Loc) (ls : List GoString) : Prop :=
  ∀ (lvs : GoSlice) (vs : List GoString) (dq : DFrac),
  {{ isPkgInitSome (PROP := IProp GF) pkg_id.github_com.prometheus.client_golang.prometheus ∗
      ⌜prometheus.labelValuesOk ls vs⌝ ∗ lvs ↦*{dq} vs }}
    (App (Val (hv @!! go.GoType.PointerType HistogramVec.ty @!! go!"WithLabelValues")) (Val #lvs))
  {{ (o : GoInterface), RET #o; ∃ oi : GoInterfaceOk, ⌜o = GoInterface.ok oi⌝ ∗
      prometheus.observerSpec oi ∗ lvs ↦*{dq} vs }}

end defs

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- `counterVecOk` from the vector's label names and `WithLabelValues`' spec. -/
theorem prometheus.counterVecOk_of
    (hs : prometheus.CounterVec.WithLabelValues.spec (GF := GF) (hG := hG))
    {cv : Loc} {ls : List GoString} (h : prometheus.vecLabels .counter cv ls) :
    prometheus.counterVecOk (GF := GF) cv ls := by
  intro lvs vs dq
  iintro %Φ ⟨Hpkg, %Hv, Hs⟩ HΦ
  iapply (hs cv lvs ls vs dq) $$ [Hpkg Hs]
  · iframe Hpkg Hs; ipureintro; exact ⟨h, Hv⟩
  iexact HΦ

/-- `gaugeVecOk` from the vector's label names and the two methods' specs. -/
theorem prometheus.gaugeVecOk_of
    (hs : prometheus.GaugeVec.WithLabelValues.spec (GF := GF) (hG := hG))
    (hw : prometheus.GaugeVec.With.spec (GF := GF) (hG := hG))
    {gv : Loc} {ls : List GoString} (h : prometheus.vecLabels .gauge gv ls) :
    prometheus.gaugeVecOk (GF := GF) gv ls := by
  constructor
  · intro lvs vs dq
    iintro %Φ ⟨Hpkg, %Hv, Hs⟩ HΦ
    iapply (hs gv lvs ls vs dq) $$ [Hpkg Hs]
    · iframe Hpkg Hs; ipureintro; exact ⟨h, Hv⟩
    iexact HΦ
  · intro labels M dq
    iintro %Φ ⟨Hpkg, %Hv, Hs⟩ HΦ
    iapply (hw gv labels ls M dq) $$ [Hpkg Hs]
    · iframe Hpkg Hs; ipureintro; exact ⟨h, Hv⟩
    iexact HΦ

/-- `histVecOk` from the vector's label names and `WithLabelValues`' spec. -/
theorem prometheus.histVecOk_of
    (hs : prometheus.HistogramVec.WithLabelValues.spec (GF := GF) (hG := hG))
    {hv : Loc} {ls : List GoString} (h : prometheus.vecLabels .histogram hv ls) :
    prometheus.histVecOk (GF := GF) hv ls := by
  intro lvs vs dq
  iintro %Φ ⟨Hpkg, %Hv, Hs⟩ HΦ
  iapply (hs hv lvs ls vs dq) $$ [Hpkg Hs]
  · iframe Hpkg Hs; ipureintro; exact ⟨h, Hv⟩
  iexact HΦ

end laws

end EtcdGrove
end Perennial
