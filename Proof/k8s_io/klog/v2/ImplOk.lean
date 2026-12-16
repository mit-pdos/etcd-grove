/-
**klog's names-only functions and methods over `opaque` bodies** (etcd-grove#94 N9a, 2026-12-15; coordinator-E
7742304004, 7742572960). Each function the proofs call but goose does not translate, whose axiom named the table
entry (`X.wp_proof`), is goose `trusted` (`Code/k8s_io/klog/v2.toml`): its body is an `opaque X.impl`
(`TrustedCode/k8s_io/klog/v2.lean`), to which the package's `Assumptions` pin the entry (`FuncUnfold`,
`MethodUnfold Verbose`). `X.implSpec impl` is `X.spec` with the body `impl` in place of the entry, the axiom
`X.implOk` is `X.implSpec X.impl`, and `X.wp_proof : X.spec` (the files `<X>.lean`) is a theorem from it.
Witnesses: `ImplOkWitness.lean` (all five).
-/
module

public import Spec.k8s_io.klog.v2.Background
public import Spec.k8s_io.klog.v2.Errorf
public import Spec.k8s_io.klog.v2.Warningf
public import Spec.k8s_io.klog.v2.Verbose__InfoS
public import Spec.k8s_io.klog.v2.Verbose__Infof

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section stmts
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : k8s_io.klog.v2.Assumptions]

/-- `klog.Background.spec` of the body `impl` in place of the table entry. -/
abbrev klog.Background.implSpec (impl : val) : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.klog.v2 }}
    (App (Val impl) (Val #()))
  {{ (l : github_com.go_logr.logr.Logger), RET #l; True }}

/-- `klog.Errorf.spec` of the body `impl` in place of the table entry. -/
abbrev klog.Errorf.implSpec (impl : val) : Prop :=
  ∀ (f : GoString) (args : GoSlice) (xs : List GoInterface) (dq : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.klog.v2 ∗ args ↦*{dq} xs ∗ klog.argsOk f xs }}
    (App (App (Val impl) (Val #f)) (Val #args))
  {{ RET #(); args ↦*{dq} xs ∗ klog.argsOk f xs }}

/-- `klog.Warningf.spec` of the body `impl` in place of the table entry. -/
abbrev klog.Warningf.implSpec (impl : val) : Prop :=
  ∀ (f : GoString) (args : GoSlice) (xs : List GoInterface) (dq : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.klog.v2 ∗ args ↦*{dq} xs ∗ klog.argsOk f xs }}
    (App (App (Val impl) (Val #f)) (Val #args))
  {{ RET #(); args ↦*{dq} xs ∗ klog.argsOk f xs }}

/-- `klog.Verbose.InfoS.spec` of the body `impl` in place of the table entry. -/
abbrev klog.Verbose.InfoS.implSpec (impl : val) : Prop :=
  ∀ (v : k8s_io.klog.v2.Verbose) (msg : GoString) (args : GoSlice) (xs : List GoInterface)
    (dq : DFrac),
  (∀ x ∈ xs, klog.infoSArgOk x) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.klog.v2 ∗ args ↦*{dq} xs }}
    (App (App (App (Val impl) (Val #v)) (Val #msg)) (Val #args))
  {{ RET #(); args ↦*{dq} xs }}

/-- `klog.Verbose.Infof.spec` of the body `impl` in place of the table entry. -/
abbrev klog.Verbose.Infof.implSpec (impl : val) : Prop :=
  ∀ (v : k8s_io.klog.v2.Verbose) (f : GoString) (args : GoSlice) (xs : List GoInterface)
    (dq : DFrac),
  {{ isPkgInit (PROP := IProp GF) pkg_id.k8s_io.klog.v2 ∗ args ↦*{dq} xs ∗ klog.argsOk f xs }}
    (App (App (App (Val impl) (Val #v)) (Val #f)) (Val #args))
  {{ RET #(); args ↦*{dq} xs ∗ klog.argsOk f xs }}

end stmts

section axioms
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : k8s_io.klog.v2.Assumptions]

include sem in
/-- The trust boundary of `Background` (until etcd-grove#94 N9a the axiom `klog.Background.wp_proof`, over the table entry);
see its spec (`Spec/k8s_io/klog/v2/Background.lean`). -/
axiom klog.Background.implOk [_root_.Perennial.k8s_io.klog.v2.Assumptions] : klog.Background.implSpec (GF := GF) (hG := hG) k8s_io.klog.v2.Background.impl

include sem in
/-- The trust boundary of `Errorf` (until etcd-grove#94 N9a the axiom `klog.Errorf.wp_proof`, over the table entry);
see its spec (`Spec/k8s_io/klog/v2/Errorf.lean`). -/
axiom klog.Errorf.implOk [_root_.Perennial.k8s_io.klog.v2.Assumptions] : klog.Errorf.implSpec (GF := GF) (hG := hG) k8s_io.klog.v2.Errorf.impl

include sem in
/-- The trust boundary of `Warningf` (until etcd-grove#94 N9a the axiom `klog.Warningf.wp_proof`, over the table entry);
see its spec (`Spec/k8s_io/klog/v2/Warningf.lean`). -/
axiom klog.Warningf.implOk [_root_.Perennial.k8s_io.klog.v2.Assumptions] : klog.Warningf.implSpec (GF := GF) (hG := hG) k8s_io.klog.v2.Warningf.impl

include sem in
/-- The trust boundary of `Verbose.InfoS` (until etcd-grove#94 N9a the axiom `klog.Verbose.InfoS.wp_proof`, over the table entry);
see its spec (`Spec/k8s_io/klog/v2/Verbose__InfoS.lean`). -/
axiom klog.Verbose.InfoS.implOk [_root_.Perennial.k8s_io.klog.v2.Assumptions] : klog.Verbose.InfoS.implSpec (GF := GF) (hG := hG) k8s_io.klog.v2.Verbose.InfoS.impl

include sem in
/-- The trust boundary of `Verbose.Infof` (until etcd-grove#94 N9a the axiom `klog.Verbose.Infof.wp_proof`, over the table entry);
see its spec (`Spec/k8s_io/klog/v2/Verbose__Infof.lean`). -/
axiom klog.Verbose.Infof.implOk [_root_.Perennial.k8s_io.klog.v2.Assumptions] : klog.Verbose.Infof.implSpec (GF := GF) (hG := hG) k8s_io.klog.v2.Verbose.Infof.impl

end axioms

end EtcdGrove
end Perennial
