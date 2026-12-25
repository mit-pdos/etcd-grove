/-
`logutil.MergeOutputPaths(cfg)` (`zap.go:74`): `cfg` with its two lists of output paths merged (`mergePaths`). Lean-first
(real start-up, 2026-12-24).
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.logutil.mergePaths

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev logutil.MergeOutputPaths.spec : Prop :=
  ∀ (cfg : _root_.Perennial.go_uber_org.zap.Config) (dq dq' : DFrac) (xs xs' : List GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.logutil ∗
      cfg.OutputPaths' ↦*{dq} xs ∗ cfg.ErrorOutputPaths' ↦*{dq'} xs' }}
    (App (Val (@! _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.logutil.MergeOutputPaths)) (Val #cfg))
  {{ (s s' : GoSlice) (ys ys' : List GoString), RET #({ cfg with OutputPaths' := s, ErrorOutputPaths' := s' } : _root_.Perennial.go_uber_org.zap.Config);
      cfg.OutputPaths' ↦*{dq} xs ∗ cfg.ErrorOutputPaths' ↦*{dq'} xs' ∗ s ↦* ys ∗ s' ↦* ys' ∗
      ⌜s ≠ slice.nil ∧ s' ≠ slice.nil ∧ logutil.mergedPaths xs ys ∧ logutil.mergedPaths xs' ys'⌝ }}

end spec

end EtcdGrove
end Perennial
