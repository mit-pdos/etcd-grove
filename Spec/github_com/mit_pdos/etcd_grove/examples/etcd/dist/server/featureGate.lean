/-
`server.featureGate(c, lg)` (`examples/etcd/dist/server/server.go`, #99, f8b106da6e0): etcd's default server
feature gate (`features.NewDefaultServerFeatureGate`) with the corruption checks set from `c`
(three `OverrideDefault`s, #99 option A: `InitialCorruptCheck`'s default as `c` says, `CompactHashCheck`'s on
exactly when its period is positive, `NonBlockingDefrag` on unless the member requests blocking defrag),
given up read-only with the four feature values. Lean-first
(#99 boot, 2026-12-19).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.features.Defs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.MemberDefs
public import Spec.go_uber_org.zap.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace server

open Iris Iris.BI Net

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]

/-- See the file header. -/
abbrev featureGate.spec : Prop :=
  ∀ (cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config) (lg : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server ∗
      zapLoggerOk lg }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.featureGate)) (Val #cv))
      (Val #lg))
  {{ (p : Loc), RET #(fgOf p);
      ⌜p ≠ null⌝ ∗ isFeatureGate (fgOf p) ∗
      featureIs (fgOf p) go!"InitialCorruptCheck" cv.InitialCorruptCheck' ∗
      featureIs (fgOf p) go!"CompactHashCheck" (decide (0 < sint.Z cv.CompactHashCheckTime')) ∗
      featureIs (fgOf p) go!"LeaseCheckpoint" false ∗
      featureIs (fgOf p) go!"NonBlockingDefrag" (!cv.BlockingDefrag') }}

end spec

end server
end etcd_dist
end EtcdGrove
end Perennial
