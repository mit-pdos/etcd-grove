/-
`(zap.Config).Build(opts...)` (`config.go`): a logger for the configuration. Over a **weak model** (`TrustedCode/go_uber_org/zap.lean`,
`Config.Build.impl`; `notes/known-limitations.md`): `zap.NewNop()`'s logger and no error, whatever the configuration. (real start-up, 2026-12-24) Lean-first.
-/
module

public import Spec.go_uber_org.zap.Defs
public import Proof.go_uber_org.zap.PkgInit

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_uber_org

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- `cfg.Build(opts...)` returns a zap logger (`zapLoggerOk`) and no error. -/
abbrev zap.Config.Build.spec : Prop :=
  ∀ (cfg : zap.Config) (opts : GoSlice),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap }}
    (App (Val (cfg @!! zap.Config.ty @!! go!"Build")) (Val #opts))
  {{ (l : Loc), RET (PairV #l #interface.nil); zapLoggerOk l }}

/-- `Build.spec`, and the logger has no name yet (#102 item 3, 2026-12-28: `newClient` names it). -/
abbrev zap.Config.Build.specE : Prop :=
  ∀ (cfg : zap.Config) (opts : GoSlice),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap }}
    (App (Val (cfg @!! zap.Config.ty @!! go!"Build")) (Val #opts))
  {{ (l : Loc), RET (PairV #l #interface.nil); zapLoggerOk l ∗ l.[go_uber_org.zap.Logger, go!"name"] ↦□ go!"" }}

end spec

end EtcdGrove
end Perennial
