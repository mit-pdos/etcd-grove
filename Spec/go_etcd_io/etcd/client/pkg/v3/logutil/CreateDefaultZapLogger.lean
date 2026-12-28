/-
`logutil.CreateDefaultZapLogger(level)` builds zap's logger that writes JSON to the standard error. Building it opens
no file, so it does not fail. Over `zap.Config.Build`'s weak model (`notes/known-limitations.md`): the logger writes nothing.
Lean-first (real start-up, 2026-12-24; no Rocq counterpart).
-/
module

public import Spec.go_uber_org.zap.Defs
public import Proof.go_etcd_io.etcd.client.pkg.v3.logutil.Init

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
abbrev logutil.CreateDefaultZapLogger.spec : Prop :=
  ∀ (level : w8),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.logutil }}
    (App (Val (@! _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.logutil.CreateDefaultZapLogger)) (Val #level))
  {{ (lg : Loc), RET (PairV #lg #interface.nil); zapLoggerOk lg }}

/-- `CreateDefaultZapLogger.spec`, and the logger has no name yet (#102 item 3, 2026-12-28: `newClient` names it). -/
abbrev logutil.CreateDefaultZapLogger.specE : Prop :=
  ∀ (level : w8),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.logutil }}
    (App (Val (@! _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.logutil.CreateDefaultZapLogger)) (Val #level))
  {{ (lg : Loc), RET (PairV #lg #interface.nil); zapLoggerOk lg ∗ lg.[go_uber_org.zap.Logger, go!"name"] ↦□ go!"" }}

end spec

end EtcdGrove
end Perennial
