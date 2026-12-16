/-
`newBoltLoggerZap` (`backend.go:1135-1138`; its body is zap's `Named("bbolt")`,
`WithOptions(zap.AddCallerSkip(1))` and `Sugar()`, wrapped as a `*zapBoltLogger`, a `bolt.Logger`).
Proved over its body (pinS boot, 2026-12-16, etcd-grove#94; until then the trust boundary, names-only). Go: on a non-nil logger it returns a logger whose methods log
through zap (`Fatal`/`Panic` stop the process or panic, as bbolt expects of its logger): what
`boltLogger` names, the logger bbolt's `Open` takes. Lean-first (no Rocq counterpart);
2026-10-17, branch `construct` (the backend's constructor).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.BboltOptions
public import Spec.go_uber_org.zap.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage.backend backend

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-- `newBoltLoggerZap(bcfg)` (the configuration's logger not nil): a logger bbolt may call, a
`*zapBoltLogger` (`&zapBoltLogger{...}`: its value a location; batch 38.1 of
`notes/bbolt-proof-plan.md`, user-approved 2026-11-04, for bbolt's `OptsM.ok`'s `loggerPtrOk`). -/
abbrev backend.newBoltLoggerZap.spec : Prop :=
  ∀ (cfg : BackendConfig),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.backend ∗
      zapLoggerOk cfg.Logger' }}
    (App (Val (@! newBoltLoggerZap)) (Val #cfg))
  {{ (l : GoInterface), RET #l; boltLogger l ∗
      ⌜∃ lc : Loc, l = interface.mkOk (go.GoType.PointerType zapBoltLogger.ty) #lc⌝ }}

end spec

end EtcdGrove
end Perennial
