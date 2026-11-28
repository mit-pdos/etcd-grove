/-
`zap.Logger.Core` (pr-nocrash etcd#21401: rafthttp's `logRaftCommunication` and the unary log
interceptor ask `lg.Core().Enabled(zap.DebugLevel)`): proved over zap's code. Lean-first (no Rocq
counterpart).
-/
module

public import Proof.go_etcd_io.etcd.cache.v3.Base
public import GeneratedProof.go_uber_org.zap
public import Spec.go_uber_org.zap.Defs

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

/-- `l.Core()` of a zap logger (`zapLoggerOk l`: as `NewNop` builds it) returns its core, zapcore's
`nopCore` (whose `Enabled` is `false` at every level). -/
abbrev zap.Logger.Core.spec : Prop :=
  ∀ (l : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap ∗ zapLoggerOk l }}
    (App (Val (l @!! go.GoType.PointerType zap.Logger.ty @!! go!"Core")) (Val #()))
  {{ RET #(interface.mkOk go_uber_org.zap.zapcore.nopCore.ty #go_uber_org.zap.zapcore.nopCore.mk);
      True }}

end spec

end EtcdGrove
end Perennial
