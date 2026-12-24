/-
`zap.Logger.check` below its logger's threshold (p2-su-zap, 2026-12-24): what `Debug`, `Info` and `Warn` need of it on
a `zapLoggerOk` logger, which writes nothing below `ErrorLevel`. A second spec of the function
(`Spec/go_uber_org/zap/Logger__check.lean`), so that their proofs rest on nothing of zap's writing path.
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

/-- `l.check(w, msg)` on a logger that writes nothing below level `m`, at a level below `m` and `DPanicLevel`, returns
nil: nothing to write. -/
abbrev zap.Logger.check.specDisabled : Prop :=
  ∀ (m : Int) (B : Nat) (l : Loc) (w : w8) (msg : GoString), sint.Z w < m → sint.Z w < 3 →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap ∗ ⌜l ≠ null⌝ ∗ zap.loggerB m B l }}
      (App (App (Val (l @!! go.GoType.PointerType zap.Logger.ty @!! go!"check")) (Val #w)) (Val #msg))
    {{ RET #(null : Loc); True }}

end spec

end EtcdGrove
end Perennial
