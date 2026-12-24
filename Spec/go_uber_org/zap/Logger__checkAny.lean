/-
`zap.Logger.check` at every level but `DPanicLevel` (p2-su-zap, 2026-12-24): the spec `Logger.check.spec`, `Logger.Panic` and
`Logger.Fatal` are proved from.
-/
module

public import Spec.go_uber_org.zap.LoggerAt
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

/-- The hook `Logger.check` gives an entry: none below `DPanicLevel`, `WriteThenPanic` at `PanicLevel`,
`WriteThenFatal` at `FatalLevel` (a logger with the default terminal hooks). -/
def zap.levelHook (w : w8) : GoInterface :=
  if w = W8 4 then interface.mkOk zap.zapcore.CheckWriteAction.ty #(W8 2)
  else if w = W8 5 then interface.mkOk zap.zapcore.CheckWriteAction.ty #(W8 3)
  else GoInterface.nil

/-- `l.check(w, msg)` at every level but `DPanicLevel`: nil (only below it, when the core does not write), or an entry
to write, with the level's hook. -/
abbrev zap.Logger.check.specAny : Prop :=
  ∀ (m : Int) (B : Nat) (l : Loc) (w : w8) (msg : GoString), (sint.Z w < 3 ∨ w = W8 4 ∨ w = W8 5) →
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap ∗ ⌜l ≠ null⌝ ∗ zap.loggerW m B l }}
      (App (App (Val (l @!! go.GoType.PointerType zap.Logger.ty @!! go!"check")) (Val #w)) (Val #msg))
    {{ (ce : Loc), RET #ce; ⌜ce = null ∧ sint.Z w < 3⌝ ∨
        (⌜ce ≠ null⌝ ∗ zapcore.loggedEntry ce msg (zap.levelHook w)) }}

end spec

end EtcdGrove
end Perennial
