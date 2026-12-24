/-
The contract of the options `zap.New` applies (p2-su-zap, 2026-12-24): a logger being built, and what each
option does to it. A built logger is a `zapLoggerAt`.
-/
module

public import Spec.go_uber_org.zap.LoggerAt
public import Spec.go_uber_org.zap.Defs
public import Proof.go_uber_org.zap.PkgInit

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_uber_org

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_uber_org.zap.Assumptions]

/-- **A logger under construction** (exclusive): its core writes nothing below `m`, it is not in development mode
and has the default terminal hooks and clock. `b`: its `errorOutput` is one zap can report to (`New`
starts with `Lock(os.Stderr)`, which nothing is claimed of; the option `ErrorOutput` replaces it). -/
def zap.loggerBuild (m : Int) (b : Bool) (l : Loc) : IProp GF :=
  iprop(∃ (v : zap.Logger) (m' : Int), l ↦ v ∗ zapcore.coreOk m' v.core' ∗
    ⌜m ≤ m' ∧ v.development' = false ∧ v.onPanic' = GoInterface.nil ∧ v.onFatal' = GoInterface.nil ∧
      v.name'.length < 2 ^ 40 ∧ ∃ c : zap.zapcore.systemClock, v.clock' = interface.mkOk zap.zapcore.systemClock.ty #c⌝ ∗
    (∃ k : Int, zapcore.enablerOk k v.addStack') ∗
    (⌜b = false⌝ ∨ zapcore.errSinkOk v.errorOutput'))

/-- `o.apply` takes a logger under construction from `b` to `b'` (persistent). -/
def zap.optOk (m : Int) (b : Bool) (o : GoInterface) (b' : Bool) : IProp GF :=
  iprop(∃ oi : GoInterfaceOk, ⌜o = GoInterface.ok oi⌝ ∗
    ∀ l : Loc, {{ zap.loggerBuild m b l }} (App (Val #(methods oi.ty go!"apply" oi.v)) (Val #l))
      {{ RET #(); zap.loggerBuild m b' l }})

instance zap.optOk_persistent (m : Int) (b b' : Bool) (o : GoInterface) :
    Persistent (zap.optOk (GF := GF) m b o b') := by
  unfold zap.optOk; infer_instance

/-- The options `os`, applied in order. -/
def zap.optsOk (m : Int) : Bool → List GoInterface → Bool → IProp GF
  | b, [], b' => iprop(⌜b = b'⌝)
  | b, o :: os, b' => iprop(∃ b1, zap.optOk m b o b1 ∗ zap.optsOk m b1 os b')

instance zap.optsOk_persistent (m : Int) (b b' : Bool) (os : List GoInterface) :
    Persistent (zap.optsOk (GF := GF) m b os b') := by
  induction os generalizing b with
  | nil => unfold zap.optsOk; infer_instance
  | cons o os ih => unfold zap.optsOk; infer_instance

theorem zap.optsOk_app (m : Int) (b b1 b' : Bool) (os os' : List GoInterface) :
    zap.optsOk (GF := GF) m b os b1 ∗ zap.optsOk m b1 os' b' ⊢ zap.optsOk m b (os ++ os') b' := by
  induction os generalizing b with
  | nil =>
    simp only [List.nil_append, zap.optsOk]
    iintro ⟨%h, H⟩
    subst h; iexact H
  | cons o os ih =>
    simp only [List.cons_append, zap.optsOk]
    iintro ⟨⟨%b2, H1, H2⟩, H3⟩
    iexists b2
    iframe H1
    iapply ih
    iframe

end proof

end EtcdGrove
end Perennial
