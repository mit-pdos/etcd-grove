/-
The atomic clock reads linked (etcd-grove#90, S5, `notes/lease-timing-s5.md` §12): `time.Now` and
`time.Until` (and, S8b, `time.Since`) as clock reads with the caller's update at the read (`time.Now.atomicSpec`,
`time.Until.atomicSpec`, `time.Since.atomicSpec`), from S2's `wp_clockNowAU` (`time.now.atomic_wp_proof`), Perennial's proved
`time` results; no interim assumption. (Until 2026-12-07 it also imported the interim drift law
`Clock.interim_readingDrift_law`, a `sorry`: the lease's `Remaining` now proves the bound from S2's history,
`Clock.readingDrift`, §15.) Lean-first.
-/
module

public import Proof.time.now_Atomic
public import Proof.time.runtimeNowAtomic
public import Proof.time.runtimeNanoAtomic
public import Proof.time.NowAtomic
public import Proof.time.UntilAtomic
public import Proof.time.SinceAtomic
public import Perennial.Proof.time.Link

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Clock

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : time.Assumptions]

theorem time.now.wp_atomic [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : time.now.atomicSpec (GF := GF) (hG := hG) :=
  time.now.atomic_wp_proof

theorem time.runtimeNow.wp_atomic [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    time.runtimeNow.atomicSpec (GF := GF) (hG := hG) :=
  time.runtimeNow.atomic_wp_proof time.now.wp_atomic

theorem time.runtimeNano.wp_atomic [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] :
    time.runtimeNano.atomicSpec (GF := GF) (hG := hG) :=
  time.runtimeNano.atomic_wp_proof time.now.wp_atomic

theorem time.Now.wp_atomic [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : time.Now.atomicSpec (GF := GF) (hG := hG) :=
  time.Now.atomic_wp_proof time.runtimeNow.wp_atomic

theorem time.Until.wp_atomic [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : time.Until.atomicSpec (GF := GF) (hG := hG) :=
  time.Until.atomic_wp_proof _root_.Perennial.time.wp_runtimeIsBubbled time.runtimeNano.wp_atomic
    _root_.Perennial.time.wp_subMono time.Now.wp_atomic _root_.Perennial.time.Time.wp_Sub

/-- (#90 S8b, ledger 2026-12-11 pg50 (S8b)) `time.Since` as a clock read. -/
theorem time.Since.wp_atomic [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] : time.Since.atomicSpec (GF := GF) (hG := hG) :=
  time.Since.atomic_wp_proof _root_.Perennial.time.wp_runtimeIsBubbled time.runtimeNano.wp_atomic
    _root_.Perennial.time.wp_subMono time.Now.wp_atomic _root_.Perennial.time.Time.wp_Sub

end linked

end EtcdGrove
end Perennial
