/-
Package initialization of `go_etcd_io.etcd.client.pkg.v3.logutil`
(item 8, 2026-10-17): its facts and trust-boundary axioms; its `wp_initialize'` is in
`InitLinked.lean` (2026-11-19: the proof applies other packages' `wp_initialize'` and
functions' proofs, so it is a linking module, CLAUDE.md "Import tiers").

Its fact (`logutilInit`, `logutil/PkgInit.lean`; real start-up, 2026-12-24, `True` until then):
`DefaultZapLoggerConfig` holds some configuration, `DefaultLogFormat` holds `"json"` and `DefaultLogLevel` `"info"`, for good. Its initializer
initializes its imports (zap, zapcore, time, fmt, slices), allocates its variables and runs their translated initializers (prove-logutil, 2026-11-28; until then `DefaultZapLoggerConfig`'s
was the trust-boundary axiom `opaqueInitsOk`, and `DefaultLogFormat`/`DefaultLogLevel` were not translated):
`DefaultLogFormat = "json"`, `DefaultLogLevel = "info"` and `DefaultZapLoggerConfig`, a `zap.Config` literal
whose level is `zap.NewAtomicLevelAt(ConvertToZapLevel(DefaultLogLevel))` (`Level.Set("info")`, which
succeeds, so `ConvertToZapLevel` does not panic) and whose `EncodeTime` is a function literal (built, not
called).
-/
module

public import Proof.go_etcd_io.etcd.client.pkg.v3.logutil.PkgInit
public import Perennial.Proof.fmt.Link
public import Perennial.Proof.slices.Link
public import Perennial.Proof.time.Link
public import Proof.go_uber_org.zap.Init
public import Proof.go_uber_org.zap.zapcore.Init
public import Perennial.Spec.sync.atomic.Int32__Store
public import Perennial.Proof.sync.atomic.Link

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false
set_option linter.iris.dupNamespace false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial

/-- `x ∈ [a, ..., x, ...]`, linear in the list (`simp` overflows on the long ones). -/
local macro "mem_tac" : tactic =>
  `(tactic| repeat (first | exact List.Mem.head _ | apply List.Mem.tail))

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section logutilinit
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF] [sem : go.Semantics]
variable [package_sem : _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.logutil.Assumptions]

/-- (prove-logutil) `ConvertToZapLevel("info")` returns (`Level.Set` over `UnmarshalText`: `[]byte("info")`,
whose `unmarshalText` matches the case `"info"`, so the error is nil and nothing panics). -/
theorem EtcdGrove.logutil_wp_ConvertToZapLevel_info :
    {{ (True : IProp GF) }}
      (App (Val (@! _root_.Perennial.go_etcd_io.etcd.client.pkg.v3.logutil.ConvertToZapLevel)) (Val #(go!"info")))
    {{ (l : _root_.Perennial.go_uber_org.zap.zapcore.Level), RET #l; True }} := by
  wp_start
  wp_auto
  wp_method_call
  wp_call
  wp_auto
  wp_apply wp_string_to_bytes as %sl ⟨Hsl, Hcap⟩
  try wp_auto
  wp_method_call
  wp_call
  wp_auto
  ihave ⟨level, %hnn⟩ := typedPointsto_not_null_dup _ _ _ $$ level
  simp only [hnn, decide_false]
  wp_auto
  wp_method_call
  wp_call
  wp_auto
  wp_apply (wp_bytes_to_string sl _ _) $$ Hsl as Hsl
  try wp_auto
  unfold _root_.Perennial.go_uber_org.zap.zapcore.InfoLevel
  wp_auto
  iapply HΦ
  itrivial

/-- (prove-logutil) `zap.NewAtomicLevelAt(l)`: a fresh `atomic.Int32` (`NewAtomicLevel`, `Store(InfoLevel)`),
then `SetLevel(l)` (`Store(l)`), over `atomic.Int32.Store`'s spec. -/
theorem EtcdGrove.logutil_wp_NewAtomicLevelAt (hStore : _root_.Perennial.sync.atomic.Int32.Store.spec (GF := GF) (hG := hG))
    (l : _root_.Perennial.go_uber_org.zap.zapcore.Level) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap }}
      (App (Val (@! _root_.Perennial.go_uber_org.zap.NewAtomicLevelAt)) (Val #l))
    {{ (a : _root_.Perennial.go_uber_org.zap.AtomicLevel), RET #a; True }} := by
  wp_start
  wp_auto
  wp_func_call
  wp_call
  wp_auto
  ihave H32 : sync.atomic.ownInt32 «$v0_ptr» (DFrac.own 1) (W32 0) $$ [«$v0»]
  · rw [sync.atomic.ownInt32_unseal]
    unfold sync.atomic.ownInt32Def
    rw [show ({ «_#0'» := zero_val _, v' := W32 0 } : sync.atomic.Int32) =
      zero_val sync.atomic.Int32 from rfl]
    iexact «$v0»
  wp_apply_core hStore $$ [] [-]
  · iPkgInit
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iexists _
  iframe H32
  iintro H32
  imod Hmask with _
  imodintro
  wp_auto
  wp_method_call
  wp_call
  wp_auto
  wp_apply_core hStore $$ [] [-]
  · iPkgInit
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  inext
  iexists _
  iframe H32
  iintro H32
  imod Hmask with _
  imodintro
  wp_auto
  iapply HΦ
  itrivial

end logutilinit

end Perennial
