/-
**Trust-boundary axioms** (dsv-fix6, mit-pdos/etcd-grove#49): `log.Default` and `*log.Logger`'s
`Printf`/`Println` on the operands go-craq logs (`argOk`, `Craq/LogHyp.lean`, whose header argues
what Go's `fmt` does with each). Until dsv-fix6 the statement premise `LogHyp` of
`craq_remote_robust`, with a wider operand condition the dsv-fix4 review refuted
(`notes/axiom-review/dsv-fix4/log-logger.md`); restated over the narrowed `argOk` and reviewed again:
`notes/axiom-review/dsv-fix6/log-logger-2.md`.

(etcd-grove#94 pinP, 2026-12-16) Perennial pins the three table entries to `opaque` bodies
(`Perennial/TrustedCode/log.lean`, goose `trusted`: `log.Assumptions.Default_unfold`,
`Logger.TypeAssumptions.ptr_Printf_unfold`/`ptr_Println_unfold`): the axioms are `LogDefault.implOk`,
`LoggerPrintf.implOk` and `LoggerPrintln.implOk`, of those bodies and of the opaque `StdLogger` (a
parameter of each `implSpec`, so that a witness may interpret it), each with a model witness
(`*.implOk_witness`: `Default` a fresh `Logger`, with `StdLogger` read as its shared interpretation
`StdLogger.interp`; `Printf`/`Println` return, with `StdLogger` kept opaque: they only assume it), and the
old `*.wp_proof` are theorems from them. Retirement: `*Logger`'s methods translated over `fmt`'s model
(`notes/dsv-fix6.md`, craq).
-/
module

public import Craq.Proof.github_com.despreston.go_craq.Craq.LogHyp

@[expose] public section

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section ax
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [log_sem : log.Assumptions]
variable [store_sem : github_com.despreston.go_craq.store.Assumptions]
variable [transport_sem : github_com.despreston.go_craq.transport.Assumptions]

namespace github_com.despreston.go_craq

/-- `LogDefault.spec` of a body `impl` in place of the table entry, and a predicate `std` in place of
`StdLogger`. -/
abbrev LogDefault.implSpec (impl : val) (std : Loc → Prop) : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.log }}
    (App (Val impl) (Val #()))
  {{ (l : Loc), RET #l; ⌜l ≠ null ∧ std l⌝ }}

/-- `LoggerPrintf.spec` of a body `impl` of `(*Logger).Printf` (applied to the receiver, then the
arguments) in place of the table entry, and `std` in place of `StdLogger`. -/
abbrev LoggerPrintf.implSpec (impl : val) (std : Loc → Prop) : Prop :=
  ∀ (l : Loc) (msg : GoString) (arg : GoSlice) (xs : List GoInterface) (dq : DFrac), std l → FmtVerbsOk msg →
  {{ isPkgInit (PROP := IProp GF) pkg_id.log ∗ arg ↦*{dq} xs ∗ [∗list] x ∈ xs, argOk x }}
    (App (App (App (Val impl) (Val #l)) (Val #msg)) (Val #arg))
  {{ RET #(); arg ↦*{dq} xs ∗ [∗list] x ∈ xs, argOk x }}

/-- `LoggerPrintln.spec` of a body `impl` of `(*Logger).Println` in place of the table entry, and `std`
in place of `StdLogger`. -/
abbrev LoggerPrintln.implSpec (impl : val) (std : Loc → Prop) : Prop :=
  ∀ (l : Loc) (arg : GoSlice) (xs : List GoInterface) (dq : DFrac), std l →
  {{ isPkgInit (PROP := IProp GF) pkg_id.log ∗ arg ↦*{dq} xs ∗ [∗list] x ∈ xs, argOk x }}
    (App (App (Val impl) (Val #l)) (Val #arg))
  {{ RET #(); arg ↦*{dq} xs ∗ [∗list] x ∈ xs, argOk x }}

include sem log_sem store_sem transport_sem in
/-- **Trust-boundary axiom** (the file header; go1.26.11 `log/log.go`: `Default` is `return std`). -/
axiom LogDefault.implOk :
  LogDefault.implSpec (GF := GF) _root_.Perennial.log.Default.impl StdLogger

include sem log_sem store_sem transport_sem in
/-- **Trust-boundary axiom** (the file header; go1.26.11 `log/log.go`, `(*Logger).Printf`). -/
axiom LoggerPrintf.implOk :
  LoggerPrintf.implSpec (GF := GF) _root_.Perennial.log.Logger.Printf.impl StdLogger

include sem log_sem store_sem transport_sem in
/-- **Trust-boundary axiom** (the file header; go1.26.11 `log/log.go`, `(*Logger).Println`). -/
axiom LoggerPrintln.implOk :
  LoggerPrintln.implSpec (GF := GF) _root_.Perennial.log.Logger.Println.impl StdLogger

/-- **The shared interpretation of `StdLogger`** (etcd-grove#94 pinA, pin gate rule G-6): the one reading
of the sealed predicate under which every axiom naming it is witnessed (`LogDefault.implOk_witness` below;
the `Printf`/`Println` witnesses keep `StdLogger` itself, which they only assume), so that the three axioms
hold together under one model. `StdLogger l` means "`l` is `log`'s standard logger `std`" (go1.26.11
`log/log.go:87`, `var std = New(os.Stderr, "", LstdFlags)`, set only by the package initializer;
`:90`, `func Default() *Logger { return std }`); `std` is `New`'s `new(Logger)` (`:72`), so it is not nil.
That is the part of the meaning a pure `Prop` of the address can state: which object `std` is, and that
its `out` is the non-nil `os.Stderr` (what `Printf`/`Println` need, `:266`, `:274`), are facts of the heap.
-/
def StdLogger.interp : Loc → Prop := fun l => l ≠ null

/-- **A model of `log.Default.impl`**: a fresh `Logger`, not nil, so `StdLogger.interp` holds of it. -/
theorem LogDefault.implOk_witness :
    LogDefault.implSpec (GF := GF)
      (λ: <>, let: "l" := (GoAlloc log.Logger.ty) (GoZeroVal log.Logger.ty #()) in "l" : val)
      StdLogger.interp := by
  wp_start
  wp_auto
  ihave %Hnn := typedPointsto_not_null _ _ _ $$ l
  iapply HΦ
  ipureintro
  exact ⟨Hnn, Hnn⟩

/-- **A model of `log.Logger.Printf.impl`**: it returns (the operands untouched), whatever `StdLogger`
is (kept opaque: the pin gate's witnesses replace only `val` bodies, #94 7761352652). -/
theorem LoggerPrintf.implOk_witness :
    LoggerPrintf.implSpec (GF := GF) (λ: "l", λ: "format", λ: "v", #() : val) StdLogger := by
  intro l msg arg xs dq _ _
  wp_start as ⟨Hsl, Hok⟩
  iapply HΦ
  iframe

/-- **A model of `log.Logger.Println.impl`**: it returns (the operands untouched), whatever `StdLogger`
is (kept opaque, as `LoggerPrintf.implOk_witness`). -/
theorem LoggerPrintln.implOk_witness :
    LoggerPrintln.implSpec (GF := GF) (λ: "l", λ: "v", #() : val) StdLogger := by
  intro l arg xs dq _
  wp_start as ⟨Hsl, Hok⟩
  iapply HΦ
  iframe

/-- `LogDefault.spec` from the axiom on the body `log.Assumptions` pin the entry to. -/
theorem LogDefault.wp_proof : LogDefault.spec GF := by
  unfold LogDefault.spec
  simp only [func_unfold]
  exact LogDefault.implOk

/-- `LoggerPrintf.spec` from the axiom on the body `log.Assumptions` pin the entry to. -/
theorem LoggerPrintf.wp_proof : LoggerPrintf.spec GF := by
  intro l msg arg xs dq hstd hfmt
  wp_start as ⟨Hsl, Hok⟩
  wp_apply (LoggerPrintf.implOk l msg arg xs dq hstd hfmt) $$ [$Hpkg $Hsl $Hok]
  iexact HΦ

/-- `LoggerPrintln.spec` from the axiom on the body `log.Assumptions` pin the entry to. -/
theorem LoggerPrintln.wp_proof : LoggerPrintln.spec GF := by
  intro l arg xs dq hstd
  wp_start as ⟨Hsl, Hok⟩
  wp_apply (LoggerPrintln.implOk l arg xs dq hstd) $$ [$Hpkg $Hsl $Hok]
  iexact HΦ

end github_com.despreston.go_craq

/-- The class the proofs take, from the axioms. -/
theorem github_com.despreston.go_craq.logSpecs_holds :
    github_com.despreston.go_craq.LogSpecs GF :=
  ⟨github_com.despreston.go_craq.LogDefault.wp_proof,
   github_com.despreston.go_craq.LoggerPrintf.wp_proof,
   github_com.despreston.go_craq.LoggerPrintln.wp_proof⟩

end ax

end Perennial
