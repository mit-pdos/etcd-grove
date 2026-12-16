/-
Package initialization of `runtime`
(item 8, 2026-10-17): its `wp_initialize'`.

Its fact (Perennial's `runtime.isInit`, `Perennial/Proof/runtime/Base.lean`): `buildVersion`,
which `Version` returns, holds some string, read-only for good. Its initializer runs the trusted
model of `buildVersion`'s initialization (Perennial's `TrustedCode/runtime.lean`: it allocates the
variable and stores an arbitrary string, the linker's; Perennial's `runtime.wp_buildVersion_init`,
whose cell is made persistent here), initializes its imports, and runs its nine trusted `init`
functions, whose models are `opaque` bodies, `init.«k».impl` (Perennial's `TrustedCode/runtime.lean`),
which the trust-boundary axioms `init_k_implOk` say return (etcd-grove#94, 2026-12-15, Perennial
`884eceeb2`; until then names-only, the trust-boundary axiom `initFuncsOk`). Its other 94 initialized
variables are skipped (goose `[[skip]]`, Perennial's `Code/runtime.toml`: the runtime's own tables and
state, which no translated code reads), so its initializer does not run them. (Until Perennial
`160fcf12a`, 2026-11-23, its fact was `True` and `buildVersion` untranslated; until 2026-11-27 the
94 were names-only, run as `X.init`s that the trust-boundary axiom `opaqueInitsOk` said return.)

And the trust-boundary assumptions `GOOS_linux` and `GOARCH_amd64`: the program runs on
linux/amd64 (`runtime.GOOS` and `runtime.GOARCH`, constants that goose leaves axiom `val`s, are
`"linux"` and `"amd64"`), as the repository's other platform facts
assume linux/amd64 (`os.Getpagesize` returns 4096, `Spec/os/Getpagesize.lean`; the Linux file
extension `fsExt`). `runtime`'s `IsPkgInit` instance is Perennial's, whose fact says nothing of
`GOOS`/`GOARCH`, so the
packages that read `GOOS`/`GOARCH` state them in their own facts from these axioms (bbolt's root package,
`bboltRootInit`).
-/
module

public import Perennial.Proof.runtime.Base
public import Perennial.Proof.internal.gomodel.Link
public import Proof.internal.runtime.atomic.Init
public import Proof.internal.runtime.sys.Init
public import Proof.runtime.PkgInitExt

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

section opaqueInits
namespace runtime
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The trust boundary: `runtime`'s `init` (`init.«0»`) returns.** Its body is the
`opaque` `init.«0».impl` (Perennial's `TrustedCode/runtime.lean`: `arena.go`: checks of the user-arena chunk size against the page and heap-arena sizes (`throw` on a mismatch), then `lockInit(&userArenaState.lock, ...)`, untranslated), an uninterpreted constant the same in every
semantics instance, to which the package's `Assumptions` pin the function table (`init.«0»_unfold`).
Go runs it at program start, and etcd starts, so it returns without panicking: the checks compare the runtime's own constants (and `physPageSize`, the kernel's page size, which divides the 8 MiB chunk on linux/amd64), and `lockInit` is empty without the `staticlockranking` experiment. The axiom mentions no table entry, so no instance can refute it by binding `init.«0»` to another
body (as vasnesterov/etcd-grove `Audit/NoGoSemantics.lean` refuted `initFuncsOk`, its form until
2026-12-15, etcd-grove#94); `init_0_implOk_witness` is its model. -/
axiom init_0_implOk [sem : go.Semantics] :
    {{ (True : IProp GF) }} (App (Val init.«0».impl) (Val #())) {{ RET #(); True }}

/-- **`init_0_implOk` has a model.** The same triple, of the witness body `λ: <>, #()` in place
of the `opaque` `init.«0».impl`, holds in every instance: interpreting the opaque as the witness
turns the axiom into this theorem. -/
theorem init_0_implOk_witness :
    {{ (True : IProp GF) }} (App (Val (λ: <>, #() : val)) (Val #())) {{ RET #(); True }} := by
  wp_start
  iapply HΦ
  itrivial

/-- **The trust boundary: `runtime`'s `init` (`init.«1»`) returns.** Its body is the
`opaque` `init.«1».impl` (Perennial's `TrustedCode/runtime.lean`: `cpuflags_amd64.go`: `memmoveBits` set from `cpu.X86.HasAVX`, `HasERMS`, `HasFSRM`, untranslated), an uninterpreted constant the same in every
semantics instance, to which the package's `Assumptions` pin the function table (`init.«1»_unfold`).
Go runs it at program start, and etcd starts, so it returns without panicking: it reads CPU feature flags and stores to a runtime variable. The axiom mentions no table entry, so no instance can refute it by binding `init.«1»` to another
body (as vasnesterov/etcd-grove `Audit/NoGoSemantics.lean` refuted `initFuncsOk`, its form until
2026-12-15, etcd-grove#94); `init_1_implOk_witness` is its model. -/
axiom init_1_implOk [sem : go.Semantics] :
    {{ (True : IProp GF) }} (App (Val init.«1».impl) (Val #())) {{ RET #(); True }}

/-- **`init_1_implOk` has a model.** The same triple, of the witness body `λ: <>, #()` in place
of the `opaque` `init.«1».impl`, holds in every instance: interpreting the opaque as the witness
turns the axiom into this theorem. -/
theorem init_1_implOk_witness :
    {{ (True : IProp GF) }} (App (Val (λ: <>, #() : val)) (Val #())) {{ RET #(); True }} := by
  wp_start
  iapply HΦ
  itrivial

/-- **The trust boundary: `runtime`'s `init` (`init.«2»`) returns.** Its body is the
`opaque` `init.«2».impl` (Perennial's `TrustedCode/runtime.lean`: `mgcstack.go`: `panic` unless `stackWorkBuf` and `stackObjectBuf` fit in a `workbuf`, untranslated), an uninterpreted constant the same in every
semantics instance, to which the package's `Assumptions` pin the function table (`init.«2»_unfold`).
Go runs it at program start, and etcd starts, so it returns without panicking: the sizes are the runtime's own types', checked at every start. The axiom mentions no table entry, so no instance can refute it by binding `init.«2»` to another
body (as vasnesterov/etcd-grove `Audit/NoGoSemantics.lean` refuted `initFuncsOk`, its form until
2026-12-15, etcd-grove#94); `init_2_implOk_witness` is its model. -/
axiom init_2_implOk [sem : go.Semantics] :
    {{ (True : IProp GF) }} (App (Val init.«2».impl) (Val #())) {{ RET #(); True }}

/-- **`init_2_implOk` has a model.** The same triple, of the witness body `λ: <>, #()` in place
of the `opaque` `init.«2».impl`, holds in every instance: interpreting the opaque as the witness
turns the axiom into this theorem. -/
theorem init_2_implOk_witness :
    {{ (True : IProp GF) }} (App (Val (λ: <>, #() : val)) (Val #())) {{ RET #(); True }} := by
  wp_start
  iapply HΦ
  itrivial

/-- **The trust boundary: `runtime`'s `init` (`init.«3»`) returns.** Its body is the
`opaque` `init.«3».impl` (Perennial's `TrustedCode/runtime.lean`: `mgcwork.go`: `throw` unless `workbufAlloc` is a multiple of `pageSize` and `_WorkbufSize`, untranslated), an uninterpreted constant the same in every
semantics instance, to which the package's `Assumptions` pin the function table (`init.«3»_unfold`).
Go runs it at program start, and etcd starts, so it returns without panicking: the operands are the runtime's constants. The axiom mentions no table entry, so no instance can refute it by binding `init.«3»` to another
body (as vasnesterov/etcd-grove `Audit/NoGoSemantics.lean` refuted `initFuncsOk`, its form until
2026-12-15, etcd-grove#94); `init_3_implOk_witness` is its model. -/
axiom init_3_implOk [sem : go.Semantics] :
    {{ (True : IProp GF) }} (App (Val init.«3».impl) (Val #())) {{ RET #(); True }}

/-- **`init_3_implOk` has a model.** The same triple, of the witness body `λ: <>, #()` in place
of the `opaque` `init.«3».impl`, holds in every instance: interpreting the opaque as the witness
turns the axiom into this theorem. -/
theorem init_3_implOk_witness :
    {{ (True : IProp GF) }} (App (Val (λ: <>, #() : val)) (Val #())) {{ RET #(); True }} := by
  wp_start
  iapply HΦ
  itrivial

/-- **The trust boundary: `runtime`'s `init` (`init.«4»`) returns.** Its body is the
`opaque` `init.«4».impl` (Perennial's `TrustedCode/runtime.lean`: `mstats.go`: `throw` unless `memstats.heapStats` is 8-byte aligned and `heapStatsDelta`'s size a multiple of 8, untranslated), an uninterpreted constant the same in every
semantics instance, to which the package's `Assumptions` pin the function table (`init.«4»_unfold`).
Go runs it at program start, and etcd starts, so it returns without panicking: the layout is the runtime's own, checked at every start. The axiom mentions no table entry, so no instance can refute it by binding `init.«4»` to another
body (as vasnesterov/etcd-grove `Audit/NoGoSemantics.lean` refuted `initFuncsOk`, its form until
2026-12-15, etcd-grove#94); `init_4_implOk_witness` is its model. -/
axiom init_4_implOk [sem : go.Semantics] :
    {{ (True : IProp GF) }} (App (Val init.«4».impl) (Val #())) {{ RET #(); True }}

/-- **`init_4_implOk` has a model.** The same triple, of the witness body `λ: <>, #()` in place
of the `opaque` `init.«4».impl`, holds in every instance: interpreting the opaque as the witness
turns the axiom into this theorem. -/
theorem init_4_implOk_witness :
    {{ (True : IProp GF) }} (App (Val (λ: <>, #() : val)) (Val #())) {{ RET #(); True }} := by
  wp_start
  iapply HΦ
  itrivial

/-- **The trust boundary: `runtime`'s `init` (`init.«5»`) returns.** Its body is the
`opaque` `init.«5».impl` (Perennial's `TrustedCode/runtime.lean`: `preempt.go`: `asyncPreemptStack` computed from the frame sizes of `asyncPreempt`, `asyncPreempt2` and `xRegRestore`, `throw` if above `stackNosplit`, untranslated), an uninterpreted constant the same in every
semantics instance, to which the package's `Assumptions` pin the function table (`init.«5»_unfold`).
Go runs it at program start, and etcd starts, so it returns without panicking: the frames are the runtime's own functions', fixed at build time. The axiom mentions no table entry, so no instance can refute it by binding `init.«5»` to another
body (as vasnesterov/etcd-grove `Audit/NoGoSemantics.lean` refuted `initFuncsOk`, its form until
2026-12-15, etcd-grove#94); `init_5_implOk_witness` is its model. -/
axiom init_5_implOk [sem : go.Semantics] :
    {{ (True : IProp GF) }} (App (Val init.«5».impl) (Val #())) {{ RET #(); True }}

/-- **`init_5_implOk` has a model.** The same triple, of the witness body `λ: <>, #()` in place
of the `opaque` `init.«5».impl`, holds in every instance: interpreting the opaque as the witness
turns the axiom into this theorem. -/
theorem init_5_implOk_witness :
    {{ (True : IProp GF) }} (App (Val (λ: <>, #() : val)) (Val #())) {{ RET #(); True }} := by
  wp_start
  iapply HΦ
  itrivial

/-- **The trust boundary: `runtime`'s `init` (`init.«6»`) returns.** Its body is the
`opaque` `init.«6».impl` (Perennial's `TrustedCode/runtime.lean`: `proc.go`: `internal/runtime/exithook`'s `Gosched`, `Goid` and `Throw` set, untranslated), an uninterpreted constant the same in every
semantics instance, to which the package's `Assumptions` pin the function table (`init.«6»_unfold`).
Go runs it at program start, and etcd starts, so it returns without panicking: it stores three function values. The axiom mentions no table entry, so no instance can refute it by binding `init.«6»` to another
body (as vasnesterov/etcd-grove `Audit/NoGoSemantics.lean` refuted `initFuncsOk`, its form until
2026-12-15, etcd-grove#94); `init_6_implOk_witness` is its model. -/
axiom init_6_implOk [sem : go.Semantics] :
    {{ (True : IProp GF) }} (App (Val init.«6».impl) (Val #())) {{ RET #(); True }}

/-- **`init_6_implOk` has a model.** The same triple, of the witness body `λ: <>, #()` in place
of the `opaque` `init.«6».impl`, holds in every instance: interpreting the opaque as the witness
turns the axiom into this theorem. -/
theorem init_6_implOk_witness :
    {{ (True : IProp GF) }} (App (Val (λ: <>, #() : val)) (Val #())) {{ RET #(); True }} := by
  wp_start
  iapply HΦ
  itrivial

/-- **The trust boundary: `runtime`'s `init` (`init.«7»`) returns.** Its body is the
`opaque` `init.«7».impl` (Perennial's `TrustedCode/runtime.lean`: `proc.go`: `go forcegchelper()`, untranslated), an uninterpreted constant the same in every
semantics instance, to which the package's `Assumptions` pin the function table (`init.«7»_unfold`).
Go runs it at program start, and etcd starts, so it returns without panicking: it starts a goroutine (which parks) and returns. The axiom mentions no table entry, so no instance can refute it by binding `init.«7»` to another
body (as vasnesterov/etcd-grove `Audit/NoGoSemantics.lean` refuted `initFuncsOk`, its form until
2026-12-15, etcd-grove#94); `init_7_implOk_witness` is its model. -/
axiom init_7_implOk [sem : go.Semantics] :
    {{ (True : IProp GF) }} (App (Val init.«7».impl) (Val #())) {{ RET #(); True }}

/-- **`init_7_implOk` has a model.** The same triple, of the witness body `λ: <>, #()` in place
of the `opaque` `init.«7».impl`, holds in every instance: interpreting the opaque as the witness
turns the axiom into this theorem. -/
theorem init_7_implOk_witness :
    {{ (True : IProp GF) }} (App (Val (λ: <>, #() : val)) (Val #())) {{ RET #(); True }} := by
  wp_start
  iapply HΦ
  itrivial

/-- **The trust boundary: `runtime`'s `init` (`init.«8»`) returns.** Its body is the
`opaque` `init.«8».impl` (Perennial's `TrustedCode/runtime.lean`: `signal_unix.go`: `throw` unless `len(sigtable) == _NSIG`, untranslated), an uninterpreted constant the same in every
semantics instance, to which the package's `Assumptions` pin the function table (`init.«8»_unfold`).
Go runs it at program start, and etcd starts, so it returns without panicking: the table is the runtime's own constant array. The axiom mentions no table entry, so no instance can refute it by binding `init.«8»` to another
body (as vasnesterov/etcd-grove `Audit/NoGoSemantics.lean` refuted `initFuncsOk`, its form until
2026-12-15, etcd-grove#94); `init_8_implOk_witness` is its model. -/
axiom init_8_implOk [sem : go.Semantics] :
    {{ (True : IProp GF) }} (App (Val init.«8».impl) (Val #())) {{ RET #(); True }}

/-- **`init_8_implOk` has a model.** The same triple, of the witness body `λ: <>, #()` in place
of the `opaque` `init.«8».impl`, holds in every instance: interpreting the opaque as the witness
turns the axiom into this theorem. -/
theorem init_8_implOk_witness :
    {{ (True : IProp GF) }} (App (Val (λ: <>, #() : val)) (Val #())) {{ RET #(); True }} := by
  wp_start
  iapply HΦ
  itrivial

end runtime
end opaqueInits

namespace runtime

/-- **The trust boundary: the program runs on Linux.** `runtime.GOOS` is the constant
`"linux"` (Go's `GOOS` of the build; goose translates `runtime` names-only, so it is an
axiom `val` with no value). Satisfiable: `GOOS` is an uninterpreted constant. -/
axiom GOOS_linux [GooseExts] [GoGlobalContext] :
    _root_.Perennial.runtime.GOOS = #(go!"linux")

/-- **The trust boundary: the program runs on amd64.** `runtime.GOARCH` is the constant
`"amd64"` (Go's `GOARCH` of the build; an axiom `val` with no value, as `GOOS`). Satisfiable:
`GOARCH` is an uninterpreted constant. -/
axiom GOARCH_amd64 [GooseExts] [GoGlobalContext] :
    _root_.Perennial.runtime.GOARCH = #(go!"amd64")

/-- **`GOOS_linux` has a model.** The same equation, of the witness value `#(go!"linux")` in
place of the `opaque` `runtime.GOOS`: interpreting the opaque as the witness turns the axiom into
this theorem (etcd-grove#94). -/
theorem GOOS_linux_witness [GooseExts] [GoGlobalContext] :
    (#(go!"linux") : val) = #(go!"linux") := rfl

/-- **`GOARCH_amd64` has a model.** The same equation, of the witness value `#(go!"amd64")` in
place of the `opaque` `runtime.GOARCH` (etcd-grove#94). -/
theorem GOARCH_amd64_witness [GooseExts] [GoGlobalContext] :
    (#(go!"amd64") : val) = #(go!"amd64") := rfl

end runtime

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.runtime.Assumptions]

namespace runtime

theorem wp_initialize'_lb (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.runtime get_is_pkg_init) (σ0 : GMap GoString Bool) :
    {{ EtcdGrove.ownInitLb get_is_pkg_init σ0 }}
      (App (Val initialize') (Val #()))
    {{ RET #(); EtcdGrove.ownInitLb get_is_pkg_init σ0 ∗
        isPkgInit (PROP := IProp GF) pkg_id.runtime }} := by
  wp_start as Hown
  iapply EtcdGrove.wp_package_init_lb (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  iapply wp_fupd
  -- buildVersion: its trusted initializer
  wp_apply _root_.Perennial.runtime.wp_buildVersion_init as Hbv
  wp_apply (EtcdGrove.initLb_of_spec pkg_id.internal.gomodel _root_.Perennial.internal.gomodel.initialize'
      EtcdGrove.ExternalInit.internal_gomodel _root_.Perennial.internal.gomodel.wp_initialize' _ Hinit.2.2.2.1) _ $$ Hown as ⟨Hown, #Hd3⟩
  wp_apply (_root_.Perennial.internal.runtime.atomic.wp_initialize'_lb _ Hinit.2.2.1) _ $$ Hown as ⟨Hown, #Hd2⟩
  wp_apply (_root_.Perennial.internal.runtime.sys.wp_initialize'_lb _ Hinit.2.1) _ $$ Hown as ⟨Hown, #Hd1⟩
  -- the trusted init.«0»: its `Assumptions` field unfolds it to its opaque body, of axiom `init_0_implOk`
  wp_func_call
  wp_apply init_0_implOk
  -- the trusted init.«1»: its `Assumptions` field unfolds it to its opaque body, of axiom `init_1_implOk`
  wp_func_call
  wp_apply init_1_implOk
  -- the trusted init.«2»: its `Assumptions` field unfolds it to its opaque body, of axiom `init_2_implOk`
  wp_func_call
  wp_apply init_2_implOk
  -- the trusted init.«3»: its `Assumptions` field unfolds it to its opaque body, of axiom `init_3_implOk`
  wp_func_call
  wp_apply init_3_implOk
  -- the trusted init.«4»: its `Assumptions` field unfolds it to its opaque body, of axiom `init_4_implOk`
  wp_func_call
  wp_apply init_4_implOk
  -- the trusted init.«5»: its `Assumptions` field unfolds it to its opaque body, of axiom `init_5_implOk`
  wp_func_call
  wp_apply init_5_implOk
  -- the trusted init.«6»: its `Assumptions` field unfolds it to its opaque body, of axiom `init_6_implOk`
  wp_func_call
  wp_apply init_6_implOk
  -- the trusted init.«7»: its `Assumptions` field unfolds it to its opaque body, of axiom `init_7_implOk`
  wp_func_call
  wp_apply init_7_implOk
  -- the trusted init.«8»: its `Assumptions` field unfolds it to its opaque body, of axiom `init_8_implOk`
  wp_func_call
  wp_apply init_8_implOk
  ipersist Hbv
  iframe Hown
  imodintro
  isplitr
  · ipureintro
    exact isPanic_intoVal _
  is_pkg_init_finish

/-- Perennial's form, from `wp_initialize'_lb`. -/
theorem wp_initialize' (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.runtime get_is_pkg_init) :
    {{ ownInitializing get_is_pkg_init }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗
        isPkgInit (PROP := IProp GF) pkg_id.runtime }} :=
  EtcdGrove.wp_init_of_lb _ _ _ (wp_initialize'_lb get_is_pkg_init Hinit)


end runtime

end init

end Perennial
