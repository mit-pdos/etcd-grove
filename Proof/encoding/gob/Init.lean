/-
Package initialization of `encoding.gob`
(item 8, 2026-10-17): its `wp_initialize'`.

Its fact is `True`. It is translated names (and types) only, no import
translated, so its initializer initializes none of its imports; it runs the untranslated initializers of
its variables (`X.init`, `opaque`s of the translation), which the trust-boundary axiom `opaqueInitsOk` says
run without panicking, and its trusted `init` functions, whose models are `opaque` bodies
(`init.«k».impl`, `TrustedCode/encoding/gob.lean`), which the trust-boundary axioms `init_k_implOk` say return.
Go runs them at program start (go1.27.3's `encoding/gob`), and every program importing the package
starts (the variables' initializers build the package's predefined wire types and operation tables, the
same at every start, whatever the environment; the `init`s' checks hold for the same reason, its
`panic`s are unreachable on a 64-bit target), so each returns without panicking; they write only the
package's own variables, names-only and not allocated in the model (no proof owns them). Until 2026-12-15 the whole initializer was the hand-written trust-boundary axiom
`wp_initialize'`, whose conclusion named the `init` functions' table entries, which no class it took
pinned (pin gate, etcd-grove#94).
-/
module

public import Proof.encoding.gob.Base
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
namespace encoding.gob
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The trust boundary: `encoding.gob`'s untranslated variable initializers run.**
Goose translates them names-only, so each `X.init` is an axiom of the translation; Go
runs them at program start, and etcd starts, so each returns without panicking.
Satisfiable whatever the semantics (the `X.init`s are uninterpreted constants). -/
axiom opaqueInitsOk :
    ∀ v ∈ ([errBadUint.init,
        decArrayHelper.init,
        decSliceHelper.init,
        errBadType.init,
        errRange.init,
        decOpTable.init,
        maxIgnoreNestingDepth.init,
        emptyStructType.init,
        errBadCount.init,
        encArrayHelper.init,
        encSliceHelper.init,
        encBufferPool.init,
        encOpTable.init,
        spaceForLength.init,
        gobEncoderInterfaceType.init,
        gobDecoderInterfaceType.init,
        binaryMarshalerInterfaceType.init,
        binaryUnmarshalerInterfaceType.init,
        textMarshalerInterfaceType.init,
        textUnmarshalerInterfaceType.init,
        wireTypeType.init,
        types.init,
        idToTypeSlice.init,
        tBool.init,
        tInt.init,
        tUint.init,
        tFloat.init,
        tBytes.init,
        tString.init,
        tComplex.init,
        decIgnoreOpMap.init,
        tInterface.init,
        tReserved7.init,
        tReserved6.init,
        tReserved5.init,
        tReserved4.init,
        tReserved3.init,
        tReserved2.init,
        tReserved1.init,
        typeInfoMapInit.init,
        tWireType.init] : List val),
    {{ (True : IProp GF) }} (App (Val v) (Val #())) {{ RET #(); True }}

/-- **`opaqueInitsOk` has a model.** The same statement, with each `opaque` `X.init` read as the
body `λ: <>, #()`, holds in every instance (etcd-grove#94). -/
theorem opaqueInitsOk_witness :
    ∀ v ∈ (List.replicate 41 (λ: <>, #()) : List val),
    {{ (True : IProp GF) }} (App (Val v) (Val #())) {{ RET #(); True }} := by
  intro v hv
  rw [List.eq_of_mem_replicate hv]
  wp_start
  iapply HΦ
  itrivial

/-- **The trust boundary: `encoding.gob`'s `init` (`init.«0»`) returns.** Its body is the
`opaque` `init.«0».impl` (`TrustedCode/encoding/gob.lean`: `decode.go:1285`'s, `decOpTable`'s `Int`, `Uint`, `Uintptr` entries by the word size, untranslated), an uninterpreted constant the same in every
semantics instance, to which the package's `Assumptions` pin the function table (`init.«0»_unfold`).
Go runs them at program start (go1.27.3's `encoding/gob`), and every program importing the package
starts (the variables' initializers build the package's predefined wire types and operation tables, the
same at every start, whatever the environment; the `init`s' checks hold for the same reason, its
`panic`s are unreachable on a 64-bit target), so each returns without panicking; they write only the
package's own variables, names-only and not allocated in the model (no proof owns them). The axiom mentions no table entry, so no instance can refute it by binding `init.«0»` to another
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

/-- **The trust boundary: `encoding.gob`'s `init` (`init.«1»`) returns.** Its body is the
`opaque` `init.«1».impl` (`TrustedCode/encoding/gob.lean`: `type.go:280`'s, the predefined wire types' ids checked and the basic types registered, untranslated), an uninterpreted constant the same in every
semantics instance, to which the package's `Assumptions` pin the function table (`init.«1»_unfold`).
Go runs them at program start (go1.27.3's `encoding/gob`), and every program importing the package
starts (the variables' initializers build the package's predefined wire types and operation tables, the
same at every start, whatever the environment; the `init`s' checks hold for the same reason, its
`panic`s are unreachable on a 64-bit target), so each returns without panicking; they write only the
package's own variables, names-only and not allocated in the model (no proof owns them). The axiom mentions no table entry, so no instance can refute it by binding `init.«1»` to another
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

/-- **The trust boundary: `encoding.gob`'s `init` (`init.«2»`) returns.** Its body is the
`opaque` `init.«2».impl` (`TrustedCode/encoding/gob.lean`: `type.go:940`'s, `typeInfoMap.Store(typeInfoMapInit)`, untranslated), an uninterpreted constant the same in every
semantics instance, to which the package's `Assumptions` pin the function table (`init.«2»_unfold`).
Go runs them at program start (go1.27.3's `encoding/gob`), and every program importing the package
starts (the variables' initializers build the package's predefined wire types and operation tables, the
same at every start, whatever the environment; the `init`s' checks hold for the same reason, its
`panic`s are unreachable on a 64-bit target), so each returns without panicking; they write only the
package's own variables, names-only and not allocated in the model (no proof owns them). The axiom mentions no table entry, so no instance can refute it by binding `init.«2»` to another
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

end encoding.gob
end opaqueInits

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.encoding.gob.Assumptions]

namespace encoding.gob

theorem wp_initialize'_lb (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.encoding.gob get_is_pkg_init) (σ0 : GMap GoString Bool) :
    {{ EtcdGrove.ownInitLb get_is_pkg_init σ0 }}
      (App (Val initialize') (Val #()))
    {{ RET #(); EtcdGrove.ownInitLb get_is_pkg_init σ0 ∗
        isPkgInit (PROP := IProp GF) pkg_id.encoding.gob }} := by
  wp_start as Hown
  iapply EtcdGrove.wp_package_init_lb (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply (opaqueInitsOk errBadUint.init (by mem_tac))
  wp_apply (opaqueInitsOk decArrayHelper.init (by mem_tac))
  wp_apply (opaqueInitsOk decSliceHelper.init (by mem_tac))
  wp_apply (opaqueInitsOk errBadType.init (by mem_tac))
  wp_apply (opaqueInitsOk errRange.init (by mem_tac))
  wp_apply (opaqueInitsOk decOpTable.init (by mem_tac))
  wp_apply (opaqueInitsOk maxIgnoreNestingDepth.init (by mem_tac))
  wp_apply (opaqueInitsOk emptyStructType.init (by mem_tac))
  wp_apply (opaqueInitsOk errBadCount.init (by mem_tac))
  wp_apply (opaqueInitsOk encArrayHelper.init (by mem_tac))
  wp_apply (opaqueInitsOk encSliceHelper.init (by mem_tac))
  wp_apply (opaqueInitsOk encBufferPool.init (by mem_tac))
  wp_apply (opaqueInitsOk encOpTable.init (by mem_tac))
  wp_apply (opaqueInitsOk spaceForLength.init (by mem_tac))
  wp_apply (opaqueInitsOk gobEncoderInterfaceType.init (by mem_tac))
  wp_apply (opaqueInitsOk gobDecoderInterfaceType.init (by mem_tac))
  wp_apply (opaqueInitsOk binaryMarshalerInterfaceType.init (by mem_tac))
  wp_apply (opaqueInitsOk binaryUnmarshalerInterfaceType.init (by mem_tac))
  wp_apply (opaqueInitsOk textMarshalerInterfaceType.init (by mem_tac))
  wp_apply (opaqueInitsOk textUnmarshalerInterfaceType.init (by mem_tac))
  wp_apply (opaqueInitsOk wireTypeType.init (by mem_tac))
  wp_apply (opaqueInitsOk types.init (by mem_tac))
  wp_apply (opaqueInitsOk idToTypeSlice.init (by mem_tac))
  wp_apply (opaqueInitsOk tBool.init (by mem_tac))
  wp_apply (opaqueInitsOk tInt.init (by mem_tac))
  wp_apply (opaqueInitsOk tUint.init (by mem_tac))
  wp_apply (opaqueInitsOk tFloat.init (by mem_tac))
  wp_apply (opaqueInitsOk tBytes.init (by mem_tac))
  wp_apply (opaqueInitsOk tString.init (by mem_tac))
  wp_apply (opaqueInitsOk tComplex.init (by mem_tac))
  wp_apply (opaqueInitsOk decIgnoreOpMap.init (by mem_tac))
  wp_apply (opaqueInitsOk tInterface.init (by mem_tac))
  wp_apply (opaqueInitsOk tReserved7.init (by mem_tac))
  wp_apply (opaqueInitsOk tReserved6.init (by mem_tac))
  wp_apply (opaqueInitsOk tReserved5.init (by mem_tac))
  wp_apply (opaqueInitsOk tReserved4.init (by mem_tac))
  wp_apply (opaqueInitsOk tReserved3.init (by mem_tac))
  wp_apply (opaqueInitsOk tReserved2.init (by mem_tac))
  wp_apply (opaqueInitsOk tReserved1.init (by mem_tac))
  wp_apply (opaqueInitsOk typeInfoMapInit.init (by mem_tac))
  wp_apply (opaqueInitsOk tWireType.init (by mem_tac))
  -- the trusted init.«0»: its `Assumptions` field unfolds it to its opaque body, of axiom `init_0_implOk`
  wp_func_call
  wp_apply init_0_implOk
  -- the trusted init.«1»: its `Assumptions` field unfolds it to its opaque body, of axiom `init_1_implOk`
  wp_func_call
  wp_apply init_1_implOk
  -- the trusted init.«2»: its `Assumptions` field unfolds it to its opaque body, of axiom `init_2_implOk`
  wp_func_call
  wp_apply init_2_implOk
  iframe Hown
  is_pkg_init_finish

/-- Perennial's form, from `wp_initialize'_lb`. -/
theorem wp_initialize' (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.encoding.gob get_is_pkg_init) :
    {{ ownInitializing get_is_pkg_init }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗
        isPkgInit (PROP := IProp GF) pkg_id.encoding.gob }} :=
  EtcdGrove.wp_init_of_lb _ _ _ (wp_initialize'_lb get_is_pkg_init Hinit)


end encoding.gob

end init

end Perennial
