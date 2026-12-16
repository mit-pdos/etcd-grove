/-
Package initialization of `gopkg_in.yaml_v2`
(item 8, 2026-10-17): its `wp_initialize'`.

Its fact is `True`. It is translated names (and types) only, no import
translated, so its initializer initializes none of its imports; it runs the untranslated initializers of
its variables (`X.init`, `opaque`s of the translation), which the trust-boundary axiom `opaqueInitsOk` says
run without panicking, and its trusted `init` functions, whose models are `opaque` bodies
(`init.«k».impl`, `QuePaxa/TrustedCode/gopkg_in/yaml_v2.lean`), which the trust-boundary axioms `init_k_implOk` say return.
Go runs them at program start (yaml.v2 v2.4.0), and quepaxa's program starts (the variables'
initializers are the package's tables, maps, regular expressions and errors, the same at every start; the
`init` stores at constant indices below 128 into a 256-byte slice and into a fresh map), so each returns
without panicking; they write only the package's own variables, names-only and not allocated in the model
(no proof owns them). Until 2026-12-15 the whole initializer was the hand-written trust-boundary axiom
`wp_initialize'`, whose conclusion named the `init` functions' table entries, which no class it took
pinned (pin gate, etcd-grove#94).
-/
module

public import QuePaxa.Proof.gopkg_in.yaml_v2.Base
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
namespace gopkg_in.yaml_v2
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The trust boundary: `gopkg_in.yaml_v2`'s untranslated variable initializers run.**
Goose translates them names-only, so each `X.init` is an axiom of the translation; Go
runs them at program start, and etcd starts, so each returns without panicking.
Satisfiable whatever the semantics (the `X.init`s are uninterpreted constants). -/
axiom opaqueInitsOk :
    ∀ v ∈ ([disableLineWrapping.init,
        mapItemType.init,
        durationType.init,
        defaultMapType.init,
        ifaceType.init,
        timeType.init,
        ptrTimeType.init,
        base60float.init,
        default_tag_directives.init,
        resolveTable.init,
        resolveMap.init,
        yamlStyleFloat.init,
        allowedTimestampFormats.init,
        structMap.init,
        eventStrings.init] : List val),
    {{ (True : IProp GF) }} (App (Val v) (Val #())) {{ RET #(); True }}

/-- **`opaqueInitsOk` has a model.** The same statement, with each `opaque` `X.init` read as the
body `λ: <>, #()`, holds in every instance (etcd-grove#94). -/
theorem opaqueInitsOk_witness :
    ∀ v ∈ (List.replicate 15 (λ: <>, #()) : List val),
    {{ (True : IProp GF) }} (App (Val v) (Val #())) {{ RET #(); True }} := by
  intro v hv
  rw [List.eq_of_mem_replicate hv]
  wp_start
  iapply HΦ
  itrivial

/-- **The trust boundary: `gopkg_in.yaml_v2`'s `init` (`init.«0»`) returns.** Its body is the
`opaque` `init.«0».impl` (`QuePaxa/TrustedCode/gopkg_in/yaml_v2.lean`: `resolve.go:20`'s, `resolveTable` and `resolveMap` filled from constants, untranslated), an uninterpreted constant the same in every
semantics instance, to which the package's `Assumptions` pin the function table (`init.«0»_unfold`).
Go runs them at program start (yaml.v2 v2.4.0), and quepaxa's program starts (the variables'
initializers are the package's tables, maps, regular expressions and errors, the same at every start; the
`init` stores at constant indices below 128 into a 256-byte slice and into a fresh map), so each returns
without panicking; they write only the package's own variables, names-only and not allocated in the model
(no proof owns them). The axiom mentions no table entry, so no instance can refute it by binding `init.«0»` to another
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

end gopkg_in.yaml_v2
end opaqueInits

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.gopkg_in.yaml_v2.Assumptions]

namespace gopkg_in.yaml_v2

theorem wp_initialize'_lb (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.gopkg_in.yaml_v2 get_is_pkg_init) (σ0 : GMap GoString Bool) :
    {{ EtcdGrove.ownInitLb get_is_pkg_init σ0 }}
      (App (Val initialize') (Val #()))
    {{ RET #(); EtcdGrove.ownInitLb get_is_pkg_init σ0 ∗
        isPkgInit (PROP := IProp GF) pkg_id.gopkg_in.yaml_v2 }} := by
  wp_start as Hown
  iapply EtcdGrove.wp_package_init_lb (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply (opaqueInitsOk disableLineWrapping.init (by mem_tac))
  wp_apply (opaqueInitsOk mapItemType.init (by mem_tac))
  wp_apply (opaqueInitsOk durationType.init (by mem_tac))
  wp_apply (opaqueInitsOk defaultMapType.init (by mem_tac))
  wp_apply (opaqueInitsOk ifaceType.init (by mem_tac))
  wp_apply (opaqueInitsOk timeType.init (by mem_tac))
  wp_apply (opaqueInitsOk ptrTimeType.init (by mem_tac))
  wp_apply (opaqueInitsOk base60float.init (by mem_tac))
  wp_apply (opaqueInitsOk default_tag_directives.init (by mem_tac))
  wp_apply (opaqueInitsOk resolveTable.init (by mem_tac))
  wp_apply (opaqueInitsOk resolveMap.init (by mem_tac))
  wp_apply (opaqueInitsOk yamlStyleFloat.init (by mem_tac))
  wp_apply (opaqueInitsOk allowedTimestampFormats.init (by mem_tac))
  wp_apply (opaqueInitsOk structMap.init (by mem_tac))
  wp_apply (opaqueInitsOk eventStrings.init (by mem_tac))
  -- the trusted init.«0»: its `Assumptions` field unfolds it to its opaque body, of axiom `init_0_implOk`
  wp_func_call
  wp_apply init_0_implOk
  iframe Hown
  is_pkg_init_finish

/-- Perennial's form, from `wp_initialize'_lb`. -/
theorem wp_initialize' (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.gopkg_in.yaml_v2 get_is_pkg_init) :
    {{ ownInitializing get_is_pkg_init }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗
        isPkgInit (PROP := IProp GF) pkg_id.gopkg_in.yaml_v2 }} :=
  EtcdGrove.wp_init_of_lb _ _ _ (wp_initialize'_lb get_is_pkg_init Hinit)


end gopkg_in.yaml_v2

end init

end Perennial
