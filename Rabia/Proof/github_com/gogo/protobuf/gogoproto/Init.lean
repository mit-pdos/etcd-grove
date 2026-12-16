/-
Package initialization of `github_com.gogo.protobuf.gogoproto`
(item 8, 2026-10-17): its `wp_initialize'`.

Its fact is `True`. It is translated names (and types) only, no import
translated, so its initializer initializes none of its imports; it runs the untranslated initializers of
its variables (`X.init`, `opaque`s of the translation), which the trust-boundary axiom `opaqueInitsOk` says
run without panicking, and its trusted `init` functions, whose models are `opaque` bodies
(`init.«k».impl`, `Rabia/TrustedCode/github_com/gogo/protobuf/gogoproto.lean`), which the trust-boundary axioms `init_k_implOk` say return.
Go runs them at program start (gogo/protobuf v1.3.2), and rabia's program starts (the variables'
initializers are the package's maps, errors, extension descriptors and descriptor bytes, the same at every
start; `RegisterType` logs a duplicate, `RegisterFile` is a map store, and the only panic,
`RegisterExtension`'s on a field number already registered for the same type, is unreachable: gogoproto's
numbers are its own, each registered once), so each returns without panicking; they write only `proto`'s
registries and the packages' own variables, names-only and not allocated in the model (rabia's registration
specs, the hypotheses `proto.Hyps`, frame nothing of them). (Go initializes `proto`, which `gogoproto` imports, before them; the translation, which
translates no import, does not.) Until 2026-12-15 the whole initializer was the hand-written trust-boundary axiom
`wp_initialize'`, whose conclusion named the `init` functions' table entries, which no class it took
pinned (pin gate, etcd-grove#94).
-/
module

public import Rabia.Proof.github_com.gogo.protobuf.gogoproto.Base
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
namespace github_com.gogo.protobuf.gogoproto
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The trust boundary: `github_com.gogo.protobuf.gogoproto`'s untranslated variable initializers run.**
Goose translates them names-only, so each `X.init` is an axiom of the translation; Go
runs them at program start, and etcd starts, so each returns without panicking.
Satisfiable whatever the semantics (the `X.init`s are uninterpreted constants). -/
axiom opaqueInitsOk :
    ∀ v ∈ ([«_».init,
        «_».init,
        «_».init,
        E_GoprotoEnumPrefix.init,
        E_GoprotoEnumStringer.init,
        E_EnumStringer.init,
        E_EnumCustomname.init,
        E_Enumdecl.init,
        E_EnumvalueCustomname.init,
        E_GoprotoGettersAll.init,
        E_GoprotoEnumPrefixAll.init,
        E_GoprotoStringerAll.init,
        E_VerboseEqualAll.init,
        E_FaceAll.init,
        E_GostringAll.init,
        E_PopulateAll.init,
        E_StringerAll.init,
        E_OnlyoneAll.init,
        E_EqualAll.init,
        E_DescriptionAll.init,
        E_TestgenAll.init,
        E_BenchgenAll.init,
        E_MarshalerAll.init,
        E_UnmarshalerAll.init,
        E_StableMarshalerAll.init,
        E_SizerAll.init,
        E_GoprotoEnumStringerAll.init,
        E_EnumStringerAll.init,
        E_UnsafeMarshalerAll.init,
        E_UnsafeUnmarshalerAll.init,
        E_GoprotoExtensionsMapAll.init,
        E_GoprotoUnrecognizedAll.init,
        E_GogoprotoImport.init,
        E_ProtosizerAll.init,
        E_CompareAll.init,
        E_TypedeclAll.init,
        E_EnumdeclAll.init,
        E_GoprotoRegistration.init,
        E_MessagenameAll.init,
        E_GoprotoSizecacheAll.init,
        E_GoprotoUnkeyedAll.init,
        E_GoprotoGetters.init,
        E_GoprotoStringer.init,
        E_VerboseEqual.init,
        E_Face.init,
        E_Gostring.init,
        E_Populate.init,
        E_Stringer.init,
        E_Onlyone.init,
        E_Equal.init,
        E_Description.init,
        E_Testgen.init,
        E_Benchgen.init,
        E_Marshaler.init,
        E_Unmarshaler.init,
        E_StableMarshaler.init,
        E_Sizer.init,
        E_UnsafeMarshaler.init,
        E_UnsafeUnmarshaler.init,
        E_GoprotoExtensionsMap.init,
        E_GoprotoUnrecognized.init,
        E_Protosizer.init,
        E_Compare.init,
        E_Typedecl.init,
        E_Messagename.init,
        E_GoprotoSizecache.init,
        E_GoprotoUnkeyed.init,
        E_Nullable.init,
        E_Embed.init,
        E_Customtype.init,
        E_Customname.init,
        E_Jsontag.init,
        E_Moretags.init,
        E_Casttype.init,
        E_Castkey.init,
        E_Castvalue.init,
        E_Stdtime.init,
        E_Stdduration.init,
        E_Wktpointer.init,
        fileDescriptor_592445b5231bc2b9.init] : List val),
    {{ (True : IProp GF) }} (App (Val v) (Val #())) {{ RET #(); True }}

/-- **`opaqueInitsOk` has a model.** The same statement, with each `opaque` `X.init` read as the
body `λ: <>, #()`, holds in every instance (etcd-grove#94). -/
theorem opaqueInitsOk_witness :
    ∀ v ∈ (List.replicate 80 (λ: <>, #()) : List val),
    {{ (True : IProp GF) }} (App (Val v) (Val #())) {{ RET #(); True }} := by
  intro v hv
  rw [List.eq_of_mem_replicate hv]
  wp_start
  iapply HΦ
  itrivial

/-- **The trust boundary: `github_com.gogo.protobuf.gogoproto`'s `init` (`init.«0»`) returns.** Its body is the
`opaque` `init.«0».impl` (`Rabia/TrustedCode/github_com/gogo/protobuf/gogoproto.lean`: `gogo.pb.go:708`'s, `proto.RegisterExtension` of the package's 76 extensions, untranslated), an uninterpreted constant the same in every
semantics instance, to which the package's `Assumptions` pin the function table (`init.«0»_unfold`).
Go runs them at program start (gogo/protobuf v1.3.2), and rabia's program starts (the variables'
initializers are the package's maps, errors, extension descriptors and descriptor bytes, the same at every
start; `RegisterType` logs a duplicate, `RegisterFile` is a map store, and the only panic,
`RegisterExtension`'s on a field number already registered for the same type, is unreachable: gogoproto's
numbers are its own, each registered once), so each returns without panicking; they write only `proto`'s
registries and the packages' own variables, names-only and not allocated in the model (rabia's registration
specs, the hypotheses `proto.Hyps`, frame nothing of them). The axiom mentions no table entry, so no instance can refute it by binding `init.«0»` to another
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

/-- **The trust boundary: `github_com.gogo.protobuf.gogoproto`'s `init` (`init.«1»`) returns.** Its body is the
`opaque` `init.«1».impl` (`Rabia/TrustedCode/github_com/gogo/protobuf/gogoproto.lean`: `gogo.pb.go:787`'s, `proto.RegisterFile("gogo.proto", ...)`, untranslated), an uninterpreted constant the same in every
semantics instance, to which the package's `Assumptions` pin the function table (`init.«1»_unfold`).
Go runs them at program start (gogo/protobuf v1.3.2), and rabia's program starts (the variables'
initializers are the package's maps, errors, extension descriptors and descriptor bytes, the same at every
start; `RegisterType` logs a duplicate, `RegisterFile` is a map store, and the only panic,
`RegisterExtension`'s on a field number already registered for the same type, is unreachable: gogoproto's
numbers are its own, each registered once), so each returns without panicking; they write only `proto`'s
registries and the packages' own variables, names-only and not allocated in the model (rabia's registration
specs, the hypotheses `proto.Hyps`, frame nothing of them). The axiom mentions no table entry, so no instance can refute it by binding `init.«1»` to another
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

end github_com.gogo.protobuf.gogoproto
end opaqueInits

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.github_com.gogo.protobuf.gogoproto.Assumptions]

namespace github_com.gogo.protobuf.gogoproto

set_option maxHeartbeats 8000000 in
theorem wp_initialize'_lb (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.gogo.protobuf.gogoproto get_is_pkg_init) (σ0 : GMap GoString Bool) :
    {{ EtcdGrove.ownInitLb get_is_pkg_init σ0 }}
      (App (Val initialize') (Val #()))
    {{ RET #(); EtcdGrove.ownInitLb get_is_pkg_init σ0 ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.gogo.protobuf.gogoproto }} := by
  wp_start as Hown
  iapply EtcdGrove.wp_package_init_lb (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply (opaqueInitsOk «_».init (by mem_tac))
  wp_apply (opaqueInitsOk «_».init (by mem_tac))
  wp_apply (opaqueInitsOk «_».init (by mem_tac))
  wp_apply (opaqueInitsOk E_GoprotoEnumPrefix.init (by mem_tac))
  wp_apply (opaqueInitsOk E_GoprotoEnumStringer.init (by mem_tac))
  wp_apply (opaqueInitsOk E_EnumStringer.init (by mem_tac))
  wp_apply (opaqueInitsOk E_EnumCustomname.init (by mem_tac))
  wp_apply (opaqueInitsOk E_Enumdecl.init (by mem_tac))
  wp_apply (opaqueInitsOk E_EnumvalueCustomname.init (by mem_tac))
  wp_apply (opaqueInitsOk E_GoprotoGettersAll.init (by mem_tac))
  wp_apply (opaqueInitsOk E_GoprotoEnumPrefixAll.init (by mem_tac))
  wp_apply (opaqueInitsOk E_GoprotoStringerAll.init (by mem_tac))
  wp_apply (opaqueInitsOk E_VerboseEqualAll.init (by mem_tac))
  wp_apply (opaqueInitsOk E_FaceAll.init (by mem_tac))
  wp_apply (opaqueInitsOk E_GostringAll.init (by mem_tac))
  wp_apply (opaqueInitsOk E_PopulateAll.init (by mem_tac))
  wp_apply (opaqueInitsOk E_StringerAll.init (by mem_tac))
  wp_apply (opaqueInitsOk E_OnlyoneAll.init (by mem_tac))
  wp_apply (opaqueInitsOk E_EqualAll.init (by mem_tac))
  wp_apply (opaqueInitsOk E_DescriptionAll.init (by mem_tac))
  wp_apply (opaqueInitsOk E_TestgenAll.init (by mem_tac))
  wp_apply (opaqueInitsOk E_BenchgenAll.init (by mem_tac))
  wp_apply (opaqueInitsOk E_MarshalerAll.init (by mem_tac))
  wp_apply (opaqueInitsOk E_UnmarshalerAll.init (by mem_tac))
  wp_apply (opaqueInitsOk E_StableMarshalerAll.init (by mem_tac))
  wp_apply (opaqueInitsOk E_SizerAll.init (by mem_tac))
  wp_apply (opaqueInitsOk E_GoprotoEnumStringerAll.init (by mem_tac))
  wp_apply (opaqueInitsOk E_EnumStringerAll.init (by mem_tac))
  wp_apply (opaqueInitsOk E_UnsafeMarshalerAll.init (by mem_tac))
  wp_apply (opaqueInitsOk E_UnsafeUnmarshalerAll.init (by mem_tac))
  wp_apply (opaqueInitsOk E_GoprotoExtensionsMapAll.init (by mem_tac))
  wp_apply (opaqueInitsOk E_GoprotoUnrecognizedAll.init (by mem_tac))
  wp_apply (opaqueInitsOk E_GogoprotoImport.init (by mem_tac))
  wp_apply (opaqueInitsOk E_ProtosizerAll.init (by mem_tac))
  wp_apply (opaqueInitsOk E_CompareAll.init (by mem_tac))
  wp_apply (opaqueInitsOk E_TypedeclAll.init (by mem_tac))
  wp_apply (opaqueInitsOk E_EnumdeclAll.init (by mem_tac))
  wp_apply (opaqueInitsOk E_GoprotoRegistration.init (by mem_tac))
  wp_apply (opaqueInitsOk E_MessagenameAll.init (by mem_tac))
  wp_apply (opaqueInitsOk E_GoprotoSizecacheAll.init (by mem_tac))
  wp_apply (opaqueInitsOk E_GoprotoUnkeyedAll.init (by mem_tac))
  wp_apply (opaqueInitsOk E_GoprotoGetters.init (by mem_tac))
  wp_apply (opaqueInitsOk E_GoprotoStringer.init (by mem_tac))
  wp_apply (opaqueInitsOk E_VerboseEqual.init (by mem_tac))
  wp_apply (opaqueInitsOk E_Face.init (by mem_tac))
  wp_apply (opaqueInitsOk E_Gostring.init (by mem_tac))
  wp_apply (opaqueInitsOk E_Populate.init (by mem_tac))
  wp_apply (opaqueInitsOk E_Stringer.init (by mem_tac))
  wp_apply (opaqueInitsOk E_Onlyone.init (by mem_tac))
  wp_apply (opaqueInitsOk E_Equal.init (by mem_tac))
  wp_apply (opaqueInitsOk E_Description.init (by mem_tac))
  wp_apply (opaqueInitsOk E_Testgen.init (by mem_tac))
  wp_apply (opaqueInitsOk E_Benchgen.init (by mem_tac))
  wp_apply (opaqueInitsOk E_Marshaler.init (by mem_tac))
  wp_apply (opaqueInitsOk E_Unmarshaler.init (by mem_tac))
  wp_apply (opaqueInitsOk E_StableMarshaler.init (by mem_tac))
  wp_apply (opaqueInitsOk E_Sizer.init (by mem_tac))
  wp_apply (opaqueInitsOk E_UnsafeMarshaler.init (by mem_tac))
  wp_apply (opaqueInitsOk E_UnsafeUnmarshaler.init (by mem_tac))
  wp_apply (opaqueInitsOk E_GoprotoExtensionsMap.init (by mem_tac))
  wp_apply (opaqueInitsOk E_GoprotoUnrecognized.init (by mem_tac))
  wp_apply (opaqueInitsOk E_Protosizer.init (by mem_tac))
  wp_apply (opaqueInitsOk E_Compare.init (by mem_tac))
  wp_apply (opaqueInitsOk E_Typedecl.init (by mem_tac))
  wp_apply (opaqueInitsOk E_Messagename.init (by mem_tac))
  wp_apply (opaqueInitsOk E_GoprotoSizecache.init (by mem_tac))
  wp_apply (opaqueInitsOk E_GoprotoUnkeyed.init (by mem_tac))
  wp_apply (opaqueInitsOk E_Nullable.init (by mem_tac))
  wp_apply (opaqueInitsOk E_Embed.init (by mem_tac))
  wp_apply (opaqueInitsOk E_Customtype.init (by mem_tac))
  wp_apply (opaqueInitsOk E_Customname.init (by mem_tac))
  wp_apply (opaqueInitsOk E_Jsontag.init (by mem_tac))
  wp_apply (opaqueInitsOk E_Moretags.init (by mem_tac))
  wp_apply (opaqueInitsOk E_Casttype.init (by mem_tac))
  wp_apply (opaqueInitsOk E_Castkey.init (by mem_tac))
  wp_apply (opaqueInitsOk E_Castvalue.init (by mem_tac))
  wp_apply (opaqueInitsOk E_Stdtime.init (by mem_tac))
  wp_apply (opaqueInitsOk E_Stdduration.init (by mem_tac))
  wp_apply (opaqueInitsOk E_Wktpointer.init (by mem_tac))
  wp_apply (opaqueInitsOk fileDescriptor_592445b5231bc2b9.init (by mem_tac))
  -- the trusted init.«0»: its `Assumptions` field unfolds it to its opaque body, of axiom `init_0_implOk`
  wp_func_call
  wp_apply init_0_implOk
  -- the trusted init.«1»: its `Assumptions` field unfolds it to its opaque body, of axiom `init_1_implOk`
  wp_func_call
  wp_apply init_1_implOk
  iframe Hown
  is_pkg_init_finish

/-- Perennial's form, from `wp_initialize'_lb`. -/
theorem wp_initialize' (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.gogo.protobuf.gogoproto get_is_pkg_init) :
    {{ ownInitializing get_is_pkg_init }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.gogo.protobuf.gogoproto }} :=
  EtcdGrove.wp_init_of_lb _ _ _ (wp_initialize'_lb get_is_pkg_init Hinit)


end github_com.gogo.protobuf.gogoproto

end init

end Perennial
