/-
Package initialization of `github_com.gogo.protobuf.proto`
(item 8, 2026-10-17): its `wp_initialize'`.

Its fact is `True`. It is translated names (and types) only, no import
translated, so its initializer initializes none of its imports; it runs the untranslated initializers of
its variables (`X.init`, `opaque`s of the translation), which the trust-boundary axiom `opaqueInitsOk` says
run without panicking, and its trusted `init` functions, whose models are `opaque` bodies
(`init.«k».impl`, `Rabia/TrustedCode/github_com/gogo/protobuf/proto.lean`), which the trust-boundary axioms `init_k_implOk` say return.
Go runs them at program start (gogo/protobuf v1.3.2), and rabia's program starts (the variables'
initializers are the package's maps, errors, extension descriptors and descriptor bytes, the same at every
start; `RegisterType` logs a duplicate, `RegisterFile` is a map store, and the only panic,
`RegisterExtension`'s on a field number already registered for the same type, is unreachable: gogoproto's
numbers are its own, each registered once), so each returns without panicking; they write only `proto`'s
registries and the packages' own variables, names-only and not allocated in the model (rabia's registration
specs, the hypotheses `proto.Hyps`, frame nothing of them). Until 2026-12-15 the whole initializer was the hand-written trust-boundary axiom
`wp_initialize'`, whose conclusion named the `init` functions' table entries, which no class it took
pinned (pin gate, etcd-grove#94).
-/
module

public import Rabia.Proof.github_com.gogo.protobuf.proto.Base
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
namespace github_com.gogo.protobuf.proto
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **The trust boundary: `github_com.gogo.protobuf.proto`'s untranslated variable initializers run.**
Goose translates them names-only, so each `X.init` is an axiom of the translation; Go
runs them at program start, and etcd starts, so each returns without panicking.
Satisfiable whatever the semantics (the `X.init`s are uninterpreted constants). -/
axiom opaqueInitsOk :
    ∀ v ∈ ([customType.init,
        errOverflow.init,
        ErrInternalBadWireType.init,
        discardInfoMap.init,
        durationType.init,
        errRepeatedHasNil.init,
        errOneofHasNil.init,
        ErrNil.init,
        ErrTooLarge.init,
        ErrMissingExtension.init,
        errNotExtendable.init,
        extProp.init,
        extensionMaps.init,
        errInvalidUTF8.init,
        defaults.init,
        int32PtrType.init,
        errNoMessageTypeID.init,
        «_».init,
        ptrSize.init,
        protoMessageType.init,
        marshalerType.init,
        propertiesMap.init,
        enumValueMaps.init,
        enumStringMaps.init,
        protoTypedNils.init,
        protoMapTypes.init,
        revProtoTypes.init,
        protoFiles.init,
        sizerType.init,
        protosizerType.init,
        marshalInfoMap.init,
        uint8SliceType.init,
        mergeInfoMap.init,
        unmarshalInfoMap.init,
        errInternalBadWireType.init,
        newline.init,
        spaces.init,
        endBraceNewline.init,
        backslashN.init,
        backslashR.init,
        backslashT.init,
        backslashDQ.init,
        backslashBS.init,
        posInf.init,
        negInf.init,
        nan.init,
        textMarshalerType.init,
        defaultTextMarshaler.init,
        compactTextMarshaler.init,
        errBadUTF8.init,
        timeType.init] : List val),
    {{ (True : IProp GF) }} (App (Val v) (Val #())) {{ RET #(); True }}

/-- **`opaqueInitsOk` has a model.** The same statement, with each `opaque` `X.init` read as the
body `λ: <>, #()`, holds in every instance (etcd-grove#94). -/
theorem opaqueInitsOk_witness :
    ∀ v ∈ (List.replicate 51 (λ: <>, #()) : List val),
    {{ (True : IProp GF) }} (App (Val v) (Val #())) {{ RET #(); True }} := by
  intro v hv
  rw [List.eq_of_mem_replicate hv]
  wp_start
  iapply HΦ
  itrivial

/-- **The trust boundary: `github_com.gogo.protobuf.proto`'s `init` (`init.«0»`) returns.** Its body is the
`opaque` `init.«0».impl` (`Rabia/TrustedCode/github_com/gogo/protobuf/proto.lean`: `duration_gogo.go:47`'s, `RegisterType` of `duration`, untranslated), an uninterpreted constant the same in every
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

/-- **The trust boundary: `github_com.gogo.protobuf.proto`'s `init` (`init.«1»`) returns.** Its body is the
`opaque` `init.«1».impl` (`Rabia/TrustedCode/github_com/gogo/protobuf/proto.lean`: `timestamp_gogo.go:47`'s, `RegisterType` of `timestamp`, untranslated), an uninterpreted constant the same in every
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

/-- **The trust boundary: `github_com.gogo.protobuf.proto`'s `init` (`init.«2»`) returns.** Its body is the
`opaque` `init.«2».impl` (`Rabia/TrustedCode/github_com/gogo/protobuf/proto.lean`: `wrappers_gogo.go:103`'s, `RegisterType` of the nine wrapper types, untranslated), an uninterpreted constant the same in every
semantics instance, to which the package's `Assumptions` pin the function table (`init.«2»_unfold`).
Go runs them at program start (gogo/protobuf v1.3.2), and rabia's program starts (the variables'
initializers are the package's maps, errors, extension descriptors and descriptor bytes, the same at every
start; `RegisterType` logs a duplicate, `RegisterFile` is a map store, and the only panic,
`RegisterExtension`'s on a field number already registered for the same type, is unreachable: gogoproto's
numbers are its own, each registered once), so each returns without panicking; they write only `proto`'s
registries and the packages' own variables, names-only and not allocated in the model (rabia's registration
specs, the hypotheses `proto.Hyps`, frame nothing of them). The axiom mentions no table entry, so no instance can refute it by binding `init.«2»` to another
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

end github_com.gogo.protobuf.proto
end opaqueInits

section init
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : _root_.Perennial.github_com.gogo.protobuf.proto.Assumptions]

namespace github_com.gogo.protobuf.proto

set_option maxHeartbeats 8000000 in
theorem wp_initialize'_lb (get_is_pkg_init : GoString → IProp GF)
    (Hinit : GetIsPkgInitProp pkg_id.github_com.gogo.protobuf.proto get_is_pkg_init) (σ0 : GMap GoString Bool) :
    {{ EtcdGrove.ownInitLb get_is_pkg_init σ0 }}
      (App (Val initialize') (Val #()))
    {{ RET #(); EtcdGrove.ownInitLb get_is_pkg_init σ0 ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.gogo.protobuf.proto }} := by
  wp_start as Hown
  iapply EtcdGrove.wp_package_init_lb (heq := Hinit.1) $$ [Hown] HΦ
  iframe Hown
  iintro Hown
  wp_auto
  wp_apply (opaqueInitsOk customType.init (by mem_tac))
  wp_apply (opaqueInitsOk errOverflow.init (by mem_tac))
  wp_apply (opaqueInitsOk ErrInternalBadWireType.init (by mem_tac))
  wp_apply (opaqueInitsOk discardInfoMap.init (by mem_tac))
  wp_apply (opaqueInitsOk durationType.init (by mem_tac))
  wp_apply (opaqueInitsOk errRepeatedHasNil.init (by mem_tac))
  wp_apply (opaqueInitsOk errOneofHasNil.init (by mem_tac))
  wp_apply (opaqueInitsOk ErrNil.init (by mem_tac))
  wp_apply (opaqueInitsOk ErrTooLarge.init (by mem_tac))
  wp_apply (opaqueInitsOk ErrMissingExtension.init (by mem_tac))
  wp_apply (opaqueInitsOk errNotExtendable.init (by mem_tac))
  wp_apply (opaqueInitsOk extProp.init (by mem_tac))
  wp_apply (opaqueInitsOk extensionMaps.init (by mem_tac))
  wp_apply (opaqueInitsOk errInvalidUTF8.init (by mem_tac))
  wp_apply (opaqueInitsOk defaults.init (by mem_tac))
  wp_apply (opaqueInitsOk int32PtrType.init (by mem_tac))
  wp_apply (opaqueInitsOk errNoMessageTypeID.init (by mem_tac))
  wp_apply (opaqueInitsOk «_».init (by mem_tac))
  wp_apply (opaqueInitsOk ptrSize.init (by mem_tac))
  wp_apply (opaqueInitsOk protoMessageType.init (by mem_tac))
  wp_apply (opaqueInitsOk marshalerType.init (by mem_tac))
  wp_apply (opaqueInitsOk propertiesMap.init (by mem_tac))
  wp_apply (opaqueInitsOk enumValueMaps.init (by mem_tac))
  wp_apply (opaqueInitsOk enumStringMaps.init (by mem_tac))
  wp_apply (opaqueInitsOk protoTypedNils.init (by mem_tac))
  wp_apply (opaqueInitsOk protoMapTypes.init (by mem_tac))
  wp_apply (opaqueInitsOk revProtoTypes.init (by mem_tac))
  wp_apply (opaqueInitsOk protoFiles.init (by mem_tac))
  wp_apply (opaqueInitsOk sizerType.init (by mem_tac))
  wp_apply (opaqueInitsOk protosizerType.init (by mem_tac))
  wp_apply (opaqueInitsOk marshalInfoMap.init (by mem_tac))
  wp_apply (opaqueInitsOk uint8SliceType.init (by mem_tac))
  wp_apply (opaqueInitsOk mergeInfoMap.init (by mem_tac))
  wp_apply (opaqueInitsOk unmarshalInfoMap.init (by mem_tac))
  wp_apply (opaqueInitsOk errInternalBadWireType.init (by mem_tac))
  wp_apply (opaqueInitsOk newline.init (by mem_tac))
  wp_apply (opaqueInitsOk spaces.init (by mem_tac))
  wp_apply (opaqueInitsOk endBraceNewline.init (by mem_tac))
  wp_apply (opaqueInitsOk backslashN.init (by mem_tac))
  wp_apply (opaqueInitsOk backslashR.init (by mem_tac))
  wp_apply (opaqueInitsOk backslashT.init (by mem_tac))
  wp_apply (opaqueInitsOk backslashDQ.init (by mem_tac))
  wp_apply (opaqueInitsOk backslashBS.init (by mem_tac))
  wp_apply (opaqueInitsOk posInf.init (by mem_tac))
  wp_apply (opaqueInitsOk negInf.init (by mem_tac))
  wp_apply (opaqueInitsOk nan.init (by mem_tac))
  wp_apply (opaqueInitsOk textMarshalerType.init (by mem_tac))
  wp_apply (opaqueInitsOk defaultTextMarshaler.init (by mem_tac))
  wp_apply (opaqueInitsOk compactTextMarshaler.init (by mem_tac))
  wp_apply (opaqueInitsOk errBadUTF8.init (by mem_tac))
  wp_apply (opaqueInitsOk timeType.init (by mem_tac))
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
    (Hinit : GetIsPkgInitProp pkg_id.github_com.gogo.protobuf.proto get_is_pkg_init) :
    {{ ownInitializing get_is_pkg_init }}
      (App (Val initialize') (Val #()))
    {{ RET #(); ownInitializing get_is_pkg_init ∗
        isPkgInit (PROP := IProp GF) pkg_id.github_com.gogo.protobuf.proto }} :=
  EtcdGrove.wp_init_of_lb _ _ _ (wp_initialize'_lb get_is_pkg_init Hinit)


end github_com.gogo.protobuf.proto

end init

end Perennial
