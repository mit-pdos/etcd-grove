/-
`(*Versions).JSONModelUnmarshal(data, v)` (jsongen's same-package method, version's `json_model_gen.go`; the
encoding/json model's `Unmarshal` calls it for a `*Versions`), **total**: on any bytes, into any `Versions` `*p`:
bytes that are not one valid JSON value (`jsoncodec.validL`) give an error and leave `*p`; valid bytes leave what
they decode to (`version.verDecode`, from the old value), with no error exactly when the decoding recorded none (a
value of the wrong kind). `isPkgInit strings` (`FoldEq`'s). #102 item 11, 2026-12-22.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.version.JsonDec

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.version.Assumptions]

open go_etcd_io.etcd.api.v3 in
/-- See the file header. -/
abbrev version.Versions.JSONModelUnmarshal.spec : Prop :=
  ∀ (jr : Loc) (data : GoSlice) (dq : DFrac) (bs : List w8) (p : Loc) (v : version.Versions),
  {{ (isPkgInit (PROP := IProp GF) pkg_id.strings ∗ data ↦*{dq} bs ∗ p ↦ v : IProp GF) }}
    (App (App (Val (jr @!! go.GoType.PointerType version.Versions.ty
        @!! go!"JSONModelUnmarshal")) (Val #data))
      (Val #(interface.mkOk (go.GoType.PointerType version.Versions.ty) #p)))
  {{ (err : GoInterface), RET #err; data ↦*{dq} bs ∗
      ((⌜¬ models_lab.jsoncodec.validL bs ∧ err ≠ GoInterface.nil⌝ ∗ p ↦ v) ∨
       (⌜models_lab.jsoncodec.validL bs ∧
          (err = GoInterface.nil ↔ (version.verDecode v bs).err = false)⌝ ∗
        p ↦ (version.verDecode v bs).v)) }}

end spec

end EtcdGrove
end Perennial
