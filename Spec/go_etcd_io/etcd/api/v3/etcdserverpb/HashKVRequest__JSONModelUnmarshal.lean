/-
`(*HashKVRequest).JSONModelUnmarshal(data, v)` (jsongen's same-package method, etcdserverpb's
`json_model_gen.go`; the encoding/json model's `Unmarshal` calls it for a `*HashKVRequest`), **total**
(#85 hashkv2, 2026-12-04): on any bytes, into any `HashKVRequest` `*p`: bytes that are not one valid JSON
value (`jsoncodec.validL`) give an error and leave `*p`; valid bytes set `Revision` to what they decode
to (`etcdserverpb.hkvDecode`, from the old `Revision`: a `revision` member, the last one if repeated,
matched exactly or under case folding; `null` or no such member keeps it) and leave the other fields, with
no error exactly when the decoding recorded none (a value of the wrong kind, a number not an `int64`).
No premise: the model is never stuck on a `HashKVRequest` (`etcdserverpb.hkvRun_some`). `isPkgInit
strings` (`FoldEq`'s).
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.JsonDecHashKV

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
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

open go_etcd_io.etcd.api.v3 in
/-- See the file header. -/
abbrev etcdserverpb.HashKVRequest.JSONModelUnmarshal.spec : Prop :=
  ∀ (jr : Loc) (data : GoSlice) (dq : DFrac) (bs : List w8) (p : Loc) (v : etcdserverpb.HashKVRequest),
  {{ (isPkgInit (PROP := IProp GF) pkg_id.strings ∗ data ↦*{dq} bs ∗ p ↦ v : IProp GF) }}
    (App (App (Val (jr @!! go.GoType.PointerType etcdserverpb.HashKVRequest.ty
        @!! go!"JSONModelUnmarshal")) (Val #data))
      (Val #(interface.mkOk (go.GoType.PointerType etcdserverpb.HashKVRequest.ty) #p)))
  {{ (err : GoInterface), RET #err; data ↦*{dq} bs ∗
      ((⌜¬ models_lab.jsoncodec.validL bs ∧ err ≠ GoInterface.nil⌝ ∗ p ↦ v) ∨
       (⌜models_lab.jsoncodec.validL bs ∧
          (err = GoInterface.nil ↔ (etcdserverpb.hkvDecode v.Revision' bs).err = false)⌝ ∗
        p ↦ { v with Revision' := (etcdserverpb.hkvDecode v.Revision' bs).rev })) }}

end spec

end EtcdGrove
end Perennial
