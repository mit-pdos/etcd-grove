/-
`json.Unmarshal(data, req)` into a `*etcdserverpb.HashKVRequest` (`hashKVHandler.ServeHTTP`'s
`json.Unmarshal(b, req)`, `server/etcdserver/corrupt.go`; #85 hashkv2, 2026-12-04), **on any bytes**, into
any `HashKVRequest` `*p`: bytes that are not one valid JSON value (`jsoncodec.validL`) are a syntax error
with `*p` unchanged; valid bytes set `Revision` to what they decode to (`etcdserverpb.hkvDecode`, from the
old value) and leave the other fields, with no error exactly when the decoding recorded none. The
encoding/json model's `Unmarshal` dispatches a `*HashKVRequest` to its generated `JSONModelUnmarshal`
(its method set has it). `isPkgInit strings` (the decoder's `FoldEq`). Proved in
`Proof/encoding/json/UnmarshalHashKVRequestPtr.lean`. Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.JsonDecHashKV
public import Proof.encoding.json.Base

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

open go_etcd_io.etcd.api.v3 in
/-- See the file header. -/
abbrev encoding.json.UnmarshalHashKVRequestPtr.spec : Prop :=
  ∀ (sl : GoSlice) (dq : DFrac) (bs : List w8) (p : Loc) (v : etcdserverpb.HashKVRequest),
  {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.json ∗ isPkgInit (PROP := IProp GF) pkg_id.strings ∗
      sl ↦*{dq} bs ∗ p ↦ v }}
    (App (App (Val (@! _root_.Perennial.encoding.json.Unmarshal)) (Val #sl))
      (Val #(interface.mkOk (go.GoType.PointerType etcdserverpb.HashKVRequest.ty) #p)))
  {{ (err : GoInterface), RET #err; sl ↦*{dq} bs ∗
      ((⌜¬ models_lab.jsoncodec.validL bs ∧ err ≠ GoInterface.nil⌝ ∗ p ↦ v) ∨
       (⌜models_lab.jsoncodec.validL bs ∧
          (err = GoInterface.nil ↔ (etcdserverpb.hkvDecode v.Revision' bs).err = false)⌝ ∗
        p ↦ { v with Revision' := (etcdserverpb.hkvDecode v.Revision' bs).rev })) }}

end spec

end EtcdGrove
end Perennial
