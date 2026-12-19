/-
`(*HashKVResponse).JSONModelUnmarshal(data, v)` (jsongen's same-package method, etcdserverpb's
`json_model_gen.go`; the encoding/json model's `Unmarshal` calls it for a `*HashKVResponse`), on any bytes
where the decoding's helpers' specs hold (`etcdserverpb.hrDec bs 0 st0 = some (st', k)`, `st0` the
`HashKVResponse` `*p` as it is, its `Header` holding `hdr0`, no error): bytes that are not one valid JSON
value (`jsoncodec.validL`) give an error and leave `*p`; valid bytes set `Header` (to a pointer holding
`st'.hdr`), `Hash`, `CompactRevision` and `HashRevision` to what they decode to and leave the other
fields, with no error exactly when the decoding recorded none. `isPkgInit strings` (`FoldEq`'s). #99
helper "http", 2026-12-19.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.JsonDecHashKVResp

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
abbrev etcdserverpb.HashKVResponse.JSONModelUnmarshal.spec : Prop :=
  ∀ (jr : Loc) (data : GoSlice) (dq : DFrac) (bs : List w8) (p : Loc)
    (v : etcdserverpb.HashKVResponse) (hdr0 : Option etcdserverpb.ResponseHeader)
    (st' : etcdserverpb.HrSt) (k : Nat),
  etcdserverpb.hrDec bs 0 ⟨hdr0, v.Hash', v.CompactRevision', v.HashRevision', false⟩ = some (st', k) →
  {{ (isPkgInit (PROP := IProp GF) pkg_id.strings ∗ data ↦*{dq} bs ∗ p ↦ v ∗
      etcdserverpb.hdrOwn v.Header' hdr0 : IProp GF) }}
    (App (App (Val (jr @!! go.GoType.PointerType etcdserverpb.HashKVResponse.ty
        @!! go!"JSONModelUnmarshal")) (Val #data))
      (Val #(interface.mkOk (go.GoType.PointerType etcdserverpb.HashKVResponse.ty) #p)))
  {{ (err : GoInterface), RET #err; data ↦*{dq} bs ∗
      ((⌜¬ models_lab.jsoncodec.validL bs ∧ err ≠ GoInterface.nil⌝ ∗ p ↦ v ∗
          etcdserverpb.hdrOwn v.Header' hdr0) ∨
       (⌜models_lab.jsoncodec.validL bs ∧ (err = GoInterface.nil ↔ st'.err = false)⌝ ∗
        ∃ hp : Loc,
          p ↦ { v with Header' := hp, Hash' := st'.hash, CompactRevision' := st'.crev,
                       HashRevision' := st'.hrev } ∗
          etcdserverpb.hdrOwn hp st'.hdr)) }}

end spec

end EtcdGrove
end Perennial
