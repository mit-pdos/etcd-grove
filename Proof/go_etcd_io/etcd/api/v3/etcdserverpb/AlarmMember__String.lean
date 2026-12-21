/-
The trust boundary: `etcdserverpb.AlarmMember.String()` (`api/etcdserverpb/rpc.pb.go:4008`, trusted:
`protoimpl.X.MessageStringOf(x)`, protobuf's reflective text format; d4-status-srv, 2026-12-21, #101 items 4/10).

As `RangeRequest.String` (etcd-grove#94 N8): the table entry is pinned by the package's `Assumptions` to an `opaque`
body (`TrustedCode/`, goose `trusted`); the axiom is `AlarmMember.String.implOk`, of that body, with the model witness
`AlarmMember.String.implOk_witness`, and `AlarmMember.String.wp_proof` is a theorem from it.

Why the claim holds of Go's body (protobuf-go v1.36.12, the fork's pin): `MessageStringOf(m)` is
`prototext.MarshalOptions{Multiline: false}.Format(m)` (`internal/impl/api_export.go:175-177`); `Format`
(`encoding/prototext/encode.go:92-101`) returns `"<nil>"` for a nil or invalid message, else marshals with
`AllowPartial`, `EmitUnknown` and invalid UTF-8 allowed and discards the error: it returns a string, and on a valid
message (a frozen one, `alarmMemRoC`) it only reads it. The spec claims nothing about the string.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmMember__String

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

/-- `AlarmMember.String.spec` (`Spec/go_etcd_io/etcd/api/v3/etcdserverpb/AlarmMember__String.lean`) of a body `impl` in place of the table entry. -/
abbrev AlarmMember.String.implSpec (impl : val) : Prop :=
  ∀ (r : Loc) (o : EtcdPb.AlarmMemC),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      EtcdPb.alarmMemRoC r o }}
    (App (App (Val impl) (Val #r))
      (Val #()))
  {{ (s : GoString), RET #s; True }}

include sem in
/-- **Trust boundary**: `AlarmMember.String.spec` of the `opaque` body `go_etcd_io.etcd.api.v3.etcdserverpb.AlarmMember.String.impl` (`TrustedCode/`, goose
`trusted`; d4-status-srv, 2026-12-21; the form of etcd-grove#94 N8), to which the package's `Assumptions` pin the table entry. Until
then the axiom `AlarmMember.String.wp_proof` over the entry itself, which an instance could bind to another body. -/
axiom AlarmMember.String.implOk [_root_.Perennial.go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions] : AlarmMember.String.implSpec (GF := GF) (hG := hG) _root_.Perennial.go_etcd_io.etcd.api.v3.etcdserverpb.AlarmMember.String.impl

/-- **A model of `go_etcd_io.etcd.api.v3.etcdserverpb.AlarmMember.String.impl`**: the body that returns the empty string has `AlarmMember.String.implSpec`, in every
semantics instance, so interpreting the `opaque` as it turns `AlarmMember.String.implOk` into this theorem. -/
theorem AlarmMember.String.implOk_witness :
    AlarmMember.String.implSpec (GF := GF) (hG := hG)
      (λ: "r", λ: <>, #(go!"") : val) := by
  intro r o
  wp_start
  iapply HΦ
  itrivial

end proof

section link
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.api.v3.etcdserverpb.Assumptions]

/-- `AlarmMember.String.spec` from the axiom on the body the `Assumptions` pin the entry to. -/
theorem AlarmMember.String.wp_proof : AlarmMember.String.spec (GF := GF) (hG := hG) := by
  intro r o
  wp_start as Hpre
  wp_apply (AlarmMember.String.implOk r o) $$ [$Hpkg $Hpre]
  iexact HΦ

end link

end EtcdGrove
end Perennial
