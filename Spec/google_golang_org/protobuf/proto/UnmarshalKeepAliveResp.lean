/-
`proto.Unmarshal(b, &pb.LeaseKeepAliveResponse{})` (2026-12-19, for `leasehttp.RenewHTTP`): the decoded
message owned, or a failure whose error `fmt` can format (`errOk`: what `fmt.ErrorfErrsNot.spec` takes of a
`%w` argument) and whose `errors.Is` tree reaches no `*errors.errorString` (`errTreeNot` at every one, so a
`fmt.Errorf("...%w...", err, ...)` wrapping it is not `lease.ErrLeaseNotFound`) and terminates at every
pointer target (`errTreeTerm`). Unlike `proto.UnmarshalPb.spec`, it says what the error is, not what the
bytes are: the caller only loads `ID` and `TTL` from a successful decode.
Of the protobuf model (`models/protobuf-go/proto/model.go`; proved,
`Proof/google_golang_org/protobuf/proto/UnmarshalKeepAliveResp.lean`): a failure's error is
`PbModelUnmarshal`'s fresh `*pbcodec.Error`, a leaf error with an `Error()` method and no `Is`/`Unwrap`/`Format`.
Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveResponse__PbModelUnmarshal
public import Spec.fmt.ErrorfErrs
public import Spec.errors.ErrTree
public import GeneratedProof.google_golang_org.protobuf.proto

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev proto.UnmarshalKeepAliveResp.spec : Prop :=
  ∀ (b : GoSlice) (bs : List w8) (dq : DFrac) (l : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.google_golang_org.protobuf.proto ∗ b ↦*{dq} bs ∗
      (EtcdPb.pbLeaseKeepAliveRespC (GF := GF)).data.blank l }}
    (App (App (Val (@! google_golang_org.protobuf.proto.Unmarshal)) (Val #b))
      (Val #(interface.mkOk
        (go.GoType.PointerType go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveResponse.ty) #l)))
  {{ (err : GoInterface), RET #err; b ↦*{dq} bs ∗
      ((⌜err = GoInterface.nil⌝ ∗ ∃ v : go_etcd_io.etcd.api.v3.etcdserverpb.LeaseKeepAliveResponse, l ↦ v) ∨
       (∃ e : GoInterfaceOk,
         ⌜err = GoInterface.ok e ∧ e.ty = go.GoType.PointerType models_lab.pbcodec.Error.ty⌝ ∗ errOk e ∗ errTreeTerm err ∗
         □ (∀ x : Loc, errTreeNot err
           (interface.mkOk (go.GoType.PointerType _root_.Perennial.errors.errorString.ty) #x)))) }}

end spec

end EtcdGrove
end Perennial
