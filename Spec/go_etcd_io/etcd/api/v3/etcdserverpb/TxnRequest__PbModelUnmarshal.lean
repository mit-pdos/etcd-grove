/-
`(*etcdserverpb.TxnRequest).PbModelUnmarshal(b)` (#37 S4.3 batch E): the message reset and `b` decoded into it at
protobuf-go's recursion limit (`txnReqDecodeC`): the owned message holding the content, or the generated error.
Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbTxnRequestOwn

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3 EtcdPb

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev TxnRequest.PbModelUnmarshal.spec : Prop :=
  ∀ (l : Loc) (b : GoSlice) (dq : DFrac) (bs : List w8),
  {{ txnReqAny (GF := GF) l ∗ b ↦*{dq} bs }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.TxnRequest.ty @!! go!"PbModelUnmarshal"))
      (Val #b))
  {{ (err : GoInterface), RET #err; b ↦*{dq} bs ∗
      match txnReqDecodeC bs with
      | none => (∃ e : Loc,
          ⌜err = interface.mkOk (go.GoType.PointerType models_lab.pbcodec.Error.ty) #e⌝ ∗
          e ↦ ({ Msg' := go!"cannot parse invalid wire-format data" } : models_lab.pbcodec.Error)) ∗
          txnReqAny l
      | some t => ⌜err = GoInterface.nil⌝ ∗ txnReqOwnC l t }}

end spec

end EtcdGrove
end Perennial
