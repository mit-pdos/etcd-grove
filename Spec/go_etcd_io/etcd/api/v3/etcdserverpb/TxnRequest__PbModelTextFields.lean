/-
`(*etcdserverpb.TxnRequest).PbModelTextFields(e)` (the protobuf model's text method, `pbtext_gen.go`): the message's
fields and unknown fields written to the encoder; it only reads them. What is written is not said.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbText.TxnRequest
public import Proof.go_etcd_io.etcd.cache.v3.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev TxnRequest.PbModelTextFields.spec : Prop :=
  ∀ (l e : Loc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ TxnRequest.textRo l ∗ models_lab.pbtext.ownEncoder e }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.TxnRequest.ty @!! go!"PbModelTextFields")) (Val #e))
  {{ RET #(); models_lab.pbtext.ownEncoder e }}

end spec

end EtcdGrove
end Perennial
