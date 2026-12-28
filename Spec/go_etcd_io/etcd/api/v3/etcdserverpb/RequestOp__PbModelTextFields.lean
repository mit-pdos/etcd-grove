/-
`(*etcdserverpb.RequestOp).PbModelTextFields(e)` (the protobuf model's text method, `pbtext_gen.go`): the operation's
member and unknown fields written to the encoder; it only reads them. What is written is not said. A nested
transaction is whatever `T` its own `PbModelTextFields` takes (the two methods call each other).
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
abbrev RequestOp.PbModelTextFields.spec : Prop :=
  ∀ (T : Loc → IProp GF) [∀ q, Persistent (T q)],
  (∀ (l e : Loc),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ T l ∗ models_lab.pbtext.ownEncoder e }}
      (App (Val (l @!! go.GoType.PointerType etcdserverpb.TxnRequest.ty @!! go!"PbModelTextFields")) (Val #e))
    {{ RET #(); models_lab.pbtext.ownEncoder e }}) →
  ∀ (l e : Loc) (n : Nat) (k : Option Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗ RequestOp.textRoWith T l k ∗ models_lab.pbtext.ownEncoderN e n }}
    (App (Val (l @!! go.GoType.PointerType etcdserverpb.RequestOp.ty @!! go!"PbModelTextFields")) (Val #e))
  {{ (m : Nat), RET #(); models_lab.pbtext.ownEncoderN e m ∗ ⌜∀ c, k = some c → m ≤ n + c⌝ }}

end spec

end EtcdGrove
end Perennial
