/-
`(*requestOpStringer).String()` (`raft_internal_stringer.go`): an operation's text, a put and a nested transaction redacted.
A transaction's stringer (`txnRequestStringer.String`) calls it and it calls that one: the nested transaction's string is
taken as a triple, at what `R` says of the transaction; `txnRequestStringer.String`'s proof closes the recursion.
-/
module

public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbText.Redact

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
abbrev requestOpStringer.String.spec : Prop :=
  ∀ (R : Loc → Nat → IProp GF), (∀ q c, Persistent (R q c)) →
  (∀ (p r : Loc) (k : Nat),
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
        p ↦□ etcdserverpb.txnRequestStringer.mk r ∗ R r k ∗ ⌜k < 2 ^ 61⌝ }}
      (App (Val (p @!! go.GoType.PointerType etcdserverpb.txnRequestStringer.ty @!! go!"String")) (Val #()))
    {{ (s : GoString), RET #s; ⌜s.length ≤ k⌝ }}) →
  ∀ (p op : Loc) (k : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      p ↦□ etcdserverpb.requestOpStringer.mk op ∗ RequestOp.redactWith R op k ∗ ⌜k < 2 ^ 61⌝ }}
    (App (Val (p @!! go.GoType.PointerType etcdserverpb.requestOpStringer.ty @!! go!"String")) (Val #()))
  {{ (s : GoString), RET #s; ⌜s.length ≤ k⌝ }}

end spec

end EtcdGrove
end Perennial
