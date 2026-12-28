/-
`(*txnRequestStringer).String()` (`raft_internal_stringer.go`) of a stringer of the transaction `r`, nested at most `n`
deep: some string, with a bound on its length. The bound is below `2^61` bytes: `strings.Join` panics when a length
overflows an `int`.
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
abbrev txnRequestStringer.String.spec : Prop :=
  ∀ (n : Nat) (p r : Loc) (k : Nat),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb ∗
      p ↦□ etcdserverpb.txnRequestStringer.mk r ∗ TxnRequest.redactN n r k ∗ ⌜k < 2 ^ 61⌝ }}
    (App (Val (p @!! go.GoType.PointerType etcdserverpb.txnRequestStringer.ty @!! go!"String")) (Val #()))
  {{ (s : GoString), RET #s; ⌜s.length ≤ k⌝ }}

end spec

end EtcdGrove
end Perennial
