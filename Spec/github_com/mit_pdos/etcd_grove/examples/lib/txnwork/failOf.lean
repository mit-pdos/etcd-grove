/- Lean-first (no Rocq counterpart).

`failOf(err)` (txnwork.go): the output of a call that returned the error `err`: a refusal's
(`failOutM`: key-not-found, duplicate key, too many operations) when `err` is the `rpctypes` variable's
error (`err == rpctypes.ErrKeyNotFound`, ...), else an unknown outcome's (`errOutM`); `err`'s `EtcdError`s are `EtcdError` values (`etcdErrTyped`,
Go's typing: what the comparisons need). New.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.ClientOps

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_txnlin

open Iris Iris.BI github_com.mit_pdos.etcd_grove.examples.lib.txnwork

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Assumptions]

/-- See the file header. -/
abbrev failOf.spec : Prop :=
  ∀ (err : GoInterface), etcdErrTyped err →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.failOf)) (Val #err))
  {{ (y : Output), RET #y;
      (outOwn y (failOutM (W64 1)) ∗
        (globalAddr go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrKeyNotFound ↦□ err : IProp GF)) ∨
      (outOwn y (failOutM (W64 2)) ∗
        (globalAddr go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrDuplicateKey ↦□ err : IProp GF)) ∨
      (outOwn y (failOutM (W64 3)) ∗
        (globalAddr go_etcd_io.etcd.api.v3.v3rpc.rpctypes.ErrTooManyOps ↦□ err : IProp GF)) ∨
      outOwn y errOutM }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
