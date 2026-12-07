/- Lean-first (no Rocq counterpart).

`ownLost(r, l)` (`examples/etcd/dist/leasetiming`): whether an owner's Put's Else branch, the reply `r` whose first
response is the ownership key's range response, found the key absent or under a lease other than `l`
(`ownLostOf`; `false` without a response). The response at `0`, if any, is a range response (`rangeAt`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.RespDefs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Assumptions]

/-- See the file header. -/
abbrev ownLost.spec : Prop :=
  ∀ (r : Loc) (m : TxnRespM) (l : w64),
  rangeAt m.resps 0 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming ∗
      txnRespMsg r m }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.ownLost)) (Val #r))
      (Val #l))
  {{ RET #(ownLostOf m.resps l); True }}

end spec

end leasetiming
end EtcdGrove
end Perennial
