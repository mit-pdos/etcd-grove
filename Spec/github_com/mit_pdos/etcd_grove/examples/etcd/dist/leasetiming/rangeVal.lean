/- Lean-first (no Rocq counterpart).

`rangeVal(r, i)` (`examples/etcd/dist/leasetiming`): the value of the first key-value of the transaction reply `r`'s
`i`-th response, `""` if there is none (`rangeValOf`). The response at `i`, if any, is a range response
(`rangeAt`: the workload reads only its gets' responses).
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
abbrev rangeVal.spec : Prop :=
  ∀ (r : Loc) (m : TxnRespM) (i : w64),
  0 ≤ sint.Z i → rangeAt m.resps (sint.nat i) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming ∗
      txnRespMsg r m }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.rangeVal)) (Val #r))
      (Val #i))
  {{ RET #(rangeValOf m.resps (sint.nat i)); True }}

end spec

end leasetiming
end EtcdGrove
end Perennial
