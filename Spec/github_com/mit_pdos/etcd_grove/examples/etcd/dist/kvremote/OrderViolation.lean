/-
`kvremote.OrderViolation(op, resp, prevRev)` (#101 item 8): the kv workload's ordering check, which panics. As
`ordering.NewKV`'s violation function (`ordVfOk`) at the precondition `False`: the workload proves it is never called.
Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Base
public import Proof.go_etcd_io.etcd.client.v3.ordering.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist

open Iris Iris.BI client

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Assumptions]

/-- See the file header (`ordVfOk`'s triple, at `False`). -/
abbrev OrderViolation.spec : Prop :=
  ∀ (op : go_etcd_io.etcd.client.v3.Op) (r : go_etcd_io.etcd.client.v3.OpResponse) (prev : w64),
  {{ □ (iprop(False) : IProp GF) }}
    (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.OrderViolation))
      (Val #op)) (Val #r)) (Val #prev))
  {{ (err : GoInterface), RET #err; ⌜err ≠ GoInterface.nil⌝ }}

end spec

end etcd_dist
end EtcdGrove
end Perennial
