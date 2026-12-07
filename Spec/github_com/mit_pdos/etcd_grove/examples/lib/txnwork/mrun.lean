/- Lean-first (no Rocq counterpart).

`mrun(in, st)` (txnwork.go): an operation's effect, output and its results' operations (`mrunL`), on a good store, for an input of the workload's size; the store it returns is read-only (it may be `st`). New (`mstep`'s former body).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.Defs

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
abbrev mrun.spec : Prop :=
  ∀ (x : Input) (m : InM) (s : store) (g : GSt),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗ inOwn x m ∗ ⌜WorkIn m⌝ ∗ storeOwn s g ∗ ⌜GoodSt g⌝ }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.mrun)) (Val #x)) (Val #s))
  {{ (s' : store) (o : Output) (ops : GoSlice), RET (PairV (PairV #s' #o) #ops); storeOwn s' (mrunL m g).1 ∗ outOwn o (mrunL m g).2.1 ∗ ops ↦*□ (mrunL m g).2.2 }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
