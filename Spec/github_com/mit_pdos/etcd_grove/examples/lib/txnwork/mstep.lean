/- Lean-first (no Rocq counterpart).

`mstep(in, st)` (txnwork.go): `mrun` without the operations (`mstepL`); premises as `mrun`'s (were: a store length bound).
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
abbrev mstep.spec : Prop :=
  ∀ (x : Input) (m : InM) (s : store) (g : GSt),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗ inOwn x m ∗ ⌜WorkIn m⌝ ∗ storeOwn s g ∗ ⌜GoodSt g⌝ }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.mstep)) (Val #x)) (Val #s))
  {{ (s' : store) (o : Output), RET (PairV #s' #o); storeOwn s' (mstepL m g).1 ∗ outOwn o (mstepL m g).2 }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
