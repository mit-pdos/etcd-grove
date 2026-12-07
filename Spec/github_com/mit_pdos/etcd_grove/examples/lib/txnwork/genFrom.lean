/- Lean-first (no Rocq counterpart).

`genFrom(rnd, sz)` (txnwork.go): with `Gen`'s sizes (`Full()`, the only ones passed) and any random
number source, an input `Apply` may take (`GenIn`). Changed: takes the source (was a number) and
the sizes; the input is held in memory (`inOwn`).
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
abbrev genFrom.spec : Prop :=
  ∀ (rnd : GoFunc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗ □ rndSpec rnd }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.genFrom)) (Val #rnd))
      (Val #(⟨W64 1024, W64 8, W64 128, W64 128, W64 1024, W64 64⟩ : Sizes)))
  {{ (x : Input) (m : InM), RET #x; inOwn x m ∗ ⌜GenIn m⌝ }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
