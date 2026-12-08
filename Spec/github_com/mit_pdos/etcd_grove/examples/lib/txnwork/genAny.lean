/- Lean-first (no Rocq counterpart).

`genAny(pick, sz)` (txnwork.go), at `Gen`'s sizes: an input of `Gen`'s shapes (`GenShape`), the
exclusion `liveBugShape` not yet applied (`genFrom`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.txnwork.GenDefs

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
abbrev genAny.spec : Prop :=
  ∀ (pick : GoFunc),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗ □ pickSpec pick }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.genAny)) (Val #pick))
      (Val #(⟨W64 1024, W64 8, W64 128, W64 128, W64 1024, W64 64⟩ : Sizes)))
  {{ (x : Input) (m : InM), RET #x; inOwn x m ∗ ⌜GenShape m⌝ }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
