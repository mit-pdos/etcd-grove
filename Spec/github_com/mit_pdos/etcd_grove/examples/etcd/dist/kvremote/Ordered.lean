/-
`kvremote.Ordered(c, kv)` (#101 item 8): of a view of etcd's KV at the empty prefix, the ordering view
(`kvOrdAt`) under `Namespace` (`"ns/"`), its violation function `OrderViolation` never called (its precondition
`False`), at any revision floor `R` the caller gives at `0`, for a thread bound of at most `2 ^ 30` (`NewKV`'s). Lean-first (no Rocq counterpart).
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

/-- See the file header. -/
abbrev Ordered.spec : Prop :=
  ∀ [ThreadBoundLe GF (2 ^ 30)] (c : w64) (v : GoInterfaceOk) (γ : KVNames) (wl : Option KVWl) (dup : Bool) (R : Int → IProp GF),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote ∗
      kvViewAt v [] γ wl dup ∗ □ R 0 }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Ordered)) (Val #c))
      (Val #(GoInterface.ok v)))
  {{ (r : GoInterfaceOk), RET #(GoInterface.ok r); kvOrdAt r go!"ns/" γ wl dup R iprop(False) }}

end spec

end etcd_dist
end EtcdGrove
end Perennial
