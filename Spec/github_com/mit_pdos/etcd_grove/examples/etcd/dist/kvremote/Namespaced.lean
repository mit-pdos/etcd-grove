/-
`kvremote.Namespaced(c, kv)` (etcd-grove#100): of a view of etcd's KV at the empty prefix, the view under
`Namespace` (`"ns/"`), whether one wrapper (`c` even) or the wrapper `"/"` of the wrapper `"ns"` (`c` odd).
Lean-first (no Rocq counterpart).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Base
public import Proof.go_etcd_io.etcd.client.v3.namespace.KVView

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
abbrev Namespaced.spec : Prop :=
  ∀ (c : w64) (v : GoInterfaceOk) (γ : KVNames) (wl : Option KVWl) (dup : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote ∗
      kvViewAt v [] γ wl dup }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.kvremote.Namespaced)) (Val #c))
      (Val #(GoInterface.ok v)))
  {{ (r : GoInterfaceOk), RET #(GoInterface.ok r); kvViewAt r go!"ns/" γ wl dup }}

end spec

end etcd_dist
end EtcdGrove
end Perennial
