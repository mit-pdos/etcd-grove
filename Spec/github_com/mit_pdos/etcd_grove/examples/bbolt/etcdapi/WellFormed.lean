/- Lean-first (no Rocq counterpart).

`WellFormed(d)` (`etcdapi.go`): both machines' first step; whether the server's address is valid
(`scw.AddrOk`, the net extension's `addrOk`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Proto

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Net

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]

/-- See the file header. -/
abbrev WellFormed.spec : Prop :=
  ∀ (d : EDeployment),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.WellFormed)) (Val #d))
  {{ (b : Bool), RET #b; ⌜b = decide (addrOk d.Server' = true)⌝ }}

end spec

end bbolt_etcdapi
end EtcdGrove
end Perennial
