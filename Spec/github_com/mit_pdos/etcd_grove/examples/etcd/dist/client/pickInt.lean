/- The maintenance workload uses `pickInt` to choose a round or index a nonempty member slice. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

/-- `pickInt(n)` returns an index in `[0, n)` for positive `n` and zero otherwise. -/
abbrev pickInt.spec : Prop :=
  ∀ (n : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client }}
    (App (Val (@! client.pickInt)) (Val #n))
  {{ (x : w64), RET #x;
      ⌜0 ≤ sint.Z x ∧ (0 < sint.Z n → sint.Z x < sint.Z n) ∧ (sint.Z n ≤ 0 → x = W64 0)⌝ }}

end spec

end etcd_dist_client
end EtcdGrove
end Perennial
