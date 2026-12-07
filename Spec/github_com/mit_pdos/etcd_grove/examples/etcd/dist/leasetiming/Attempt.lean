/- Lean-first (no Rocq counterpart).

`Attempt(maxTTL)` (`examples/etcd/dist/leasetiming`): the bound of one call to a machine, in
nanoseconds: `clampTTL(maxTTL)` seconds plus twice `etcdstart.RequestTimeout` (5 s) plus 5 s, exactly
(no overflow: at most 9·10¹⁸ + 1.5·10¹⁰ < 2⁶³).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Assumptions]

/-- See the file header. -/
abbrev Attempt.spec : Prop :=
  ∀ (m : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Attempt)) (Val #m))
  {{ (d : w64), RET #d;
      ⌜sint.Z d = max 1 (min (sint.Z m) 9000000000) * 1000000000 + 15000000000⌝ }}

end spec

end leasetiming
end EtcdGrove
end Perennial
