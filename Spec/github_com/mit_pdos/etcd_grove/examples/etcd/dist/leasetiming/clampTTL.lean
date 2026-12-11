/- Lean-first (no Rocq counterpart).

`clampTTL(maxTTL)` (`examples/etcd/dist/leasetiming`): `maxTTL` clamped to `[1, MaxLeaseTTL]`
(`MaxLeaseTTL` = 946080000 s, `lease.MaxLeaseTTL` since lease-fix12).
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
abbrev clampTTL.spec : Prop :=
  ∀ (m : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.clampTTL)) (Val #m))
  {{ (r : w64), RET #r; ⌜sint.Z r = max 1 (min (sint.Z m) 946080000)⌝ }}

end spec

end leasetiming
end EtcdGrove
end Perennial
