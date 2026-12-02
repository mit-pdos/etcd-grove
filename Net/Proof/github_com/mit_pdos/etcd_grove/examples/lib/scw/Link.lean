/-
`examples/lib/scw`'s linked results (notes/scw.md): `wp_AddrOk`, `AddrOk`'s proof applied to
`decimal`'s, the callee every self-checking workload's `WellFormed` proof takes (vr's, paxos's,
swiftpaxos's, craq's, epaxos's, rabia's, hraft's `hraftnet` and `antithesis` `Link.lean`).
-/
module

public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.scw.AddrOk
public import Net.Proof.github_com.mit_pdos.etcd_grove.examples.lib.scw.decimal

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic

namespace EtcdGrove.scw

open github_com.mit_pdos.etcd_grove.examples.lib.scw

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.scw.Assumptions]

theorem wp_decimal : decimal.spec (GF := GF) (hG := hG) := decimal.wp_proof

theorem wp_AddrOk : AddrOk.spec (GF := GF) (hG := hG) := AddrOk.wp_proof wp_decimal

end linked

end EtcdGrove.scw
end Perennial
