/- Lean-first (no Rocq counterpart).

`closure(s, max)` (txnwork.go): every configuration reachable by pending writes taking effect at a
revision at most `max` (`ClosureOk`), sorted, `Bounded` as its argument's.
Changed (cacheoom, 2026-12-06): the bound `max`; the result no longer closed (`GClosed`, gone).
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
abbrev closure.spec : Prop :=
  ∀ (sl : GoSlice) (cs : List mcfg) (gs : List GCfg) (dq : DFrac) (n : Nat) (m : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.txnwork ∗ sl ↦*{dq} cs ∗ ([∗list] c;g ∈ cs;gs, cfgOwn c g) ∗ ⌜n < 2 ^ 62 ∧ (∀ g ∈ gs, Bounded n g)⌝ }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.lib.txnwork.closure)) (Val #sl)) (Val #m))
  {{ (out : GoSlice) (ocs : List mcfg) (ogs : List GCfg), RET #out; sl ↦*{dq} cs ∗ out ↦*□ ocs ∗ ([∗list] c;g ∈ ocs;ogs, cfgOwn c g) ∗ ⌜ClosureOk gs ogs m ∧ CfgSorted ogs ∧ ∀ g ∈ ogs, Bounded n g⌝ }}

end spec

end etcd_txnlin
end EtcdGrove
end Perennial
