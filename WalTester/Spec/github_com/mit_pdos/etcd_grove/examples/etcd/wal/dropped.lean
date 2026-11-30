/- Lean-first (no Rocq counterpart).

`dropped(h, i)` (`examples/etcd/wal/ref.go`, R3-38): the operation at position `i` of the history is
dropped by a later drop record (`tDropped`).
-/
module

public import WalTester.Proof.github_com.mit_pdos.etcd_grove.examples.etcd.wal.Rep

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_wal

open Iris Iris.BI github_com.mit_pdos.etcd_grove.examples.etcd.wal

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.wal.Assumptions]

/-- See the file header. -/
abbrev dropped.spec : Prop :=
  ∀ (s : GoSlice) (h : List TOp) (i : w64),
  0 ≤ sint.Z i → sint.nat i < h.length →
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.wal ∗ opsRep s h }}
    (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.wal.dropped)) (Val #s)) (Val #i))
  {{ RET #(tDropped h (sint.nat i)); True }}

end spec

end etcd_wal
end EtcdGrove
end Perennial
