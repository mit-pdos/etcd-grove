/- Lean-first (no Rocq counterpart).

`needsDrop(h)` (`examples/etcd/wal/ref.go`, R3-38): a restart's read writes a drop record
(`tNeedsDrop`: after the last drop record, a snapshot record above the last saved commit).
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
abbrev needsDrop.spec : Prop :=
  ∀ (s : GoSlice) (h : List TOp),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.wal ∗ opsRep s h }}
    (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.wal.needsDrop)) (Val #s))
  {{ RET #(tNeedsDrop h); True }}

end spec

end etcd_wal
end EtcdGrove
end Perennial
