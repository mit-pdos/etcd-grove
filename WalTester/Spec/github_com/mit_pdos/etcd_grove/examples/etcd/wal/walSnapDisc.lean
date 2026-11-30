/- Lean-first (no Rocq counterpart).

`walSnapDisc(s, d, idx)` (`examples/etcd/wal/ref.go`): `ReadAll`'s flag after a snapshot record of index
`idx`, from the contents `s` before it and the flag `d` (`tSnapDisc`).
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
abbrev walSnapDisc.spec : Prop :=
  ∀ (v : contents) (c : TContents) (d : Bool) (idx : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.wal ∗ contentsRep v c }}
    (App (App (App (Val (@! github_com.mit_pdos.etcd_grove.examples.etcd.wal.walSnapDisc)) (Val #v))
      (Val #d)) (Val #idx))
  {{ RET #(tSnapDisc c d idx); True }}

end spec

end etcd_wal
end EtcdGrove
end Perennial
