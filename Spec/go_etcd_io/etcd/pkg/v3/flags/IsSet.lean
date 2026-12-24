/-
`IsSet(fs, name)`: whether the registered flag `name` was set.
Lean-first (real start-up, 2026-12-24; no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.pkg.v3.flags.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI map

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev flags.IsSet.spec : Prop :=
  ∀ (f : Loc) (st : flag.FlagSetSt) (name : GoString),
  st.flags.length ≤ 2 ^ 62 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.flags ∗ flag.ownFlagSet f st }}
    (App (App (Val (@! _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.IsSet)) (Val #f)) (Val #name))
  {{ RET #(decide (name ∈ st.wasSet)); flag.ownFlagSet f st }}

end spec

end EtcdGrove
end Perennial
