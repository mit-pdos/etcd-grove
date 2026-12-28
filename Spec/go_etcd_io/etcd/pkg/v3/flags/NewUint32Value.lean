/-
`NewUint32Value(v)`: a new value holding `v`.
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
abbrev flags.NewUint32Value.spec : Prop :=
  ∀ (v : w32),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.flags }}
    (App (Val (@! _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.NewUint32Value)) (Val #v))
  {{ (p : Loc), RET #p; p ↦ v }}

end spec

end EtcdGrove
end Perennial
