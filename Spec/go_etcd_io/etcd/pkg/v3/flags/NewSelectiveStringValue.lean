/-
`NewSelectiveStringValue(valids...)` of at least one string (Go: "or it will panic"): a new value, the first of
them, that accepts them. The caller's slice is only read.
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
abbrev flags.NewSelectiveStringValue.spec : Prop :=
  ∀ (sl : GoSlice) (dq : DFrac) (v : GoString) (rest : List GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.flags ∗ sl ↦*{dq} (v :: rest) }}
    (App (Val (@! _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.NewSelectiveStringValue)) (Val #sl))
  {{ (p : Loc), RET #p; sl ↦*{dq} (v :: rest) ∗ flags.ownSelective p (v :: rest) v }}

end spec

end EtcdGrove
end Perennial
