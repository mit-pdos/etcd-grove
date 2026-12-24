/-
`NewStringsValue("")`: a new value with no strings. (Of a list separated by commas: not covered.)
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
abbrev flags.NewStringsValue.spec : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.flags }}
    (App (Val (@! _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.NewStringsValue)) (Val #(go!"")))
  {{ (p : Loc), RET #p; flags.ownStrings p [] }}

end spec

end EtcdGrove
end Perennial
