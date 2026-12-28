/-
`(*UniqueURLs).Set(s)` of a text it has, of one of its exceptions, or of one plain URL (`http://host:port`): nil, and
the state moves by `flags.urlsSet`. (Several URLs, other URLs and errors: not covered.)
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
abbrev flags.UniqueURLs.Set.spec : Prop :=
  ∀ (p : Loc) (st : flags.URLsSt) (s : GoString),
  s ∈ st.texts ∨ s ∈ st.allowed ∨ types.plainPeerURL s →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.flags ∗ flags.ownUniqueURLs p st }}
    (App (Val (p @!! go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.UniqueURLs.ty @!! go!"Set")) (Val #s))
  {{ (st' : flags.URLsSt), RET #(GoInterface.nil); ⌜flags.urlsSet st s st'⌝ ∗ flags.ownUniqueURLs p st' }}

end spec

end EtcdGrove
end Perennial
