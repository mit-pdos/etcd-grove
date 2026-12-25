/-
`types.URLsMap.String` (`client/pkg/types/urlsmap.go`) of a nil map: the empty string. etcd's `print` (`server/embed/etcd.go`) formats one when the
member is initialized already. (p2-su-start, 2026-12-25) Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.types.URLsMap__String

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **`m.String()` of the nil map**: the empty string. -/
abbrev types.URLsMap.String.specNil : Prop :=
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types }}
    (App (Val (map.nil @!! go_etcd_io.etcd.client.pkg.v3.types.URLsMap.ty @!! go!"String")) (Val #()))
  {{ RET #([] : GoString); True }}

end spec

end EtcdGrove
end Perennial
