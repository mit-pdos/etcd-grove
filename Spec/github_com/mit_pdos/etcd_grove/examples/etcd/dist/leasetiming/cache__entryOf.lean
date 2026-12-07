/- Lean-first (no Rocq counterpart).

`(*cache).entryOf(key)` (`examples/etcd/dist/leasetiming`): `key`'s entry in the cache `c`'s map `c.ents` (the field
read-only, the map owned): the entry the map holds, the map unchanged; or, if the map has none, a new entry (the zero
`entry`: not owned), inserted.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Base

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace leasetiming

open Iris Iris.BI github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.Assumptions]

/-- See the file header. -/
abbrev cache.entryOf.spec : Prop :=
  ∀ (c : Loc) (mref : GoMap) (ents : GMap GoString Loc) (key : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming ∗
      structFieldRef github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.cache go!"ents" c ↦□ mref ∗
      mref ↦$ ents }}
    (App (Val (c @!! go.GoType.PointerType github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.cache.ty
      @!! go!"entryOf")) (Val #key))
  {{ (e : Loc), RET #e;
      (⌜ents !! key = some e⌝ ∗ mref ↦$ ents) ∨
      (⌜ents !! key = none⌝ ∗ mref ↦$ (<[key := e]> ents) ∗
        e ↦ (zero_val github_com.mit_pdos.etcd_grove.examples.etcd.dist.leasetiming.entry)) }}

end spec

end leasetiming
end EtcdGrove
end Perennial
