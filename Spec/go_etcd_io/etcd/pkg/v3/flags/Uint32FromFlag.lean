/-
`Uint32FromFlag(fs, name)` of a registered flag whose value is a `uint32Value`: the number it holds.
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
abbrev flags.Uint32FromFlag.spec : Prop :=
  ∀ (f : Loc) (st : flag.FlagSetSt) (fl : _root_.Perennial.flag.Flag) (p : Loc) (v : w32),
  fl ∈ st.flags → fl.Value' = flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.uint32Value.ty p →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.flags ∗ flag.ownFlagSet f st ∗ p ↦ v }}
    (App (App (Val (@! _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.Uint32FromFlag)) (Val #f)) (Val #fl.Name'))
  {{ RET #v; flag.ownFlagSet f st ∗ p ↦ v }}

end spec

end EtcdGrove
end Perennial
