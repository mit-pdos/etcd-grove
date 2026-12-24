/-
`UniqueStringsFromFlag(fs, name)` of a registered flag whose value is a `UniqueStringsValue`: a new slice of its
strings, sorted.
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
abbrev flags.UniqueStringsFromFlag.spec : Prop :=
  ∀ (f : Loc) (st : flag.FlagSetSt) (fl : _root_.Perennial.flag.Flag) (p : Loc) (l : List GoString),
  fl ∈ st.flags → fl.Value' = flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.UniqueStringsValue.ty p → l.length ≤ 2 ^ 62 →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.flags ∗ flag.ownFlagSet f st ∗ flags.ownUniqueStrings p l }}
    (App (App (Val (@! _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.UniqueStringsFromFlag)) (Val #f)) (Val #fl.Name'))
  {{ (s : GoSlice), RET #s; s ↦* l ∗ flag.ownFlagSet f st ∗ flags.ownUniqueStrings p l }}

end spec

end EtcdGrove
end Perennial
