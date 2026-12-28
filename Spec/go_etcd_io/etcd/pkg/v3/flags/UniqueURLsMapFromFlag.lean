/-
`UniqueURLsMapFromFlag(fs, name)` of a registered flag whose value is a `UniqueURLs`: its map of texts, which the value still
holds: giving it back restores the value.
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
abbrev flags.UniqueURLsMapFromFlag.spec : Prop :=
  ∀ (f : Loc) (st : flag.FlagSetSt) (fl : _root_.Perennial.flag.Flag) (p : Loc) (ss : flags.URLsSt),
  fl ∈ st.flags → fl.Value' = flag.ptrValue _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.UniqueURLs.ty p →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.flags ∗ flag.ownFlagSet f st ∗ flags.ownUniqueURLs p ss }}
    (App (App (Val (@! _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.UniqueURLsMapFromFlag)) (Val #f)) (Val #fl.Name'))
  {{ (r : Loc), RET #r; flag.ownFlagSet f st ∗ (flags.ownKeys r ss.texts ∗ (flags.ownKeys r ss.texts -∗ flags.ownUniqueURLs p ss)) }}

end spec

end EtcdGrove
end Perennial
