/-
`FlagToEnv(prefix, name)`: the name of the flag's environment variable (`flags.envName`): `prefix`, `_`, and the name in
upper case with `_` for `-`.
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
abbrev flags.FlagToEnv.spec : Prop :=
  ∀ (pre name : GoString), flags.envNameOk name →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.flags }}
    (App (App (Val (@! _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.FlagToEnv)) (Val #pre)) (Val #name))
  {{ RET #(flags.envName pre name); True }}

end spec

end EtcdGrove
end Perennial
