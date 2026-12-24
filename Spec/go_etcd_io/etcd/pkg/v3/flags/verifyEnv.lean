/-
`verifyEnv(lg, prefix, usedEnvKey, alreadySet)`: it only logs. An entry of the environment that names a flag already set
is reported with `Fatal`, which does not return. The environment is the machine's, as `os.Environ` lists it
(`Spec/os/Environ.lean`).
Lean-first (real start-up, 2026-12-24; no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.pkg.v3.flags.Defs
public import GooseLang.Ext.Fs.World
public import Spec.go_uber_org.zap.Defs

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
abbrev flags.verifyEnv.spec : Prop :=
  ∀ [_S : ExtSemantics Fs.fsExt] [_ok : Fs.FsSemOk] [_hX : HasExt Fs.fsExt]
    (lg : Loc) (pre : GoString) (used set : Loc) (mu ms : GMap GoString Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.flags ∗ zapLoggerOk lg ∗ used ↦$ mu ∗ set ↦$ ms }}
    (App (App (App (App (Val (@! _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.verifyEnv)) (Val #lg)) (Val #pre)) (Val #used)) (Val #set))
  {{ RET #(); used ↦$ mu ∗ set ↦$ ms }}

end spec

end EtcdGrove
end Perennial
