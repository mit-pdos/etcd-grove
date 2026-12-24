/-
`setFlagFromEnv(lg, fs, prefix, fname, usedEnvKey, alreadySet, log)` of a flag whose environment variable is not set or
is in `alreadySet`: nil, and nothing is done. (A variable that is set would set the flag: not covered.) `usedEnvKey` and
`fs` are not used.
Lean-first (real start-up, 2026-12-24; no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.pkg.v3.flags.Defs
public import GooseLang.Ext.Fs.World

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
abbrev flags.setFlagFromEnv.spec : Prop :=
  ∀ [_S : ExtSemantics Fs.fsExt] [_ok : Fs.FsSemOk] [_hX : HasExt Fs.fsExt]
    (lg : Loc) (fs : GoInterface) (pre fname : GoString) (used set : Loc) (m : GMap GoString Bool) (log : Bool),
  flags.envNameOk fname →
  ((m !! flags.envName pre fname).getD false = false → Fs.fsEnv (L := hG.goose_localGS) (flags.envName pre fname) = []) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.flags ∗ set ↦$ m }}
    (App (App (App (App (App (App (App (Val (@! _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.setFlagFromEnv)) (Val #lg)) (Val #fs)) (Val #pre)) (Val #fname)) (Val #used)) (Val #set)) (Val #log))
  {{ RET #(GoInterface.nil); set ↦$ m }}

end spec

end EtcdGrove
end Perennial
