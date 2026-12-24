/-
`SetFlagsFromEnv(lg, prefix, fs)` when no environment variable of a flag that is not set is itself set: nil, and the
set is unchanged. (A variable that is set would set its flag: not covered.) It does not return when an entry of the
environment names a flag already set: `verifyEnv` calls `Fatal`. The variables are those of the machine's environment,
which `os.Getenv` reads; `os.Environ` is the separate premise `flags.environIs`.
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
abbrev flags.SetFlagsFromEnv.spec : Prop :=
  ∀ [_S : ExtSemantics Fs.fsExt] [_ok : Fs.FsSemOk] [_hX : HasExt Fs.fsExt]
    (env : List GoString) (lg f : Loc) (pre : GoString) (st : flag.FlagSetSt),
  flags.environIs (GF := GF) (hG := hG) env →
  st.flags.length ≤ 2 ^ 62 → (∀ fl ∈ st.flags, flags.envNameOk fl.Name') →
  (∀ fl ∈ st.flags, fl.Name' ∉ st.wasSet → Fs.fsEnv (L := hG.goose_localGS) (flags.envName pre fl.Name') = []) →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.flags ∗ zapLoggerOk lg ∗ flag.ownFlagSet f st }}
    (App (App (App (Val (@! _root_.Perennial.go_etcd_io.etcd.pkg.v3.flags.SetFlagsFromEnv)) (Val #lg)) (Val #pre)) (Val #f))
  {{ RET #(GoInterface.nil); flag.ownFlagSet f st }}

end spec

end EtcdGrove
end Perennial
