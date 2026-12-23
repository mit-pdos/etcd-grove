/-
`etcdserverpb.AlarmType.String`: the trust boundary (`etcdserverpb` is names-only for its methods). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Base
public import Proof.unicode.utf8.Valid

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

/-- `a.String()` (`m.Alarm.String()`) returns an ASCII
string (`protoimpl.X.EnumStringOf`: the value's name in the enum's descriptor, else its number in
decimal; D19l (iii), 2026-10-18: until then some string). -/
abbrev etcdserverpb.AlarmType.String.spec : Prop :=
  ∀ (a : w32),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb }}
    (App (Val (a @!! go_etcd_io.etcd.api.v3.etcdserverpb.AlarmType.ty @!! go!"String")) (Val #()))
  {{ (s : GoString), RET #s; ⌜asciiStr s⌝ }}

end spec

end EtcdGrove
end Perennial
