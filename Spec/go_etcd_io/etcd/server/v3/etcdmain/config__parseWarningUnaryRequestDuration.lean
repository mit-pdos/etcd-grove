/-
`(*config).parseWarningUnaryRequestDuration()`: the configured duration, or etcd's default for zero.
Lean-first (real start-up, 2026-12-24; no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdmain.Defs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- See the file header; for a duration that is not zero. -/
abbrev etcdmain.config.parseWarningUnaryRequestDuration.spec : Prop :=
  ∀ (p : Loc) (dq : DFrac) (c : _root_.Perennial.go_etcd_io.etcd.server.v3.embed.Config),
  c.WarningUnaryRequestDuration' ≠ W64 0 →
  {{ ((structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p) ↦{dq} c : IProp GF) }}
    (App (Val (p @!! go.GoType.PointerType _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config.ty @!! go!"parseWarningUnaryRequestDuration")) (Val #()))
  {{ RET #c.WarningUnaryRequestDuration'; (structFieldRef _root_.Perennial.go_etcd_io.etcd.server.v3.etcdmain.config go!"ec" p) ↦{dq} c }}

end spec

end EtcdGrove
end Perennial
