/-
`(*EtcdServer).CorruptionChecker()` (`server.go`: `return s.corruptionChecker`), the accessor the dist member calls
for its initial corruption check (#99 boot2, 2026-12-19). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvApplier

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- `s.CorruptionChecker()` returns the server's `corruptionChecker` field (read-only). -/
abbrev EtcdServer.CorruptionChecker.spec : Prop :=
  ∀ (s : Loc) (cc : GoInterface),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗
      structFieldRef EtcdServer go!"corruptionChecker" s ↦□ cc }}
    (App (Val (s @!! go.GoType.PointerType EtcdServer.ty @!! go!"CorruptionChecker")) (Val #()))
  {{ RET #cc; True }}

end spec

end EtcdGrove
end Perennial
