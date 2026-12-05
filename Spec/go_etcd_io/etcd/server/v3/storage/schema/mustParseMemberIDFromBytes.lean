/-
`schema.mustParseMemberIDFromBytes(lg, key)` (`schema/membership.go`, `snapshotmeta.MustParseMemberID`'s wrapper): a
membership bucket's key, a member id's hex string (`types.idStr id`), parses back to the id, so no `lg.Panic`. The
key slice is only read, at any fraction. (mrm-noax, 2026-12-05.) Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.schema.snapshotmeta.MustParseMemberID
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.BackendMemberKey

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- See the file header. -/
abbrev schema.mustParseMemberIDFromBytes.spec : Prop :=
  ∀ (lg : Loc) (ks : GoSlice) (dq : DFrac) (id : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      ks ↦*{dq} types.idStr id }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.schema.mustParseMemberIDFromBytes)) (Val #lg))
      (Val #ks))
  {{ RET #id; ks ↦*{dq} types.idStr id }}

end spec

end EtcdGrove
end Perennial
