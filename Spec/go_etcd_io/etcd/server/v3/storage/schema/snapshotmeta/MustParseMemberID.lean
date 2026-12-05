/-
`snapshotmeta.MustParseMemberID(lg, key)` (`schema/snapshotmeta/read.go`): a membership bucket's key, a member id's
hex string (`BackendMemberKey`'s `types.idStr id`), parses back to the id (`types.IDFromString`), so no
`lg.Panic`. The key slice is only read, at any fraction. (mrm-noax, 2026-12-05.) Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.client.pkg.v3.types.IDFromString
public import Proof.go_etcd_io.etcd.server.v3.storage.schema.snapshotmeta.PkgInit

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
abbrev snapshotmeta.MustParseMemberID.spec : Prop :=
  ∀ (lg : Loc) (ks : GoSlice) (dq : DFrac) (id : w64),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema.snapshotmeta ∗
      ks ↦*{dq} types.idStr id }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.schema.snapshotmeta.MustParseMemberID)) (Val #lg))
      (Val #ks))
  {{ RET #id; ks ↦*{dq} types.idStr id }}

end spec

end EtcdGrove
end Perennial
