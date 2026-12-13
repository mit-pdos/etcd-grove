/-
`schema.UnsafeReadMembers(lg, tx)` (`schema/membership.go`): `snapshotmeta.ReadMembers(lg, tx, Members)` of a held
shared read transaction whose `members` bucket is the tracked buckets' `bk`'s, every entry as the apply thread
writes it (`membership.membersDecode bk`): no error and a fresh map of whole records (`membersReadT`).
(mrm-noax, 2026-12-05.) Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.schema.snapshotmeta.ReadMembers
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
abbrev schema.UnsafeReadMembers.spec : Prop :=
  ∀ (lg : Loc) (γ : backend.BNames) (P : backend.BParams) (W Pk : IProp GF) (Pr : GMap GoString backend.BktData → IProp GF) (b rt rtx : Loc)
    (rv : backend.RView) (p : Qp) (bk : GMap GoString backend.BktData),
  P.has mvcc.membersBI → rv.2.Wf →
  backend.rvBkt P rv go!"members" = (bk.lookup go!"members").getD ∅ →
  membership.membersDecode bk →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      backend.isBackend γ P W Pk b Pr ∗ backend.bF go!"readTx" b ↦□ rt ∗ backend.rtHeldF γ P b rtx rv p }}
    (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.schema.UnsafeReadMembers)) (Val #lg))
      (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.readTx.ty)
        #rt : GoInterface)))
  {{ (mp : Loc) (err : GoInterface), RET (PairV #mp #err); ⌜err = GoInterface.nil⌝ ∗
      backend.rtHeldF γ P b rtx rv p ∗ membership.membersReadT mp bk }}

end spec

end EtcdGrove
end Perennial
