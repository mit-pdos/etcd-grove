/-
`snapshotmeta.ReadMembers(lg, tx, bucket)` (`schema/snapshotmeta/read.go`): the walk of the `members` bucket
(`tx.UnsafeForEach`) of a held shared read transaction at the readers' state `rv`, whose `members` bucket is the
tracked buckets' `bk`'s, every entry as the apply thread writes it (`membership.membersDecode bk`: a member id's
key, `json.Marshal` of a member). Each key parses (`MustParseMemberID`, no `lg.Panic`), each value decodes into
a fresh `&Member{ID: memberID}` without error (`json.Unmarshal(v, &m)`, the encoding/json model's `**Member`
route: `memDecodeT` of `memberEncB`), so no error and a fresh map of whole records (`membersReadT`). The
held read transaction is handed back. (mrm-noax, 2026-12-05.) Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRest
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RdPool
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.InvStore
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
abbrev snapshotmeta.ReadMembers.spec : Prop :=
  ∀ (lg : Loc) (γ : backend.BNames) (P : backend.BParams) (W Pk : IProp GF) (Pr : GMap GoString backend.BktData → IProp GF) (b rt rtx : Loc)
    (rv : backend.RView) (p : Qp) (bkt : GoInterface) (bk : GMap GoString backend.BktData),
  P.has mvcc.membersBI → rv.2.Wf →
  backend.rvBkt P rv go!"members" = (bk.lookup go!"members").getD ∅ →
  membership.membersDecode bk →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema.snapshotmeta ∗
      backend.isBackend γ P W Pk b Pr ∗ backend.bF go!"readTx" b ↦□ rt ∗ backend.rtHeldF γ P b rtx rv p ∗
      backend.isBucket bkt mvcc.membersBI }}
    (App (App (App (Val (@! go_etcd_io.etcd.server.v3.storage.schema.snapshotmeta.ReadMembers)) (Val #lg))
      (Val #(interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.readTx.ty)
        #rt : GoInterface))) (Val #bkt))
  {{ (mp : Loc) (err : GoInterface), RET (PairV #mp #err); ⌜err = GoInterface.nil⌝ ∗
      backend.rtHeldF γ P b rtx rv p ∗ membership.membersReadT mp bk }}

end spec

end EtcdGrove
end Perennial
