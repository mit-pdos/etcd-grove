/-
`(*membershipBackend).readMembersFromBackend()` (`schema/membership.go`): `MustReadMembersFromBackend`'s body
without the panic: under the same precondition (see `membershipBackend__MustReadMembersFromBackend.lean`), the
read through `be.ReadTx()` (`RLock`, `UnsafeReadMembers`, the walk of `members_removed`, the deferred `RUnlock`)
returns the members' map, the removed map and no error. (mrm-noax, 2026-12-05.) Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.schema.membershipBackend__MustSaveMemberToBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.IdleRead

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
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [mem_sem : go_etcd_io.etcd.server.v3.etcdserver.api.membership.Assumptions]

/-- See the file header. -/
abbrev schema.membershipBackend.readMembersFromBackend.spec : Prop :=
  ∀ (mb lg : Loc) (d : mvcc.KBReal) (W Pk : IProp GF) (Pr : GMap GoString backend.BktData → IProp GF) (bk : GMap GoString backend.BktData),
  membership.membersDecode bk → d.P.has mvcc.membersBI → d.P.has mvcc.membersRemovedBI →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      schema.mbF go!"be" mb ↦□
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty)
          #d.be : GoInterface) ∗
      schema.mbF go!"lg" mb ↦□ lg ∗ backend.isBackend d.γB d.P W Pk d.be Pr ∗
      backend.bkRPool d.γB d.P d.be ∗ threadTok ∗ backend.rbNoClaim d.γB d.P membership.memberBkts ∗
      backend.rbOwnIn d.γB membership.memberBkts bk }}
    (App (Val (mb @!! go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.schema.membershipBackend.ty @!!
      go!"readMembersFromBackend")) (Val #()))
  {{ (mp rp : Loc) (err : GoInterface), RET (PairV (PairV #mp #rp) #err); ⌜err = GoInterface.nil⌝ ∗
      backend.bkRPool d.γB d.P d.be ∗ threadTok ∗
      backend.rbOwnIn d.γB membership.memberBkts bk ∗
      membership.membersReadT mp bk ∗
      rp ↦$ (membership.membersOfBk bk).2 }}

end spec

end EtcdGrove
end Perennial
