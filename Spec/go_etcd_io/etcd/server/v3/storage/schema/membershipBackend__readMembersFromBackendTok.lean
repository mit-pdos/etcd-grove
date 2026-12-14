/-
Lean-first (no Rocq counterpart). `(*membershipBackend).readMembersFromBackend()` (`schema/membership.go`) on
a reader's own token (d4 M1 recF, 2026-12-11): `readMembersFromBackend.spec` with the caller's reader slot and
an open share (`rdTok`, `bOpen`, given back) in place of the pool and the thread token (`bkRPool`,
`threadTok`). For `Recover` on a cluster not yet shared (`Recover.specFolded`'s owned case), whose caller holds
a slot of the constructor's, not the pool.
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

/-- **`mb.readMembersFromBackend()` on the caller's reader slot**: as `readMembersFromBackend.spec` (see its
docstring), the read's `RLock`/`RUnlock` on the slot `rdTok` with the open share `bOpen d.γB qo`, both given
back. -/
abbrev schema.membershipBackend.readMembersFromBackend.specTok : Prop :=
  ∀ (mb lg : Loc) (d : mvcc.KBReal) (W Pk : IProp GF) (Pr : GMap GoString backend.BktData → IProp GF) (bk : GMap GoString backend.BktData) (qo : Qp),
  membership.membersDecode bk → d.P.has mvcc.membersBI → d.P.has mvcc.membersRemovedBI →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      schema.mbF go!"be" mb ↦□
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty)
          #d.be : GoInterface) ∗
      schema.mbF go!"lg" mb ↦□ lg ∗ backend.isBackend d.γB d.P W Pk d.be Pr ∗
      backend.rdTok d.γB d.P d.be ∗ backend.bOpen d.γB qo ∗ backend.rbNoClaim d.γB d.P membership.memberBkts ∗
      backend.rbOwnIn d.γB membership.memberBkts bk }}
    (App (Val (mb @!! go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.schema.membershipBackend.ty @!!
      go!"readMembersFromBackend")) (Val #()))
  {{ (mp rp : Loc) (err : GoInterface), RET (PairV (PairV #mp #rp) #err); ⌜err = GoInterface.nil⌝ ∗
      backend.rdTok d.γB d.P d.be ∗ backend.bOpen d.γB qo ∗
      backend.rbOwnIn d.γB membership.memberBkts bk ∗
      membership.membersReadT mp bk ∗
      rp ↦$ (membership.membersOfBk bk).2 }}

end spec

end EtcdGrove
end Perennial
