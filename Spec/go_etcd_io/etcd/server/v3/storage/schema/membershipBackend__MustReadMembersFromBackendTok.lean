/-
Lean-first (no Rocq counterpart). `(*membershipBackend).MustReadMembersFromBackend()` (`schema/membership.go`)
on a reader's own token (d4 M1 recF, 2026-12-11): `MustReadMembersFromBackend.spec` with the caller's reader
slot and an open share (`rdTok`, `bOpen`, given back) in place of the pool and the thread token. For
`UnsafeLoad.specTok` (`Recover.specFolded`'s owned case).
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

/-- **`mb.MustReadMembersFromBackend()` on the caller's reader slot**: as `MustReadMembersFromBackend.spec`
(see its docstring), the read on the slot `rdTok` with the open share `bOpen d.γB qo`, both given back. -/
abbrev schema.membershipBackend.MustReadMembersFromBackend.specTok : Prop :=
  ∀ (mb lg : Loc) (d : mvcc.KBReal) (W Pk : IProp GF) (Pr : GMap GoString backend.BktData → IProp GF) (bk : GMap GoString backend.BktData) (qo : Qp),
  membership.membersDecode bk → d.P.has mvcc.membersBI → d.P.has mvcc.membersRemovedBI →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      schema.mbF go!"be" mb ↦□
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.backend.backend.ty)
          #d.be : GoInterface) ∗
      schema.mbF go!"lg" mb ↦□ lg ∗ ⌜lg ≠ null⌝ ∗ backend.isBackend d.γB d.P W Pk d.be Pr ∗
      backend.rdTok d.γB d.P d.be ∗ backend.bOpen d.γB qo ∗ backend.rbNoClaim d.γB d.P membership.memberBkts ∗
      backend.rbOwnIn d.γB membership.memberBkts bk }}
    (App (Val (mb @!! go.GoType.PointerType
      go_etcd_io.etcd.server.v3.storage.schema.membershipBackend.ty @!!
      go!"MustReadMembersFromBackend")) (Val #()))
  {{ (mp rp : Loc), RET (PairV #mp #rp);
      backend.rdTok d.γB d.P d.be ∗ backend.bOpen d.γB qo ∗
      backend.rbOwnIn d.γB membership.memberBkts bk ∗
      membership.membersReadT mp bk ∗
      rp ↦$ (membership.membersOfBk bk).2 }}

end spec

end EtcdGrove
end Perennial
