/-
`apply.authApplierV3.LeaseRevoke` (auth.go). Lean-first (no Rocq counterpart); the vocabulary is
`Proof/go_etcd_io/etcd/server/v3/etcdserver/apply/Chain.lean`.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.Chain

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver.apply go_etcd_io.etcd.api.v3

section spec
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

/-- **`aa.LeaseRevoke(lc)`** (#102 item 6: with the apply thread's hold on the auth store, `applyTokC`, so it never finds the store closed): `checkLeasePuts` of the lease (an auth error: rejected), then the inner applier's `LeaseRevoke`. (T10 step 2) Without the
lock (the lease not live) the live set and the rest buckets are unchanged (`kvPost`'s `N`, `revokeNoEff`). -/
abbrev apply.authApplierV3.LeaseRevoke.spec : Prop :=
  ∀ (E : AEnv GF) (Ch : apply.KChan GF) (c : apply.Chain) (inner : GoInterface) (p r : Loc) (rq : IRRModel) (id : w64) (log : mvcc.Log)
    (T : List w64) (rs : apply.RestM) (Pre Q Post : IProp GF)
    (info : go_etcd_io.etcd.server.v3.auth.AuthInfo) (γc : auth.AuthBkNames),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗ apply.authIs E p inner ∗ apply.applierSpec E Ch c inner ∗
      apply.applyTokC E γc ∗ apply.revokePre E Ch (.auth E.authOn c) (interface.mkOk (go.GoType.PointerType authApplierV3.ty) #p) info r rq id log T rs Pre Q Post }}
    (App (Val (p @!! go.GoType.PointerType authApplierV3.ty @!! go!"LeaseRevoke")) (Val #r))
  {{ (resp : Loc) (err : GoInterface), RET (PairV #resp #err);
      apply.applyTokC E γc ∗ apply.kvPost E (.auth E.authOn c) (interface.mkOk (go.GoType.PointerType authApplierV3.ty) #p) info rq log
        (fun o => iprop(apply.revokeOutcomeIs resp err o ∗ apply.revokeResAfter E rq T rs resp err o)) Pre Post
        (apply.revokeNoEff rq T rs) }}

end spec

end EtcdGrove
end Perennial
