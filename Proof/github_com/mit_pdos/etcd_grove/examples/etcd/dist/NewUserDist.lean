/-
`clientv3.New(cfg)` with a user name, across machines, auth on, at the cluster view (F7, `notes/etcd-dist-f7.md`;
`notes/etcd-dist-plan.md` §18.4): proved over `clientv3.New.spec` (#92 authd, 2026-12-10; until then an interim
trust-boundary axiom). Lean-first (no Rocq counterpart).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.NewUserDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnAuthnReg
public import Proof.go_etcd_io.etcd.client.v3.ErrorsNewOk
public import Spec.go_etcd_io.etcd.client.v3.New
public import Spec.context.ErrAny

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace authd

open Iris Iris.BI Net

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt] [HasExt reflectExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

open Iris.ProofMode authon client in
/-- **`New_user_dist`** (#92 authd, 2026-12-10; until then an interim trust-boundary axiom, reviewed `f7-a.md`,
`f7-rerev-a.md`): `clientv3.New.spec` at the token predicate `userTokAt`'s (C1: the log binds the token to
`principalOf cfg`'s user), with `clientAuthPre`'s registration of `Authenticate` read off the view's members
(`authTokReg_of_members`: each endpoint's member registers `etcdSvcOn`'s `etcdAuthenticateSpecV Γ mid`, whose reply
is bound by the log to the request's user, `cfg.Username'` = the principal) and every context's `Err()` returning
client errors (`ctxErrClientAllW_of`). The spec's injectivity premise on `Γ.au` is not used. -/
theorem New_user_dist.wp_proof (wp_New : clientv3.New.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG)) :
    New_user_dist.spec (GF := GF) (hG := hG) := by
  intro _ _ cfg eps V Γ _hinj hauth hprin
  have hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty := Or.inr (by go_type_set)
  have htb : threadBound GF ≤ 2 ^ 30 := ThreadBoundLe.threadBound_le
  wp_start as ⟨Hlt, #Hcfg, %Hsz, #Hms⟩
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Ppb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.etcdserverpb $$ []
  · iPkgInit
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Hall := client.ctxErrClientAllW_of wp_ErrAny hAs $$ Pctx
  iunfold client.ctxErrClientAllW at Hall
  ihave #Hreg := authTokReg_of_members Γ hauth eps cfg.Username' cfg.Password'
    (fun t => iprop(∃ u, ⌜principalOf cfg = some u⌝ ∗ tokLogD Γ.kv.rlog t u))
    (fun t => by
      iintro #Ht
      imodintro
      iexists cfg.Username'
      iframe Ht
      ipureintro; exact hprin) $$ Hms
  wp_apply (wp_New cfg eps V (fun t => iprop(∃ u, ⌜principalOf cfg = some u⌝ ∗ tokLogD Γ.kv.rlog t u)))
    $$ [$Hlt] as %cl %cerr ⟨Hlt, Hcl⟩
  · iframe #
    iunfold clientAuthPre
    iright
    isplitl []
    · ipureintro; exact htb
    isplitl []
    · iunfold client.ctxErrClientAll; iexact Hall
    iframe #
    ipureintro; exact Hsz
  iapply HΦ
  iframe Hlt
  icases Hcl with (⟨%Hcerr, #Hnc, #Htok, #Hcf⟩ | %Hcfail)
  · ileft
    iframe #
    ipureintro; exact Hcerr
  · iright
    ipureintro; exact Hcfail

end proof

end authd
end etcd_dist
end EtcdGrove
end Perennial
