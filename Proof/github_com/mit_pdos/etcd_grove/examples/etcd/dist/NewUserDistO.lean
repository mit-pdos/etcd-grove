/-
`clientv3.New(cfg)` with a user name, across machines, auth on, and its retry bound (`New_user_dist.specO`, #101 item
6, option 2, stage (D), 2026-12-21): `New_user_dist.wp_proof`'s proof over `clientv3.New.spec`, the one-attempt client
from `isNewClient`'s conjunct at the client's configuration (`isNewClient_onceOf`). Lean-first (no Rocq counterpart).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.NewUserDistO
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
/-- **`New_user_dist.specO`** (#101 item 6 D): `New_user_dist.wp_proof`'s proof, and `onceClient cl` for a
configuration of one attempt per call (`isNewClient_onceOf`). -/
theorem New_user_dist.wp_proofO (wp_New : clientv3.New.spec (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG)) :
    New_user_dist.specO (GF := GF) (hG := hG) := by
  intro _ _ cfg eps V Γ hauth hprin
  have hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty := Or.inr (by go_type_set)
  have htb : threadBound GF ≤ 2 ^ 30 := ThreadBoundLe.threadBound_le
  iintro %Φ ⟨#Pcli, #Ppb, Hlt, #Hcfg, %Hsz, #Hms⟩ HΦ
  ihave #Pctx : isPkgInit (PROP := IProp GF) pkg_id.context $$ []
  · iPkgInit
  ihave #Hall := client.ctxErrClientAllW_of wp_ErrAny hAs $$ Pctx
  iunfold client.ctxErrClientAllW at Hall
  imod monoListLbOwn_nil (GF := GF) Γ.kv.rlog with #HL0
  ihave #Hreg := authTokReg_of_members Γ hauth eps cfg.Username' cfg.Password'
    (fun t => iprop(∃ u, ⌜principalOf cfg = some u⌝ ∗ tokCmtV Γ.cl t u))
    (fun t => by
      iintro #Ht
      imodintro
      iexists cfg.Username'
      iframe Ht
      ipureintro; exact hprin) $$ []
  · iframe Hms HL0
  wp_apply (wp_New cfg eps V (fun t => iprop(∃ u, ⌜principalOf cfg = some u⌝ ∗ tokCmtV Γ.cl t u)))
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
    isplitl []
    · ipureintro; exact Hcerr
    iframe Hnc Hcf
    isplitl []
    · iunfold userTokAt
      iexact Htok
    iapply (isNewClient_onceOf cl eps V cfg)
    iframe Hnc Hcf
  · iright
    ipureintro; exact Hcfail

end proof

end authd
end etcd_dist
end EtcdGrove
end Perennial
