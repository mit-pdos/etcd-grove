/-
`clientv3.New(cfg)` with a user name, across machines, auth on, and what its success says of the password
(`New_user_dist.specF`, #101 item 6's old-password check). Lean-first (no Rocq counterpart).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.NewUserDistF
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.LoginFreshReg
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
/-- **`New_user_dist.specF`**: `New_user_dist.wp_proofO`'s proof over `clientv3.New.specF`, `Authenticate`
registered with the login's freshness (`authTokRegF_of_members`). -/
theorem New_user_dist.wp_proofF (wp_New : clientv3.New.specF (GF := GF) (hG := hG))
    (wp_ErrAny : context.ErrAny.spec (GF := GF) (hG := hG)) :
    New_user_dist.specF (GF := GF) (hG := hG) := by
  intro _ _ cfg eps V Γ L₀ hauth hprin hun hpn
  have hAs : errors.AsTarget go_etcd_io.etcd.api.v3.v3rpc.rpctypes.EtcdError.ty := Or.inr (by go_type_set)
  have htb : threadBound GF ≤ 2 ^ 30 := ThreadBoundLe.threadBound_le
  iintro %Φ ⟨#Pcli, #Ppb, Hlt, #Hcfg, %Hsz, #Hms, #HL⟩ HΦ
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
  ihave #HregF := authTokRegF_of_members Γ hauth eps cfg.Username' cfg.Password' L₀
    (fun t => iprop(∃ u, ⌜principalOf cfg = some u⌝ ∗ tokCmtV Γ.cl t u))
    (fun t => by
      iintro #Ht
      imodintro
      iexists cfg.Username'
      iframe Ht
      ipureintro; exact hprin) $$ []
  · iframe Hms HL
  wp_apply (wp_New cfg eps V (fun t => iprop(∃ u, ⌜principalOf cfg = some u⌝ ∗ tokCmtV Γ.cl t u))
      (loginFreshV Γ L₀ cfg.Username' cfg.Password'))
    $$ [$Hlt] as %cl %cerr ⟨Hlt, Hcl⟩
  · iframe Hcfg
    isplitr
    rotate_left
    · isplitl []
      · ipureintro; exact ⟨hun, hpn⟩
      · iexact HregF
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
  icases Hcl with (⟨%Hcerr, #Hnc, #Htok, #Hcf, -, #HF⟩ | %Hcfail)
  · ileft
    isplitl []
    · ipureintro; exact Hcerr
    iframe Hnc Hcf
    isplitl []
    · iunfold userTokAt
      iexact Htok
    iexact HF
  · iright
    ipureintro; exact Hcfail

end proof

end authd
end etcd_dist
end EtcdGrove
end Perennial
