/-
`clientv3.New(cfg)` without credentials, across machines, auth on, and its retry bound (`New_anon_dist.specO`, #101
item 6, option 2, stage (D), 2026-12-21): over `clientv3.New.spec`, at `userTokAt`'s token predicate (which no token
meets at `principalOf cfg = none`; `clientAuthPre`'s anonymous arm asks nothing of it), the one-attempt client from
`isNewClient`'s conjunct (`isNewClient_onceOf`). Lean-first (no Rocq counterpart).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.NewAnonDistO
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthViewDist
public import Spec.go_etcd_io.etcd.client.v3.New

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

open Iris.ProofMode client in
/-- **`New_anon_dist.specO`** (#101 item 6 D): `clientv3.New.spec` at `userTokAt`'s predicate, `clientAuthPre`'s
anonymous arm (an empty user name or password: `principalOf cfg = none`), and `onceClient cl` for a configuration of
one attempt per call (`isNewClient_onceOf`). -/
theorem New_anon_dist.wp_proofO (wp_New : clientv3.New.spec (GF := GF) (hG := hG)) :
    New_anon_dist.specO (GF := GF) (hG := hG) := by
  intro _ _ cfg eps V Γ hauth hprin
  have hanon : cfg.Username' = go!"" ∨ cfg.Password' = go!"" := by
    unfold principalOf at hprin
    by_cases h : cfg.Username' = go!"" ∨ cfg.Password' = go!""
    · exact h
    · rw [if_neg h] at hprin
      cases hprin
  iintro %Φ ⟨#Pcli, #Ppb, Hlt, #Hcfg⟩ HΦ
  wp_apply (wp_New cfg eps V (fun t => iprop(∃ u, ⌜principalOf cfg = some u⌝ ∗ tokCmtV Γ.cl t u)))
    $$ [$Hlt] as %cl %cerr ⟨Hlt, Hcl⟩
  · iframe #
    iunfold clientAuthPre
    ileft
    ipureintro; exact hanon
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
