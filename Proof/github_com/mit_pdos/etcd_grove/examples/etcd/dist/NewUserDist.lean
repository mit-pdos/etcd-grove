/-
`clientv3.New(cfg)` with a user name, across machines, auth on, at the cluster view (F7, `notes/etcd-dist-f7.md`;
`notes/etcd-dist-plan.md` §18.4): from `New_user_dist.specO` (#101 item 6 D, 2026-12-21: its retry bound dropped; until
then proved over `clientv3.New.spec` directly, #92 authd, 2026-12-10; before that an interim trust-boundary axiom).
Lean-first (no Rocq counterpart).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.NewUserDist
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.NewUserDistO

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

open Iris.ProofMode in
/-- **`New_user_dist`** from `New_user_dist.specO` (#101 item 6 D): its one-attempt conjunct dropped. -/
theorem New_user_dist.wp_proof (wp_NewO : New_user_dist.specO (GF := GF) (hG := hG)) :
    New_user_dist.spec (GF := GF) (hG := hG) := by
  intro _ _ cfg eps V Γ hauth hprin
  iintro %Φ Hpre HΦ
  wp_apply (wp_NewO cfg eps V Γ hauth hprin) $$ [Hpre] as %cl %cerr ⟨Hlt, Hcl⟩
  · iexact Hpre
  iapply HΦ
  iframe Hlt
  icases Hcl with (⟨%He, #Hnc, #Hcf, #Htok, -⟩ | %He)
  · ileft
    isplitr
    · ipureintro; exact He
    iframe Hnc Hcf Htok
  · iright
    ipureintro; exact He

end proof

end authd
end etcd_dist
end EtcdGrove
end Perennial
