/-
Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/client/aaPwRefused.lean`. Lean-first.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.aaPwRefused
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.newUserClientF
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.server.v3.etcdserver
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist etcd_dist.authd

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem aaPwRefused.wp_proof (wp_newUserClient : newUserClient.specF (GF := GF) (hG := hG)) :
    aaPwRefused.spec (GF := GF) (hG := hG) := by
  intro π addr pw step V Γ γR γp γf Lc Htb Hpe Hsz Hpw Hau Hauth hγR hn
  wp_start as ⟨Hlt, #Hms, Hs⟩
  icases (aaSess_lb2 Γ γR γp γf 16 Lc) $$ Hs with ⟨Hs, #HL⟩
  (try wp_auto)
  wp_apply (wp_newUserClient addr go!"w" pw V Γ Lc Htb Hpe Hsz (by decide) Hpw Hau Hauth) $$ [$Hlt]
    as %cl %err ⟨Hlt, Hcl⟩
  · iframe #
    iunfold srvReqLogLb at HL; rw [← hγR]; iexact HL
  icases Hcl with (⟨%Hcerr, %cfg, -, -, HF⟩ | %Hcfail)
  · iapply fupd_wp
    imod (aaSess_oldpw_refused Γ γR γp γf Lc pw hγR hn) $$ Hs HF with %Hf
    exact Hf.elim
  obtain ⟨Hce, -⟩ := Hcfail
  cases err with
  | nil => exact absurd rfl Hce
  | ok ei => ?_
  (try wp_auto)
  iapply HΦ
  iframe Hlt Hs

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
