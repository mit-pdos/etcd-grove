/- Lean-first (no Rocq counterpart); #102 item 8, 2026-12-22.

The proof of `RunMirror`: a client of the cluster (`newClient`), the workload's hold on its prefix (`mirKV_alloc`, from
the share), and the rounds, each with its writer in a goroutine that the round's wait group joins (`maintJoin`, a wait
group a round). Between rounds only the revision to start from is kept, which is not negative.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunMirror
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.mirrorRound
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.mirrorWrite
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.newClient
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.ended
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MaintJoin
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVClientDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.WatchClientDist
public import Spec.go_etcd_io.etcd.client.v3.Client__Close
public import Spec.strconv.Itoa

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.cache.v3
open etcd_dist
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [v3rpc_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [cache_sem : go_etcd_io.etcd.cache.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions]

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 8192 in
theorem RunMirror.wp_proof
    (wp_newClient : newClient.spec (GF := GF) (hG := hG))
    (wp_ended : ended.spec (GF := GF) (hG := hG))
    (wp_mirrorRound : mirrorRound.spec (GF := GF) (hG := hG))
    (wp_mirrorWrite : mirrorWrite.spec (GF := GF) (hG := hG))
    (wp_Itoa : EtcdGrove.strconv.Itoa.spec (GF := GF) (hG := hG))
    (wp_Close : EtcdGrove.Client.Close.spec (GF := GF) (hG := hG)) :
    RunMirror.spec (GF := GF) (hG := hG) := by
  intro π eps addrs hV Htb hpl hAs
  wp_start as ⟨Hlt, #Heps, Hsh⟩
  iunfold mirrorShare at Hsh
  icases Hsh with ⟨%Γ, %γ, %γh, %σ₀, %Hfacts, #Hms, #Hpfx, Hhalf⟩
  obtain ⟨Hauth, Hrev0⟩ := Hfacts
  imod (mirKV_alloc Γ.kv γ γh σ₀ Hrev0 ⊤) $$ [Hhalf] with #Hmi
  · iframe Hhalf; iframe #
  ihave #Pcli : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.v3 $$ []
  · iPkgInit
  ihave #Psync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Pstr : isPkgInit (PROP := IProp GF) pkg_id.strconv $$ []
  · iPkgInit
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  imod (auth.modeTag_alloc (GF := GF) auth.AuthMode.off) with ⟨%tg, #Htg⟩
  wp_apply (wp_newClient eps addrs (tableWEnv Γ addrs tg (Classical.choice hV)) Htb hpl) $$ [$Hlt]
    as %cl %cerr ⟨Hlt, Hcl⟩
  · iframe #
  icases Hcl with (⟨%Hcerr, #Hnc, -, #Hnp, -⟩ | %Hcfail)
  rotate_left
  · obtain ⟨Hcerr, -⟩ := Hcfail
    cases cerr with
    | nil => exact absurd rfl Hcerr
    | ok ei => ?_
    wp_auto
    wp_apply wp_ended as %r -
    (try wp_auto)
    iapply HΦ; iframe Hlt
  subst Hcerr
  ihave #Hcore := clientCoreAt_of_new cl addrs (tableWEnv Γ addrs tg (Classical.choice hV)) $$ [Hnc Hnp]
  · iframe #
  ihave ⟨%api, #Hkv⟩ := kvClient_of_new cl addrs (tableWEnv Γ addrs tg (Classical.choice hV)) Γ $$ [Hnc Hnp Hms]
  · iframe #
  ihave #Hkc := kvCallsAt_of_kvClientAt cl api addrs _ Γ Hauth $$ Hkv
  ihave ⟨%w, #Hwc⟩ := watchClient_of_new cl addrs (tableWEnv Γ addrs tg (Classical.choice hV)) Γ $$ [Hnc Hnp Hms]
  · iframe #
  (try wp_auto)
  ipersist cli
  -- the rounds
  ihave IB : (∃ (ip : Loc) (j nv rv : w64), "i" ∷ «$iter_i_ptr» ↦ ip ∗ "ip" ∷ ip ↦ j ∗ "n" ∷ n_ptr ↦ nv ∗
      "rev" ∷ rev_ptr ↦ rv ∗ "Hlt" ∷ levelTok 0 ∗ "%Hrv" ∷ ⌜0 ≤ sint.Z rv⌝ : IProp GF)
    $$ [i «$iter_i» n rev Hlt]
  · iexists _, _, _, _
    simp only [named]
    iframe
    ipureintro; decide
  wp_for IB
  wp_if_destruct
  · (try wp_auto)
    imod maintJoin.init wg_ptr Htb $$ wg with Hwg
    ipersist ip
    wp_apply (maintJoin.wp_Add wg_ptr 0) $$ [$Psync $Hwg $Hlt] as ⟨Hwg, Hpend⟩
    wp_apply (maintJoin.wp_fork wg_ptr) $$ [$Hpend] []
    · iintro Hdone Hlt
      wp_auto
      wp_apply (wp_mirrorWrite cl api j Γ γh σ₀ hAs) $$ [$Hlt] as Hlt
      · iframe #
      (try wp_auto)
      wp_apply (maintJoin.wp_Done wg_ptr) $$ [$Psync $Hdone $Hlt] as Hthread
      (try wp_auto)
      iframe Hthread
    iintro Hlt
    (try wp_auto)
    wp_apply (wp_mirrorRound cl api w addrs tg (Classical.choice hV) j rv Γ γh σ₀ hAs hpl.1 Hrv) $$ [$Hlt]
      as %e ⟨Hlt, %He⟩
    · iframe #
    (try wp_auto)
    wp_apply (maintJoin.wp_Wait wg_ptr 1) $$ [$Psync $Hwg]
    (try wp_auto)
    wp_if_destruct
    all_goals
      (try wp_auto)
      wp_if_destruct
      all_goals
        (try wp_auto)
        wp_for_post
        iframe
        iexists _, _, _, _
        simp only [named]
        iframe
        ipureintro
        first | exact He | decide
  · (try wp_auto)
    wp_if_destruct
    · wp_apply wp_ended as %r -
      (try wp_auto)
      wp_apply wp_Close as %ce -
      · iframe #
      (try wp_auto)
      iapply HΦ; iframe Hlt
    · (try wp_auto)
      wp_apply wp_Itoa as %s -
      (try wp_auto)
      wp_apply wp_Close as %ce -
      · iframe #
      (try wp_auto)
      iapply HΦ; iframe Hlt

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
