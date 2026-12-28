/- Lean-first (no Rocq counterpart); #102 item 13, 2026-12-24.

The proof of `RunSTM`: a client of the cluster (`newClient`), an STM's on the workload's prefix (`stmClient_of_new.law`),
the workload's invariant (`stmInv_alloc`, from the share) and counters, and the loops, goroutines that a wait group joins
(`maintJoin`).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.RunSTM
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.stmTransfer
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.stmAudit
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.pickInt
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.newClient
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.ended
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.MaintJoin
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.KVClientDist
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.PfxSTMClientLaw
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.WatchClientDist
public import Spec.strconv.FormatInt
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
theorem RunSTM.wp_proof
    (hcl : stmClient_of_new.law (GF := GF) (hG := hG))
    (wp_newClient : newClient.spec (GF := GF) (hG := hG))
    (wp_ended : ended.spec (GF := GF) (hG := hG))
    (wp_pickInt : pickInt.spec (GF := GF) (hG := hG))
    (wp_stmTransfer : stmTransfer.spec (GF := GF) (hG := hG))
    (wp_stmAudit : stmAudit.spec (GF := GF) (hG := hG))
    (wp_Itoa : EtcdGrove.strconv.Itoa.spec (GF := GF) (hG := hG))
    (wp_FormatInt : EtcdGrove.strconv.FormatInt.spec (GF := GF) (hG := hG))
    (wp_Close : EtcdGrove.Client.Close.spec (GF := GF) (hG := hG))
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG)) :
    RunSTM.spec (GF := GF) (hG := hG) := by
  intro π eps addrs loops rounds hV Htb hrb hpl hAs
  wp_start as ⟨Hlt, #Heps, Hsh⟩
  iunfold stmShare at Hsh
  icases Hsh with ⟨%Γ, %γ, %γh, %σ₀, %γr, %Hfacts, #Hms, #Hkvi, #Hpfx, Hhalf⟩
  obtain ⟨Hauth, Hfr, Hlog⟩ := Hfacts
  imod (stmInv_alloc γ ⊤) $$ Hhalf with ⟨%γm, %γt, #Hinv, #Hlb0⟩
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
    (try wp_auto)
    wp_apply wp_ended as %r -
    (try wp_auto)
    iapply HΦ; iframe Hlt
  subst Hcerr
  ihave #Hcore := isNewClient_close cl addrs (tableWEnv Γ addrs tg (Classical.choice hV)) $$ Hnc
  ihave ⟨%api, #Hkv⟩ := kvClient_of_new cl addrs (tableWEnv Γ addrs tg (Classical.choice hV)) Γ $$ [Hnc Hnp Hms]
  · iframe #
  ihave #Hkc := kvCallsAt_of_kvClientAt cl api addrs _ Γ Hauth $$ Hkv
  letI EM : EtcdModel GF := etcdModelOfKV (pfxNames Γ.kv γh)
  ihave #Hstm : isStmClient cl Γ.kv.lm γ γm γt $$ []
  · iunfold isStmClient
    iframe Hinv
    isplitl []
    · iapply hcl cl addrs (tableWEnv Γ addrs tg (Classical.choice hV)) Γ γr stmPfx γ γh σ₀ Hauth Hfr Hlog hAs
      iframe #
    iunfold etcdReached
    ileft
    ipureintro; decide
  (try wp_auto)
  imod isStmCount_alloc γm γt «$r0_ptr» ⊤ $$ [«$r0»] with #Hcnt
  · iframe «$r0» Hlb0
  imod maintJoin.init wg_ptr Htb $$ wg with Hwg
  ipersist cli
  ipersist cnt
  ipersist rounds
  have h4 : 0 < sint.Z (W64 4) := by decide
  have h4' : sint.Z (W64 4) = 4 := by decide
  -- the loops
  ihave IL : (∃ (lv : w64) (k : Nat),
      "l" ∷ l_ptr ↦ lv ∗ "Hlt" ∷ levelTok 0 ∗ "Hwg" ∷ maintJoin.adder wg_ptr k : IProp GF) $$ [l Hlt Hwg]
  · iexists _, 0; iframe
  wp_for IL
  wp_if_destruct
  · wp_apply (maintJoin.wp_Add wg_ptr k) $$ [$Psync $Hwg $Hlt] as ⟨Hwg, Hpend⟩
    wp_apply (maintJoin.wp_fork wg_ptr) $$ [$Hpend] []
    · iintro Hdone Hlt
      (try wp_auto)
      ihave IR : (∃ rv : w64, "r" ∷ r_ptr ↦ rv ∗ "Hlt" ∷ levelTok 0 : IProp GF) $$ [r Hlt]
      · iexists _; iframe
      wp_for IR
      wp_if_destruct
      · wp_apply wp_pickInt as %f %Hf
        (try wp_auto)
        wp_apply wp_pickInt as %t %Ht
        (try wp_auto)
        have hf4 := Hf.2.1 h4
        have ht4 := Ht.2.1 h4
        rw [h4'] at hf4 ht4
        wp_apply (wp_stmTransfer cl «$r0_ptr» f t Γ.kv.lm γ γm γt hrb hAs ⟨Hf.1, hf4⟩ ⟨Ht.1, ht4⟩) $$ [$Hlt] as Hlt
        · iframe #
        (try wp_auto)
        wp_apply (wp_stmAudit cl api «$r0_ptr» Γ γ γm γt γh σ₀ hrb hAs) $$ [$Hlt] as Hlt
        · iframe #
        wp_for_post
        iframe
        iexists _
        iframe
      wp_apply (maintJoin.wp_Done wg_ptr) $$ [$Psync $Hdone $Hlt] as Hthread
      iframe Hthread
    iintro Hlt
    (try wp_auto)
    wp_for_post
    iframe
    iexists _, k+1
    iframe
  wp_apply (maintJoin.wp_Wait wg_ptr k) $$ [$Psync $Hwg]
  (try wp_auto)
  -- the result's note
  iunfold isStmCount at Hcnt
  icases Hcnt with ⟨%γl, #Hmu⟩
  wp_apply wp_Lock γl _ (stmCountInv γm γt «$r0_ptr») $$ [$Psync $Hmu] as ⟨Hown, HC⟩
  iunfold stmCountInv at HC
  icases HC with ⟨%ks, %r, %au, Hp, Hrn, Hau, Hks, #Hlb⟩
  (try wp_auto)
  wp_if_destruct
  · wp_apply wp_ended as %res -
    (try wp_auto)
    wp_apply wp_Unlock γl _ (stmCountInv γm γt «$r0_ptr») $$ [Hown Hp Hrn Hau Hks]
    · iframe Hmu Hown
      inext
      iapply stmCountInv_close γm γt «$r0_ptr» ks _ _ _ rfl
      iframe Hp Hrn Hau Hks Hlb
    (try wp_auto)
    wp_apply wp_Close as %ce -
    · iframe #
    (try wp_auto)
    iapply HΦ; iframe Hlt
  · (try wp_auto)
    wp_apply wp_FormatInt as %s1 -
    · ipureintro; decide
    (try wp_auto)
    wp_apply wp_Itoa as %s2 -
    (try wp_auto)
    wp_apply wp_Itoa as %s3 -
    (try wp_auto)
    wp_apply wp_Unlock γl _ (stmCountInv γm γt «$r0_ptr») $$ [Hown Hp Hrn Hau Hks]
    · iframe Hmu Hown
      inext
      iapply stmCountInv_close γm γt «$r0_ptr» ks _ _ _ rfl
      iframe Hp Hrn Hau Hks Hlb
    (try wp_auto)
    wp_apply wp_Close as %ce -
    · iframe #
    (try wp_auto)
    iapply HΦ; iframe Hlt

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
