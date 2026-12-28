/- Keep the founder configuration at every bootstrap position. A later
   joiner can use the entire interval even if the live quorum has changed. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCfgView

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.MembershipWriter
open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [HeapGS HasLC.hasLC GF]
variable [go.Semantics] [go_etcd_io.raft.v3.Assumptions]

/-- Decide the finite boot prefix once. The result is persistent and
    independent of the ID computed by any future learner add. Only decisions
    within the boot log are required to preserve the founders. -/
theorem confAt_boot (γ : ServerRaftNames) (boot : List LogEntry) (E : CoPset)
    (hC : ↑srvConfN ⊆ E) (hlen : boot.length = γ.raft.cl.bootLen)
    {ctxs : List (List w8)} (hlog : BootLog γ.raft.vs ctxs boot)
    (hv : (Membership.simple γ.raft.cfg).Valid)
    {c0 : w64} (hrule : γ.raft.rule = srvRule c0 γ.raft.boot) :
    letI := srvStor (GF := GF) γ.raft
    isCluster (GF := GF) γ.raft.cl srvClusterN ∗ confPolicy γ.raft.cl srvConfN γ.raft.rule ∗
      isCommittedLogLb γ.raft.cl boot ∗ confAt γ.raft.cl 0 (Membership.simple γ.raft.cfg) ⊢
    |={E}=> □ (∀ k : Nat, ⌜k ≤ γ.raft.cl.bootLen⌝ -∗
      confAt γ.raft.cl k (Membership.simple γ.raft.cfg)) := by
  letI := srvStor (GF := GF) γ.raft
  have hboot : ∀ k e, boot[k]? = some e → e.isConfChange →
      (ConfDecision.ofRule (γ.raft.rule (boot.take k) (Membership.simple γ.raft.cfg) e)).step
        (Membership.simple γ.raft.cfg) = some (Membership.simple γ.raft.cfg) := by
    intro k e he _
    obtain ⟨id, ctx, hp, -, -, ht, hm⟩ := hlog.2.2 k e he
    have hd : ccDecodeV1 e.data = some ⟨W32 0, id, ctx, W64 0⟩ := hm
    have hin : id ∈ γ.raft.cfg :=
      (GMap.elem_of_list_to_set _ _).2 (List.mem_of_getElem? hp)
    rw [hrule]
    simp only [srvRule, ht, ↓reduceIte, hd, Option.map_some, ConfDecision.ofRule, ConfDecision.step]
    unfold membership.ccRaftEff
    split
    · exact Membership.applyChange_addVoter _ _ rfl hin hv
    · exact Membership.applyChange_nodeZero _ _ rfl hv
  have step := srv_confAt_prefix_ind (GF := GF) γ boot E hC
    (fun _ => Membership.simple γ.raft.cfg) hboot (fun _ _ _ _ => rfl)
  generalize hn : γ.raft.cl.bootLen = n at hlen ⊢
  have hle : n ≤ boot.length := by omega
  clear hlen hn
  induction n with
  | zero =>
    iintro ⟨-, -, -, #H0⟩
    imodintro
    iintro !> %k %hk
    have : k = 0 := by omega
    subst k
    iexact H0
  | succ n ih =>
    iintro #H
    imod ih (by omega) $$ H with #Hprev
    imod step (n + 1) hle $$ H with #Hlast
    imodintro
    iintro !> %k %hk
    by_cases he : k = n + 1
    · subst k; iexact Hlast
    · iapply Hprev; ipureintro; omega

end Perennial.EtcdGrove.etcd_dist.MembershipWriter
