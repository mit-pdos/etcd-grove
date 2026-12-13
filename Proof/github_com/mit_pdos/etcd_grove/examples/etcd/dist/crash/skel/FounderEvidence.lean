/-
G10 W72 and W74. The server's committed configuration and the precise
respondent or snapshot destination at a surviving WAL cut.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.FounderWal
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.FounderCopy

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1200000
noncomputable section
namespace Perennial.EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

namespace Founder

open ApiImpl in
/-- I-R. The leader's tracker contains every founder and an effective
server change only touches an old voter. The raw tracker can be a strict
prefix on restart, but RNTie excludes that state at a leader. -/
theorem leader_all {γ : RaftNames} {rs : RNState} {cf : CfgM} {s : NState}
    {V : GSet w64} (ht : RNTie γ rs (stOf (Membership.simple V)) cf s)
    (hd : rs.mode.isDyn = true) (hr : s.role = .leader)
    (base : GMap w64 tracker.Progress) (hfl : flagsOf base = trkFlags s.prvals)
    (hgood : CCGood ⟨cf, trkFlags s.prvals⟩) :
    rs.bpend = false ∧ (∀ x ∈ V, flagsOf base !! x = some false) ∧
    ∀ (cm : ConfChangeM), ccApplyOk V cm → ∀ bk : GMap GoString backend.BktData,
      oldVoters base (ccV2Of (.v1 (membership.ccRaftEff bk cm))).2 := by
  have hn : s.role ≠ .follower := by rw [hr]; decide
  have hg := ht.gc_eq_nonfol hd hn
  rw [stOf_simple] at hg
  have hall : ∀ x ∈ V, flagsOf base !! x = some false := by
    intro x hx
    rw [hfl,hgood.flags,← ht.cfg hd,← hg]
    change cfgFlags (CfgM.simple V ∅).voters ∅ !! x = some false
    rw [CfgM.voters_simple,cfgFlags_lookup,ite_eq_left hx]
  refine ⟨ht.bpend_of_nonfol hd hn,hall,?_⟩
  intro cm hm bk cc hcc
  simp only [ccV2Of,List.mem_singleton] at hcc
  subst cc
  unfold membership.ccRaftEff
  split
  · exact .inr ⟨hm.1,hall _ hm.2.1⟩
  · exact .inl rfl

section
variable [sem : go.Semantics] [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- I-R. Obtain the guard for every committed v1 change, including failed
validation, promotion and replay. The ghost configuration's committed prefix
and the entry's prefix need not have the same length. No srvCfgOk premise. -/
theorem leader_committed (γ : ServerRaftNames) (a : Nat) (M : Membership)
    (l : List LogEntry) (rs : RNState) (cf : CfgM) (s : NState)
    (ht : RNTie γ.raft.cl.raftNames rs (ApiImpl.stOf M) cf s)
    (hd : rs.mode.isDyn = true) (hr : s.role = .leader)
    (base : GMap w64 tracker.Progress) (hfl : flagsOf base = trkFlags s.prvals)
    (hgood : CCGood ⟨cf, trkFlags s.prvals⟩) :
    letI := srvStor (GF := GF) γ.raft
    srvRaftLogInv γ ∗ confAt γ.raft.cl a M ∗ isCommittedLogLb γ.raft.cl l ⊢
      |={⊤}=> ⌜rs.bpend = false ∧ (∀ x ∈ γ.raft.cfg, flagsOf base !! x = some false) ∧
        ∀ e ∈ l, e.type = W32 1 → ∀ cm, ccDecodeV1 e.data = some cm →
          ∀ bk : GMap GoString backend.BktData,
            oldVoters base (ccV2Of (.v1 (membership.ccRaftEff bk cm))).2⌝ := by
  letI := srvStor (GF := GF) γ.raft
  iintro ⟨#Hi,#Hm,#Hl⟩
  ihave ⟨%l0,#H0,%h0⟩ := confAt_committed γ.raft.cl a M $$ Hm
  imod srv_confAt_simple γ l0 a h0 ⊤ (by simp) (by simp) $$ [$Hi $H0] with #Hf
  ihave %heq := confAt_agree γ.raft.cl a M (Membership.simple γ.raft.cfg) $$ [$Hm $Hf]
  imod srv_committed_ccBoot γ l ⊤ (by simp) $$ [$Hi $Hl] with %hall
  imodintro; ipureintro
  rw [heq] at ht
  obtain ⟨hb,hall',hchange⟩ := leader_all ht hd hr base hfl hgood
  exact ⟨hb,hall',fun e he hty cm hdec => hchange cm (hall e he hty cm hdec)⟩

end
end Founder

namespace etcd_dist.Skel
open WalFs WalEnc

/-- I-W. An entered positive-term acknowledgement excludes an absent
or stateless WAL for its respondent at every surviving cut. -/
theorem founder_ack_state (cl : Cluster) (id t i : w64)
    (md : Robust.WalMeta) (H : WalHist) (m : Nat) (ht : 0 < uint.Z t) :
    ⊢ ackFrag (GF := GF) cl.raftNames id t i -∗
      raftProtoX cl id (Robust.walAbsOfHist md H m) -∗
      raftProtoX cl id (Robust.walAbsOfHist md H m) ∗ ⌜walHasState H⌝ := by
  iintro #Ha HX
  iapply founder_has_state cl id md H m $$ [] HX
  iintro !> %S HS
  ihave HS := (raftState_open cl id S).1 $$ HS
  iunfold ownDurGhost at HS
  icases HS with ⟨⟨%E,Hsh,#Hd,#Hs⟩,#Ht,#Hb⟩
  icases Founder.ack_excludes_blank cl.raftNames id _ S E t i ht $$ Hsh Hd Ha with ⟨Hsh,%hpos⟩
  isplitl [Hsh]
  · iapply (raftState_open cl id S).2
    iunfold ownDurGhost
    iframe Ht Hb
    iexists E; iframe Hsh Hd Hs
  · ipureintro; exact hpos

/-- I-W. A rejection or successful nonzero acknowledgement identifies the
member directly by its wire source. This survives duplicate or late receipt. -/
theorem founder_reply_state (cl : Cluster) (m : Msg) (md : Robust.WalMeta)
    (H : WalHist) (cut : Nat) (ht : m.ty = .appResp)
    (hi : m.reject = true ∨ uint.Z m.index ≠ 0) (hp : 0 < uint.Z m.term) :
    ⊢ recvMsg (GF := GF) cl.raftNames m -∗
      raftProtoX cl m.src (Robust.walAbsOfHist md H cut) -∗
      raftProtoX cl m.src (Robust.walAbsOfHist md H cut) ∗ ⌜walHasState H⌝ := by
  iintro #Hr HX
  iunfold recvMsg at Hr
  icases Hr with ⟨#Hm,-⟩
  icases Founder.app_response cl.raftNames m ht hi $$ Hm with ⟨%i,#Ha⟩
  iapply founder_ack_state cl m.src m.term i md H cut hp $$ Ha HX

/-- I-W. A snapshot whose last term is older than its message term
certifies the destination's prior state, independently of the sender. -/
theorem founder_snapshot_state (cl : Cluster) (m : Msg) (md : Robust.WalMeta)
    (H : WalHist) (cut : Nat) (ht : m.ty = .snap) (ho : uint.Z m.logterm < uint.Z m.term) :
    ⊢ recvMsg (GF := GF) cl.raftNames m -∗
      raftProtoX cl m.dst (Robust.walAbsOfHist md H cut) -∗
      raftProtoX cl m.dst (Robust.walAbsOfHist md H cut) ∗ ⌜walHasState H⌝ := by
  unfold recvMsg msgF3
  rw [ht]
  iintro ⟨-,#Hf⟩ HX
  icases Hf with (%Hle | ⟨%i,#Ha⟩)
  · exact absurd Hle (Int.not_le.mpr ho)
  · iapply founder_ack_state cl m.dst m.term i md H cut (by word) $$ Ha HX

end etcd_dist.Skel
end Perennial.EtcdGrove
