/-
**The restart core inside the bootstrap batch** (member-start lead 23a, step D; ledger "Member/Start lead 23a: step D").
I-R, I-N. A crash-aware restart's backend is at an index `i` that may be inside the bootstrap batch (`i < bootLen`, F12):
the recovered members are the first `k0 = min i bootLen` boot members, and raft's view at `i` is the members' ids
(`srvMemIds 0 boot k0 A`: the voters past the batch, the boot prefix `bootPfx` inside it).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.BootConfRows
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.RestAtK0
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootApplyCC

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section pure
variable [GooseExts]

/-- (I-R) The boot log's entries are conf entries (`srvBootLogOk`: `Type' = 1`), so a prefix of it is
(`srvRestM_restartAt`'s second arm). -/
theorem bootTake_typ (ps : List w64) (b : List EntryM) (hps : srvBootLogOk ps b) (n : Nat) :
    ∀ m ∈ (b.take n).map EntryModel.ofM, m.typ ≠ W32 0 := by
  intro m hm
  obtain ⟨e, he, rfl⟩ := List.mem_map.1 hm
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem (List.mem_of_mem_take he)
  obtain ⟨-, -, hkk⟩ := hps
  obtain ⟨-, -, hty, -⟩ := hkk k _ (List.getElem?_eq_getElem hk)
  change b[k].Type' ≠ W32 0
  rw [hty]; first | word | simp | decide

/-- (I-N) **The members' bounds at a restart from the recovered prefix** (`srvMemOk` at `k0 ≤ |A|`): the applied
members' ids the first `|A|` boot voters (`restart_window`) are voters, and all of them once the log holds the
boot log. -/
theorem srvMemOk_window (γs : ServerRaftNames) (c0 : w64) (k0 : Nat) (A : List EntryModel)
    (hc0 : c0 = W64 0) (hpre : γs.pre = []) (hk : k0 ≤ A.length)
    (hids : srvMemIds (W64 0) γs.raft.boot k0 A = GMap.listToSet (γs.raft.vs.take A.length))
    (hlen : γs.raft.boot.length = γs.raft.vs.length) (hsz : GMap.size γs.raft.cfg ≤ 2 ^ 20) :
    srvMemOk γs c0 k0 A := by
  subst hc0
  unfold srvMemOk srvMemCover
  rw [hpre, List.nil_append]
  refine ⟨fun x hx => ?_, hsz, fun hb x hx => ?_⟩
  · have h := (srvMemIds_elem _ _ _ _ x).2 hx
    rw [hids, GMap.elem_of_list_to_set] at h
    unfold SrvRaft.cfg
    rw [GMap.elem_of_list_to_set]
    exact List.mem_of_mem_take h
  · apply (srvMemIds_elem _ _ _ _ x).1
    unfold srvBootPast at hb
    rw [hpre, List.nil_append, Nat.max_eq_right hk] at hb
    rw [hids, GMap.elem_of_list_to_set, List.take_of_length_le (by omega)]
    unfold SrvRaft.cfg at hx
    rwa [GMap.elem_of_list_to_set] at hx

/-- (I-N) **The directory at the recovered members** (`ccDirOk` at the ids `ps.take k`, `Members()`' at a restart
inside the batch): the directory's ids are the boot voters `ps`, each with its boot URLs (`hurl`); the recovered
prefix is all of them once the log holds the boot log. -/
theorem ccDirOk_window (γs : ServerRaftNames) (k0 : Nat) (A : List EntryModel) (dir : w64 → List GoString)
    (ps : List w64) (k : Nat) (hnet : netDirOk dir) (hiff : ∀ f, dir f ≠ [] ↔ f ∈ ps)
    (hcfg : ∀ f, f ∈ γs.raft.cfg → f ∈ ps)
    (hurl : ∀ f ∈ ps, ((memBoot γs.raft.boot) !! f).map apply.MemberM.peerURLs = some (dir f))
    (hpast : srvBootPast γs k0 A → ps.take k = ps) :
    ccDirOk γs k0 A dir (ps.take k) := by
  refine ⟨hnet, fun f hf => (hiff f).2 (hcfg f hf), fun f hf => (hiff f).2 (List.mem_of_mem_take hf),
    fun f hf => hurl f ((hiff f).1 hf), fun hb f hf => ?_⟩
  rw [hpast hb]; exact (hiff f).1 hf

/-- (I-R) An image's members bucket is its rest model's (`bkRestAtNAL`; the bucket is not a lease or auth one). -/
theorem memBkt_of_bkRest {mt : w64} {T : LeaseTable} {c0 : w64} {boot : List EntryM} {A : List EntryModel}
    {D : backend.Data} (h : bkRestAtNAL mt T c0 boot A D) : memBktOf D = memBktOf (restModel c0 boot A).bk := by
  obtain ⟨f, -, hr⟩ := h
  unfold memBktOf
  rw [hr go!"members" (by decide) (by unfold auth.authBkts; decide),
    restLeasesWith_lookup_other _ _ _ _ (by decide)]

end pure

section ghost
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (I-N, I-R) **The recovered window at a committed log `A`**: from the first `min |A| bootLen` boot members, the
applied members' ids are the first `|A|` boot voters (`srvMemIds_rlog`), and a log shorter than the boot log is its
prefix. -/
theorem restart_window (γ : SrvRaft) (A : List EntryModel) :
    srvRaftLogInv (GF := GF) ⟨γ, [], W64 0⟩ ∗ srvRLogLb ⟨γ, [], W64 0⟩ A ⊢
      |={⊤}=> ⌜srvMemIds (W64 0) γ.boot (min A.length γ.boot.length) A = GMap.listToSet (γ.vs.take A.length) ∧
        (A.length < γ.boot.length → A = (γ.boot.take A.length).map EntryModel.ofM) ∧
        γ.cl.bootVoters = γ.vs ∧ γ.cl.bootLen = γ.boot.length ∧ srvBootLogOk γ.vs γ.boot ∧ γ.vs.Nodup⌝ := by
  letI := srvStor (GF := GF) γ
  iintro ⟨#Hinv, #HA⟩
  imod srvMemIds_rlog ⟨γ, [], W64 0⟩ (min A.length γ.boot.length) A $$ [$Hinv $HA] with %h
  obtain ⟨hS, hbv, hnd⟩ := h
  ihave #Hi := Hinv
  iunfold srvRaftLogInv at Hi
  icases Hi with ⟨-, #Hcl, -, -, -, #Hb, %Hok⟩
  ihave %Hp := srvRLogLb_prefix ⟨γ, [], W64 0⟩ (γ.boot.map EntryModel.ofM) A $$ [$Hb $HA]
  iunfold srvClusterOk at Hcl
  icases Hcl with ⟨-, -, -, -, -, -, -, -, %Hbl, -⟩
  obtain ⟨-, -, Hbo, -⟩ := Hok
  imodintro; ipureintro
  simp only [List.nil_append] at hS
  rw [Nat.max_eq_right (Nat.min_le_left _ _), hbv] at hS
  refine ⟨hS, fun hlt => ?_, hbv, Hbl, Hbo, hnd⟩
  have hp : A <+: γ.boot.map EntryModel.ofM := by
    rcases Hp with hp | hp
    · have := hp.length_le
      rw [List.length_map] at this
      omega
    · exact hp
  obtain ⟨R, hR⟩ := hp
  rw [List.map_take, ← hR, List.take_left' rfl]

/-- (I-R, I-N) **Raft's view at a restart's backend**, at the members' ids (`srvMemIds 0 boot (min i bootLen) A`):
past the bootstrap batch the voters, from the members row `confRowW` (arm 2 refuted, arm 3 excluded); inside it the
boot prefix, boot-pending (`bootConfRows`, from the image's members bucket `hDm`, `memBkt_of_bkRest`). The backend's conf state is
that membership's, and its ids are voters. -/
theorem restart_confView (γ : SrvRaft) (i : w64) (A : List EntryModel) (D : backend.Data)
    (mb : Membership) (hiA : uint.nat i = A.length) (hDm : memBktOf D = memBktOf (restModel (W64 0) γ.boot A).bk)
    (h0 : W64 0 ∉ γ.vs) :
    srvRaftLogInv (GF := GF) ⟨γ, [], W64 0⟩ ∗ srvRLogLb ⟨γ, [], W64 0⟩ A ∗ confAt γ.cl A.length mb ∗
      confRowW γ.cl i D mb ⊢
      |={⊤}=> confView γ.cl A.length
          (Membership.simple (srvMemIds (W64 0) γ.boot (min (uint.nat i) γ.boot.length) A)) ∗
        ⌜(∀ cs, v3ConfStateIs D cs →
            confStateIs cs (Membership.simple (srvMemIds (W64 0) γ.boot (min (uint.nat i) γ.boot.length) A))) ∧
          srvMemIds (W64 0) γ.boot (min (uint.nat i) γ.boot.length) A ⊆ γ.cfg⌝ := by
  letI := srvStor (GF := GF) γ
  iintro ⟨#Hinv, #HA, #Hm, Hrow⟩
  imod restart_window γ A $$ [$Hinv $HA] with %hw
  obtain ⟨hids, hpfx, hbv, hbl, hbo, hnd⟩ := hw
  rw [hiA, hids]
  have hsub : GMap.listToSet (γ.vs.take A.length) ⊆ γ.cfg := by
    refine (GMap.elem_of_subseteq _ _).2 fun x hx => ?_
    unfold SrvRaft.cfg
    rw [GMap.elem_of_list_to_set] at hx ⊢
    exact List.mem_of_mem_take hx
  by_cases hlt : A.length < γ.boot.length
  · -- inside the bootstrap batch: the boot prefix, boot-pending
    have hA := hpfx hlt
    have hi : uint.nat i < (⟨γ, [], W64 0⟩ : ServerRaftNames).raft.cl.bootLen := by
      show uint.nat i < γ.cl.bootLen
      rw [hiA, hbl]; exact hlt
    have hD : memBktOf D = memBktOf (restModel (W64 0) (⟨γ, [], W64 0⟩ : ServerRaftNames).raft.boot
        (((⟨γ, [], W64 0⟩ : ServerRaftNames).raft.boot.take (uint.nat i)).map EntryModel.ofM)).bk := by
      show memBktOf D = memBktOf (restModel (W64 0) γ.boot ((γ.boot.take (uint.nat i)).map EntryModel.ofM)).bk
      rw [hiA, ← hA]; exact hDm
    ihave #Hm' : confAt (⟨γ, [], W64 0⟩ : ServerRaftNames).raft.cl (uint.nat i) mb $$ []
    · rw [hiA]; iexact Hm
    imod bootConfRows (GF := GF) ⟨γ, [], W64 0⟩ ⊤ (by simp) i D mb hi
      (by show W64 0 ∉ γ.vs; exact h0) hD $$ [$Hinv $Hm'] with ⟨-, Hview, %hcs⟩
    have hpf : bootPfx γ.cl A.length = Membership.simple (GMap.listToSet (γ.vs.take A.length)) := by
      unfold bootPfx; rw [hbv]
    rw [← hpf]
    imodintro
    isplitl [Hview]
    · rw [← hiA]; iexact Hview
    ipureintro
    refine ⟨fun cs h => ?_, hsub⟩
    have := (hcs cs h).1
    change confStateIs cs (bootPfx γ.cl (uint.nat i)) at this
    rw [hiA] at this
    exact this
  · -- past the bootstrap batch: the voters
    have hcfg : GMap.listToSet (γ.vs.take A.length) = γ.cfg := by
      rw [List.take_of_length_le (by rw [← hbo.1]; omega)]; rfl
    rw [hcfg]
    ihave #HAc : isCommittedLogLb γ.cl (srvLE ⟨γ, [], W64 0⟩ A) $$ []
    · ihave #HA' := HA
      iunfold srvRLogLb at HA'
      icases HA' with ⟨#H, -⟩
      iexact H
    imod srv_confAt_eq_simple ⟨γ, [], W64 0⟩ (srvLE ⟨γ, [], W64 0⟩ A) A.length mb (by simp [srvLE]) ⊤
      (by simp) (by simp) $$ [$Hinv $HAc $Hm] with %Hmb
    ihave Hcsm : |={⊤}=> ⌜∀ cs, v3ConfStateIs D cs → confStateIs cs (Membership.simple γ.cfg)⌝ $$ [Hrow]
    · iunfold confRowW at Hrow
      icases Hrow with (%H1 | H2 | %H3)
      · imodintro; ipureintro; rw [← Hmb]; exact H1
      · iapply (confRowW_arm2_refute ⟨γ, [], W64 0⟩ i D ⊤ (by simp) (by simp))
        iframe Hinv H2
      · exfalso; have := H3.1; omega
    imod Hcsm with %Hcsm
    imodintro
    isplitl []
    · iunfold confView; ileft; rw [← Hmb]; iexact Hm
    ipureintro
    exact ⟨Hcsm, (GMap.elem_of_subseteq _ _).2 fun x hx => hx⟩

end ghost

end EtcdGrove
end Perennial
