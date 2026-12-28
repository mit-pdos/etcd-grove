/-
I-N, I-R. The applied membership on the committed prefix. The stored boot members
and the processed entries each give a lower bound on the tracker's voters.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ApplyRDefs
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.BootRestartCore

@[expose] public section
set_option linter.unusedSectionVars false
noncomputable section
namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

variable [GooseExts]
variable [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]

/-- I-N. At entry n inside the boot log the members cover exactly the larger
of the recovered and processed prefixes. This also holds for an empty prefix. -/
theorem srvMemIds_boot_window (ps : List w64) (b : List EntryM) (k0 n : Nat)
    (hps : srvBootLogOk ps b) (hnd : ps.Nodup) (hurl : bootURLsOk b)
    (hbcc : ∀ e ∈ b, ∀ cc, ccDecodeV1 e.Data' = some cc → ccAddOk (GMap.listToSet ps) cc) :
    srvMemIds (W64 0) b k0 ((b.take n).map EntryModel.ofM) = GMap.listToSet (ps.take (max k0 n)) := by
  apply GMap.set_eq
  intro x
  rw [srvMemIds_elem, restModelAt_window ps b k0 n hps hnd hurl hbcc, GMap.elem_of_list_to_set]
  exact memBoot_isSome_iff _ _ (srvBootLogOk_take ps b _ hps) x

variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- I-N. A committed log from index one admits its canonical server model. -/
theorem srvRLogLb_withIdx (γ : ServerRaftNames) (l : List LogEntry) (E : CoPset)
    (hL : ↑srvLogN ⊆ E) (hC : ↑srvConfN ⊆ E) :
    srvRaftLogInv (GF := GF) γ ∗ isCommittedLogLb γ.raft.cl l ⊢
      |={E}=> srvRLogLb γ (withIdx l) := by
  letI := srvStor (GF := GF) γ.raft
  iintro ⟨#Hinv,#Hl⟩
  ihave #Hi := Hinv
  iunfold srvRaftLogInv at Hi
  icases Hi with ⟨-, #Hcl, -, %Hai, %Hp, -⟩
  iunfold srvClusterOk at Hcl
  icases Hcl with ⟨-, -, -, #Hf, -⟩
  ihave %Hlen := isCommittedLogLb_length γ.raft.cl srvClusterN l $$ [$Hf $Hl]
  have hidx : ∀ (n : Nat) (m : EntryModel), (withIdx l)[n]? = some m →
      uint.Z m.index = uint.Z γ.ai0 + 1 + n := by
    intro n m hm
    have hn : n < l.length := by simpa [withIdx] using (List.getElem?_eq_some_iff.1 hm).1
    rw [withIdx, List.getElem?_mapIdx, List.getElem?_eq_getElem hn] at hm
    cases hm
    rw [Hai, Hp]
    simp only [List.length_nil]
    word
  have heq : srvLE γ (withIdx l) = l := by
    unfold srvLE
    rw [Hp, List.nil_append]
    apply List.ext_getElem?
    intro n
    rw [List.getElem?_map, withIdx, List.getElem?_mapIdx]
    cases hl : l[n]? <;> rfl
  iapply srvRLogLb_intro γ E hL hC _ hidx $$ Hinv
  rw [heq]
  iexact Hl

/-- I-N (member-start lead 16). On every committed log, members are exactly the bootstrap voters up to the larger
of the recovered and processed indices (saturated by take). -/
theorem srvMemIds_rlog (γ : ServerRaftNames) (k0 : Nat) (L : List EntryModel) :
    srvRaftLogInv (GF := GF) γ ∗ srvRLogLb γ L ⊢
      |={⊤}=> ⌜srvMemIds (W64 0) γ.raft.boot k0 (γ.pre ++ L) =
          GMap.listToSet (γ.raft.cl.bootVoters.take (max k0 (γ.pre ++ L).length)) ∧
        γ.raft.cl.bootVoters = γ.raft.vs ∧ γ.raft.vs.Nodup⌝ := by
  letI := srvStor (GF := GF) γ.raft
  iintro ⟨#Hinv,#HA⟩
  ihave #Hi := Hinv
  iunfold srvRaftLogInv at Hi
  icases Hi with ⟨-, #Hcl, -, -, %Hpre, #Hb, %Hok⟩
  ihave %Hp := srvRLogLb_prefix γ (γ.raft.boot.map EntryModel.ofM) L $$ [$Hb $HA]
  iunfold srvClusterOk at Hcl
  icases Hcl with ⟨#Hc, -, -, -, -, -, -, -, %Hbl, %Hurl, -, -, %Hbcc⟩
  iunfold srvRLogLb at Hb
  icases Hb with ⟨#Hlb,-⟩
  obtain ⟨-, Hnd, Hbo, -⟩ := Hok
  have Hids : BootIds γ.raft.vs (srvLE γ (γ.raft.boot.map EntryModel.ofM)) := by
    obtain ⟨hl, -, hk⟩ := Hbo
    refine ⟨by simp [srvLE, Hpre, hl], fun k e hb => ?_⟩
    simp only [srvLE, Hpre, List.nil_append, List.map_map, List.getElem?_map] at hb
    cases hk' : γ.raft.boot[k]? with
    | none => rw [hk'] at hb; simp at hb
    | some e0 =>
      rw [hk'] at hb
      simp only [Option.map_some, Option.some.injEq] at hb
      subst hb
      obtain ⟨-, -, -, m, hm, -, hp⟩ := hk k e0 hk'
      exact ⟨m, hm, hp⟩
  imod bootVoters_ids γ.raft.cl srvClusterN ⊤ γ.raft.vs _ (by simp) Hids
    (by simp [srvLE, Hpre, Hbl]) $$ Hc Hlb with %Hv
  rw [Hpre, List.nil_append]
  by_cases h : γ.raft.boot.length ≤ max k0 L.length
  · imod srvMemIds_cfg_inv γ k0 L ⊤ (by simp)
      (by simpa [Hpre, withIdx] using h) $$ [$Hinv $HA] with %Hcfg
    imodintro; ipureintro
    rw [Hpre, List.nil_append] at Hcfg
    refine ⟨?_,Hv,Hnd⟩
    rw [Hv, List.take_of_length_le (by rw [← Hbo.1]; exact h)]
    exact Hcfg
  · imodintro; ipureintro
    have hp : L <+: γ.raft.boot.map EntryModel.ofM := by
      rcases Hp with hp | hp
      · have := hp.length_le
        rw [List.length_map] at this
        omega
      · exact hp
    have heq : L = (γ.raft.boot.take L.length).map EntryModel.ofM := by
      obtain ⟨R,hR⟩ := hp
      rw [List.map_take, ← hR, List.take_left' rfl]
    refine ⟨?_,Hv,Hnd⟩
    have hw := srvMemIds_boot_window _ _ k0 L.length Hbo Hnd Hurl (fun e he cc hd => Hbcc e he cc hd)
    rw [← heq] at hw
    rw [Hv]
    exact hw

/-- I-N. On every committed prefix, members are exactly the bootstrap voters
up to the larger of the recovered and processed indices (saturated by take). -/
theorem srvMemIds_committed (γ : ServerRaftNames) (k0 : Nat) (l : List LogEntry) :
    srvRaftLogInv (GF := GF) γ ∗ isCommittedLogLb γ.raft.cl l ⊢
      |={⊤}=> ⌜srvMemIds (W64 0) γ.raft.boot k0 (withIdx l) =
          GMap.listToSet (γ.raft.cl.bootVoters.take (max k0 l.length)) ∧
        γ.raft.cl.bootVoters = γ.raft.vs ∧ γ.raft.vs.Nodup⌝ := by
  iintro ⟨#Hinv,#Hl⟩
  imod srvRLogLb_withIdx γ l ⊤ (by simp) (by simp) $$ [$Hinv $Hl] with #HA
  ihave #Hi := Hinv
  iunfold srvRaftLogInv at Hi
  icases Hi with ⟨-, -, -, -, %Hpre, -⟩
  imod srvMemIds_rlog γ k0 (withIdx l) $$ [$Hinv $HA] with %h
  imodintro; ipureintro
  rw [Hpre, List.nil_append] at h
  simpa [withIdx] using h

/-- I-N. The applied-members row suffices for Advance's pending guard. -/
theorem srvMemIds_pending_le (γ : ServerRaftNames) (k0 : Nat) (l : List LogEntry) (v : ConfigView)
    (hrow : v.membership = Membership.simple (srvMemIds (W64 0) γ.raft.boot k0 (withIdx l))) :
    srvRaftLogInv (GF := GF) γ ∗ isCommittedLogLb γ.raft.cl l ⊢
      |={⊤}=> ⌜bootPend γ.raft.cl v.applied v.membership → max k0 l.length ≤ v.applied⌝ := by
  iintro H
  imod srvMemIds_committed γ k0 l $$ H with %h
  imodintro; ipureintro
  intro hb
  apply hb.covered_le (by rw [h.2.1]; exact h.2.2)
  rw [hrow, h.1]
  exact fun x hx => (GMap.elem_of_list_to_set _ _).2 hx

/-- I-N (member-start lead 16). `srvMemIds_pending_le` over a committed server log (`srvRLogLb`): the law
`srvMemIds_pend.law` (`InvCfgView.lean`), `Advance`'s pending guard at the raft loop's view. -/
theorem srvMemIds_pend_law_holds : srvMemIds_pend.law (GF := GF) := by
  intro γ k0 L v hrow
  iintro H
  imod srvMemIds_rlog γ k0 L $$ H with %h
  imodintro; ipureintro
  intro hb
  apply hb.covered_le (by rw [h.2.1]; exact h.2.2)
  rw [hrow, h.1]
  exact fun x hx => (GMap.elem_of_list_to_set _ _).2 hx

/-- I-N. The policy accepts the next boot AddNode. Rejection would leave
the member set unchanged, contradicting the two adjacent prefix equations. -/
theorem srvRule_boot_next (ps : List w64) (b : List EntryM) (k : Nat) (e : EntryM)
    (hps : srvBootLogOk ps b) (hnd : ps.Nodup) (hurl : bootURLsOk b)
    (hbcc : ∀ e ∈ b, ∀ cc, ccDecodeV1 e.Data' = some cc → ccAddOk (GMap.listToSet ps) cc)
    (he : b[k]? = some e) :
    ∃ cm, ccDecodeV1 e.Data' = some cm ∧ cm.type = W32 0 ∧ ps[k]? = some cm.nodeId ∧
      membership.ccValidOn (restModel (W64 0) b ((b.take k).map EntryModel.ofM)).bk cm = true := by
  obtain ⟨-,hidx,ht,cm,hd,hct,hid⟩ := hps.2.2 k e he
  refine ⟨cm,hd,hct,hid,?_⟩
  have hb : (restModelAt (W64 0) b 0 ((b.take k).map EntryModel.ofM)).bk =
      (restModel (W64 0) b ((b.take k).map EntryModel.ofM)).bk := by
    apply restModelAt_bk_boot
    intro m hm
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hm
    exact srvBootLog_restAdd hps hbcc _ (List.mem_map.mpr ⟨x, List.mem_of_mem_take hx, rfl⟩)
  have hs := srvMemIds_snoc_cc (W64 0) b 0 ((b.take k).map EntryModel.ofM) (EntryModel.ofM e)
    cm (by simp [EntryModel.ofM,ht]) hd (by simp [EntryModel.ofM,hidx]; word) hct
    (fun _ => membership.ccIsPromote_of _ _ _ (hbcc e (List.mem_of_getElem? he) cm hd).2.2.1)
  rw [hb] at hs
  by_cases hv : membership.ccValidOn (restModel (W64 0) b ((b.take k).map EntryModel.ofM)).bk cm = true
  · exact hv
  ·
    have hh : (b.take k).map EntryModel.ofM ++ [EntryModel.ofM e] =
        (b.take (k+1)).map EntryModel.ofM := by
      rw [List.take_add_one, he, List.map_append]; rfl
    rw [ite_eq_right hv, hh, srvMemIds_boot_window ps b _ _ hps hnd hurl hbcc,
      srvMemIds_boot_window ps b _ _ hps hnd hurl hbcc, Nat.zero_max, Nat.zero_max] at hs
    have hin : cm.nodeId ∈ GMap.listToSet (ps.take (k+1)) := by
      rw [GMap.elem_of_list_to_set, List.take_add_one, hid]
      simp
    rw [hs,GMap.elem_of_list_to_set] at hin
    have hout : cm.nodeId ∈ ps.drop k := by
      obtain ⟨h,hh⟩ := List.getElem?_eq_some_iff.1 hid
      rw [List.drop_eq_getElem_cons h,hh]
      exact List.mem_cons_self
    rw [← List.take_append_drop k ps] at hnd
    exact False.elim ((List.nodup_append.1 hnd).2.2 _ hin _ hout rfl)

/-- I-N. The two pure facts of the committed prefix used in dvView_cc's
Hdyn argument. Index k is measured before the entry m. The membership
argument k0 may differ from the index recovered by the backend. -/
theorem srvMemIds_cc_inv (γ : ServerRaftNames) (k0 : Nat) (L : List EntryModel)
    (m : EntryModel) (cm : ConfChangeM) (hd : ccDecodeV1 m.data = some cm) :
    srvRaftLogInv (GF := GF) γ ∗ srvRLogLb γ (L ++ [m]) ⊢
      |={⊤}=> ⌜(∀ x ∈ γ.raft.vs.take (γ.pre ++ L).length,
          x ∈ srvMemIds (W64 0) γ.raft.boot k0 (γ.pre ++ L)) ∧
        ∀ x, γ.raft.vs[(γ.pre ++ L).length]? = some x →
          cm.nodeId = x ∧ membership.ccValidOn
            (restModel (W64 0) γ.raft.boot (γ.pre ++ L)).bk cm = true⌝ := by
  iintro ⟨#Hinv,#HJ⟩
  ihave #HL := srvRLogLb_mono γ L (L ++ [m]) (List.prefix_append _ _) $$ HJ
  ihave #Hi := Hinv
  iunfold srvRaftLogInv at Hi
  icases Hi with ⟨-, #Hcl, -, -, %Hpre, #Hb, %Hok⟩
  obtain ⟨-, hnd, hbo, -⟩ := Hok
  have hlen := hbo.1
  by_cases h : γ.raft.boot.length ≤ L.length
  · imod srvMemIds_cfg_inv γ k0 L ⊤ (by simp) (by rw [Hpre, List.nil_append]; omega)
      $$ [$Hinv $HL] with %Hcfg
    imodintro; ipureintro
    rw [Hcfg,Hpre,List.nil_append]
    refine ⟨fun x hx => (GMap.elem_of_list_to_set _ _).2 (List.mem_of_mem_take hx), ?_⟩
    intro x hx
    rw [List.getElem?_eq_none (by omega : γ.raft.vs.length ≤ L.length)] at hx
    cases hx
  · ihave %Hp := srvRLogLb_prefix γ (γ.raft.boot.map EntryModel.ofM) (L ++ [m]) $$ [$Hb $HJ]
    iunfold srvClusterOk at Hcl
    icases Hcl with ⟨-, -, -, -, -, -, -, -, -, %Hurl, -, -, %Hbcc⟩
    imodintro; ipureintro
    rw [Hpre, List.nil_append]
    have hp : L ++ [m] <+: γ.raft.boot.map EntryModel.ofM := by
      rcases Hp with hp | hp
      · refine ⟨[], ?_⟩
        rw [List.append_nil]
        exact (hp.eq_of_length (by simpa using
          (show γ.raft.boot.length = L.length + 1 by
            have hh := hp.length_le
            simp at hh
            omega))).symm
      · exact hp
    obtain ⟨R,hR⟩ := hp
    have hD : L = (γ.raft.boot.take L.length).map EntryModel.ofM := by
      rw [List.map_take, ← hR, List.append_assoc, List.take_left]
    obtain ⟨e,he⟩ : ∃ e, γ.raft.boot[L.length]? = some e :=
      ⟨_, List.getElem?_eq_getElem (by omega)⟩
    have hm : m = EntryModel.ofM e := by
      have hmap : (γ.raft.boot.map EntryModel.ofM)[L.length]? = some (EntryModel.ofM e) := by
        rw [List.getElem?_map, he]; rfl
      rw [← hR, List.append_assoc, List.getElem?_append_right (by omega), Nat.sub_self] at hmap
      exact Option.some.inj hmap
    constructor
    · intro x hx
      rw [hD, srvMemIds_boot_window _ _ _ _ hbo hnd Hurl (fun e he cc hd => Hbcc e he cc hd),
        GMap.elem_of_list_to_set]
      exact (List.take_sublist_take_left (Nat.le_max_right k0 L.length)).subset hx
    · intro x hx
      obtain ⟨cc,hd',-,hid,hv⟩ := srvRule_boot_next _ _ _ e hbo hnd Hurl
        (fun e he cc hd => Hbcc e he cc hd) he
      rw [hm] at hd
      have heq : cm = cc := Option.some.inj (hd.symm.trans hd')
      rw [heq,hD]
      exact ⟨Option.some.inj (hid.symm.trans hx),hv⟩

end EtcdGrove
end Perennial
