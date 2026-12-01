/-
Ported from dsverify-lab examples/hraft/proof/HrVerify/Proof/github_com/hashicorp/raft/Raft__preElectSelf.lean (241f27e).
-/
/-
The proof of `raft.(*Raft).preElectSelf` (and of its `askPeer` closure and goroutines).
-/
module

public import Dsverify.Spec.github_com.hashicorp.raft.Raft__preElectSelf
public import Dsverify.Spec.github_com.hashicorp.raft.Raft__getRPCHeader
public import Dsverify.Spec.github_com.hashicorp.raft.raftState__getCurrentTerm
public import Dsverify.Spec.github_com.hashicorp.raft.raftState__getLastEntry
public import Dsverify.Spec.github_com.hashicorp.raft.raftState__goFunc
public import Perennial.Spec.strings.Contains
public import Dsverify.Proof.github_com.hashicorp.raft.handlers.Elect
public import Dsverify.Proof.github_com.hashicorp.raft.DurHelpers

@[expose] public section

set_option linter.deprecated false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.hashicorp.raft.Assumptions]
variable [hRB : ReceiptBoundLe GF (2 ^ 62)]

open github_com.hashicorp.raft proto gprot

theorem chan_start_ok {V : Type} (cap : w64) :
    match (if cap = W64 0 then ChanState.Idle else ChanState.Buffered ([] : List V)) with
    | .Idle | .Buffered [] => True | _ => False := by
  by_cases h : cap = W64 0
  · rw [if_pos h]; trivial
  · rw [if_neg h]; trivial

set_option maxHeartbeats 1000000 in
theorem github_com.hashicorp.raft.Raft.preElectSelf.wp_proof
    (wp_getCurrentTerm : github_com.hashicorp.raft.raftState.getCurrentTerm.spec (GF := GF) (hG := hG))
    (wp_getLastEntry : github_com.hashicorp.raft.raftState.getLastEntry.spec (GF := GF) (hG := hG))
    (wp_getRPCHeader : github_com.hashicorp.raft.Raft.getRPCHeader.spec (GF := GF) (hG := hG))
    (wp_goFunc : github_com.hashicorp.raft.raftState.goFunc.spec (GF := GF) (hG := hG))
    (wp_Contains : strings.Contains.spec (GF := GF) (hG := hG)) :
    github_com.hashicorp.raft.Raft.preElectSelf.spec (GF := GF) (hG := hG) :=
  fun r γ rc sid s tid b o => by
  wp_start as ⟨#Hr, Hmain, %Hpvd0, Htok⟩
  ihave #Himm := isRaft_imm r γ rc sid $$ Hr
  unfold raftImm
  icases Himm with ⟨-, #Hlid, -⟩
  ihave #Hif := isRaft_ifaces r γ rc sid $$ Hr
  unfold raftIfaces
  icases Hif with ⟨%logsI, %stableI, %snapsI, %x, %fsmI, %rpcCh, %eof, -, -, -, -, -, -, -, -, #Htr, #Ht,
    %htyp, -⟩
  ihave ⟨#HI, #Hvi⟩ := isRaft_proto r γ rc sid $$ Hr
  ihave #Htc := isRaft_termCell r γ rc sid $$ Hr
  ihave #Hdur := isRaft_durInv r γ rc sid $$ Hr
  iunfold mainOwnAtV at Hmain
  iunfold mainOwnAtG at Hmain
  icases Hmain with ⟨%a, %sst, %cfg, %ccfg, %cidx, %li, %lch, %γl, %bs, %cmp, Hsrv, Hpw, HS, %Hvm, Hll, Hst, Hldr,
    Htn, Hvreg, Hap, %Hale, Hprod, Hpnd, Hcomp, %Hcmp, Hcfgs, #Hcfg, #Hccfg, %Hcc, #Hcmt, #Hlch, #Hlchan, Hlown, %Hcap⟩
  -- (#68 H2b, helper hr: P5b) the client opens the pre-election's epoch, from the view of the state and the role
  ihave #Hpo := isRaft_pvOpen r γ rc sid $$ Hr
  iunfold mslotV at Htn
  icases Htn with ⟨Htn, Hpv, -⟩
  iunfold srvV at Hsrv
  icases (ghostVar_split_half rc.dur.sv (1 : Qp).half _).1 $$ Hsrv with ⟨Hsv1, Hsv2⟩
  icases (ghostVar_split_half rc.dur.role (1 : Qp).half stCandidate).1 $$ Hst with ⟨Hst1, Hst2⟩
  iunfold pvOpen at Hpo
  -- (#68 H2b, helper ht: P5-G5, fix (a)) the open lends the client its mirror of the role, from the `state` cell
  -- (its value `Candidate`: the main goroutine's role quarter agrees)
  ihave #Hsc := isRaft_stateCell r γ rc sid $$ Hr
  ihave Hopen : (|={⊤}=> ∃ pe : Nat, srvVq rc s ∗ roleW rc stCandidate ∗
      ghostVar rc.dur.role (1 : Qp).half.half stCandidate ∗
      rc.hk.elect.pvSt sid (some (pe, s.term + 1, s.log.length, lastTerm s.log)) ∗
      rc.hk.elect.pvRd sid pe (s.term + 1) s.log.length (lastTerm s.log)) $$ [Hsv2 Hst1 Hst2 Hpv]
  · iunfold stateCell at Hsc
    imod inv_acc (E := ⊤) (fun _ _ => CoPset.mem_full) $$ Hsc with ⟨Hi, Hclose⟩
    imod later_exists_except0 $$ Hi with ⟨%stc, Hi⟩
    icases Hi with ⟨Hpt, >Hg', Hro, >%hx, Hob⟩
    ihave %hstc := ghostVar_agree _ _ _ _ _ $$ Hst1 Hg'
    subst hstc
    imod Hpo $$ %s %o [Hsv2] [Hst2] Hro Hpv with ⟨%pe, Hsv2, Hst2, Hro, Hpv, #Hpvrd⟩
    · unfold srvVq; iexact Hsv2
    · unfold roleW; iexact Hst2
    imod Hclose $$ [Hpt Hg' Hro Hob] with -
    · inext; iexists stCandidate; iframe; ipureintro; exact hx
    imodintro
    iexists pe; iframe; iframe #
  imod Hopen with ⟨%pe, Hsv2, Hst2, Hst1, Hpv, #Hpvrd⟩
  iunfold srvVq at Hsv2
  iunfold roleW at Hst2
  ihave Hsrv : srvV rc s $$ [Hsv1 Hsv2]
  · unfold srvV; iapply (ghostVar_split_half rc.dur.sv (1 : Qp).half _).2; iframe
  ihave Hst := (ghostVar_split_half rc.dur.role (1 : Qp).half stCandidate).2 $$ [$Hst1 $Hst2]
  ihave %hcv := isRaft_cv r γ rc sid $$ Hr
  icases cfgAtIs_srvsV γ s.log _ cfg hcv Hcc.1 $$ Hcfg with ⟨%ss, #Hss, %Hok0⟩
  obtain ⟨Hok, Hvs⟩ := Hok0
  ihave %Hsllen := ownSlice_len $$ Hss
  have Hssl : ss.length < 2 ^ 32 := Hok.2.1
  icases cfgsServers_acc' r ccfg cfg cidx li (DFrac.own 1) $$ Hcfgs with ⟨Hsv, Hcl⟩
  wp_auto
  simp only [htyp, if_true]
  wp_auto
  have hcap : sint.Z cfg.Servers'.len < 2 ^ 32 := by
    have := Hok.2.1; have := Hsllen; word
  wp_apply (chan.wp_make2 (V := Loc) cfg.Servers'.len) with %ch %γch ⟨#Hch, %Hγcap, Hoch⟩
  · ipureintro; constructor <;> word
  imod (ghost_map_alloc_empty (GF := GF) (K := SID) (V := Unit)) with ⟨%γp, Hauth⟩
  imod start_bag (pvP γ rc.hk sid (s.term + 1) (cfgOfC γ.cv s.log) γp pe) _ ch γch (chan_start_ok _) $$ Hch Hoch
    with #Hbag
  iapply wp_ncfupd _ _ rfl
  iintro Hnc
  ihave H2 := srvOwn_facts_R γ rc sid gd_top s $$ [$HI $Hdur $Hsrv]
  imod H2 $$ Hnc with ⟨Hnc, Hsrv, #Hself, %Hsf⟩
  -- (#68 H2b, helper la) the last entry's term is at most the term (the request's fields below `2^63`, `pvOwn`)
  ihave H3 := srvOwn_lastTerm_R γ rc sid gd_top s $$ [$HI $Hdur $Hsrv]
  imod H3 $$ Hnc with ⟨Hnc, Hsrv, %Hlt3⟩
  iframe Hnc
  imodintro
  wp_apply (wp_getCurrentTerm.1 r γ rc sid s) $$ [$HI $Htc $Hdur $Hsrv] with Hsrv
  wp_apply (wp_getLastEntry r γ rc sid s a) $$ [$Hr $Hll $Hsrv $Hap] with %lli %lt ⟨%Hlilt, Hll, Hsrv, Hap⟩
  · ipureintro; exact Hale.1
  wp_apply (wp_getRPCHeader r γ rc sid) $$ [$Hr] with %hdr #Hhdr
  ipersist r
  ipersist prevoteTrans
  ipersist respCh
  generalize «$r0_ptr» = rqp at *
  irename «$r0» => Hrqfull
  ipersist Hrqfull
  ihave #Hrq := Hrqfull
  iStructNamedPrefix Hrq "rq_"
  ipersist req
  ipersist askPeer
  ihave HI : (∃ (k : Nat) (M : GMap SID Unit), "Hctr" ∷ i_ptr ↦ W64 k ∗
      "server" ∷ (∃ v : Server, server_ptr ↦ v) ∗ "%Hk" ∷ ⌜k ≤ ss.length⌝ ∗
      "Hauth" ∷ ghostMapAuth γp 1 M ∗
      "%HM" ∷ ⌜∀ j, (M.lookup j).isSome ↔ j ∈ srvVoters (ss.take k)⌝ : IProp GF) $$ [i server Hauth]
  · iexists 0, ∅; iframe
    isplitl [server]
    · iexists _; iexact server
    ipureintro
    refine ⟨by omega, ?_⟩
    intro j; simp [srvVoters]
  wp_for HI
  split
  · rename_i Hc
    icases server with ⟨%sv0, server⟩
    have hk : k < ss.length := by simp only [decide_eq_true_eq] at Hc; word
    list_elem ss k as sv
    wp_auto
    rw [ite_eq_left_iff.mpr (by intro h; exfalso; apply h; constructor <;> word)]
    wp_apply (wp_load_slice_index cfg.Servers' (sint.Z (W64 k)) ss DFrac.discard sv (by word))
      $$ [$Hss] with -
    · ipureintro
      have : (sint.Z (W64 (k : Int))).toNat = k := by word
      rw [this]; exact Hsv_lookup
    have hsv_mem := List.mem_of_getElem? Hsv_lookup
    have hsv := Hok.1 sv hsv_mem
    wp_if_destruct
    rotate_left
    · -- not a voter: skipped
      wp_for_post
      iframe
      iexists (k + 1), M
      have hctr : W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) := by word
      rw [hctr]
      iframe
      isplitl [server]
      · iexists _; iframe
      ipureintro
      have hns := srvVoters_take_succ_not ss k sv Hsv_lookup Hif
      exact ⟨by omega, fun j => by rw [hns j]; exact HM j⟩
    have hnotin : (sv.ID' : SID) ∉ srvVoters (ss.take k) := srvVoters_not_take ss k sv Hok.2.2 Hsv_lookup
    have hmemV : (sv.ID' : SID) ∈ cfgOfC γ.cv s.log := by
      rw [Hvs]; exact srvVoters_mem ss k sv Hsv_lookup Hif
    have hvk := srvVoters_take_succ ss k sv Hsv_lookup
    have Hsuf := Hif
    have hlk : M.lookup sv.ID' = none := by
      cases h0 : M.lookup sv.ID' with
      | none => rfl
      | some _ => exact absurd ((HM sv.ID').1 (by rw [h0]; rfl)) hnotin
    imod (ghost_map_insert (GF := GF) (γ := γp) sv.ID' () hlk) $$ Hauth with ⟨Hauth, Htokj⟩
    have HM' : ∀ j, ((M.insert sv.ID' ()).lookup j).isSome ↔ j ∈ srvVoters (ss.take (k + 1)) := by
      intro j
      rw [hvk]
      simp only [GMap.lookup_insert_eq_iff]
      by_cases hj : sv.ID' = j
      · subst hj; simp [Hsuf]
      · rw [if_neg hj, HM j]; constructor
        · intro h; exact Or.inl h
        · rintro (h | h); exact h; exact absurd h.2.symm hj
    wp_if_destruct
    · -- our own pre-vote
      wp_apply (wp_getRPCHeader r γ rc _) $$ [$Hr] with %hdr2 #Hhdr2
      iStructNamed «$v»
      wp_apply (wp_bag_send γch ch «$v_ptr» (pvP γ rc.hk _ (s.term + 1) (cfgOfC γ.cv s.log) γp pe))
        $$ [$Hbag RequestPreVoteResponse Htokj]
      · unfold pvP
        iexists _, _
        iframe
        isplitr
        · ipureintro; exact hmemV
        have := Hsf.2.2.2.2.2.1
        isplitl
        · ileft; ipureintro; simp only; word
        · ileft; ipureintro; simp only; exact ⟨by word, Or.inr trivial⟩
      wp_for_post
      iframe
      iexists (k + 1), _
      have hctr : W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) := by word
      rw [hctr]
      iframe
      isplitl [server]
      · iexists _; iframe
      ipureintro; exact ⟨by omega, HM'⟩
    · -- ask another voter
      have hj : sv.ID' ∈ γ.srvs := hsv.1
      imod isSrv_of_mem γ ⊤ (by solve_ndisj) sv.ID' hj $$ HI with #Hvj
      wp_apply (wp_goFunc r γ rc sid) $$ [$Hr $Htok peer Htokj] with Htok
      · iintro %tid' Htok
        wp_pures
        wp_auto
        iStructNamed «$r0»
        unfold isTransport
        icases Ht with ⟨-, -, -, -, -, -, -, -, -, #HRPV, -⟩
        rw [hsv.2]
        ihave #HRPV0 := HRPV $$ %_ %_ %_ %_ %_ %_ %_ %_ %_ %_ %pe
        wp_apply HRPV0 $$ [] [] [] [] [] [] [] [RequestPreVoteResponse] [Htok] with %err Hrqfull2 Htok Hres
        · iexact Hvj
        · iexact Hrqfull
        · unfold pvReq
          isplitl
          · ipureintro; exact ⟨rfl, rfl, rfl⟩
          iexact Hhdr
        · ipureintro
          have := Hsf.2.2.2.2.2.1; have := Hsf.2.2.2.2.2.2.1; have := Hlilt.1; have := Hlilt.2
          refine ⟨Hpvd0, ?_, ?_, ?_⟩ <;> simp only <;> word
        · -- (#68 H2b, helper ho: P1/P2) the sender's own request, to another server
          ipureintro; refine ⟨rfl, ?_⟩
          exact Hif
        · iexact Hself
        · -- (#68 H2b, helper hr: P5d) the epoch's read, with the request
          have := Hsf.2.2.2.2.2.1
          rw [show uint.nat (W64 (s.term : Int) + W64 1) = s.term + 1 by word, Hlilt.1, Hlilt.2]
          iexact Hpvrd
        · iexact RequestPreVoteResponse
        · iexact Htok
        icases Hres with (⟨%Hnil, %rp, Hrp, Hpv, #Hann⟩ | ⟨Hne, #Hni, %rp, Hrp⟩)
        · subst Hnil
          wp_auto
          wp_apply (wp_bag_send γch ch «$r0_ptr» (pvP γ rc.hk _ (s.term + 1) (cfgOfC γ.cv s.log) γp pe))
            $$ [$Hbag Hrp Hpv Htokj]
          · unfold pvP pvResp
            icases Hpv with ⟨Hpv, -⟩
            iexists _, sv.ID'; iframe
            isplitr
            · ipureintro; exact hmemV
            have hT : uint.nat (W64 (s.term : Int) + W64 1) = s.term + 1 := by
              have := Hsf.2.2.2.2.2.1; word
            rw [← hT]
            isplitl [Hpv]
            · iexact Hpv
            iright; iexists _, _; first | iexact Hann | (rw [hT]; iexact Hann) | (rw [← hT]; iexact Hann)
          iframe
          ipureintro; rfl
        · unfold errNotIn
          icases Hni with ⟨%e, %he, #HE⟩
          subst he
          wp_auto
          wp_apply HE as %m %Hm
          wp_apply wp_Contains
          have hT : uint.nat (W64 (s.term : Int) + W64 1) = s.term + 1 := by
            have := Hsf.2.2.2.2.2.1; word
          -- (#68 H2b) the transport's pre-vote errors never contain `unexpected command`: not a grant
          rw [decide_eq_false Hm]
          (try wp_auto)
          all_goals
            wp_apply (wp_bag_send γch ch «$r0_ptr» (pvP γ rc.hk _ (s.term + 1) (cfgOfC γ.cv s.log) γp pe))
              $$ [$Hbag Hrp Htokj]
            · unfold pvP; iexists _, sv.ID'; iframe
              isplitr
              · ipureintro; exact hmemV
              isplitl
              · ileft; ipureintro; exact hT
              · ileft; ipureintro; simp only; first | exact ⟨hT, trivial⟩ | exact ⟨hT, Or.inl rfl⟩ | simpa using hT
            iframe
            ipureintro; rfl
      wp_for_post
      iframe
      iexists (k + 1), _
      have hctr : W64 (k : Int) + W64 1 = W64 ((k + 1 : Nat) : Int) := by word
      rw [hctr]
      iframe
      isplitl [server]
      · iexists _; iframe
      ipureintro; exact ⟨by omega, HM'⟩
  rename_i Hc
  have hkn : k = ss.length := by simp only [decide_eq_true_eq] at Hc; word
  wp_auto
  ihave Hcfgs := Hcl $$ Hsv
  ihave Htn : mslotV rc.hk sid stCandidate b (some (pe, s.term + 1, s.log.length, lastTerm s.log)) $$ [Htn Hpv]
  · unfold mslotV; iframe; ipureintro; intro h; exact absurd rfl h
  iapply HΦ
  iexists γp, γch, pe
  unfold mainOwnAtV mainOwnAtG
  iframe
  iframe #
  iframe #
  ipureintro; exact ⟨Hvm, Hale, Hcmp, Hcc, Hcap⟩

end proof

end Perennial
