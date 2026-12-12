/- I-R W72. Specialize the existing Changer proofs to the guard supplied by leader_apply. -/
module
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.FounderApply
public import Proof.go_etcd_io.raft.v3.InvApplyConfC
public import Spec.fmt.Errorf
public import Spec.go_etcd_io.raft.v3.confchange.Changer__checkAndCopy
public import Spec.go_etcd_io.raft.v3.confchange.Changer__err
public import Spec.go_etcd_io.raft.v3.confchange.checkAndReturn
public import Spec.go_etcd_io.raft.v3.confchange.incoming
public import Spec.go_etcd_io.raft.v3.confchange.joint
public import Spec.go_etcd_io.raft.v3.confchange.nilAwareDelete
public import Spec.go_etcd_io.raft.v3.confchange.symdiff
public import Spec.go_etcd_io.raft.v3.raftpb.ConfChangeSingle__GetNodeId
public import Spec.go_etcd_io.raft.v3.raftpb.ConfChangeSingle__GetType
@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 6000000
noncomputable section
namespace Perennial.EtcdGrove.Founder
open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

/-- I-R. Each effective change is rejected or adds an existing voter. -/
def oldVoters [GooseExts] (base : GMap w64 tracker.Progress) (l : List ConfChangeSingleM) : Prop :=
  ∀ cc ∈ l, cc.NodeId' = W64 0 ∨ cc.Type' = W32 0 ∧ flagsOf base !! cc.NodeId' = some false

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
open ApiImpl in
/-- I-R. Instantiate oldVoters from the actual effective change, node view
and the flags supplied by ownTrackerC_toCC. -/
theorem leader_guard {γ : RaftNames} {rs : RNState} {cf : CfgM} {s : NState}
    {V : GSet w64} {D : List EntryModel} {v : ConfigView}
    (ht : RNTie γ rs (stOf v.membership) cf s) (hd : rs.mode.isDyn = true)
    (hr : s.role = .leader) (hv : srvCfgOk V D v) {m : ConfChangeM}
    (hm : ccApplyOk V m) (bk : GMap GoString backend.BktData)
    (base : GMap w64 tracker.Progress) (hfl : flagsOf base = trkFlags s.prvals)
    (hgood : CCGood ⟨cf, trkFlags s.prvals⟩) :
    oldVoters base (ccV2Of (.v1 (membership.ccRaftEff bk m))).2 := by
  have hb : flagsOf base = rs.cfg.prs := by
    have hg := ht.gc_eq_nonfol hd (by rw [hr]; decide)
    rw [hv.2.1, stOf_simple] at hg
    have hcfg : CCGood rs.cfg := hg ▸ ccGood_cfgState V
    have hflags : rs.cfg.prs = cfgFlags rs.cfg.cfg.voters rs.cfg.cfg.learners :=
      CCGood.flags (c := rs.cfg.cfg) (f := rs.cfg.prs) hcfg
    rw [hfl, hgood.flags, hflags, ht.cfg hd]
  intro cc hcc
  obtain ⟨hg, he⟩ := (Founder.leader_apply ht hd hr hv hm bk).2 cc hcc
  rcases hg with hz | ⟨ha, hm'⟩
  · exact .inl hz
  by_cases hz : cc.NodeId' = W64 0
  · exact .inl hz
  rw [Founder.add_tracked _ _ hz ha hm', Option.some.injEq] at he
  refine .inr ⟨ha, ?_⟩
  rw [hb, ← congrArg CCState.prs he]
  exact GMap.lookup_insert_eq _ _ _
end

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- I-R. Preserve checkAndCopy's exact physical records at fresh addresses. -/
def exactWork (base : GMap w64 tracker.Progress) (cfgp trk : Loc) (s : CCState) : IProp GF :=
  iprop(ownCfgAt cfgp s.cfg ∗ ∃ prs : GMap w64 Loc, trk ↦$ prs ∗
    ([∗map] _k ↦ pr;pv ∈ prs;base, pr ↦ pv) ∗ ⌜flagsOf base = s.prs⌝)

/-- I-R. Simple returns the exact records whenever it succeeds. -/
def exactResult (base : GMap w64 tracker.Progress) (r : Option CCState)
    (cfg : tracker.Config) (trk : Loc) (err : GoInterface) : IProp GF :=
  match r with
  | none => iprop(⌜err ≠ interface.nil⌝)
  | some s => iprop(⌜err = interface.nil⌝ ∗ ownCfgCC cfg (DFrac.own 1) s.cfg ∗
      ∃ prs : GMap w64 Loc, trk ↦$ prs ∗
      ([∗map] _k ↦ pr;pv ∈ prs;base, pr ↦ pv) ∗ ⌜flagsOf base = s.prs⌝)

/-- I-R. An existing voter's IsLearner bit is already false, so the
Go store to it leaves the entire copied record unchanged. -/
theorem wp_makeVoter
    (wp_confchange_incoming : confchange.incoming.spec (GF := GF) (hG := hG))
    (wp_confchange_nilAwareDelete : confchange.nilAwareDelete.spec (GF := GF) (hG := hG)) :
  ∀ (p cfgp trk : Loc) (chg : confchange.Changer) (base : GMap w64 tracker.Progress)
    (s : CCState) (id : w64) (dq : DFrac),
  flagsOf base !! id = some false →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.confchange ∗ p ↦{dq} chg ∗ exactWork base cfgp trk s }}
    (App (App (App (Val (p @!! go.GoType.PointerType confchange.Changer.ty @!! go!"makeVoter")) (Val #cfgp)) (Val #trk)) (Val #id))
  {{ RET #(); p ↦{dq} chg ∗ exactWork base cfgp trk (makeVoterM id s) }} := by
  intro p cfgp trk chg base s id dq Hmi
  wp_start as ⟨Hp, Hw⟩
  iunfold exactWork at Hw
  iunfold ownCfgAt at Hw
  icases Hw with ⟨⟨%cfg, Hcfgp, Hc⟩, %prs, Htrk, Hprs, %Hflags⟩
  ihave %Hdom0 := BigSepM2.bigSepM2_lookup_iff $$ Hprs
  have Hdom : ∀ k, (prs !! k).isSome ↔ (base !! k).isSome := Hdom0
  wp_auto
  wp_method_call
  wp_call
  wp_auto
  -- `pr := trk[id]`
  wp_apply wp_map_lookup1 $$ Htrk as Htrk
  rcases Hlk : prs !! id with _ | pr
  · have h : (base !! id).isSome := (flagsOf_mem _ _).1 (by rw [GMap.mem_iff, Hmi]; rfl)
    rw [← Hdom, Hlk] at h
    cases h
  · -- a tracked id: marked a non-learner, out of the learner sets, an incoming voter
    simp only [Option.getD_some]
    obtain ⟨pv, Hpv⟩ : ∃ pv, base !! id = some pv :=
      Option.isSome_iff_exists.1 ((Hdom id).1 (by rw [Hlk]; rfl))
    have Hmem : id ∈ s.prs := by
      rw [← Hflags, flagsOf_mem, Hpv]; rfl
    ihave Hnew := ownNewPr_copies (GF := GF) chg base
    icases ownPrs_borrow chg base prs base id pr pv Hlk Hpv $$ [$Hprs $Hnew] with ⟨Hpr, Hback⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hpr with ⟨Hpr, %Hprnn⟩
    wp_if_destruct
    · exact absurd rfl Hprnn
    icases ownCfgCC_elim _ _ _ $$ Hc with ⟨%vin, %vout, %Harr, Hin, Hout, Hl, Hln, %Hal⟩
    icases typedPointsto_not_null_dup _ _ _ $$ Hcfgp with ⟨Hcfgp, %Hcnn⟩
    iStructNamed Hcfgp
    icases Hback $$ %false Hpr with ⟨Hprs, Hnew⟩
    ihave Hl := ownIdsetC_Q _ _ _ $$ Hl
    wp_apply wp_confchange_nilAwareDelete $$ [$Learners $Hl] as %ml ⟨Learners, Hl⟩
    ihave Hln := ownIdsetC_Q _ _ _ $$ Hln
    wp_apply wp_confchange_nilAwareDelete $$ [$LearnersNext $Hln] as %mln ⟨LearnersNext, Hln⟩
    wp_apply wp_confchange_incoming _ vin vout Harr
    wp_apply wp_mapInsert $$ Hin as Hin
    ihave Hcfgp : (cfgp ↦ ({ cfg with Learners' := ml, LearnersNext' := mln } : tracker.Config)) $$
        [Voters AutoLeave Learners LearnersNext]
    · iapply typedPointsto_combine _ _ _ Hcnn
      simp only [TypedPointsto.typedPointstoDef]
      iframe
    ihave Hc : ownCfgCC ({ cfg with Learners' := ml, LearnersNext' := mln } : tracker.Config)
        (DFrac.own 1) (makeVoterM id s).cfg $$ [Hin Hout Hl Hln]
    · iapply ownCfgCC_intro ({ cfg with Learners' := ml, LearnersNext' := mln } : tracker.Config)
        (DFrac.own 1) (makeVoterM id s).cfg vin vout Harr (by simp [makeVoterM, Hmem, Hal])
        $$ [Hin] [Hout] [Hl] [Hln]
      all_goals simp only [makeVoterM, ite_eq_left Hmem]
      · iexact Hin
      · iexact Hout
      · iexact Hl
      · iexact Hln
    iapply HΦ
    iframe Hp
    have hb : pv.IsLearner' = false := Option.some.inj ((flagsOf_lookup _ _ _ Hpv).symm.trans Hmi)
    have hp : <[id := {pv with IsLearner' := false}]> base = base := by
      rw [← hb]; exact GMap.insert_id _ _ _ Hpv
    irevert Hprs
    rw [hp]
    iintro Hprs
    unfold exactWork ownCfgAt
    isplitl [Hcfgp Hc]
    · iexists _; iframe
    iexists prs
    iframe Htrk Hprs
    ipureintro
    simp only [makeVoterM, ite_eq_left Hmem]
    rw [← Hflags, GMap.insert_id _ _ _ Hmi]

/-- I-R. During apply the old voter guard is stable for every list prefix. -/
theorem wp_apply
    (wp_confchange_nilAwareDelete : confchange.nilAwareDelete.spec (GF := GF) (hG := hG))
    (wp_confchange_incoming : confchange.incoming.spec (GF := GF) (hG := hG))
    (wp_ConfChangeSingle_GetNodeId : raftpb.ConfChangeSingle.GetNodeId.spec (GF := GF) (hG := hG))
    (wp_ConfChangeSingle_GetType : raftpb.ConfChangeSingle.GetType.spec (GF := GF) (hG := hG)) :
  ∀ (p cfgp trk : Loc) (chg : confchange.Changer) (base : GMap w64 tracker.Progress)
    (s : CCState) (ccs : GoSlice) (ls : List Loc) (l : List ConfChangeSingleM) (dq dqs : DFrac),
  oldVoters base l →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.confchange ∗ p ↦{dq} chg ∗
      ccs ↦*{dqs} ls ∗ ([∗list] q;c ∈ ls;l, ccsRO q c) ∗ exactWork base cfgp trk s }}
    (App (App (App (Val (p @!! go.GoType.PointerType confchange.Changer.ty @!! go!"apply")) (Val #cfgp)) (Val #trk)) (Val #ccs))
  {{ (err : GoInterface), RET #err; p ↦{dq} chg ∗ ccs ↦*{dqs} ls ∗
      match applyM l s with
      | none => ⌜err ≠ interface.nil⌝
      | some s' => ⌜err = interface.nil⌝ ∗ exactWork base cfgp trk s' }} := by
  intro p cfgp trk chg base s ccs ls l dq dqs Hmi
  wp_start as ⟨Hp, Hccs, #Hcl, Hw⟩
  wp_auto
  wp_method_call
  wp_call
  wp_auto
  ihave %Hclen := ownSlice_len $$ Hccs
  ihave %Hll := BigSepL2.bigSepL2_length $$ Hcl
  -- `for _, cc := range ccs`: after `n` changes, the state is `applyAll (l.take n) s`
  ihave IH : iprop(∃ (n : w64) (x : Loc) (s' : CCState),
      "i" ∷ i_ptr ↦ n ∗
      "cc" ∷ cc_ptr ↦ x ∗
      "Hw" ∷ exactWork base cfgp trk s' ∗
      "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z ccs.len ∧
        applyAll (l.take (sint.nat n)) s = some s'⌝) $$ [i cc Hw]
  · iexists W64 0, _, s
    iframe
    ipureintro; refine ⟨by decide, by word, rfl⟩
  wp_for IH
  wp_if_destruct
  · have Hbnd' : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z ccs.len := ⟨Hn.1, Hif⟩
    simp only [Hbnd', _root_.and_self]
    have Hlt : sint.nat n < l.length := by have := Hclen.1; rw [← Hll]; word
    have Hltq : sint.nat n < ls.length := by rw [Hll]; exact Hlt
    obtain ⟨cc, Hcc⟩ : ∃ cc, l[sint.nat n]? = some cc := ⟨_, List.getElem?_eq_getElem Hlt⟩
    obtain ⟨q, Hq⟩ : ∃ q, ls[sint.nat n]? = some q := ⟨_, List.getElem?_eq_getElem Hltq⟩
    ihave #Hcq := BigSepL2.bigSepL2_lookup (Φ := fun _ q c => ccsRO (GF := GF) q c) Hq Hcc $$ Hcl
    wp_apply wp_load_slice_index ccs (sint.Z n) _ _ q Hn.1 $$ [Hccs] with Hccs
    · iframe Hccs; ipureintro; exact Hq
    have Htake : l.take (sint.nat (n + W64 1)) = l.take (sint.nat n) ++ [cc] := by
      rw [show sint.nat (n + W64 1) = sint.nat n + 1 by word, List.take_add_one, Hcc]; rfl
    have Hstep : applyAll (l.take (sint.nat (n + W64 1))) s = applyOne cc s' := by
      rw [Htake, applyAll_snoc, Hn.2.2]; rfl
    wp_apply wp_ConfChangeSingle_GetNodeId.1 q DFrac.discard cc $$ [Hcq] as -
    · iexact Hcq
    wp_if_destruct
    · -- `NodeId == 0`: skipped
      wp_for_post
      iframe
      iexists n + W64 1, q, s'
      iframe
      ipureintro
      refine ⟨by word, by word, ?_⟩
      rw [Hstep]; simp [applyOne, Hif]
    have H0 := Hif
    obtain ⟨Hadd, Htracked⟩ := (Hmi cc (List.mem_of_getElem? Hcc)).resolve_left H0
    wp_apply wp_ConfChangeSingle_GetType.1 q DFrac.discard cc $$ [Hcq] as -
    · iexact Hcq
    wp_if_destruct
    · -- `AddNode`
      wp_apply wp_ConfChangeSingle_GetNodeId.1 q DFrac.discard cc $$ [Hcq] as -
      · iexact Hcq
      wp_apply Founder.wp_makeVoter wp_confchange_incoming wp_confchange_nilAwareDelete c_ptr cfgp trk chg base s' cc.NodeId' _ Htracked $$ [$c $Hw]
        as ⟨c, Hw⟩
      wp_for_post
      iframe
      iexists n + W64 1, q, _
      iframe
      ipureintro
      refine ⟨by word, by word, ?_⟩
      rw [Hstep]; simp only [applyOne, ite_eq_right H0, ite_eq_left Hif]
    exact absurd Hadd Hif
  · -- the loop is over: `len(incoming(cfg.Voters)) == 0`?
    have Hall : l.take (sint.nat n) = l := by
      apply List.take_of_length_le; have := Hclen.1; word
    rw [Hall] at Hn
    iunfold exactWork at Hw
    iunfold ownCfgAt at Hw
    icases Hw with ⟨⟨%cfg, Hcfgp, Hc⟩, %prs, Htrk, Hprs, %Hflags⟩
    icases ownCfgCC_elim _ _ _ $$ Hc with ⟨%vin, %vout, %Harr, Hin, Hout, Hl, Hln, %Hal⟩
    wp_auto
    wp_apply wp_confchange_incoming _ vin vout Harr
    wp_apply wp_map_len_lt $$ Hin as ⟨Hin, %Hlt⟩
    ihave Hc := ownCfgCC_intro cfg (DFrac.own 1) s'.cfg vin vout Harr Hal $$ Hin Hout Hl Hln
    ihave Hw : exactWork base cfgp trk s' $$ [Hcfgp Hc Htrk Hprs]
    · unfold exactWork ownCfgAt
      isplitl [Hcfgp Hc]
      · iexists cfg; iframe
      iexists prs; iframe; ipureintro; exact Hflags
    wp_if_destruct
    · -- "removed all voters"
      wp_apply errors.wp_New as %e #He
      iapply HΦ
      iframe
      have Hempty : s'.cfg.incoming = ∅ := by
        apply GMap.map_size_empty_inv
        have := congrArg sint.Z Hif
        word
      simp only [applyM, Hn.2.2, Option.bind_some, Hempty, ite_true]
      ipureintro; intro h; cases h
    · iapply HΦ
      iframe
      have Hne : s'.cfg.incoming ≠ ∅ := by
        intro h; rw [h, GMap.map_size_empty] at Hif; exact Hif rfl
      simp only [applyM, Hn.2.2, Option.bind_some, Hne, ite_false]
      iframe

/-- I-R. Thread the exact records from checkAndCopy through apply
and the error checks to the final configuration result. -/
theorem wp_Simple
    (wp_Changer_checkAndCopy : confchange.Changer.checkAndCopy.spec (GF := GF) (hG := hG))
    (wp_confchange_joint : confchange.joint.spec (GF := GF) (hG := hG))
    (wp_Changer_err : confchange.Changer.err.spec (GF := GF) (hG := hG))
    (wp_confchange_nilAwareDelete : confchange.nilAwareDelete.spec (GF := GF) (hG := hG))
    (wp_ConfChangeSingle_GetNodeId : raftpb.ConfChangeSingle.GetNodeId.spec (GF := GF) (hG := hG))
    (wp_ConfChangeSingle_GetType : raftpb.ConfChangeSingle.GetType.spec (GF := GF) (hG := hG))
    (wp_confchange_incoming : confchange.incoming.spec (GF := GF) (hG := hG))
    (wp_confchange_symdiff : confchange.symdiff.spec (GF := GF) (hG := hG))
    (wp_confchange_checkAndReturn : confchange.checkAndReturn.spec (GF := GF) (hG := hG)) :
  ∀ (p : Loc) (chg : confchange.Changer) (c : CfgM) (prs : GMap w64 Loc)
    (pvs : GMap w64 tracker.Progress) (ccs : GoSlice) (ls : List Loc) (l : List ConfChangeSingleM)
    (dq dqs dqc dqm dqp : DFrac),
  oldVoters pvs l →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.confchange ∗ p ↦{dq} chg ∗ ccs ↦*{dqs} ls ∗
      ([∗list] q;c ∈ ls;l, ccsRO q c) ∗ ownTrackerCC chg.Tracker' dqc dqm dqp c prs pvs }}
    (App (Val (p @!! go.GoType.PointerType confchange.Changer.ty @!! go!"Simple")) (Val #ccs))
  {{ (cfg : tracker.Config) (trk : Loc) (err : GoInterface),
      RET (PairV (PairV #cfg #trk) #err);
      p ↦{dq} chg ∗ ccs ↦*{dqs} ls ∗ ownTrackerCC chg.Tracker' dqc dqm dqp c prs pvs ∗
      exactResult pvs (simpleM l { cfg := c, prs := flagsOf pvs }) cfg trk err }} := by
  intro p chg c prs pvs ccs ls l dq dqs dqc dqm dqp Hmi
  wp_start as ⟨Hp, Hccs, #Hcl, Htc⟩
  wp_auto
  wp_method_call
  wp_call
  wp_auto
  -- `cfg, trk, err := c.checkAndCopy()`
  wp_apply wp_Changer_checkAndCopy c_ptr chg c prs pvs _ dqc dqm dqp $$ [$c $Htc]
    as %cfg' %trk %err ⟨c, Htc, Hres⟩
  icases Hres with (⟨%Hninv, %Herr⟩ | ⟨⟨%Hinv, %Herr⟩, Hc', ⟨%prs', Htrk, Hcopies⟩⟩)
  · -- the tracker fails `checkInvariants`
    cases err with
    | nil => exact absurd rfl Herr
    | ok e =>
      wp_auto
      wp_apply wp_Changer_err $$ [$c] as %cfg0 c
      iapply HΦ
      iframe
      simp only [simpleM, ite_eq_left Hninv, exactResult]
      ipureintro; intro h; cases h
  subst Herr
  wp_auto
  have Hs0 : ¬ ¬ CfgInv (clearAutoLeave { cfg := c, prs := flagsOf pvs }) := fun h => h Hinv
  icases ownCfgCC_elim _ _ _ $$ Hc' with ⟨%vin, %vout, %Harr, Hin, Hout, Hl, Hln, %Hal⟩
  icases ownIdsetC_split _ _ _ $$ Hout with ⟨Hout, %Hcout⟩
  wp_apply wp_confchange_joint _ vin vout _ _ Harr $$ [$Hout] as Hout
  wp_if_destruct
  · -- joint: "can't apply simple config change in joint config"
    have Hj : c.outgoing ≠ ∅ := by
      intro h; rw [h, GMap.map_size_empty] at Hif; exact absurd Hif (by decide)
    wp_apply errors.wp_New as %e #He
    wp_apply wp_Changer_err $$ [$c] as %cfg0 c
    iapply HΦ
    iframe
    simp only [simpleM, ite_eq_right Hs0, ite_eq_left Hj, exactResult]
    ipureintro; intro h; cases h
  have Hj : ¬ c.outgoing ≠ ∅ := fun h => Hif (by
    rcases Nat.eq_zero_or_pos (GMap.size c.outgoing) with h0 | h0
    · exact absurd (GMap.map_size_empty_inv _ h0) h
    · exact h0)
  -- `c.apply(&cfg, trk, ccs...)` on the copies
  ihave Hout := ownIdsetC_join _ _ _ Hcout $$ Hout
  ihave Hc' : ownCfgCC cfg' (DFrac.own 1) (clearAutoLeave { cfg := c, prs := flagsOf pvs }).cfg
    $$ [Hin Hout Hl Hln]
  · iapply ownCfgCC_intro cfg' (DFrac.own 1) (clearAutoLeave { cfg := c, prs := flagsOf pvs }).cfg
      vin vout Harr (by simpa using Hal) $$ [Hin] [Hout] [Hl] [Hln]
    all_goals simp only [clearAutoLeave.proj_cfg]
    · iexact Hin
    · iexact Hout
    · iexact Hl
    · iexact Hln
  ihave Hw : exactWork pvs cfg_ptr trk (clearAutoLeave { cfg := c, prs := flagsOf pvs })
      $$ [cfg Hc' Htrk Hcopies]
  · unfold exactWork ownCfgAt
    isplitl [cfg Hc']
    · iexists cfg'; iframe
    iexists prs'; iframe; ipureintro; rfl
  wp_apply Founder.wp_apply wp_confchange_nilAwareDelete wp_confchange_incoming
      wp_ConfChangeSingle_GetNodeId wp_ConfChangeSingle_GetType c_ptr cfg_ptr trk chg pvs _ ccs ls l _ _ Hmi $$ [$c $Hccs $Hcl $Hw]
    as %err2 ⟨c, Hccs, Hres⟩
  rcases Happ : applyM l (clearAutoLeave { cfg := c, prs := flagsOf pvs }) with _ | s1
  · -- `apply` fails
    icases Hres with %Herr2
    cases err2 with
    | nil => exact absurd rfl Herr2
    | ok e =>
      wp_auto
      wp_apply wp_Changer_err $$ [$c] as %cfg0 c
      iapply HΦ
      iframe
      simp only [simpleM, ite_eq_right Hs0, ite_eq_right Hj, Happ, exactResult]
      ipureintro; intro h; cases h
  icases Hres with ⟨%Herr2, Hw⟩
  subst Herr2
  wp_auto
  -- `symdiff(incoming(c.Tracker.Voters), incoming(cfg.Voters))`
  unfold ownTrackerCC
  icases Htc with ⟨Htcc, Hpm, Hprs⟩
  icases ownCfgCC_elim _ _ _ $$ Htcc with ⟨%vin0, %vout0, %Harr0, Hin0, Hout0, Hl0, Hln0, %Hal0⟩
  iunfold exactWork at Hw
  iunfold ownCfgAt at Hw
  icases Hw with ⟨⟨%cfg1, Hcfgp, Hc1⟩, %prs1, Htrk, Hprs1, %Hflags1⟩
  icases ownCfgCC_elim _ _ _ $$ Hc1 with ⟨%vin1, %vout1, %Harr1, Hin1, Hout1, Hl1, Hln1, %Hal1⟩
  wp_apply wp_confchange_incoming _ vin0 vout0 Harr0
  wp_apply wp_confchange_incoming _ vin1 vout1 Harr1
  wp_apply wp_confchange_symdiff $$ [$Hin0 $Hin1] as ⟨Hin0, Hin1⟩
  ihave Htcc := ownCfgCC_intro _ dqc c vin0 vout0 Harr0 Hal0 $$ Hin0 Hout0 Hl0 Hln0
  ihave Hc1 := ownCfgCC_intro cfg1 (DFrac.own 1) s1.cfg vin1 vout1 Harr1 Hal1 $$ Hin1 Hout1 Hl1 Hln1
  wp_if_destruct
  · -- "more than one voter changed without entering joint config"
    wp_apply errors.wp_New as %e #He
    iapply HΦ
    iframe
    have Hbig : SymdiffTooBig c.incoming s1.cfg.incoming := by
      unfold SymdiffTooBig; simpa using Hif
    simp only [simpleM, ite_eq_right Hs0, ite_eq_right Hj, Happ, ite_eq_left Hbig, exactResult]
    ipureintro; intro h; cases h
  have Hbig : ¬ SymdiffTooBig c.incoming s1.cfg.incoming := by
    unfold SymdiffTooBig; simpa using Hif
  -- `checkAndReturn(cfg, trk)`
  wp_apply wp_confchange_checkAndReturn _ _ _ _ _ _ _ _ $$ [$Hc1 $Htrk $Hprs1]
    as %cfg2 %trk2 %err3 ⟨Hc1, Htrk, Hprs1, %Hres3⟩
  iapply HΦ
  iframe
  simp only [simpleM, ite_eq_right Hs0, ite_eq_right Hj, Happ, ite_eq_right Hbig, checkedM]
  rw [Hflags1] at Hres3
  rcases Hres3 with ⟨Hinv3, Herr3, rfl, rfl⟩ | ⟨Hinv3, Herr3⟩
  · simp only [ite_eq_left Hinv3, exactResult]
    iframe
    isplitr
    · ipureintro; exact Herr3
    ipureintro; exact Hflags1
  · simp only [ite_eq_right Hinv3, exactResult]
    ipureintro; exact Herr3

/-- I-R. Move each original ring once to the corresponding copied record. The
result is indexed by the very same abstract peer map, including Next and pause. -/
theorem transfer_exact (s' : CCState) (Hgood : CCGood s') (Hinv : CfgInv s')
    (pvs : GMap w64 tracker.Progress) (peers : GMap w64 Progress) (cfgv : tracker.Config)
    (trk : Loc) (err : GoInterface) (Hsz : (GMap.size s'.cfg.ids : Int) ≤ 2 ^ 62)
    (Hold : flagsOf pvs = trkFlags peers) :
    exactResult (GF := GF) pvs (some s') cfgv trk err ∗
      ([∗map] k ↦ pv ∈ pvs, progRAt peers k pv) ⊢
      |==> ∃ (prs : GMap w64 Loc), ownConfigC s'.cfg cfgv trk prs peers := by
  simp only [exactResult]
  iintro ⟨⟨-, Hc, %prs, Htrk, Hprs, %Hflags⟩, HR⟩
  ihave %Hdom0 := BigSepM2.bigSepM2_lookup_iff $$ Hprs
  have Hdom : ∀ k, (prs !! k).isSome ↔ (pvs !! k).isSome := Hdom0
  obtain ⟨Hgd, Hgf, -, -⟩ := Hgood
  have Hlf : ∀ k pv, pvs !! k = some pv → pv.IsLearner' = decide (k ∈ s'.cfg.learners) := by
    intro k pv h
    have h' := flagsOf_lookup pvs k pv h
    rw [Hflags] at h'
    exact Hgf k _ h'
  have Hpdom : domSet prs = s'.cfg.ids := by
    apply GMap.set_eq; intro k
    rw [GMap.elem_of_dom', GMap.mem_iff, Hdom k, ← flagsOf_mem, Hflags]
    exact Hgd k
  ihave HQ2 := (BigSepM2.bigSepM2_sepM (Φ1 := fun (_ : w64) (_ : Loc) => (emp : IProp GF))
    (Φ2 := fun k pv => progRAt (GF := GF) peers k pv) (m1 := prs) (m2 := pvs) Hdom0).2 $$ [HR]
  · isplitr
    · iapply (BigSepM.bigSepM_emp (m := prs)).2
      iempintro
    · iexact HR
  ihave H := BigSepM2.bigSepM2_sep_eqv.2 $$ [$Hprs $HQ2]
  ihave H : ([∗map] k ↦ pr;pv ∈ prs;pvs, ((∃ p, ownProgress pr p ∗
      ⌜peers !! k = some p ∧
        p.learner = decide (k ∈ s'.cfg.learners)⌝) ∗ emp :
        IProp GF)) $$ [H]
  · iapply (BigSepM2.bigSepM2_mono (fun {k pr pv} _ hpv => ?_)) $$ H
    iintro ⟨Hp, -, HQ⟩
    iunfold progRAt at HQ
    icases HQ with ⟨%p, %Hm, Hinfl, %Habs⟩
    isplitl
    · iexists p
      isplitl
      · iapply ownProgress_intro _ _ p $$ Hp Hinfl
        ipureintro; exact Habs
      · ipureintro
        exact ⟨Hm, ((progressAbs_Some _ _ _).1 Habs).1.symm.trans (Hlf k pv hpv)⟩
    · iempintro
  icases (BigSepM2.bigSepM2_sepM (Φ1 := fun k pr => iprop(∃ p, ownProgress (GF := GF) pr p ∗
      ⌜peers !! k = some p ∧
        p.learner = decide (k ∈ s'.cfg.learners)⌝))
    (Φ2 := fun (_ : w64) (_ : tracker.Progress) => (emp : IProp GF)) (m1 := prs) (m2 := pvs)
    Hdom0).1 $$ H with ⟨H, -⟩
  icases bigSepM_exist_sepM2 prs _ $$ H with ⟨%ps, H⟩
  ihave %Hdom2 := BigSepM2.bigSepM2_lookup_iff $$ H
  icases BigSepM2.bigSepM2_sep_eqv.1 $$ H with ⟨Hprogs, Hmk⟩
  ihave %Hmk := BigSepM2.bigSepM2_pure_intro $$ Hmk
  have Hdom2' : ∀ k, (prs !! k).isSome ↔ (ps !! k).isSome := Hdom2
  have Hflc : LearnerFlagsC s'.cfg ps := by
    intro k p hp
    obtain ⟨pr, hpr⟩ := Option.isSome_iff_exists.1 ((Hdom2' k).2 (by rw [hp]; rfl))
    exact (Hmk k pr p hpr hp).2
  have Htf : trkFlags ps = s'.prs := by
    apply GMap.map_eq; intro k
    rw [trkFlags_lookup]
    cases hp : ps !! k with
    | none =>
      have h1 : (prs !! k).isSome = false := by
        cases h : prs !! k with
        | none => rfl
        | some _ => have := (Hdom2' k).1 (by rw [h]; rfl); rw [hp] at this; cases this
      have h2 : k ∉ s'.prs := by
        rw [← Hflags, flagsOf_mem, ← Hdom k, h1]; simp
      rw [GMap.mem_iff] at h2
      cases h3 : s'.prs !! k with
      | none => rfl
      | some _ => rw [h3] at h2; exact absurd rfl h2
    | some p =>
      simp only [Option.map_some]
      obtain ⟨pr, hpr⟩ := Option.isSome_iff_exists.1 ((Hdom2' k).2 (by rw [hp]; rfl))
      obtain ⟨pv, hpv⟩ := Option.isSome_iff_exists.1 ((Hdom k).1 (by rw [hpr]; rfl))
      have h' := flagsOf_lookup pvs k pv hpv
      rw [Hflags] at h'
      rw [h', Hflc k p hp, ← Hlf k pv hpv]
  have he : ps = peers := by
    apply GMap.map_eq
    intro k
    cases hp : ps !! k with
    | some p =>
      obtain ⟨pr, hpr⟩ := Option.isSome_iff_exists.1 ((Hdom2' k).2 (by rw [hp]; rfl))
      exact (Hmk k pr p hpr hp).1.symm
    | none =>
      have hf : trkFlags ps = trkFlags peers := Htf.trans (Hflags.symm.trans Hold)
      have hk := congrArg (fun f : GMap w64 Bool => f !! k) hf
      simp only [trkFlags_lookup, hp, Option.map_none] at hk
      cases h : peers !! k with
      | none => rfl
      | some q => rw [h] at hk; cases hk
  subst ps
  imod ownMap_persist $$ Htrk with #Htrk
  imodintro
  iexists prs
  · unfold ownConfigC
    simp only [named]
    iframe Hc Htrk Hprogs
    ipureintro
    refine ⟨?_, Hpdom, Hflc, ?_⟩
    · rw [Htf]; exact Hinv
    · rw [← GMap.size_dom, Hpdom]; exact Hsz

end proof
end Perennial.EtcdGrove.Founder
