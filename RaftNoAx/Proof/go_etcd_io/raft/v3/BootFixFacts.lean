-- The copy for the part `RaftNoAx/` of `Proof/go_etcd_io/raft/v3/BootFixFacts.lean` (etc/copy-part.py; rerun it, do not edit).
/- keepfix (c) law 3 (2026-11-27; 2026-12-10 for the approved texts, coordinator-E #84 7582078361,
approved 7582099257): raft's boot law, proved: `raftBootFix_law : raftBootFix.law` (running form) and
`raftBootFixC_law : raftBootFixC.law` (crash form), over the ghost lemmas of
`Protocol/BootFix.lean`. -/
module
public import RaftNoAx.Proof.go_etcd_io.raft.v3.InvNodeRule
import RaftNoAx.Proof.go_etcd_io.raft.v3.Protocol.BootFix
public import RaftNoAx.Spec.go_etcd_io.raft.v3.RaftBootFix
import RaftNoAx.Proof.go_etcd_io.raft.v3.Protocol.Enter
import RaftNoAx.Proof.go_etcd_io.raft.v3.InvNodeChan
import all RaftNoAx.Proof.go_etcd_io.raft.v3.InvNodeRule
import all RaftNoAx.Proof.go_etcd_io.raft.v3.InvNode
import RaftNoAx.Proof.go_etcd_io.raft.v3.InvApi
import RaftNoAx.Proof.go_etcd_io.raft.v3.InvApiDec

@[expose] public section
noncomputable section
namespace Perennial
namespace EtcdGrove
open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3

variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- (L1) **What the boot law's premises give**: the log `F` raft committed through `c ≥ ci` at
the saved raft term `rt` (`committedAtTerm`), its records, certificate and committed prefix, the
term budget at `rt` (N1), and, from the committed log `l` with `l[ci-1] = e`: `F`'s entry at `ci`
is `e`'s term, which is at most `rt` (`commitIn_termLe`; `rt ≠ 0` covers the bootstrap log's
term `1`). -/
private theorem bootCommit_facts (γ : Cluster) (N : Namespace) (Em : CoPset) (hEm : ↑N ⊆ Em)
    (l : List LogEntry) (ci : Nat) (e : LogEntry) (rt c : w64) :
    0 < ci → l[ci - 1]? = some e → ci ≤ uint.nat c → rt ≠ W64 0 →
    isCluster (GF := GF) γ N ∗ isCommittedLogLb γ l ∗ committedAtTerm γ N rt c ⊢ |={Em}=>
      ∃ F : List EntryM,
        ⌜PlogWf base0 F ∧ plogTermAt base0 F (W64 (ci : Int)) = some e.term ∧
          uint.Z e.term ≤ uint.Z rt ∧ uint.Z c ≤ plogLastIndexZ base0 F⌝ ∗
        logRecs (ApiImpl.Cluster.raft γ) base0 F ∗ commitIn (ApiImpl.Cluster.raft γ) F c rt ∗
        isCommitted (ApiImpl.Cluster.raft γ) (F.take (uint.Z c).toNat) ∗
        termLB (ApiImpl.Cluster.bud γ) rt := by
  intro Hci0 Hle Hcic Hrt
  iintro ⟨#Hcluster, #Hlb, #Hcat⟩
  iunfold isCluster at Hcluster
  iunfold ApiImpl.isClusterU at Hcluster
  icases Hcluster with ⟨-, #Hcinv, -⟩
  iunfold committedAtTerm at Hcat
  iunfold ApiImpl.committedAtTerm at Hcat
  icases Hcat with ⟨#Hw, #Htlb, -⟩
  iunfold commitWit at Hw
  icases Hw with ⟨%F, %Hwf, #Hr, #Hc, #Hknown⟩
  iunfold isCommittedLogLb at Hlb
  imod ApiImpl.api_committed_cert γ N Em hEm l $$ Hcinv Hlb with (%Hl | ⟨%P, %HP, #HPc, -⟩)
  · subst Hl; simp at Hle
  obtain ⟨Hpre, -⟩ := HP
  icases commitIn_has _ F c rt $$ Hc with %Hhas
  have Hcr := (word.unsigned_range c)
  have HFlen : uint.Z c ≤ plogLastIndexZ base0 F := by
    obtain ⟨x, Hx⟩ := Option.isSome_iff_exists.mp Hhas
    exact (plogTermAt_some_range _ _ _ _ Hx).2
  have HFl : uint.nat c ≤ F.length := by
    unfold plogLastIndexZ at HFlen; rw [base0_index] at HFlen; word
  icases isCommitted_agree _ P (F.take (uint.Z c).toNat) $$ HPc Hknown with %Hpp
  icases commitIn_termLe _ F c rt Hwf (by intro h; apply Hrt; word) $$ Hr Hc with %Hterm
  imodintro
  -- the entry at `ci`
  have Hlt : ci - 1 < l.length := (List.getElem?_eq_some_iff.mp Hle).1
  obtain ⟨r, hr⟩ := Hpre
  have HlP : l.length ≤ P.length := by
    have := congrArg List.length hr; simp [strip] at this; omega
  have HPe : (strip P)[ci - 1]? = some e := by rw [← hr, List.getElem?_append_left Hlt]; exact Hle
  have HtakeL : (F.take (uint.Z c).toNat).length = uint.nat c := by
    rw [List.length_take]; word
  have HPF : P[ci - 1]? = (F.take (uint.Z c).toNat)[ci - 1]? := by
    rcases Hpp with H | H
    · obtain ⟨s, hs⟩ := H
      rw [← hs, List.getElem?_append_left (by omega)]
    · obtain ⟨s, hs⟩ := H
      rw [← hs, List.getElem?_append_left (by rw [HtakeL]; omega)]
  have HFe : ∃ x : EntryM, F[ci - 1]? = some x ∧ x.Term' = e.term := by
    have HPe' : ∃ x, P[ci - 1]? = some x ∧ LogEntry.ofEntryM x = e := by
      simp only [strip, List.getElem?_map, Option.map_eq_some_iff] at HPe; exact HPe
    obtain ⟨x, hx, hxe⟩ := HPe'
    rw [HPF, List.getElem?_take] at hx
    split at hx
    · exact ⟨x, hx, by rw [← hxe]; rfl⟩
    · cases hx
  obtain ⟨x, hx, hxe⟩ := HFe
  have Hci64 : uint.Z (W64 (ci : Int)) = ci := by word
  have HtAt : plogTermAt base0 F (W64 (ci : Int)) = some e.term := by
    unfold plogTermAt; rw [base0_index, Hci64]
    simp only [show ¬ ((ci : Int) < 0) by omega, show ¬ ((ci : Int) = 0) by omega, ↓reduceIte]
    rw [show ((ci : Int) - 0 - 1).toNat = ci - 1 by omega, hx]
    simp [hxe]
  iexists F
  iframe Hr Hc Hknown Htlb
  ipureintro
  refine ⟨Hwf, HtAt, ?_, HFlen⟩
  exact Hterm _ _ (by rw [Hci64]; word) HtAt

/-- (4(b) run 16, P15-1, coordinator-E #84 7604227597/7604276452) **A committed entry's term is at most a
certificate's raft term**: the entry `e` of the committed log `l` at `ci ≤ c`, with raft having committed
through `c` at a non-zero term `rt` (`committedAtTerm`), has `e.term ≤ rt` (`bootCommit_facts`'s pure part). -/
theorem committedAtTerm_entry_termLe (γ : Cluster) (N : Namespace) (Em : CoPset) (hEm : ↑N ⊆ Em)
    (l : List LogEntry) (ci : Nat) (e : LogEntry) (rt c : w64) :
    0 < ci → l[ci - 1]? = some e → ci ≤ uint.nat c → rt ≠ W64 0 →
    isCluster (GF := GF) γ N ∗ isCommittedLogLb γ l ∗ committedAtTerm γ N rt c ⊢ |={Em}=>
      ⌜uint.Z e.term ≤ uint.Z rt⌝ := by
  intro Hci0 Hle Hcic Hrt
  iintro H
  imod bootCommit_facts γ N Em hEm l ci e rt c Hci0 Hle Hcic Hrt $$ H with ⟨%F, %HF, -, -, -, -⟩
  imodintro; ipureintro; exact HF.2.2.1

section law

/-- The durable invariants' facts the boot law reads (L7's opening). -/
private theorem durPers_bootPure (γ : RaftNames) (id : w64) (S : RaftState) (E : DurMaps) :
    durPers (GF := GF) γ id S E ⊢ ∃ (kd : Option w64) (fp : List EntryM),
      ⌜VoteHistOkD E.voted S ∧ (∀ T, (E.camps !! T).isSome → uint.Z T ≤ uint.Z S.term) ∧
        FullOk S.base fp ∧ PlogWf S.base S.ents⌝ ∗
      klOkD γ id S kd ∗ ([∗map] k ↦ _u ∈ E.acks, hist γ (fp ++ S.ents) k.1 k.2 (bndD S kd)) := by
  iintro #Hd
  iunfold durPers at Hd
  icases Hd with ⟨%kd, %fp, %Hp, -, -, -, -, #Hhs, #Hkl, -, -, -, -, -, -, -⟩
  obtain ⟨Hvh, -, Hcp, -, Hfull, Hwf, -, -, -⟩ := Hp
  iexists kd, fp
  iframe Hhs Hkl
  ipureintro; exact ⟨Hvh, Hcp, Hfull, Hwf⟩

/-- **The boot law's core**, over a vacancy `R` whose campaign-key close (`Hclose`) the running form
takes from `raft_vacant_close` and the crash form from `raft_slot_close`. The raised term is `rt`
(the certified log's entry at `ci` has a term at most `rt`, `commitIn_termLe`), within the budget by
`committedAtTerm`'s bound (`termLB rt`). Case (A): the commit raised (`durPers_commitRaise`), after the
term raise (`bootDur_raise`) if any. Case (B): the log replaced by the committed prefix
(`bootB_hists`), with the term raised (`durPers_snapRaise`) or kept with the vote
(`durPers_snapKeep`, `bootKeep_noAck`, `bootKeep_campLink`). -/
private theorem bootFix_core (γ : Cluster) (N : Namespace) (id : w64) (S : RaftState)
    (l : List LogEntry) (ci : Nat) (e : LogEntry) (rt c : w64) (E : CoPset) (R : IProp GF)
    (Hclose : ∀ (Ed : DurMaps) (T : w64), Ed.camps !! T = none →
      ⊢ R -∗ durShares (ApiImpl.Cluster.raft γ) id (1 : Qp).half Ed ={E}=∗
        R ∗ durShares (ApiImpl.Cluster.raft γ) id (1 : Qp).half (Ed.add (.close T)) ∗
        isCampNone (ApiImpl.Cluster.raft γ) id T) :
    ↑N ⊆ E → 0 < ci → ci < 2 ^ 64 → l[ci - 1]? = some e → uint.Z S.base.index' < ci →
    (plogTermAt S.base S.ents (W64 ci) ≠ some e.term → uint.nat S.commit < ci) →
    ci ≤ uint.nat c → rt ≠ W64 0 →
    ⊢ isCluster (GF := GF) γ N -∗ R -∗ isCommittedLogLb γ l -∗ committedAtTerm γ N rt c -∗
      raftState γ id S ={E}=∗ R ∗ raftState γ id (raftBootFix S ci e.term rt) := by
  intro hN hci hci64 hl hbi hB hcc hrt
  iintro #Hcl HR #Hlb #Hcat Hrs
  imod (entails_wand (bootCommit_facts γ N E hN l ci e rt c hci hl hcc hrt)) $$ [] with
    ⟨%F, %HF, #HrF, #HcF, #HkF, #Htlb⟩
  · iframe Hcl Hlb Hcat
  obtain ⟨HwF, HtF, Hle, HFlen⟩ := HF
  ihave #Hcl2 := Hcl
  iunfold isCluster at Hcl2
  iunfold ApiImpl.isClusterU at Hcl2
  icases Hcl2 with ⟨-, #Hci, -⟩
  iunfold ApiImpl.clusterInv at Hci
  icases Hci with ⟨%HNs, -, -⟩
  have HrN : ↑(raftN (ApiImpl.Cluster.raft γ)) ⊆ E := by
    unfold raftN; rw [HNs]; exact ApiImpl.raftN_sub N hN
  have HsE : (↑(slotN (ApiImpl.Cluster.raft γ) id) : CoPset) ⊆ E :=
    fun p hp => HrN p (slotN_raftN _ id p hp)
  have HlgE : (↑(raftLogN (ApiImpl.Cluster.raft γ)) : CoPset) ⊆ E := raftLogN_of HrN
  iunfold raftState at Hrs
  iunfold ApiImpl.raftStateU at Hrs
  icases Hrs with ⟨Hdur, #HtlbS, #Hbud⟩
  iunfold ownDurGhost at Hdur
  icases Hdur with ⟨%Ed, Hsh, #Hdp, #Hslot⟩
  icases (entails_wand (durPers_bootPure _ id S Ed)) $$ Hdp with ⟨%kd, %fp, %Hp, #Hkl, #Hhs⟩
  obtain ⟨Hvh, Hcp, Hfull, Hwf⟩ := Hp
  have Hci64 : uint.Z (W64 (ci : Int)) = ci := by word
  have hcc' : (ci : Int) ≤ uint.Z c := by have := uint_nat_eq c; omega
  have Hfresh : ∀ T, uint.Z S.term < uint.Z T → Ed.camps !! T = none := fun T hT => by
    cases h : Ed.camps !! T with
    | none => rfl
    | some y => exfalso; have := Hcp T (by rw [h]; rfl); omega
  icases commitIn_termLe _ F c rt HwF (by intro h; apply hrt; word) $$ HrF HcF with %HtermF
  have HtF' : plogTermAt base0 F (W64 (ci : Int)) = some e.term := HtF
  have HcL : uint.Z c ≤ (F.length : Int) := by
    unfold plogLastIndexZ at HFlen; rw [base0_index] at HFlen; omega
  -- the raised term is `rt`
  simp only [raftBootFix, if_pos Hle]
  by_cases HA : plogTermAt S.base S.ents (W64 (ci : Int)) = some e.term
  · -- branch A: the log holds the committed entry at `ci`
    simp only [if_pos HA]
    have HsomeA : (plogTermAt S.base S.ents (W64 (ci : Int))).isSome := by rw [HA]; rfl
    have HagA : plogTermAt base0 F (W64 (ci : Int)) = plogTermAt S.base S.ents (W64 (ci : Int)) := by
      rw [HtF', HA]
    -- the raise, if any: the state `S1` with its maps `E1`, the new term's bound
    ihave Hraise : |={E}=> ∃ E1 : DurMaps,
        durShares (ApiImpl.Cluster.raft γ) id (1 : Qp).half E1 ∗ R ∗
        durPers (ApiImpl.Cluster.raft γ) id
          { S with term := if uint.Z S.term < uint.Z rt then rt else S.term,
                   vote := if uint.Z S.term < uint.Z rt then W64 0 else S.vote } E1 ∗
        termLB (ApiImpl.Cluster.bud γ) (if uint.Z S.term < uint.Z rt then rt else S.term) ∗
        ⌜uint.Z rt ≤ uint.Z (if uint.Z S.term < uint.Z rt then rt else S.term)⌝ $$ [Hsh HR]
    · by_cases HR' : uint.Z S.term < uint.Z rt
      · simp only [if_pos HR']
        imod Hclose Ed rt (Hfresh rt HR') $$ HR Hsh with ⟨HR, Hsh, -⟩
        ihave #Hd1 := bootDur_raise _ id S Ed rt HR' $$ Hdp
        imodintro
        iexists Ed.add (.close rt)
        iframe Hsh HR Hd1 Htlb
        ipureintro; exact Int.le_refl _
      · simp only [if_neg HR']
        imodintro
        iexists Ed
        iframe Hsh HR HtlbS
        isplitr; · iExactEq Hdp; rfl
        ipureintro; omega
    imod Hraise with ⟨%E1, Hsh, HR, #Hd1, #Htlb1, %HS1⟩
    imodintro
    iframe HR
    iunfold raftState
    iunfold ApiImpl.raftStateU
    iframe Hbud
    simp only [] at HS1 ⊢
    isplitl [Hsh]
    · iunfold ownDurGhost
      iexists E1
      iframe Hsh Hslot
      by_cases Hc : uint.nat S.commit < ci
      · simp only [if_pos Hc]
        ihave #Hd2 := (entails_wand (durPers_commitRaise _ id
          { S with term := if uint.Z S.term < uint.Z rt then rt else S.term,
                   vote := if uint.Z S.term < uint.Z rt then W64 0 else S.vote } E1 F (W64 (ci : Int)) c rt
          (by (try simp only); rw [Hci64]; have := uint_nat_eq S.commit; omega) HsomeA HwF
          (by rw [Hci64]; omega) HS1 HagA)) $$ [Hd1 HrF HcF HkF]
        · iframe Hd1 HrF HcF HkF
        iExactEq Hd2; rfl
      · simp only [if_neg Hc]
        iExactEq Hd1; rfl
    iexact Htlb1
  · -- branch B: the log replaced by the committed prefix
    simp only [if_neg HA]
    have hSc : uint.Z S.commit < (ci : Int) := by have := hB HA; have := uint_nat_eq S.commit; omega
    have Hci0 : 0 < uint.Z (W64 (ci : Int)) := by rw [Hci64]; omega
    imod durShares_frags E _ id Ed HsE $$ Hsh Hslot with ⟨Hsh, #Hfr⟩
    by_cases HR' : uint.Z S.term < uint.Z rt
    · simp only [if_pos HR']
      imod bootB_hists E _ id S Ed kd fp F (W64 (ci : Int)) c rt rt (W64 0) e.term Hfull HwF Hci0
          (by rw [Hci64]; omega) HtF' HA (by omega) (Int.le_refl _)
          (fun _ t0 h => by have := Hvh.1 t0 h; omega)
          (fun h => by exfalso; rw [h] at HR'; omega) (by rw [Hci64]; omega)
          $$ HrF HcF Hkl Hhs Hsh with ⟨Hsh, %kd', #Hkl', #Hhs'⟩
      imod Hclose Ed rt (Hfresh rt HR') $$ HR Hsh with ⟨HR, Hsh, -⟩
      ihave #Hd' := (entails_wand (durPers_snapRaise _ id S Ed F (W64 (ci : Int)) c rt rt e.term kd'
        HR' (Int.le_refl _) (by rw [Hci64]; omega) Hci0 HwF HtF' HtermF)) $$ []
      · iframe Hdp HrF HcF HkF Hkl' Hhs'
      imodintro
      iframe HR
      iunfold raftState
      iunfold ApiImpl.raftStateU
      isplitl [Hsh]
      · iunfold ownDurGhost
        iexists Ed.add (.close rt)
        iframe Hsh Hslot
        iExactEq Hd'; rfl
      iframe Htlb Hbud
    · simp only [if_neg HR']
      have HrT : uint.Z rt ≤ uint.Z S.term := by omega
      imod bootKeep_noAck E _ id S Ed F (W64 (ci : Int)) c rt e.term HlgE HrT HwF
          (by rw [Hci64]; omega) HcL HtF' HA (by rw [Hci64]; omega) (by rw [Hci64]; omega)
          $$ Hdp HrF HcF with %Hna
      imod bootB_hists E _ id S Ed kd fp F (W64 (ci : Int)) c rt S.term S.vote e.term Hfull HwF Hci0
          (by rw [Hci64]; omega) HtF' HA (Int.le_refl _) HrT
          (fun hv t0 h => by
            have h1 := Hvh.1 t0 h
            have h2 := Hvh.2
            rw [if_pos hv] at h2
            rcases Int.lt_or_eq_of_le h1 with h3 | h3
            · exact h3
            · exfalso
              have h4 : t0 = S.term := uint_Z_inj.mp h3
              rw [h4, h2] at h; cases h)
          (fun _ => rfl) (by rw [Hci64]; omega)
          $$ HrF HcF Hkl Hhs Hsh with ⟨Hsh, %kd', #Hkl', #Hhs'⟩
      ihave #Hlk := bootKeep_campLink _ id S Ed F (W64 (ci : Int)) c rt e.term HrT HwF Hci0
        (by rw [Hci64]; omega) HtF' HA (by rw [Hci64]; omega) $$ Hdp Hfr HrF HcF
      ihave #Hd' := (entails_wand (durPers_snapKeep _ id S Ed F (W64 (ci : Int)) c rt e.term kd'
        HrT (by rw [Hci64]; omega) Hci0 HwF HtF' HtermF Hna)) $$ []
      · iframe Hdp HrF HcF HkF Hkl' Hhs' Hlk
      imodintro
      iframe HR
      iunfold raftState
      iunfold ApiImpl.raftStateU
      isplitl [Hsh]
      · iunfold ownDurGhost
        iexists Ed
        iframe Hsh Hslot
        iExactEq Hd'; rfl
      iframe HtlbS Hbud

/-- (keepfix (c) law 3) **Raft's boot law, crash form, proved**: the core over the unarmed vacancy,
whose key close is `raft_slot_close` (no generation running: no `notCrashed`). -/
theorem raftBootFixC_law : raftBootFixC.law (GF := GF) := by
  intro γ N id S l ci e rt c E hN hci hci64 hl hbi hB hcc hrt
  iintro #Hcl Hvac #Hlb #Hcat Hrs
  ihave #Hcl2 := Hcl
  iunfold isCluster at Hcl2
  iunfold ApiImpl.isClusterU at Hcl2
  icases Hcl2 with ⟨-, #Hci, -⟩
  iunfold ApiImpl.clusterInv at Hci
  icases Hci with ⟨%HNs, -, -⟩
  have HrN : ↑(raftN (ApiImpl.Cluster.raft γ)) ⊆ E := by
    unfold raftN; rw [HNs]; exact ApiImpl.raftN_sub N hN
  iapply bootFix_core γ N id S l ci e rt c E (nodeVacant γ id)
      (fun Ed T hT => by
        iintro Hvac Hsh
        iunfold nodeVacant at Hvac
        iunfold ApiImpl.nodeVacantU at Hvac
        imod raft_slot_close E _ id Ed T HrN hT $$ Hvac Hsh with ⟨Hvac, Hsh, #Hcn⟩
        imodintro
        iframe Hsh Hcn
        iunfold nodeVacant; iunfold ApiImpl.nodeVacantU; iexact Hvac)
      hN hci hci64 hl hbi hB hcc hrt $$ Hcl Hvac Hlb Hcat Hrs

section running
variable [CrashGS GF]

/-- (keepfix (c) law 3) **Raft's boot law, running form, proved**: the core over the armed vacancy
with the generation running, whose key close is `raft_vacant_close`. -/
theorem raftBootFix_law : raftBootFix.law (GF := GF) := by
  intro γ N id x S l ci e rt c E hN hci hci64 hl hbi hB hcc hrt
  iintro Hnc #Hcl Hvac #Hlb #Hcat Hrs
  ihave #Hcl2 := Hcl
  iunfold isCluster at Hcl2
  iunfold ApiImpl.isClusterU at Hcl2
  icases Hcl2 with ⟨-, #Hci, -⟩
  iunfold ApiImpl.clusterInv at Hci
  icases Hci with ⟨%HNs, -, -⟩
  have HrN : ↑(raftN (ApiImpl.Cluster.raft γ)) ⊆ E := by
    unfold raftN; rw [HNs]; exact ApiImpl.raftN_sub N hN
  imod bootFix_core γ N id S l ci e rt c E iprop(notCrashed ∗ nodeVacantA γ id x)
      (fun Ed T hT => by
        iintro ⟨Hnc, Hvac⟩ Hsh
        iunfold nodeVacantA at Hvac
        iunfold ApiImpl.nodeVacantAU at Hvac
        imod raft_vacant_close E _ id x Ed T HrN hT $$ Hnc Hvac Hsh with ⟨Hnc, Hvac, Hsh, #Hcn⟩
        imodintro
        iframe Hnc Hsh Hcn
        iunfold nodeVacantA; iunfold ApiImpl.nodeVacantAU; iexact Hvac)
      hN hci hci64 hl hbi hB hcc hrt $$ Hcl [Hnc Hvac] Hlb Hcat Hrs with ⟨⟨Hnc, Hvac⟩, Hrs⟩
  · iframe Hnc Hvac
  imodintro
  iframe Hnc Hvac Hrs

end running

end law

/-! ## The boot law's log, before the move (C12, I-CU; walcu, 2026-12-11)

The catch-up writes the boot-fixed state to the WAL before raft's durable state moves (law 3 runs after `Sync`),
so its read (E8: committed up to its commit) is taken of the state raft still holds. -/

/-- A durable state's full log, committed through its commit (`raftState_logViewE`'s view, of `durPers` alone). -/
private theorem durPers_commitView (γ : Cluster) (N : Namespace) (Em : CoPset) (hEm : ↑N ⊆ Em)
    (id : w64) (S : RaftState) (E : DurMaps) :
    isCluster (GF := GF) γ N ∗ durPers (ApiImpl.Cluster.raft γ) id S E ⊢ |={Em}=>
      ∃ fp : List EntryM, ⌜FullOk S.base fp ∧ uint.nat S.commit ≤ (fp ++ S.ents).length⌝ ∗
        isCommittedLogLb γ (strip ((fp ++ S.ents).take (uint.nat S.commit))) := by
  iintro ⟨#Hcluster, #Hpers⟩
  iunfold isCluster at Hcluster
  iunfold ApiImpl.isClusterU at Hcluster
  icases Hcluster with ⟨-, #Hci, -⟩
  iunfold durPers at Hpers
  icases Hpers with ⟨%kd, %fp, %hf, -, -, -, -, -, -, -, -, #Hcommit, -⟩
  obtain ⟨-, -, -, -, hfull, -, -, -, hmax⟩ := hf
  have hc : (uint.Z S.commit).toNat = uint.nat S.commit := by word
  isimp only [hc] at Hcommit
  imod ApiImpl.api_committed_lb γ N Em hEm
      ((fp ++ S.ents).take (uint.nat S.commit)) $$ Hci Hcommit with ⟨Hlb, -⟩
  imodintro
  iexists fp
  iunfold isCommittedLogLb
  iframe Hlb
  ipureintro
  refine ⟨hfull, ?_⟩
  have hlen := hfull.1
  unfold plogLastIndexZ at hmax
  simp only [List.length_append]
  have := uint_nat_eq S.commit
  omega

/-- (C12, I-CU) **Raft's durable log through the backend's consistent index is committed**, when it holds the
committed entry `e` at `ci` (the boot law's case (A), `raftBootFix`'s first arm), before any move: log matching,
through the commit raise `durPers_commitRaise` of the (possibly term-raised, `bootDur_raise`) durable state,
which only reads. Its log is the boot-fixed state's (`raftBootFix` keeps `base` and `ents` in case (A)). -/
theorem raftState_bootFixLog (γ : Cluster) (N : Namespace) (Em : CoPset) (hEm : ↑N ⊆ Em) (id : w64)
    (S : RaftState) (l : List LogEntry) (ci : Nat) (e : LogEntry) (rt c : w64) :
    0 < ci → ci < 2 ^ 64 → l[ci - 1]? = some e → ci ≤ uint.nat c → rt ≠ W64 0 →
    plogTermAt S.base S.ents (W64 ci) = some e.term →
    isCluster (GF := GF) γ N ∗ isCommittedLogLb γ l ∗ committedAtTerm γ N rt c ∗ raftState γ id S ⊢ |={Em}=>
      raftState γ id S ∗ ∃ fp : List EntryM, ⌜FullOk S.base fp ∧ ci ≤ (fp ++ S.ents).length⌝ ∗
        isCommittedLogLb γ (strip ((fp ++ S.ents).take ci)) := by
  intro hci hci64 hl hcc hrt HA
  iintro ⟨#Hcl, #Hlb, #Hcat, Hrs⟩
  have Hci64 : uint.Z (W64 (ci : Int)) = ci := by word
  iunfold raftState at Hrs
  iunfold ApiImpl.raftStateU at Hrs
  icases Hrs with ⟨Hdur, #HtlbS, #Hbud⟩
  iunfold ownDurGhost at Hdur
  icases Hdur with ⟨%Ed, Hsh, #Hdp, #Hslot⟩
  ihave Hview : |={Em}=> ∃ fp : List EntryM, ⌜FullOk S.base fp ∧ ci ≤ (fp ++ S.ents).length⌝ ∗
      isCommittedLogLb γ (strip ((fp ++ S.ents).take ci)) $$ []
  · by_cases Hc : ci ≤ uint.nat S.commit
    · imod durPers_commitView γ N Em hEm id S Ed $$ [] with ⟨%fp, %Hfp, #HlbS⟩
      · iframe Hcl Hdp
      have Hp : (fp ++ S.ents).take ci <+: (fp ++ S.ents).take (uint.nat S.commit) := by
        rw [show (fp ++ S.ents).take ci = ((fp ++ S.ents).take (uint.nat S.commit)).take ci by
          rw [List.take_take]; congr 1; omega]
        exact List.take_prefix _ _
      ihave #Hlb' := isCommittedLogLb_mono γ (strip ((fp ++ S.ents).take ci)) _
        (by unfold strip; exact Hp.map _) $$ HlbS
      imodintro
      iexists fp
      iframe Hlb'
      ipureintro; exact ⟨Hfp.1, by omega⟩
    · imod (entails_wand (bootCommit_facts γ N Em hEm l ci e rt c hci hl hcc hrt)) $$ [] with
        ⟨%F, %HF, #HrF, #HcF, #HkF, -⟩
      · iframe Hcl Hlb Hcat
      obtain ⟨HwF, HtF, -, -⟩ := HF
      have HsomeA : (plogTermAt S.base S.ents (W64 (ci : Int))).isSome := by rw [HA]; rfl
      have HagA : plogTermAt base0 F (W64 (ci : Int)) = plogTermAt S.base S.ents (W64 (ci : Int)) := by
        rw [HtF, HA]
      have HSc : uint.Z S.commit ≤ uint.Z (W64 (ci : Int)) := by
        rw [Hci64]; have := uint_nat_eq S.commit; omega
      have Hcc' : uint.Z (W64 (ci : Int)) ≤ uint.Z c := by rw [Hci64]; have := uint_nat_eq c; omega
      ihave #Hd2 : (∃ S1 : RaftState, ⌜S1.base = S.base ∧ S1.ents = S.ents ∧ S1.commit = W64 (ci : Int)⌝ ∗
          durPers (ApiImpl.Cluster.raft γ) id S1 Ed) ∨
          (∃ S1 : RaftState, ⌜S1.base = S.base ∧ S1.ents = S.ents ∧ S1.commit = W64 (ci : Int)⌝ ∗
          durPers (ApiImpl.Cluster.raft γ) id S1 (Ed.add (.close rt))) $$ []
      · by_cases HR' : uint.Z S.term < uint.Z rt
        · ihave #Hd1 := bootDur_raise _ id S Ed rt HR' $$ Hdp
          ihave #Hd2 := (entails_wand (durPers_commitRaise _ id { S with term := rt, vote := W64 0 }
            (Ed.add (.close rt)) F (W64 (ci : Int)) c rt HSc HsomeA HwF Hcc' (Int.le_refl _) HagA)) $$ []
          · iframe Hd1 HrF HcF HkF
          iright
          iexists { S with term := rt, vote := W64 0, commit := W64 (ci : Int) }
          iframe Hd2
          ipureintro; exact ⟨rfl, rfl, rfl⟩
        · ihave #Hd2 := (entails_wand (durPers_commitRaise _ id S Ed F (W64 (ci : Int)) c rt HSc HsomeA
            HwF Hcc' (by omega) HagA)) $$ []
          · iframe Hdp HrF HcF HkF
          ileft
          iexists { S with commit := W64 (ci : Int) }
          iframe Hd2
          ipureintro; exact ⟨rfl, rfl, rfl⟩
      ihave Hfin : ∀ (S1 : RaftState) (E1 : DurMaps),
          ⌜S1.base = S.base ∧ S1.ents = S.ents ∧ S1.commit = W64 (ci : Int)⌝ -∗
          durPers (ApiImpl.Cluster.raft γ) id S1 E1 -∗ |={Em}=> ∃ fp : List EntryM,
            ⌜FullOk S.base fp ∧ ci ≤ (fp ++ S.ents).length⌝ ∗
            isCommittedLogLb γ (strip ((fp ++ S.ents).take ci)) $$ []
      · iintro %S1 %E1 %HS1 #Hd
        obtain ⟨Hb, He, Hcm⟩ := HS1
        imod durPers_commitView γ N Em hEm id S1 E1 $$ [] with ⟨%fp, %Hfp, #HlbS⟩
        · iframe Hcl Hd
        have Hn : uint.nat S1.commit = ci := by rw [Hcm]; word
        rw [Hb, He, Hn] at Hfp
        rw [He, Hn]
        imodintro
        iexists fp
        iframe HlbS
        ipureintro; exact Hfp
      icases Hd2 with (⟨%S1, %HS1, #Hd⟩ | ⟨%S1, %HS1, #Hd⟩)
      · iapply Hfin $$ %S1 %Ed %HS1 Hd
      · iapply Hfin $$ %S1 %(Ed.add (.close rt)) %HS1 Hd
  imod Hview with ⟨%fp, %Hfp, #Hv⟩
  imodintro
  isplitl [Hsh]
  · iunfold raftState
    iunfold ApiImpl.raftStateU
    iframe HtlbS Hbud
    iunfold ownDurGhost
    iexists Ed
    iframe Hsh Hdp Hslot
  iexists fp
  iframe Hv
  ipureintro; exact Hfp


/-- (C12, I-CU) **Raft's commit is below the backend's consistent index when its log does not hold the committed
entry there** (the boot law's case (B) premise, `raftBootFixC.law`): raft's durable log is committed through its
commit (`durPers_commitView`), so if the commit reached `ci`, its entry at `ci` would be the committed log `l`'s
(log matching, `isCommittedLogLb_agree`). What the catch-up's arm B (`bootstrap.go:826-846`) needs of the state
the keep holds; it only reads. -/
theorem raftState_bootFixCommit (γ : Cluster) (N : Namespace) (Em : CoPset) (hEm : ↑N ⊆ Em) (id : w64)
    (S : RaftState) (l : List LogEntry) (ci : Nat) (e : LogEntry) :
    0 < ci → ci < 2 ^ 64 → l[ci - 1]? = some e → uint.Z S.base.index' < ci →
    isCluster (GF := GF) γ N ∗ isCommittedLogLb γ l ∗ raftState γ id S ⊢ |={Em}=>
      raftState γ id S ∗ ⌜plogTermAt S.base S.ents (W64 ci) ≠ some e.term → uint.nat S.commit < ci⌝ := by
  intro hci hci64 hl hb
  iintro ⟨#Hcl, #Hlb, Hrs⟩
  iunfold raftState at Hrs
  iunfold ApiImpl.raftStateU at Hrs
  icases Hrs with ⟨Hdur, #HtlbS, #Hbud⟩
  iunfold ownDurGhost at Hdur
  icases Hdur with ⟨%Ed, Hsh, #Hdp, #Hslot⟩
  ihave Hfact : |={Em}=> ⌜plogTermAt S.base S.ents (W64 ci) ≠ some e.term → uint.nat S.commit < ci⌝ $$ []
  · by_cases Hc : ci ≤ uint.nat S.commit
    · imod durPers_commitView γ N Em hEm id S Ed $$ [] with ⟨%fp, %Hfp, #HlbS⟩
      · iframe Hcl Hdp
      icases isCommittedLogLb_agree γ _ _ $$ [HlbS Hlb] with %Hag
      · isplitl
        · iexact HlbS
        · iexact Hlb
      imodintro
      ipureintro
      intro Hne
      exfalso
      apply Hne
      obtain ⟨Hfull, Hlen⟩ := Hfp
      have Hlt : ci - 1 < ((fp ++ S.ents).take (uint.nat S.commit)).length := by
        rw [List.length_take]; omega
      have HL : (strip ((fp ++ S.ents).take (uint.nat S.commit)))[ci - 1]? = some e := by
        rcases Hag with ⟨t, ht⟩ | ⟨t, ht⟩
        · have hlt' : ci - 1 < (strip ((fp ++ S.ents).take (uint.nat S.commit))).length := by
            unfold strip; rw [List.length_map]; exact Hlt
          rw [← hl, ← ht, List.getElem?_append_left hlt']
        · have hlt' : ci - 1 < l.length := (List.getElem?_eq_some_iff.mp hl).1
          rw [← ht, List.getElem?_append_left hlt', hl]
      have Hlt2 : ci - 1 < (fp ++ S.ents).length := by omega
      have HF : (fp ++ S.ents)[ci - 1]? = some ((fp ++ S.ents)[ci - 1]'Hlt2) :=
        List.getElem?_eq_getElem Hlt2
      have Hterm : ((fp ++ S.ents)[ci - 1]'Hlt2).Term' = e.term := by
        unfold strip at HL
        rw [List.getElem?_map, List.getElem?_take_of_lt (by omega), HF] at HL
        simp only [Option.map_some, Option.some.injEq] at HL
        rw [← HL]; rfl
      have Hci64 : uint.Z (W64 (ci : Int)) = ci := by word
      have Hj : uint.Z S.base.index' ≤ uint.Z (W64 (ci : Int)) := by rw [Hci64]; omega
      rw [← full_term_at S.base fp S.ents (W64 (ci : Int)) Hfull Hj]
      unfold plogTermAt
      rw [base0_index, Hci64]
      simp only [show ¬ ((ci : Int) < 0) by omega, show ¬ ((ci : Int) = 0) by omega, ↓reduceIte]
      have : ((ci : Int) - 0 - 1).toNat = ci - 1 := by omega
      rw [this, HF]
      simp only [Option.map_eq_map, Option.map_some, Hterm]
    · imodintro
      ipureintro
      intro _
      omega
  imod Hfact with %Hfact
  imodintro
  isplitl [Hsh]
  · iunfold raftState
    iunfold ApiImpl.raftStateU
    iframe HtlbS Hbud
    iunfold ownDurGhost
    iexists Ed
    iframe Hsh Hdp Hslot
  ipureintro; exact Hfact

end EtcdGrove
end Perennial
