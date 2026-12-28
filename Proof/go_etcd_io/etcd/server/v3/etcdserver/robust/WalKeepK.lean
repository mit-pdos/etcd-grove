/- Lean-first (no Rocq counterpart).

**C10: the WAL keep's crash law at raft's live representation** (design §4; ruling (B) of 2026-12-11, ledger
"skeleton `walKeep_crash.spec`/`dataStoreR_crash.spec`/`member_crash` -- I-S is the data side's invariant").

`walKeep_crashK` proves the skeleton's `walKeep_crash.spec` (`skel/MemberCrash.lean`) at `WK := rnDurInvK` with the
slot handed (`walHandedK`), from raft's crash law with the slot's facts (`rnDurK_crashW.law`, C11):
- `w := walAbsOfHist h.md Hs n`, the WAL's abstract state recomputed from the body's history `Hs` and synced bound
  `n`; `w'` the crashed prefix's (`walAbsOfHist_crash`, `walOf_crash`);
- I-W: the slot's `walReadsCommitted` gives each read a committed log; the logs are comparable (raft's
  `isCommittedLogLb_agree`), so one bound `C` covers every read (`walReads_bound`; `walOk_of_readCmt`);
- I-S's WAL half: each read's snapshot record certified by the WAL's hook `νk.sd` (`walReads_sd`, the slot's
  `walSnapDur`), the skeleton's `SD` (`SDK`); the data store's crash law turns them into `dbOK`;
- `RestW` and `Proto` are the instance's: `hRest` is the WAL's own crash at the history (the at-rest representation
  of the crashed prefix), `hProto` raft's crashed state at the crashed prefix's read-back. The real instance
  (`walBornC`, `raftProtoX`) is stated over the facade's rows once `d4-m1-facade` has adapted to the new
  `walKeep_crash.spec`.

The stop's take (`rnTakenK`) is refuted by the stop's claim the crash handler holds (`memberCrash.rnTakenK_stop`).

Defs tier: lemmas over hypotheses, no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.MemberCrash
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Maps
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.MemberCrash
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWalCrashSteps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.WalReads
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalCommitBridge

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProofMode go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.etcd_dist.Skel (skelK skelP walOf rsOf walOf_crash skelK_αw walOf_made)

section pure
variable [GooseExts]

/-- A read committed in `l` (`ReadCmt`) is `walOk` in K1's terms at every committed log `C` extending `l`. -/
theorem walOk_of_readCmt {σ : StorContents} {l C : List LogEntry} (h : ReadCmt σ l) (hp : l <+: C) :
    Skel.Model.walOk skelP C (rsOf σ) := by
  obtain ⟨h1, h2, h3⟩ := h
  have hlen := hp.length_le
  refine ⟨?_, by simpa only [rsOf] using h1, .inr (by simp [rsOf]), fun k hk hkc => ?_⟩
  · show σ.commit ≤ @List.length LogEntry C
    omega
  simp only [rsOf] at hk hkc ⊢
  rw [if_pos hk]
  refine (h3 k hk hkc).trans ?_
  obtain ⟨t, rfl⟩ := hp
  exact (List.getElem?_append_left (by omega)).symm

/-- (C9) The converse of `walOk_of_readCmt`: a read `walOk` at `C` in K1's terms is committed in `C`. -/
theorem readCmt_of_walOk {σ : StorContents} {C : List LogEntry} (h : Skel.Model.walOk skelP C (rsOf σ)) :
    ReadCmt σ C := by
  obtain ⟨h1, h2, -, h4⟩ := h
  refine ⟨h2, h1, fun i hi hic => ?_⟩
  have := h4 i hi hic
  simp only [rsOf] at this
  rw [if_pos hi] at this
  exact this

/-- (C9) The fresh read-back is committed in any log. -/
theorem readCmt_walFresh (l : List LogEntry) : ReadCmt EtcdGrove.walFresh l := by
  refine ⟨Nat.le_refl _, ?_, fun i hi hic => ?_⟩ <;>
    simp [EtcdGrove.walFresh, StorContents.b, StorContents.commit] at * <;> omega

/-- The fresh read-back is `walOk` at any committed log. -/
theorem walOk_walFresh (C : List LogEntry) : Skel.Model.walOk skelP C (rsOf EtcdGrove.walFresh) := by
  refine ⟨?_, ?_, .inl ?_, fun k hk hkc => ?_⟩ <;>
    simp_all [rsOf, EtcdGrove.walFresh, StorContents.b, StorContents.commit]

end pure

section crash
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **The skeleton's record certificate at raft's WAL** (`walKeep_crash.spec`'s `SD`, ruling (B)): record `0` (no
snapshot), or a record whose index the snapshot hook `sd` (the WAL's `νk.sd`) certifies (the dist's `srvSnapSd`: its `.snap.db`
saved or the backend durable through it). -/
def SDK (sd : w64 → IProp GF) (j : Nat) : IProp GF :=
  iprop(⌜j = 0⌝ ∨ ∃ x : w64, ⌜uint.nat x = j⌝ ∗ □ sd x)

instance SDK_persistent (sd : w64 → IProp GF) (j : Nat) : Persistent (SDK (GF := GF) sd j) := by
  unfold SDK; infer_instance

/-- **One committed bound for every read** (I-W): the reads' committed logs are comparable, so the longest covers
them all. -/
theorem walReads_bound (cl : Cluster) (sd : w64 → IProp GF) (Hs : WalHist) :
    walReadsCommitted (GF := GF) cl sd 0 Hs ⊢ ∃ C : List LogEntry, isCommittedLogLb cl C ∗
      ⌜∀ τ ∈ walReadsOf Hs, Skel.Model.walOk skelP C (rsOf τ)⌝ := by
  iintro #H
  have key : ∀ i : Nat, ⊢ walReadsCommitted (GF := GF) cl sd 0 Hs -∗ ∃ C : List LogEntry, isCommittedLogLb cl C ∗
      ⌜∀ i' τ, i' < i → (walReadsOf Hs)[i']? = some τ → Skel.Model.walOk skelP C (rsOf τ)⌝ := by
    intro i
    induction i with
    | zero =>
      iintro -
      iexists []
      isplitl
      · iapply isCommittedLogLb_nil
      · ipureintro; intro i' τ hi; omega
    | succ i ih =>
      iintro #H
      ihave HC := ih $$ H
      icases HC with ⟨%C, #HC, %hC⟩
      cases hr : (walReadsOf Hs)[i]? with
      | none =>
        iexists C; iframe HC; ipureintro
        intro i' τ hi' he
        rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with hlt | rfl
        · exact hC i' τ hlt he
        · rw [hr] at he; cases he
      | some τ =>
        obtain ⟨k, hk1, hk2, hkτ⟩ := walReadsOf_getElem?_some hr
        cases hrd : walRead (Hs.take k) with
        | none =>
          rw [hrd] at hkτ
          simp only [Option.getD_none] at hkτ
          iexists C; iframe HC; ipureintro
          intro i' τ' hi' he
          rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with hlt | rfl
          · exact hC i' τ' hlt he
          · rw [hr] at he; cases he; subst hkτ; exact walOk_walFresh C
        | some σ =>
          rw [hrd] at hkτ
          simp only [Option.getD_some] at hkτ
          iunfold walReadsCommitted at H
          icases H with ⟨-, #H⟩
          ihave Hσ := H $$ %k %σ []
          · ipureintro; exact ⟨Nat.zero_le _, hk2, hrd⟩
          iunfold walReadOk at Hσ
          icases Hσ with ⟨⟨%l, #Hl, %hl0⟩, -⟩
          ihave %hcmp := isCommittedLogLb_agree cl C l $$ [HC Hl]
          · iframe HC Hl
          have hnew : ∀ C', l <+: C' → C <+: C' → ∀ i' τ', i' < i + 1 → (walReadsOf Hs)[i']? = some τ' →
              Skel.Model.walOk skelP C' (rsOf τ') := by
            intro C' hl hc i' τ' hi' he
            rcases Nat.lt_succ_iff_lt_or_eq.1 hi' with hlt | rfl
            · exact Skel.Model.walOk_prefix hc (hC i' τ' hlt he)
            · rw [hr] at he; cases he; subst hkτ; exact walOk_of_readCmt hl0 hl
          rcases hcmp with hCl | hlC
          · iexists l; iframe Hl; ipureintro
            exact hnew l (List.prefix_refl _) hCl
          · iexists C; iframe HC; ipureintro
            exact hnew C hlC (List.prefix_refl _)
  ihave HC := key (walReadsOf Hs).length $$ H
  icases HC with ⟨%C, #HC, %hC⟩
  iexists C; iframe HC; ipureintro
  intro τ hτ
  obtain ⟨i, hi, he⟩ := List.getElem_of_mem hτ
  exact hC i τ hi (by rw [List.getElem?_eq_getElem hi, he])

/-- **Every read's snapshot record is certified** (I-S's WAL half): the slot's `walSnapDur` of each read, at its
base (`walRead_snapBase`: the base is the snapshot's index, or `0` without one). -/
theorem walReads_sd (cl : Cluster) (νk : WalNamesK GF) (Hs : WalHist) :
    walReadsCommitted (GF := GF) cl νk.sd 0 Hs ⊢
      □ ∀ j, ⌜j ∈ (walReadsOf Hs).map StorContents.b⌝ → SDK νk.sd j := by
  iintro #H
  imodintro
  iintro %j %hj
  obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hj
  obtain ⟨k, -, hk2, hkτ⟩ := walReadsOf_mem hτ
  cases hrd : walRead (Hs.take k) with
  | none =>
    rw [hrd] at hkτ
    simp only [Option.getD_none] at hkτ
    subst hkτ
    iunfold SDK; ileft; ipureintro; rfl
  | some σ =>
    rw [hrd] at hkτ
    simp only [Option.getD_some] at hkτ
    subst hkτ
    iunfold walReadsCommitted at H
    icases H with ⟨-, #H⟩
    ihave Hσ := H $$ %k %σ []
    · ipureintro; exact ⟨Nat.zero_le _, hk2, hrd⟩
    iunfold walReadOk at Hσ
    icases Hσ with ⟨-, Hd⟩
    iunfold walSnapDur at Hd
    iunfold SDK
    rcases walRead_snapBase hrd with ⟨hn, hb⟩ | ⟨m, hm, hb⟩
    · ileft; ipureintro; simp [StorContents.b, hb]
    · icases Hd with (%hn | ⟨%m', %hm', #Hd⟩)
      · rw [hm] at hn; cases hn
      · rw [hm] at hm'
        simp only [Option.some.injEq, SnapshotM.mk.injEq, true_and] at hm'
        subst hm'
        iright; iexists m.Index'; iframe Hd; ipureintro; simp [StorContents.b, hb]

/-- (C9) **An image's WAL slice gives the slot's reads' facts at a restart** (gap 2: every prefix, no certificate
base): K1's `WOk C (walOf w) A` at the history `Open` read back (`w = walAbsOfHist md Hs n`), the committed bound `C`,
the records' certificates (`SDK sd`, the data store's open gives them) and record `0`'s (`□ sd 0`: `SDK`'s `0` arm
says nothing of a snapshot record at index `0`; the dist's `srvSnapSd γd γf 0` holds by its backend floor). -/
theorem walReadsCommitted_of_WOk (cl : Cluster) (sd : w64 → IProp GF) (md : WalMeta) (Hs : WalHist) (n : Nat)
    (C : List LogEntry) (A : List Nat)
    (hW : Skel.Model.WOk (P := skelP) C (walOf (walAbsOfHist md Hs n)) A) :
    ⊢ isCommittedLogLb (GF := GF) cl C -∗ (□ ∀ j, ⌜j ∈ A⌝ → SDK sd j) -∗ □ sd (W64 0) -∗
      walReadsCommitted cl sd 0 Hs := by
  iintro #HC #HA #H0
  iunfold walReadsCommitted
  isplitr
  · ipureintro; exact Nat.zero_le _
  imodintro
  iintro %j %σ %hj
  obtain ⟨-, hjl, hr⟩ := hj
  iunfold walReadOk
  rcases walRead_take_mem hr with rfl | hσm
  · isplitl
    · iexists C; iframe HC; ipureintro; exact readCmt_walFresh C
    · iunfold walSnapDur; ileft; ipureintro; rfl
  · have hmem : rsOf σ ∈ Skel.Model.hist (walOf (walAbsOfHist md Hs n)) := by
      simp only [walAbsOfHist, walOf_made, Skel.Model.hist]
      exact List.mem_map_of_mem hσm
    obtain ⟨hok, hrecs⟩ := hW.2 _ hmem
    have hb : σ.b ∈ A := hrecs σ.b (by simp [rsOf])
    ihave #Hsd := HA $$ %σ.b %hb
    isplitl
    · iexists C; iframe HC; ipureintro; exact readCmt_of_walOk hok
    · iunfold walSnapDur
      rcases walRead_snapBase hr with ⟨hn, -⟩ | ⟨m, hm, hbm⟩
      · ileft; ipureintro; exact hn
      · iright; iexists m
        isplitr
        · ipureintro; exact hm
        have hbi : σ.b = uint.nat m.Index' := by simp [StorContents.b, hbm]
        iunfold SDK at Hsd
        icases Hsd with (%h0 | ⟨%x, %hx, #Hx⟩)
        · have : m.Index' = W64 0 := by word
          rw [this]; iexact H0
        · have : x = m.Index' := by word
          rw [← this]; iexact Hx

/-- **`walKeep_crashK` with the boot floor** (I-W; W02 `hBF`, `walKeep_crashKBF.law`): the same law, the callback
`hRest` also given the history's boot floor (`walBootOrAnchor`, `rnDurBodyK`'s, through `rnDurK_crashWF.law`). -/
theorem walKeep_crashK_floor (γn : SrvRaft) (id : w64) (νk : WalNamesK GF) (h : WalH GF)
    (RestW Proto : WalAbs → IProp GF) (WS CW CD : IProp GF) (WLb : Nat → IProp GF)
    (hWLb : ∀ j, WLb j ⊢ rnCommitLb νk.γc j)
    (hRest : letI := srvStor (GF := GF) γn;
      ⊢ WS -∗ CW -∗ crashed ={⊤}=∗ CD ∗ ∀ (Hs : WalHist) (n : Nat),
        ⌜n = 0 → snapLone Hs⌝ -∗
        -- (W02 the mark) a blank synced prefix: a lone snapshot record at most (`snapLone_of_blank`)
        ⌜Robust.walNz (Hs.take n) = [] → snapLone Hs⌝ -∗ ⌜walBootOrAnchor γn.cl.bootLen Hs n⌝ -∗
        -- (I-W; WI-2 (c), ruling 1 of #92 7673056834) the history facts raft's owner has at the crash
        -- (`rnDurK_crashW.law`'s): the certificates from the base, and the frozen commit bound with its facts
        walHistCertsK γn.cl (γn.snapLoc id) νk.sd Hs n -∗
        (∃ c : Nat, rnCommitFrozen νk.γc c ∗ ⌜CommitBndK Hs n c ∧ walCommitMono Hs ∧ n ≤ Hs.length ∧
          ∀ k, n ≤ k → k ≤ Hs.length → ∃ σ, walRead (Hs.take k) = some σ⌝) -∗
        walHistH h Hs true -∗ (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc n)
        ={(⊤ \ ↑rnDurKN) \ ↑walHistKN}=∗ walHistH h Hs true ∗ ∃ j : Nat, ⌜n ≤ j ∧ j ≤ Hs.length⌝ ∗
          ∀ σ : StorContents, ⌜walRead (Hs.take j) = some σ ∧ walCommitLe (Hs.take j) ∧
              walCommitMono (Hs.take j) ∧ walIdxLe (2 ^ 61 - 1) (Hs.take j) ∧ SnapPos (Hs.take j)⌝ -∗
            RestW (walAbsOfHist h.md (Hs.take j) j))
    (hProto : ∀ (S : RaftState) (σ : StorContents) (l : List LogEntry) (Hc : WalHist), letI := srvStor (GF := GF) γn;
      ⊢ raftState γn.cl id S -∗ nodeVacant γn.cl id -∗
        ⌜StorageHoldsHF S σ ∧ σ.b ≤ l.length ∧ DurAgrees S l ∧ walReadFacts σ ∧ walRead Hc = some σ⌝ -∗
        walSnapCert γn.cl σ -∗ isCommittedLogLb γn.cl l -∗ Proto (walAbsOfHist h.md Hc Hc.length)) :
    letI := srvStor (GF := GF) γn;
    etcd_dist.Skel.walKeep_crash.spec (skelK (GF := GF) γn.cl) (SDK νk.sd) WLb (walHandedNz νk.ν)
      iprop(rnDurInvK γn id νk h ∗ isCluster γn.cl srvClusterN ∗ ∃ γw md, walHandedK νk γw md ∗ ⌜νk.rk = 0⌝)
      iprop(£ 1 ∗ token νk.tk ∗ nodeCrashTok γn.cl id νk.x ∗ token νk.ν.stop ∗ WS) CW CD
      RestW Proto := by
  letI := srvStor (GF := GF) γn
  iintro ⟨#Hinv, #Hcl, %γw, %md, #Hh, %hrk⟩ ⟨Hlc, Htk, Hct, Hst, HWS⟩ HCW #Hcr
  imod hRest $$ HWS HCW Hcr with ⟨HCD, Hcb⟩
  let Φ : WalHist → StorContents → IProp GF := fun Hc _ =>
    iprop(∃ (Hs : WalHist) (n j : Nat), ⌜Hc = Hs.take j ∧ n ≤ j ∧ j ≤ Hs.length⌝ ∗
      walReadsCommitted γn.cl νk.sd 0 Hs ∗ RestW (walAbsOfHist h.md Hc Hc.length) ∗
      -- (I-W; G5) the keep's commit bound, frozen, with its facts
      (∃ c : Nat, rnCommitFrozen νk.γc c ∗ ⌜CommitBndK Hs n c ∧ walCommitMono Hs ∧ n ≤ Hs.length ∧
        ∀ k, n ≤ k → k ≤ Hs.length → ∃ σ, walRead (Hs.take k) = some σ⌝) ∗
      -- (I-W; WAL lead 65) the frozen handed log's wand
      □ (walHandedNz νk.ν -∗ ⌜Robust.walNz (Hs.take n) ≠ []⌝))
  imod (rnDurK_crashWF_law_holds γn id νk h ⊤ Φ CoPset.subseteq_top srvClusterN_rnDurKN
      walHistKN_sub_top_rnDurKN) $$
      Hinv Hcl Hlc Hcr Htk Hct [Hcb] with
    (⟨%S, %σ, %l, %Hc, HΦ, HS, Hv, %hf, #Hsc, -, -, #Hl⟩ | Htk2)
  · iintro %Hs %n %hz %hzb #Hf %hfloor #Hhc #Hfz #Hnz - Hr Hsy
    iunfold walSlotFacts at Hf
    ihave #Hrc : walReadsCommitted γn.cl νk.sd 0 Hs $$ []
    · rw [← hrk]; iapply Hf $$ %γw %md Hh
    imod Hcb $$ %Hs %n %hz %hzb %hfloor Hhc Hfz Hr Hsy with ⟨Hr, %j, %hj, HR⟩
    imodintro
    iframe Hr
    iexists j
    isplitr
    · ipureintro; exact hj
    iintro %σ %hσ
    ihave HR := HR $$ %σ %hσ
    iexists Hs, n, j
    iframe Hrc Hfz Hnz
    isplitr
    · ipureintro; exact ⟨rfl, hj⟩
    have hlen : (Hs.take j).length = j := by simp; omega
    rw [hlen]; iexact HR
  · obtain ⟨hh, hb, hda, hrf, hrd⟩ := hf
    icases HΦ with ⟨%Hs, %n, %j, %hc, #Hrc, HR, ⟨%c, #Hfz, %hcb⟩, #Hnz⟩
    obtain ⟨hcb, hcm, hnl, hdef⟩ := hcb
    obtain ⟨rfl, hnj, hj⟩ := hc
    ihave HP := hProto S σ l (Hs.take j) $$ HS Hv [] Hsc Hl
    · ipureintro; exact ⟨hh, hb, hda, hrf, hrd⟩
    ihave HC := walReads_bound γn.cl νk.sd Hs $$ Hrc
    icases HC with ⟨%C, #HC, %hC⟩
    ihave #Hsd := walReads_sd γn.cl νk Hs $$ Hrc
    have hlen : (Hs.take j).length = j := by simp; omega
    imodintro
    iexists walAbsOfHist h.md Hs n, walAbsOfHist h.md (Hs.take j) (Hs.take j).length, C,
      (walReadsOf Hs).map StorContents.b
    iframe HR HP Hsd HCD
    isplitr
    rotate_left
    · -- (I-W; G5) a lower bound is at most the frozen bound, which bounds the durable commit
      isplitr
      · have hClb : (skelK (GF := GF) γn.cl).Clb C = isCommittedLogLb γn.cl C := rfl
        rw [hClb]; iexact HC
      isplitr
      · imodintro
        iintro %j' Hw
        ihave #Hl := (hWLb j') $$ Hw
        ihave %hle := rnCommitFrozen_lb νk.γc c j' $$ Hfz Hl
        ipureintro
        simp only [skelK_αw]
        exact etcd_dist.Skel.walDurCommitGe_of_bnd h.md hcb hcm hnl hdef hle
      · -- (I-W; WAL lead 65) a non-empty handed log: the synced prefix writes a record
        imodintro
        iintro #Hhn
        ihave %hnz := Hnz $$ Hhn
        ipureintro
        simp only [skelK_αw, walAbsOfHist, walOf_made]
        exact ⟨_, _, _, rfl, List.length_pos_iff.2 hnz⟩
    · ipureintro
      refine ⟨by simp [walAbsOfHist], ⟨?_, ?_⟩, ?_⟩
      · intro md' H m he
        simp only [skelK_αw, walAbsOfHist, walOf_made, Skel.Model.WalAbsG.made.injEq] at he
        obtain ⟨-, rfl, rfl⟩ := he
        have := (walNz_prefix (List.take_prefix n Hs)).length_le
        simp [walReadsOf_length] at this ⊢; omega
      · intro τ' hτ'
        simp only [skelK_αw, walAbsOfHist, walOf_made, Skel.Model.hist] at hτ'
        obtain ⟨τ, hτ, rfl⟩ := List.mem_map.1 hτ'
        refine ⟨hC τ hτ, fun k hk => ?_⟩
        simp only [rsOf, List.mem_singleton] at hk
        subst hk
        exact List.mem_map_of_mem hτ
      · rw [hlen]
        exact walOf_crash (walAbsOfHist_crash h.md hnj hj)
  · imod (memberCrash.rnTakenK_stop γn id νk h ⊤ CoPset.subseteq_top) $$ Hinv Htk2 Hst with %hF
    exact hF.elim


/-- **The WAL keep's crash law at raft's live representation** (C10; `walKeep_crash.spec` at `WK := rnDurInvK`
with the slot handed, the cluster's invariant; the crash handler's `tokW`: a later credit, raft's crash token, the
node's crash token, the stop's claim and the WAL store's part `WS`). `hRest` is the WAL's own crash: `WS` at the
crash gives the callback raft's crash law runs on the history it lends (the history kept, the crashed prefix's at-rest
representation; `walKeep_crashK_born`: the lent residue and `walRepR_born_crash`); `hProto` raft's crashed state at the
crashed prefix's read-back. -/
theorem walKeep_crashK (γn : SrvRaft) (id : w64) (νk : WalNamesK GF) (h : WalH GF)
    (RestW Proto : WalAbs → IProp GF) (WS CW CD : IProp GF) (WLb : Nat → IProp GF)
    (hWLb : ∀ j, WLb j ⊢ rnCommitLb νk.γc j)
    (hRest : letI := srvStor (GF := GF) γn;
      ⊢ WS -∗ CW -∗ crashed ={⊤}=∗ CD ∗ ∀ (Hs : WalHist) (n : Nat),
        ⌜n = 0 → snapLone Hs⌝ -∗
        -- (I-W; WI-2 (c), ruling 1 of #92 7673056834) the history facts raft's owner has at the crash
        -- (`rnDurK_crashW.law`'s): the certificates from the base, and the frozen commit bound with its facts
        walHistCertsK γn.cl (γn.snapLoc id) νk.sd Hs n -∗
        (∃ c : Nat, rnCommitFrozen νk.γc c ∗ ⌜CommitBndK Hs n c ∧ walCommitMono Hs ∧ n ≤ Hs.length ∧
          ∀ k, n ≤ k → k ≤ Hs.length → ∃ σ, walRead (Hs.take k) = some σ⌝) -∗
        walHistH h Hs true -∗ (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc n)
        ={(⊤ \ ↑rnDurKN) \ ↑walHistKN}=∗ walHistH h Hs true ∗ ∃ j : Nat, ⌜n ≤ j ∧ j ≤ Hs.length⌝ ∗
          ∀ σ : StorContents, ⌜walRead (Hs.take j) = some σ ∧ walCommitLe (Hs.take j) ∧
              walCommitMono (Hs.take j) ∧ walIdxLe (2 ^ 61 - 1) (Hs.take j) ∧ SnapPos (Hs.take j)⌝ -∗
            RestW (walAbsOfHist h.md (Hs.take j) j))
    (hProto : ∀ (S : RaftState) (σ : StorContents) (l : List LogEntry) (Hc : WalHist), letI := srvStor (GF := GF) γn;
      ⊢ raftState γn.cl id S -∗ nodeVacant γn.cl id -∗
        ⌜StorageHoldsHF S σ ∧ σ.b ≤ l.length ∧ DurAgrees S l ∧ walReadFacts σ ∧ walRead Hc = some σ⌝ -∗
        walSnapCert γn.cl σ -∗ isCommittedLogLb γn.cl l -∗ Proto (walAbsOfHist h.md Hc Hc.length)) :
    letI := srvStor (GF := GF) γn;
    etcd_dist.Skel.walKeep_crash.spec (skelK (GF := GF) γn.cl) (SDK νk.sd) WLb (walHandedNz νk.ν)
      iprop(rnDurInvK γn id νk h ∗ isCluster γn.cl srvClusterN ∗ ∃ γw md, walHandedK νk γw md ∗ ⌜νk.rk = 0⌝)
      iprop(£ 1 ∗ token νk.tk ∗ nodeCrashTok γn.cl id νk.x ∗ token νk.ν.stop ∗ WS) CW CD
      RestW Proto := by
  refine walKeep_crashK_floor γn id νk h RestW Proto WS CW CD WLb hWLb ?_ hProto
  letI := srvStor (GF := GF) γn
  iintro HWS HCW #Hcr
  imod hRest $$ HWS HCW Hcr with ⟨HCD, Hcb⟩
  imodintro; iframe HCD
  iintro %Hs %n %hz %_ - Hhc Hfz Hr Hsy
  iapply Hcb $$ %Hs %n %hz Hhc Hfz Hr Hsy
end crash

end Robust
end EtcdGrove
end Perennial
