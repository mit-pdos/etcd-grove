/-
(member-start lead 23b, ledger 2026-12-13 "the restart allocation at a synced mark with a non-writing tail") **The
crash-aware durability's restart allocation at a synced mark `n` below the history's end**, where every operation after
`n` writes nothing (`walNz (Hs.drop n) = []`: `Save`s of no entries and an empty hard state). The owner-held restart
(`codeR_restart.lawSeam`) hands the durability the WAL store's history `H`; the code knows it synced only up to its
own lower bound `H'`, and the abstract state (`walReadsOf`, `walNz`) cannot tell `H` from `H'` when `H = H' ++ T` with
`T` non-writing (`storeR_sync`). Every crash prefix from `n` on reads as the whole history (`walRead_walNz`,
`walLastHS_walNz`), so the durability's body holds at mark `n`.

Defs tier: a law and its proof over pure transport lemmas.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWalCrashSteps

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section pure
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]

/-- (I-W) A history of operations that write nothing has no drop record. -/
theorem walNoDrop_of_walNz_nil {U : WalHist} (h : Robust.walNz U = []) : walNoDrop U := by
  intro hs hm
  have : WalOpG.drop hs ∈ Robust.walNz U := by
    unfold Robust.walNz; exact List.mem_filter.2 ⟨hm, rfl⟩
  rw [h] at this; cases this

/-- (I-W) Every operation of a history that writes nothing is a `Save` of no entries. -/
theorem save_of_walNz_nil {U : WalHist} (h : Robust.walNz U = []) {o : WalOp} (ho : o ∈ U) :
    ∃ hs, o = WalOpG.save hs [] := by
  have hw : Robust.walWrites o = false := by
    cases hwo : Robust.walWrites o
    · rfl
    · have : o ∈ Robust.walNz U := by unfold Robust.walNz; exact List.mem_filter.2 ⟨ho, hwo⟩
      rw [h] at this; cases this
  obtain ⟨hs, rfl, -⟩ := Robust.walWrites_false hw
  exact ⟨hs, rfl⟩

/-- (I-W) A suffix of a non-writing tail writes nothing. -/
theorem walNz_drop_nil {Hs : WalHist} {n j : Nat} (hn : Robust.walNz (Hs.drop n) = []) (hj : n ≤ j) :
    Robust.walNz (Hs.drop j) = [] := by
  have hs : Hs.drop j <:+ Hs.drop n := by
    rw [show Hs.drop j = (Hs.drop n).drop (j - n) by rw [List.drop_drop]; congr 1; omega]
    exact List.drop_suffix _ _
  have h2 : Robust.walNz (Hs.drop j) <:+ Robust.walNz (Hs.drop n) := by
    unfold Robust.walNz; exact hs.filter _
  rw [hn] at h2
  exact List.suffix_nil.1 h2

/-- (I-W) Appending a non-writing tail changes neither the writing operations nor the last hard state. -/
theorem walNz_append_nil {A U : WalHist} (h : Robust.walNz U = []) : Robust.walNz (A ++ U) = Robust.walNz A := by
  rw [Robust.walNz_append, h, List.append_nil]

theorem walLastHS_append_nil {A U : WalHist} (h : Robust.walNz U = []) : walLastHS (A ++ U) = walLastHS A := by
  rw [← Robust.walLastHS_walNz, walNz_append_nil h, Robust.walLastHS_walNz]

theorem walRead_append_nil {A U : WalHist} (h : Robust.walNz U = []) : walRead (A ++ U) = walRead A := by
  rw [← Robust.walRead_walNz, walNz_append_nil h, Robust.walRead_walNz]

/-- (I-W) Raft's `committed ≤ lastIndex` along the restart's fold survives dropping a non-writing tail: the tail is
`Save`s (no drop record), so the kept live records of `A ++ U` are `A`'s followed by `U`, and every prefix of `A`'s is
one of theirs. -/
theorem walCommitLeFrom_of_append {τ : StorContents} {F U : WalHist} {d : Bool}
    (hc : walCommitLeFrom τ (F ++ U) d) : walCommitLeFrom τ F d := by
  unfold walCommitLeFrom at hc ⊢
  intro k τ' hk
  apply hc (min k F.length) τ'
  rw [List.take_append_of_le_length (by omega)]
  rcases Nat.le_total k F.length with hle | hle
  · rw [Nat.min_eq_left hle]; exact hk
  · rw [Nat.min_eq_right hle, List.take_length]
    rw [List.take_of_length_le hle] at hk; exact hk

theorem walCommitLe_of_append_nil {A U : WalHist} (h : Robust.walNz U = []) (hc : walCommitLe (A ++ U)) :
    walCommitLe A := by
  unfold walCommitLe at hc ⊢
  rw [walLastHS_append_nil h, walLive_append_noDrop A (walNoDrop_of_walNz_nil h), List.filter_append] at hc
  exact walCommitLeFrom_of_append hc

/-- (I-W) No dangling live snapshot record survives dropping a non-writing tail. -/
theorem walNoDangling_of_append_nil {A U : WalHist} (h : Robust.walNz U = []) (hd : walNoDangling (A ++ U)) :
    walNoDangling A := by
  unfold walNoDangling at hd ⊢
  intro m al hm
  have := hd m al (by
    rw [walLive_append_noDrop A (walNoDrop_of_walNz_nil h)]; exact List.mem_append_left _ hm)
  rwa [walLastHS_append_nil h] at this

/-- (I-W) The history split at `j ≥ n` (the non-writing tail from `n` on). -/
theorem take_append_drop_nil {Hs : WalHist} {n j : Nat} (hn : Robust.walNz (Hs.drop n) = []) (hj : n ≤ j) :
    Robust.walNz (Hs.drop j) = [] ∧ Hs = Hs.take j ++ Hs.drop j :=
  ⟨walNz_drop_nil hn hj, (List.take_append_drop j Hs).symm⟩

theorem walRead_take_nil {Hs : WalHist} {n j : Nat} (hn : Robust.walNz (Hs.drop n) = []) (hj : n ≤ j) :
    walRead (Hs.take j) = walRead Hs := by
  obtain ⟨h0, he⟩ := take_append_drop_nil hn hj
  conv => rhs; rw [he]
  rw [walRead_append_nil h0]

theorem walLastHS_take_nil {Hs : WalHist} {n j : Nat} (hn : Robust.walNz (Hs.drop n) = []) (hj : n ≤ j) :
    walLastHS (Hs.take j) = walLastHS Hs := by
  obtain ⟨h0, he⟩ := take_append_drop_nil hn hj
  conv => rhs; rw [he]
  rw [walLastHS_append_nil h0]

theorem walNz_take_nil {Hs : WalHist} {n j : Nat} (hn : Robust.walNz (Hs.drop n) = []) (hj : n ≤ j) :
    Robust.walNz (Hs.take j) = Robust.walNz Hs := by
  obtain ⟨h0, he⟩ := take_append_drop_nil hn hj
  conv => rhs; rw [he]
  rw [walNz_append_nil h0]

theorem walCommitLe_take_nil {Hs : WalHist} {n j : Nat} (hn : Robust.walNz (Hs.drop n) = []) (hj : n ≤ j)
    (hc : walCommitLe Hs) : walCommitLe (Hs.take j) := by
  obtain ⟨h0, he⟩ := take_append_drop_nil hn hj
  rw [he] at hc
  exact walCommitLe_of_append_nil h0 hc

/-- (I-W) The restart's history facts at the synced mark `n` (`histOk_restart` at `n` in place of `|Hs|`). -/
theorem histOk_restart_tail {Hs : WalHist} {σ : StorContents} {v : WalView} {n : Nat} (hn0 : n ≤ Hs.length)
    (hn : Robust.walNz (Hs.drop n) = []) (hrd : walRead Hs = some σ)
    (hcl : walCommitLe Hs) (hidx : walIdxLe (2 ^ 61 - 1) Hs) (hcm : walCommitMono Hs) (hok : ImgOk v.S v.l σ)
    (hsp : SnapPos Hs) :
    HistOkK (v, none) Hs n := by
  unfold HistOkK HistOkK0 PosOkK HistReadOk HistCommitMono CrashReadsHold SnapLoneK
  refine ⟨⟨hn0, fun _ _ _ hp => by simp at hp, ?_, ⟨hidx, ?_⟩, ?_, hcm⟩, ?_, hsp⟩
  · intro j hnj _
    refine ⟨σ, by rw [walRead_take_nil hn hnj]; exact hrd, ?_⟩
    simp only [crashOk]; exact hok
  · intro j hnj _
    exact walCommitLe_take_nil hn hnj hcl
  · intro j hnj _
    exact Nat.le_of_eq (congrArg (fun hs : HardStateM => uint.nat hs.Commit') (walLastHS_take_nil hn hnj))
  · intro h0 k o hk
    subst h0
    left
    have hm : o ∈ Hs.drop 0 := by rw [List.drop_zero]; exact List.mem_of_getElem? hk
    exact save_of_walNz_nil hn hm

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open Iris.ProofMode in
/-- (I-W) The dangling records' certificates of a history without its non-writing tail. -/
theorem walDanglingValid_take_nil (cl : Cluster) (sl : Option GName) {Hs : WalHist} {n : Nat}
    (hn : Robust.walNz (Hs.drop n) = []) :
    walDanglingValid (GF := GF) cl sl Hs ⊢ walDanglingValid cl sl (Hs.take n) := by
  iintro #H
  iunfold walDanglingValid at H
  iunfold walDanglingValid
  imodintro
  iintro %m %al %hm
  obtain ⟨hm1, hm2⟩ := hm
  iapply H
  ipureintro
  rw [walLastHS_take_nil hn (Nat.le_refl n)] at hm2
  refine ⟨?_, hm2⟩
  rw [← List.take_append_drop n Hs, walLive_append_noDrop _ (walNoDrop_of_walNz_nil hn)]
  exact List.mem_append_left _ hm1

open Iris.ProofMode in
/-- (I-W) The history's certificates at the synced mark `n`: the records up to `n` read `σ`, the tail certifies
nothing (its `Save`s), and no snapshot record lies at or after `n`. -/
theorem walHistCertsK_tail (cl : Cluster) (sl : Option GName) (sd : w64 → IProp GF) (Hs : WalHist)
    (σ : StorContents) (n : Nat) (hn0 : n ≤ Hs.length) (hn : Robust.walNz (Hs.drop n) = [])
    (hrd : walRead Hs = some σ) (hcl : walCommitLe Hs) (hnd : walNoDangling Hs) :
    walSnapCert (GF := GF) cl σ ∗ walSnapDur sd σ ∗ walDanglingValid cl sl Hs ⊢
      walHistCertsK cl sl sd Hs n := by
  iintro ⟨#Hc0, #Hd0, #Hdg⟩
  have h0 : Robust.walNz (Hs.drop n) = [] ∧ Hs = Hs.take n ++ Hs.drop n := take_append_drop_nil hn (Nat.le_refl n)
  have hrn : HistReads σ (Hs.take n) := by
    have hcl' : walCommitLe (Hs.take n) := walCommitLe_take_nil hn (Nat.le_refl n) hcl
    have hnd' : walNoDangling (Hs.take n) := by
      have hnd2 := hnd
      rw [h0.2] at hnd2
      exact walNoDangling_of_append_nil h0.1 hnd2
    exact histReads_of_noDangling (by rw [walRead_take_nil hn (Nat.le_refl n)]; exact hrd) hcl' hnd'
  ihave #Hdgn := walDanglingValid_take_nil cl sl hn $$ Hdg
  iunfold walHistCertsK
  iexists σ, n
  iframe Hc0 Hd0 Hdgn
  isplitr
  · ipureintro
    refine ⟨Nat.le_refl _, hn0, hrn, ?_, walNoDrop_of_walNz_nil hn⟩
    intro j hnj _
    exact Nat.le_of_eq (by rw [walLastHS_take_nil hn (Nat.le_refl n), walLastHS_take_nil hn hnj])
  isplitr
  · have h1 : iprop(□ (True : IProp GF)) ⊢ walHistCerts cl sd (Hs.drop n) := by
      unfold walHistCerts
      exact BigSepL.bigSepL_intro (fun _ o hk => by
        obtain ⟨hs, rfl⟩ := save_of_walNz_nil hn (List.mem_of_getElem? hk)
        unfold walOpCert; iintro -; itrivial)
    iapply h1
    imodintro; itrivial
  iunfold walRecvSaved
  imodintro
  iintro %p %m %al %j %h
  obtain ⟨h1, h2, -⟩ := h
  have hm : WalOpG.snap m al ∈ Hs.drop n := by
    rw [List.mem_iff_getElem?]
    refine ⟨p - n, ?_⟩
    rw [List.getElem?_drop, show n + (p - n) = p by omega]; exact h2
  obtain ⟨hs, he⟩ := save_of_walNz_nil hn hm
  cases he

/-- (member-start lead 23b; I-W, I-R) **The restart allocation at a synced mark with a non-writing tail**
(`rnRestartAllocKS.law` with the handover's synced mark `n ≤ |Hs|` in place of `|Hs|`, the operations after it writing
nothing): the owner-held restart's (`codeR_restart.lawSeam`), whose code knows its sync only through its own lower
bound of the store's history. The handover's rows are spelled out (`rnRestartWal`'s, at the mark). -/
theorem walBootOrAnchor_tail {b n : Nat} {H : WalHist} {σ : StorContents}
    (hn : Robust.walNz (H.drop n) = []) (hr : walRead H = some σ) (hb : b ≤ σ.commit) :
    walBootOrAnchor b H n :=
  .inr (.inr ⟨σ, by rw [walRead_take_nil hn (Nat.le_refl n)]; exact hr, hb⟩)


abbrev rnRestartAllocKT.law : Prop :=
  ∀ (E : CoPset) (γn : SrvRaft) (id : w64) (x : CrashNames) (sd : w64 → IProp GF) (h : WalH GF) (σ : StorContents)
    (S : RaftState) (l₀ : List LogEntry) (γs γw : GName) (md : Robust.WalMeta) (bc : IProp GF) (γb : GName) (c0 : Nat)
    (Hs : WalHist) (c n : Nat),
    ViewOkB ⟨S, σ.hs, none, l₀⟩ σ → γn.cl.bootLen ≤ σ.commit → c0 ≤ σ.commit → n ≤ Hs.length → Robust.walNz (Hs.drop n) = [] →
    walIdxLe (2 ^ 61 - 1) Hs ∧ walRead Hs = some σ ∧ walCommitLe Hs ∧ walCommitMono Hs ∧ walNoDangling Hs ∧
      SnapPos Hs →
    ⊢ walHistShK γs (1 : Qp).half Hs -∗ walAbsPartK γw md Hs c -∗
      (letI := h.W; WalFs.walSyncedLb h.dir h.γ.inc n) -∗
      walDanglingValid γn.cl (γn.snapLoc id) Hs -∗ walReadsCommitted γn.cl sd 0 Hs -∗
      walHistAccK h γs (walAbsPartK γw md) γn.cl sd 0 -∗ □ bc -∗
      walSnapCert γn.cl σ -∗ walSnapDur sd σ -∗ isCommittedLogLb γn.cl l₀ -∗
      raftState γn.cl id S -∗ monoNatAuthOwn γb 1 c0 ={E}=∗
      ∃ νk : WalNamesK GF, ⌜νk.x = x ∧ νk.sd = sd ∧ νk.ν.h = h ∧ νk.γs = γs ∧ νk.ab = walAbsPartK γw md ∧
          νk.bc = bc ∧ νk.rk = 0 ∧ νk.γc = γb⌝ ∗ rnDurInvK γn id νk h ∗
        rnWalViewKF νk (⟨S, σ.hs, none, l₀⟩, none) false ∗
        token νk.ν.stop ∗ token νk.ν.app ∗ walCommitLb νk.ν l₀ ∗ walHandedK νk γw md ∗ token νk.tk

open Iris.ProofMode in
/-- **`rnRestartAllocKT.law`**: `rnRestartAllocKS_law_holds`'s allocation, the body at the synced mark `n`. -/
theorem rnRestartAllocKT_law_holds : rnRestartAllocKT.law (GF := GF) := by
  intro E γn id x sd h σ S l₀ γh γw md bc γb c0 Hs c n hv Hfloor hc0 hn0 hn Hp
  iintro Hsh Hab #Hsy #Hdg #Hrc #Hacc #Hbc0 #Hc #Hd #Hl HrS Hb
  obtain ⟨hidx, hrd0, hcl, hcm, hnd, hsp⟩ := Hp
  have hrd : HistReads σ Hs := histReads_of_noDangling hrd0 hcl hnd
  have hok : HistOkK ((⟨S, σ.hs, none, l₀⟩ : WalView), none) Hs n :=
    histOk_restart_tail hn0 hn hrd0 hcl hidx hcm hv.1.1 hsp
  have hrdn : walRead (Hs.take n) = some σ := by rw [walRead_take_nil hn (Nat.le_refl n)]; exact hrd0
  ihave #Hhc := walHistCertsK_tail γn.cl (γn.snapLoc id) sd Hs σ n hn0 hn hrd0 hcl hnd $$ [Hc Hd Hdg]
  · iframe Hc Hd Hdg
  let v : WalView := ⟨S, σ.hs, none, l₀⟩
  imod (ghostVar_alloc (GF := GF) ((((v, none) : WalViewK), false) : WalViewK × Bool)) with ⟨%γv, Hvw⟩
  imod (mono_list_own_alloc (GF := GF) v.l) with ⟨%γc, Hca, #Hcl⟩
  imod (token_alloc (GF := GF)) with ⟨%γo, Ho⟩
  imod (token_alloc (GF := GF)) with ⟨%γs, Hs'⟩
  imod (token_alloc (GF := GF)) with ⟨%γa, Ha⟩
  imod (token_alloc (GF := GF)) with ⟨%γk, Hk⟩
  imod (dghostVar_alloc (GF := GF) ()) with ⟨%γt, Ht⟩
  imod (dghostVar_alloc (GF := GF) (some (γw, md) : Option (GName × Robust.WalMeta))) with ⟨%γu, Hu⟩
  imod (dghostVar_persist γu 1 _) $$ Hu with #Hu
  icases (ghostVar_split_half γv 1 ((((v, none) : WalViewK), false) : WalViewK × Bool)).1 $$ Hvw with ⟨Hv1, Hv2⟩
  let νk : WalNamesK GF := ⟨⟨h, γv, γc, γo, γs, γa⟩, γk, x, γt, sd, γu, γb, γh, walAbsPartK γw md, bc, 0⟩
  ihave Hca : walCmK νk (entL ((v, none) : WalViewK)) $$ [Hca]
  · rw [show entL ((v, none) : WalViewK) = v.l from rfl]; iunfold walCmK; ileft; iexact Hca
  iunfold walAbsPartK at Hab
  icases Hab with ⟨Hg, %hc⟩
  imod (inv_alloc rnDurKN E iprop(rnDurBodyK γn id νk h ∨
      (token νk.ν.stop ∗ token νk.ν.app ∗ token νk.ν.ok ∗ dghostVar νk.tkn DFrac.discard ())))
    $$ [Hv1 Hca Ht Hsh HrS Hg Hb] with #Hinv
  · inext
    ileft
    iunfold rnDurBodyK
    iexists (v, none), σ, Hs, n, false
    have hr : recsOf v σ = σ := rfl
    rw [hr]
    iframe Hv1 Hca Ht Hsh Hc Hsy Hhc Hrc
    isplitr
    · ipureintro; exact fun h => by cases h
    isplitr
    · iunfold rnLogLbsK; iframe Hl
    isplitr
    · iapply rnBaseRowK_none (γn.snapLoc id) v σ hv.2 rfl
    isplitr
    · ipureintro; exact ⟨hv.1, fun _ _ _ hp => by simp at hp, hok, histReadsK_of_none rfl hrd, walBootOrAnchor_tail hn hrd0 Hfloor⟩
    isplitl [HrS]
    · ileft
      simp only [durOf]
      isplitl [HrS]
      · iexact HrS
      · iunfold rnPendK; itrivial
    isplitr
    · iunfold walBcK; iright; iexact Hbc0
    · isplitl [Hg]
      · iunfold walSlotK; iright; iright; iexists γw, md
        iunfold walHandedK; iframe Hu
        isplitr
        · ipureintro; rfl
        iexists c
        iframe Hg
        ipureintro; rw [walNz_take_nil hn (Nat.le_refl n)]; exact hc
      · iunfold walCommitK; iexists c0; iframe Hb; ipureintro
        exact Or.inr ⟨σ, hrdn, hc0⟩
  imodintro
  iexists νk
  isplitr
  · ipureintro; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  iunfold rnDurInvK
  iframe Hinv Hs' Ha Hacc
  isplitr
  · ipureintro; rfl
  isplitl [Hv2 Ho]
  · iunfold rnWalViewKF; iframe Hv2 Ho
  isplitr
  · iunfold walCommitLb; iexact Hcl
  isplitr
  · iunfold walHandedK; iexact Hu
  iexact Hk

end defs

end EtcdGrove
end Perennial
