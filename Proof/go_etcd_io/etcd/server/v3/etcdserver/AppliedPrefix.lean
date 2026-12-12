/-
**The applied prefixes** (#90, the promise ghost's S7b, T2 of ledger "2026-12-11 pg28 (S7b)", corrected by pg29): a
committed prefix `P` of the server's log after its start (`srvRLogLb`) that the applied index has reached
(`appliedPrefixLb`), and the index arithmetic of `leaseFreshRead`'s read: a read at the index of the longest of the
registration's committed prefixes (`committedAtLeast`'s `srvRLogLb` disjunct) makes every one of them applied
(`appliedPrefixLb_of_read`, `appliedPrefixLb_of_reads`). Lean-first.

pg28's text `P.length ≤ γr.raft.pre.length + (uint.nat i - uint.nat γr.raft.ai0)` corrected (pg29): `P` is the log
*after* the start (`srvLE γ P = (γ.pre ++ P).map toLE`, its entries' indices `ai0 + 1, ai0 + 2, …`, `srvIdxOkW`), so
`P` is applied when the applied index reaches `ai0 + P.length`; the `pre.length` term admitted `pre.length` entries
past the applied index. And `P` is named a committed prefix (`srvRLogLb`): without it `appliedPrefixLb γr P` says
nothing of `P`'s entries, and T3's invariant (`kvClaim` of every applied prefix at most the latest claim) could not
hold.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRequest

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section appliedPrefix
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **`P` is an applied prefix** (persistent): a committed prefix of the server's log after its start whose last
index, `ai0 + P.length`, the applied index has reached. -/
def appliedPrefixLb (γr : ReadNames) (P : List EntryModel) : IProp GF :=
  iprop(srvRLogLb γr.raft P ∗
    ∃ i : w64, appliedAtLeast γr i ∗ ⌜uint.Z γr.raft.ai0 + P.length ≤ uint.Z i⌝)

instance appliedPrefixLb_persistent (γr : ReadNames) (P : List EntryModel) :
    Persistent (appliedPrefixLb (GF := GF) γr P) := by
  unfold appliedPrefixLb; infer_instance

/-- A prefix of an applied prefix is applied. -/
theorem appliedPrefixLb_mono (γr : ReadNames) (P Q : List EntryModel) (h : P <+: Q) :
    appliedPrefixLb (GF := GF) γr Q ⊢ appliedPrefixLb γr P := by
  iintro H
  iunfold appliedPrefixLb at H
  icases H with ⟨#HQ, %i, #Hi, %hi⟩
  iunfold appliedPrefixLb
  have hl : P.length ≤ Q.length := h.length_le
  isplitl
  · iapply srvRLogLb_mono γr.raft P Q h $$ HQ
  · iexists i; iframe Hi; ipureintro; omega

/-- **T2's index arithmetic**: a committed prefix `Pm` gives the read its committed index `i = ai0 + Pm.length`
(`committedAtLeast`'s `srvRLogLb` disjunct), and a read that succeeded at `i` (`readIndexOk`) makes every prefix of
`Pm` applied. -/
theorem appliedPrefixLb_of_read (γr : ReadNames) (Pm : List EntryModel) (i : w64)
    (hi : uint.Z i = uint.Z γr.raft.ai0 + Pm.length) :
    srvRLogLb (GF := GF) γr.raft Pm ⊢
      committedAtLeast γr i ∗ (readIndexOk γr i -∗ □ ∀ P, ⌜P <+: Pm⌝ -∗ appliedPrefixLb γr P) := by
  iintro #HPm
  isplitl
  · iapply committedAtLeast_of_rlog γr i Pm (by omega) $$ HPm
  · iintro Hr
    iunfold readIndexOk at Hr
    icases Hr with ⟨%ci, %hci, #Hci⟩
    imodintro
    iintro %P %hP
    iapply appliedPrefixLb_mono γr P Pm hP
    iunfold appliedPrefixLb
    iframe HPm
    iexists ci; iframe Hci; ipureintro; omega

/-- (#90 R (1)) **The committed index is at least `0`**: a caller of `leaseFreshRead` with no bound of its own. -/
theorem committedAtLeast_zero (γr : ReadNames) : ⊢ |==> committedAtLeast (GF := GF) γr (W64 0) := by
  imod (monoNatLbOwn_0 (GF := GF) γr.committed) with #H0
  imodintro
  iapply committedAtLeast_of_lb γr (W64 0)
  rw [show uint.nat (W64 0) = 0 from rfl]
  iexact H0

/-- (#90 R (1)) **Two committed bounds give one at least both**: the larger. -/
theorem committedAtLeast_max (γr : ReadNames) (a b : w64) :
    ⊢ committedAtLeast (GF := GF) γr a -∗ committedAtLeast γr b -∗
      ∃ m : w64, ⌜uint.Z a ≤ uint.Z m ∧ uint.Z b ≤ uint.Z m⌝ ∗ committedAtLeast γr m := by
  iintro #Ha #Hb
  by_cases h : uint.Z a ≤ uint.Z b
  · iexists b; iframe Hb; ipureintro; omega
  · iexists a; iframe Ha; ipureintro; omega

/-- (#90 R (1)) A read that succeeded at `m` succeeded at every smaller index. -/
theorem readIndexOk_le (γr : ReadNames) (c m : w64) (h : uint.Z c ≤ uint.Z m) :
    readIndexOk (GF := GF) γr m ⊢ readIndexOk γr c := by
  iintro Hr
  iunfold readIndexOk at Hr
  icases Hr with ⟨%ci, %hci, #Hci⟩
  iunfold readIndexOk
  iexists ci; iframe Hci; ipureintro; omega

/-- (#90 R (1)) A read that succeeded at `c` made the applied index reach `c`. -/
theorem readIndexOk_applied (γr : ReadNames) (c : w64) :
    readIndexOk (GF := GF) γr c ⊢ appliedAtLeast γr c := by
  iintro Hr
  iunfold readIndexOk at Hr
  icases Hr with ⟨%ci, %hci, #Hci⟩
  iunfold appliedAtLeast at Hci
  iunfold appliedAtLeast
  ihave #Hk := monoNatLbOwn_le (GF := GF) (γ := γr.applied) (n := uint.nat ci) (uint.nat c) (by word) $$ Hci
  iexact Hk

/-- Every listed prefix of `Pm` is applied, from `appliedPrefixLb_of_read`'s post. -/
theorem appliedPrefixLb_all (γr : ReadNames) (Ps : List (List EntryModel)) (Pm : List EntryModel)
    (h : ∀ P ∈ Ps, P <+: Pm) :
    (□ ∀ P, ⌜P <+: Pm⌝ -∗ appliedPrefixLb (GF := GF) γr P) ⊢ [∗list] P ∈ Ps, appliedPrefixLb γr P :=
  BigSepL.bigSepL_intro fun _ x hx => by
    iintro #H
    iapply H $$ %x %(h x (List.mem_of_getElem? hx))

/-- **The longest of a list of committed prefixes** (`srvRLogLb_prefix`: two are comparable): every one is a prefix
of one of them, or the list is empty. -/
theorem srvRLogLb_longest (γ : ServerRaftNames) (Ps : List (List EntryModel)) :
    ([∗list] P ∈ Ps, srvRLogLb (GF := GF) γ P) ⊢
      ⌜Ps = []⌝ ∨ ∃ Pm, srvRLogLb γ Pm ∗ ⌜Pm ∈ Ps ∧ ∀ P ∈ Ps, P <+: Pm⌝ := by
  induction Ps with
  | nil => iintro -; ileft; ipureintro; rfl
  | cons Q Ps ih =>
    iintro ⟨#HQ, #HPs⟩
    iright
    icases ih $$ HPs with (%h0 | ⟨%Pm, #HPm, %hm, %hPm⟩)
    · iexists Q; iframe HQ; ipureintro
      subst h0
      exact ⟨List.mem_singleton_self Q, fun P hP => by
        rw [List.mem_singleton] at hP; subst hP; exact List.prefix_refl _⟩
    · icases srvRLogLb_prefix γ Q Pm $$ [HQ HPm] with %hc
      · iframe HQ HPm
      rcases hc with hc | hc
      · iexists Pm; iframe HPm; ipureintro
        refine ⟨List.mem_cons_of_mem _ hm, fun P hP => ?_⟩
        rcases List.mem_cons.1 hP with rfl | hP
        · exact hc
        · exact hPm P hP
      · iexists Q; iframe HQ; ipureintro
        refine ⟨List.mem_cons_self .., fun P hP => ?_⟩
        rcases List.mem_cons.1 hP with rfl | hP
        · exact List.prefix_refl _
        · exact (hPm P hP).trans hc

/-- **`leaseFreshRead`'s read covers every listed prefix** (T2, pg29): given the committed prefixes the
registration lists, a committed index `i` to read at (the longest's last index, `0` for none) such that a read that
succeeded at `i` makes every one of them applied. `hsm`: the indices fit a word (the KV invariant's `kvLogSmall`). -/
theorem appliedPrefixLb_of_reads (γr : ReadNames) (Ps : List (List EntryModel))
    (hsm : ∀ P ∈ Ps, uint.Z γr.raft.ai0 + P.length < 2 ^ 64) :
    ([∗list] P ∈ Ps, srvRLogLb (GF := GF) γr.raft P) ⊢
      |==> ∃ i : w64, committedAtLeast γr i ∗
        (readIndexOk γr i -∗ [∗list] P ∈ Ps, appliedPrefixLb γr P) := by
  iintro #HPs
  icases srvRLogLb_longest γr.raft Ps $$ HPs with (%h0 | ⟨%Pm, #HPm, %hm, %hPm⟩)
  · subst h0
    imod (monoNatLbOwn_0 (GF := GF) γr.committed) with #H0
    imodintro
    iexists (W64 0)
    isplitl
    · iapply committedAtLeast_of_lb γr (W64 0)
      rw [show uint.nat (W64 0) = 0 from rfl]
      iexact H0
    · iintro -; iapply BigSepL.bigSepL_nil.2; iempintro
  · have hs := hsm Pm hm
    have hi : uint.Z (W64 (uint.Z γr.raft.ai0 + Pm.length)) = uint.Z γr.raft.ai0 + Pm.length := by
      word
    icases appliedPrefixLb_of_read γr Pm _ hi $$ HPm with ⟨#Hc, Hrd⟩
    imodintro
    iexists _; iframe Hc
    iintro #Hr
    ihave #Hall := Hrd $$ Hr
    iapply appliedPrefixLb_all γr Ps Pm hPm
    iexact Hall

/-- A committed prefix's last index fits a word: its entries' indices are consecutive words from `ai0 + 1`
(`srvIdxOkW`), so the last, `ai0 + P.length`, is one. -/
theorem srvIdxOkW_fits (ai0 : w64) (P : List EntryModel) (h : srvIdxOkW ai0 P) :
    uint.Z ai0 + P.length < 2 ^ 64 := by
  rcases List.eq_nil_or_concat P with rfl | ⟨L, m, rfl⟩
  · have h1 : uint.Z ai0 < 2 ^ 64 := by word
    simpa using h1
  · have hm := (h L.length m (by simp)).1
    have hb : uint.Z m.index < 2 ^ 64 := by word
    simp only [List.length_concat]
    push_cast
    omega

/-- (#90 S7b, pg38; coordinator-E #84 7601674157) **The registration's claims as a list of prefixes**: from a
registration's committed prefixes, claim by claim (`register_mint`'s post), a list `Ps` of them whose claims are
the listed claims `S`, each a lower bound of the requested log and a committed prefix whose last index fits a word. -/
theorem appliedPrefix_regs_choose (γr : ReadNames) (S : List w64) :
    (□ ∀ c : w64, ⌜c ∈ S⌝ -∗ ∃ P Pr : List EntryModel, monoListLbOwn (GF := GF) γr.kv.rlog Pr ∗
        srvRLogLb γr.raft P ∗ ⌜srvEqv γr.raft P Pr ∧ kvClaim γr.kv P = c⌝) ⊢
      ∃ Ps : List (List EntryModel), ⌜S = Ps.map (kvClaim γr.kv)⌝ ∗
        ⌜∀ P ∈ Ps, uint.Z γr.raft.ai0 + P.length < 2 ^ 64⌝ ∗
        ([∗list] P ∈ Ps, ∃ Pr : List EntryModel, monoListLbOwn γr.kv.rlog Pr ∗ ⌜srvEqv γr.raft P Pr⌝) ∗
        ([∗list] P ∈ Ps, srvRLogLb γr.raft P) := by
  induction S with
  | nil =>
    iintro -
    iexists []
    isplitr
    · ipureintro; rfl
    isplitr
    · ipureintro; intro P hP; exact absurd hP List.not_mem_nil
    isplitl
    · iapply BigSepL.bigSepL_nil.2; iempintro
    · iapply BigSepL.bigSepL_nil.2; iempintro
  | cons c S ih =>
    iintro #H
    ihave ⟨%P, %Pq, #HPl, #HPr, %hP⟩ := H $$ %c %(List.mem_cons_self ..)
    ihave %hfit := srvRLogLb_idx γr.raft P $$ HPr
    icases ih $$ [] with ⟨%Ps, %hS, %hsm, #HL, #HR⟩
    · imodintro
      iintro %c' %hc'
      iapply H $$ %c' %(List.mem_cons_of_mem _ hc')
    iexists (P :: Ps)
    isplitr
    · ipureintro; subst hS; simp [hP.2]
    isplitr
    · ipureintro
      intro Q hQ
      rcases List.mem_cons.1 hQ with rfl | hQ
      · exact srvIdxOkW_fits _ _ hfit
      · exact hsm Q hQ
    isplitl
    · iapply BigSepL.bigSepL_cons.2
      isplitr
      · iexists Pq; iframe HPl; ipureintro; exact hP.1
      · iexact HL
    · iapply BigSepL.bigSepL_cons.2; iframe HPr HR

/-- (#90 S7b, pg38) **`leaseFreshRead`'s read covers a registration's claims**: from a registration's committed
prefixes (`register_mint`'s post), a committed index `i` to read at such that a read that succeeded at `i` makes,
for each listed claim, a committed prefix of that claim applied (`appliedPrefixLb_of_reads` at the prefixes
`appliedPrefix_regs_choose` lists). -/
theorem appliedPrefixLb_of_regs (γr : ReadNames) (S : List w64) :
    (□ ∀ c : w64, ⌜c ∈ S⌝ -∗ ∃ P Pr : List EntryModel, monoListLbOwn (GF := GF) γr.kv.rlog Pr ∗
        srvRLogLb γr.raft P ∗ ⌜srvEqv γr.raft P Pr ∧ kvClaim γr.kv P = c⌝) ⊢
      |==> ∃ i : w64, committedAtLeast γr i ∗ (readIndexOk γr i -∗ □ ∀ c : w64, ⌜c ∈ S⌝ -∗
        ∃ P Pr : List EntryModel, monoListLbOwn γr.kv.rlog Pr ∗ ⌜srvEqv γr.raft P Pr ∧ kvClaim γr.kv P = c⌝ ∗
          appliedPrefixLb γr P) := by
  iintro #H
  icases appliedPrefix_regs_choose γr S $$ H with ⟨%Ps, %hS, %hsm, #HL, #HR⟩
  imod appliedPrefixLb_of_reads γr Ps hsm $$ HR with ⟨%i, #Hc, Hrd⟩
  imodintro
  iexists i
  iframe Hc
  iintro #Hr
  ihave #Happ := Hrd $$ Hr
  imodintro
  iintro %c %hc
  subst hS
  obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hc
  ihave ⟨%Pr, #HPl, %he⟩ := (BigSepL.bigSepL_mem (Φ := fun P => iprop(∃ Pr : List EntryModel,
    monoListLbOwn (GF := GF) γr.kv.rlog Pr ∗ ⌜srvEqv γr.raft P Pr⌝)) hP) $$ HL
  ihave #HPa := (BigSepL.bigSepL_mem (Φ := fun P => appliedPrefixLb (GF := GF) γr P) hP) $$ Happ
  iexists P, Pr
  isplitr
  · iexact HPl
  isplitr
  · ipureintro; exact ⟨he, rfl⟩
  · iexact HPa

/-- (#90 S7b, pg38; coordinator-E #84 7601674157) **`leaseFreshRead`'s claims as a list of applied prefixes**
(`confirmLeaseClaim`'s `Ps` for `LeaseClaimCurrent`): from each listed claim's applied prefix, a list `Ps` of them
whose claims are the listed claims. -/
theorem appliedPrefix_choose (γr : ReadNames) (S : List w64) :
    (□ ∀ c : w64, ⌜c ∈ S⌝ -∗ ∃ P Pr : List EntryModel, monoListLbOwn (GF := GF) γr.kv.rlog Pr ∗
        ⌜srvEqv γr.raft P Pr ∧ kvClaim γr.kv P = c⌝ ∗ appliedPrefixLb γr P) ⊢
      ∃ Ps : List (List EntryModel), ⌜S = Ps.map (kvClaim γr.kv)⌝ ∗ ([∗list] P ∈ Ps, appliedPrefixLb γr P) := by
  induction S with
  | nil =>
    iintro -
    iexists []
    isplitr
    · ipureintro; rfl
    · iapply BigSepL.bigSepL_nil.2; iempintro
  | cons c S ih =>
    iintro #H
    ihave ⟨%P, %Pr, -, %hP, #HPa⟩ := H $$ %c %(List.mem_cons_self ..)
    icases ih $$ [] with ⟨%Ps, %hS, #HA⟩
    · imodintro
      iintro %c' %hc'
      iapply H $$ %c' %(List.mem_cons_of_mem _ hc')
    iexists (P :: Ps)
    isplitr
    · ipureintro; subst hS; simp [hP.2]
    · iapply BigSepL.bigSepL_cons.2; iframe HPa HA

/-- (#90 S7b, pg38) **A registration's claims under an answer's claim** (`confirmLeaseClaim`'s stamp): every
listed claim is that of one of the prefixes `Ps`, each of whose claims is at most `k`. -/
theorem regs_claims_le (γk : KVNames) (S : List w64) (Ps : List (List EntryModel)) (k : w64)
    (hS : S = Ps.map (kvClaim γk)) (hPs : ∀ P ∈ Ps, uint.Z (kvClaim γk P) ≤ uint.Z k) :
    ∀ c ∈ S, uint.Z c ≤ uint.Z k := by
  intro c hc
  subst hS
  obtain ⟨P, hP, rfl⟩ := List.mem_map.1 hc
  exact hPs P hP

/-- **An applied prefix under the floor**:the applied index's authority at `a` bounds the prefix's index, so the
floor at `a` bounds its claim. -/
theorem claimFloor_applied (γr : ReadNames) (q : Qp) (a c : w64) (P : List EntryModel) :
    monoNatAuthOwn (GF := GF) γr.applied q (uint.nat a) ∗ claimFloor γr a c ∗ appliedPrefixLb γr P ⊢
      monoNatAuthOwn γr.applied q (uint.nat a) ∗ ⌜uint.Z (kvClaim γr.kv P) ≤ uint.Z c⌝ := by
  iintro ⟨Ha, #Hf, #HP⟩
  iunfold appliedPrefixLb at HP
  icases HP with ⟨#HPl, %i, #Hi, %hi⟩
  iunfold appliedAtLeast at Hi
  ihave %Hle := monoNatLbOwn_valid γr.applied _ _ _ $$ Ha Hi
  iunfold claimFloor at Hf
  ihave %Hc := Hf $$ %P HPl
  iframe Ha
  ipureintro
  apply Hc
  have h2 : uint.Z i ≤ uint.Z a := by have := Hle.2; word
  omega

/-- **The caller's applied prefixes under the floor** (`LeaseClaimCurrent`'s post at `h = none`, T3′). -/
theorem claimFloor_applieds (γr : ReadNames) (q : Qp) (a c : w64) (Ps : List (List EntryModel)) :
    monoNatAuthOwn (GF := GF) γr.applied q (uint.nat a) ∗ claimFloor γr a c ∗
        ([∗list] P ∈ Ps, appliedPrefixLb γr P) ⊢
      monoNatAuthOwn γr.applied q (uint.nat a) ∗ ⌜∀ P ∈ Ps, uint.Z (kvClaim γr.kv P) ≤ uint.Z c⌝ := by
  induction Ps with
  | nil =>
    iintro ⟨Ha, -, -⟩
    iframe Ha
    ipureintro
    intro P hP
    exact absurd hP List.not_mem_nil
  | cons Q Ps ih =>
    iintro ⟨Ha, #Hf, #HQ, #HPs⟩
    icases claimFloor_applied γr q a c Q $$ [Ha] with ⟨Ha, %hQ⟩
    · iframe Ha Hf HQ
    icases ih $$ [Ha] with ⟨Ha, %hPs⟩
    · iframe Ha Hf HPs
    iframe Ha
    ipureintro
    intro P hP
    rcases List.mem_cons.1 hP with rfl | hP
    · exact hQ
    · exact hPs P hP

end appliedPrefix

end EtcdGrove
end Perennial
