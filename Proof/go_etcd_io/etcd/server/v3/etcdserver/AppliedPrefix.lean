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

/-- **T3′'s claim floor at a state** (#90, the promise ghost's S7b; ledger "2026-12-11 pg31 (S7b): T3 as approved
cannot be maintained", T3′ approved by coordinator-E, #84 7599833134): at the ghost applied index `a` and the latest
applied claim `c`, every committed prefix of the server's log after its start that the index has reached claims at
most `c`. Stable: `a` and `c` are fixed in the state, and committed prefixes are prefixes of one log. Its home is the
applied index's authority (`srvAppliedBody`, `srvAppliedBodyM`) with a share of `γcl` at `c` (pg32's plan, ledger
"2026-12-11 pg32 (S7b)"): every writer of `a` re-establishes it from the applied log (`claimFloor_of_log`), every
writer of `c` raises it (`claimFloor_raise`), and `LeaseClaimCurrent`'s reader reads it against the caller's applied
prefixes (`claimFloor_applieds`). -/
def claimFloor (γr : ReadNames) (a c : w64) : IProp GF :=
  iprop(□ ∀ P, srvRLogLb γr.raft P -∗
    ⌜uint.Z γr.raft.ai0 + P.length ≤ uint.Z a → uint.Z (kvClaim γr.kv P) ≤ uint.Z c⌝)

instance claimFloor_persistent (γr : ReadNames) (a c : w64) :
    Persistent (claimFloor (GF := GF) γr a c) := by
  unfold claimFloor; infer_instance

/-- **The floor from the applied log**: the committed log `A` through the index `a`, claiming at most `c`, bounds
every committed prefix the index has reached (each is a prefix of `A`: `srvRLogLb_prefix`, and the claim only grows
along a prefix, `kvClaim_mono_prefix`). The fresh start (`A = []`), a restart (the image's applied log and
`loadLeaseClaim`'s claim), `setAppliedIndex` and `applied_jump` (the apply thread's applied log) all use it. -/
theorem claimFloor_of_log (γr : ReadNames) (a c : w64) (A : List EntryModel)
    (ha : uint.Z a = uint.Z γr.raft.ai0 + A.length) (hs : A.length < 2 ^ 64)
    (hc : uint.Z (kvClaim γr.kv A) ≤ uint.Z c) :
    srvRLogLb (GF := GF) γr.raft A ⊢ claimFloor γr a c := by
  iintro #HA
  iunfold claimFloor
  imodintro
  iintro %P #HP
  icases srvRLogLb_prefix γr.raft P A $$ [HP HA] with %h
  · iframe HP HA
  ipureintro
  intro hP
  have hpa : P <+: A := by
    rcases h with h | h
    · exact h
    · have hl := h.length_le
      have e := List.IsPrefix.eq_of_length h (by omega)
      subst e
      exact List.prefix_refl _
  exact Int.le_trans (kvClaim_mono_prefix γr.kv P A hpa hs) hc

/-- **The floor at a higher claim** (`ApplyLeasePrimary` raises `c`). -/
theorem claimFloor_raise (γr : ReadNames) (a c c' : w64) (h : uint.Z c ≤ uint.Z c') :
    claimFloor (GF := GF) γr a c ⊢ claimFloor γr a c' := by
  iintro #Hf
  iunfold claimFloor at Hf
  iunfold claimFloor
  imodintro
  iintro %P #HP
  ihave %Hc := Hf $$ %P HP
  ipureintro
  intro hP
  exact Int.le_trans (Hc hP) h

/-- **An applied prefix under the floor**: the applied index's authority at `a` bounds the prefix's index, so the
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
