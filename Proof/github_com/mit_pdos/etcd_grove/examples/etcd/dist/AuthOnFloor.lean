/- Lean-first (no Rocq counterpart).

**R3: a member's read floors are the view's** (#84 part 2, AO2 group 2b, `notes/p2-AO.md` "AO2 group 2b"): the
proof of `authFloorV_M.law` (`AuthOnTxn.lean`), which the auth-on `Txn` entry's server side
(`etcdTxnSpecVOn_M`) takes.

At an auth-on member's read facts (`isServerReadM_tie`: the raft log's, the KV's and the auth tie's invariants)
and a lower bound `L₀` of the requested log:

1. **A read index covering `L₀`** (`srvRLogLb_of_reqLogLb`): the committed requested entries `Lf ⊒ L₀`
   (`srvLogCore`) are those of a committed raft log `l` (`ownCommittedOps_get_lb`), numbered from the start
   (`ai0 = 0`, `γ.pre = []`; its length fits, `isCommittedLogLb_length` at `readyFits`) into a committed prefix
   `A₀` (`srvRLogLb_intro`). The read index is `c = |A₀|`.
2. **The floor above `L₀`**: a floor's committed log `A` reaches `c`, so it extends `A₀`; its requested log `L`
   (`srvReqLogLb_of_rlogLb`) then has at least `Lf`'s requested entries, so `L₀ <+: Lf <+: L`; its auth state is
   `kvAuth` of `L` (`kvRaftOfOn_eqv`, `c0 ≤ ai0` from `kvInv`).
3. **The floor's `□` conjunct** (`authFloor_wand`): a state recorded at `j ≥ i` is in the cap, the history
   `srvHist γk Lc` of a requested log `Lc` (the tie's invariant, `capAuth_lb_prefixW`, `admStates_eqv`), and so
   is the floor's at `i`. With no state twice (`srvHist_nodup`), the floor's `L` has its last state at `i`;
   so either `j = i` and the state is `L`'s, or the state is the last of a longer prefix `L'` of `Lc`, which
   extends `L` (`hist_floor_witness`, over `srvHist_idx_prefix`: every index past `0` of a log's history is a
   prefix's last).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.AuthOnTxn

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace authon

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.api.v3 go_etcd_io.etcd.server.v3.etcdserver
open go_etcd_io.raft.v3
open authd

section pure
variable [GooseExts]

/-- An element of a prefix is the list's at the same index. -/
theorem prefix_getElem?_some {α : Type _} {l₁ l₂ : List α} (h : l₁ <+: l₂) {k : Nat} {x : α}
    (hx : l₁[k]? = some x) : l₂[k]? = some x := by
  obtain ⟨t, rfl⟩ := h
  rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hx).1]
  exact hx

/-- A history's prefix by a log's prefix. -/
theorem srvHist_prefix (γk : KVNames) {L₁ L₂ : List EntryModel} (h : L₁ <+: L₂) :
    srvHist γk L₁ <+: srvHist γk L₂ := by
  unfold srvHist
  exact (List.prefix_cons_inj _).mpr (admStates_prefix γk L₁ L₂ h)

/-- The history's last index holds the log's auth state. -/
theorem srvHist_getElem_last (γk : KVNames) (L : List EntryModel) :
    (srvHist γk L)[(srvHist γk L).length - 1]? = some (kvAuth γk L) := by
  rw [← List.getLast?_eq_getElem?]; exact srvHist_last γk L

/-- **Every index past `0` of a log's history is the last of a prefix's history.** -/
theorem srvHist_idx_prefix (γk : KVNames) (L : List EntryModel) : ∀ (j : Nat) (st : auth.AuthState),
    (srvHist γk L)[j]? = some st → 1 ≤ j →
    ∃ L', L' <+: L ∧ srvHist γk L' = (srvHist γk L).take (j + 1) := by
  suffices h : ∀ R : List EntryModel, ∀ (j : Nat) (st : auth.AuthState),
      (srvHist γk R.reverse)[j]? = some st → 1 ≤ j →
      ∃ L', L' <+: R.reverse ∧ srvHist γk L' = (srvHist γk R.reverse).take (j + 1) by
    simpa using h L.reverse
  intro R
  induction R with
  | nil =>
    intro j st h hj
    simp only [List.reverse_nil] at h ⊢
    refine ⟨[], List.prefix_refl _, ?_⟩
    rw [srvHist_nil] at h ⊢
    have hl := (List.getElem?_eq_some_iff.mp h).1
    simp only [List.length_cons, List.length_nil] at hl
    have : j = 1 := by omega
    subst this; rfl
  | cons m R ih =>
    intro j st h hj
    rw [List.reverse_cons] at h ⊢
    by_cases ha : admEntry γk.c0 (kvAuth γk R.reverse) m
    · have hs : srvHist γk (R.reverse ++ [m]) =
          srvHist γk R.reverse ++ [kvAuth γk (R.reverse ++ [m])] := by
        unfold srvHist; rw [admStates_snoc_adm _ _ _ ha]; rfl
      by_cases hj' : j < (srvHist γk R.reverse).length
      · rw [hs, List.getElem?_append_left hj'] at h
        obtain ⟨L', hp, he⟩ := ih j st h hj
        refine ⟨L', hp.trans (List.prefix_append _ _), ?_⟩
        rw [hs, he, List.take_append_of_le_length (by omega)]
      · have hl := (List.getElem?_eq_some_iff.mp h).1
        rw [hs] at hl
        simp only [List.length_append, List.length_cons, List.length_nil] at hl
        refine ⟨R.reverse ++ [m], List.prefix_refl _, ?_⟩
        rw [List.take_of_length_le]
        rw [hs]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
    · have hs : srvHist γk (R.reverse ++ [m]) = srvHist γk R.reverse := by
        unfold srvHist; rw [admStates_snoc_other _ _ _ ha]
      rw [hs] at h ⊢
      obtain ⟨L', hp, he⟩ := ih j st h hj
      exact ⟨L', hp.trans (List.prefix_append _ _), he⟩

/-- The state at `i` of a history that ends with it is its last: `i` is the last index. -/
theorem srvHist_idx_last (γk : KVNames) (L M : List EntryModel) (hp : srvHist γk L <+: srvHist γk M)
    (i : Nat) (hi : (srvHist γk M)[i]? = some (kvAuth γk L)) : i = (srvHist γk L).length - 1 := by
  have hl := srvHist_getElem_last γk L
  have hlM := prefix_getElem?_some hp hl
  have hlen : (srvHist γk L).length - 1 < (srvHist γk M).length :=
    (List.getElem?_eq_some_iff.mp hlM).1
  exact ((srvHist_nodup γk M).eq_of_getElem?_eq hlen (hlM.trans hi.symm)).symm

/-- **The witness of the floor's `□` conjunct** (see the file header, 3). -/
theorem hist_floor_witness (γk : KVNames) (L Lc : List EntryModel) (i j : Nat) (st : auth.AuthState)
    (hcmp : L <+: Lc ∨ Lc <+: L) (hi : (srvHist γk Lc)[i]? = some (kvAuth γk L))
    (hj : (srvHist γk Lc)[j]? = some st) (hij : i ≤ j) :
    st = kvAuth γk L ∨ ∃ L', L <+: L' ∧ L' <+: Lc ∧ st = kvAuth γk L' := by
  have hpos : 0 < (srvHist γk L).length := by unfold srvHist; simp
  rcases hcmp with hLc | hcL
  · have hp := srvHist_prefix γk hLc
    have hiL := srvHist_idx_last γk L Lc hp i hi
    by_cases hji : j = i
    · subst hji; left; rw [hi] at hj; exact (Option.some.inj hj).symm
    · right
      obtain ⟨L', hL'c, he⟩ := srvHist_idx_prefix γk Lc j st hj (by omega)
      have hjl : j < (srvHist γk Lc).length := (List.getElem?_eq_some_iff.mp hj).1
      have hlen' : (srvHist γk L').length = j + 1 := by rw [he, List.length_take]; omega
      have hLL' : L <+: L' := by
        rcases Nat.le_total L.length L'.length with h | h
        · exact List.prefix_of_prefix_length_le hLc hL'c h
        · have hp' := srvHist_prefix γk (List.prefix_of_prefix_length_le hL'c hLc h)
          have := hp'.length_le
          omega
      refine ⟨L', hLL', hL'c, ?_⟩
      have hl := srvHist_getElem_last γk L'
      rw [hlen', Nat.add_sub_cancel, he, List.getElem?_take_of_lt (by omega), hj] at hl
      exact Option.some.inj hl
  · have hp := srvHist_prefix γk hcL
    have hl := srvHist_getElem_last γk L
    have hiL : i = (srvHist γk L).length - 1 :=
      ((srvHist_nodup γk L).eq_of_getElem?_eq (List.getElem?_eq_some_iff.mp
        (prefix_getElem?_some hp hi)).1 ((prefix_getElem?_some hp hi).trans hl.symm))
    have hjl : j < (srvHist γk Lc).length := (List.getElem?_eq_some_iff.mp hj).1
    have := hp.length_le
    have hji : j = i := by omega
    subst hji; left; rw [hi] at hj; exact (Option.some.inj hj).symm

/-- **A committed raft log numbered from the start** (`ai0 = 0`): its entries at indices `1, 2, …`. -/
def idxEntries (l : List LogEntry) : List EntryModel :=
  l.mapIdx (fun n e => (⟨e.term, W64 ((n : Int) + 1), e.type, e.data⟩ : EntryModel))

theorem idxEntries_toLE (l : List LogEntry) : (idxEntries l).map EntryModel.toLE = l := by
  apply List.ext_getElem?
  intro n
  simp only [idxEntries, List.getElem?_map, List.getElem?_mapIdx]
  cases l[n]? <;> rfl

theorem idxEntries_length (l : List LogEntry) : (idxEntries l).length = l.length := by
  simp [idxEntries]

theorem idxEntries_idx (l : List LogEntry) (hl : (l.length : Int) + 1 < 2 ^ 64) (n : Nat) (m : EntryModel)
    (h : (idxEntries l)[n]? = some m) : uint.Z m.index = 0 + 1 + n := by
  unfold idxEntries at h
  rw [List.getElem?_mapIdx] at h
  cases he : l[n]? with
  | none => rw [he] at h; cases h
  | some e =>
    rw [he] at h
    simp only [Option.map_some, Option.some.injEq] at h
    subst h
    have hn := (List.getElem?_eq_some_iff.mp he).1
    simp only
    word

end pure

section floor
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

/-- The KV invariant's start index is at or below raft's. -/
theorem kvInvOn_c0 (γ : ServerRaftNames) (γk : KVNames) (E : CoPset) (hE : ↑kvN ⊆ E) :
    ⊢ kvInv (GF := GF) γ γk ={E}=∗ ⌜uint.Z γk.c0 ≤ uint.Z γ.ai0⌝ := by
  iintro #Hinv
  iunfold kvInv at Hinv
  icases Hinv with ⟨#Hinv, -⟩
  have HkvM := kvMainN_sub_of hE
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG⟩
  imod Hclose $$ [HL Hσ Hh HG] with -
  · inext; iexists L; iframe HL Hσ Hh Hw HG; ipureintro; exact Hok
  imodintro
  ipureintro
  exact Hok.2.2.2.1

/-- **A committed prefix covering a lower bound of the requested log** (see the file header, 1). -/
theorem srvRLogLb_of_reqLogLb (γ : ServerRaftNames) (E : CoPset) (hE0 : ↑srvRaftN ⊆ E) (hC : ↑srvConfN ⊆ E)
    (L₀ : List EntryModel) :
    ⊢ srvRaftLogInv (GF := GF) γ -∗ srvReqLogLb γ L₀ ={E}=∗
      ∃ (A₀ Lf : List EntryModel), srvRLogLb γ A₀ ∗ srvReqLogLb γ Lf ∗
        ⌜L₀ <+: Lf ∧ opsOf (A₀.map EntryModel.toLE) = Lf.map EntryModel.toLE ∧ uint.Z γ.ai0 = 0 ∧
          (A₀.length : Int) + 1 < 2 ^ 64⌝ := by
  have hE : (↑srvLogN : CoPset) ⊆ E := fun p hp => hE0 p (srvLogN_sub p hp)
  iintro #Hinv #H0
  ihave %Hai := srvRaftLogInv_facts γ $$ Hinv
  ihave #Hinv' := Hinv
  iunfold srvRaftLogInv at Hinv
  icases Hinv with ⟨#Hli, #Hcl, -, -, %Hpre, -⟩
  iunfold srvClusterOk at Hcl
  icases Hcl with ⟨-, -, -, #Hfits, -⟩
  iunfold srvLogInv at Hli
  iinv Hli with ⟨%Lf, %P, %F, %R, >Hcore, Hregs⟩ Hclose
  iunfold srvLogCore at Hcore
  icases Hcore with ⟨Hown, Hlog, HP, HF, HR, Hfr, %Hfacts⟩
  ihave #Hlb := monoListLbOwn_get γ.raft.log _ Lf $$ Hlog
  iunfold srvReqLogLb at H0
  ihave %Hp0 := mono_list_auth_lb_valid γ.raft.log _ Lf L₀ $$ Hlog H0
  ihave ⟨Hown, %l, #Hl, %Hops⟩ := ownCommittedOps_get_lb γ.raft.cl _ $$ Hown
  imod Hclose $$ [Hown Hlog HP HF HR Hfr Hregs] with -
  · inext
    iexists Lf, P, F, R
    iunfold srvLogCore
    iframe Hown Hlog HP HF HR Hfr Hregs
    ipureintro; exact Hfacts
  ihave %Hlen := isCommittedLogLb_length γ.raft.cl srvClusterN l $$ [Hfits Hl]
  · iframe Hfits Hl
  have hsrv : srvLE γ (idxEntries l) = l := by
    unfold srvLE; rw [Hpre, List.nil_append, idxEntries_toLE]
  have hai0 : uint.Z γ.ai0 = 0 := by rw [Hai, Hpre]; rfl
  have hidx : ∀ (n : Nat) (m : EntryModel), (idxEntries l)[n]? = some m →
      uint.Z m.index = uint.Z γ.ai0 + 1 + n := by
    intro n m h; rw [hai0]; exact idxEntries_idx l Hlen n m h
  ihave #Hl' : isCommittedLogLb γ.raft.cl (srvLE γ (idxEntries l)) $$ []
  · rw [hsrv]; iexact Hl
  imod srvRLogLb_intro γ E hE hC (idxEntries l) hidx $$ Hinv' Hl' with #HA0
  imodintro
  iexists idxEntries l, Lf
  iframe HA0
  isplitl []
  · iunfold srvReqLogLb; iexact Hlb
  ipureintro
  refine ⟨Hp0.2, ?_, hai0, by rw [idxEntries_length]; exact Hlen⟩
  rw [idxEntries_toLE, Hops, srvLE_ops_nofill γ Lf Hfacts.2.1]
  unfold srvLE; rw [Hpre]; rfl

/-- **The floor's `□` conjunct at the member's names** (see the file header, 3). -/
theorem authFloor_wand (E : apply.AEnv GF) (γr : ReadNames) (γa : auth.AuthNames)
    (hγa : E.authMode = .on γa) (hc : uint.Z γr.kv.c0 ≤ uint.Z γr.raft.ai0) (L₀ L : List EntryModel)
    (i : Nat) (hL : L₀ <+: L) :
    srvRaftLogInv γr.raft ∗ authHistTie E γr ∗ srvReqLogLb γr.raft L ∗ auth.authStateAt γa i (kvAuth γr.kv L) ⊢
      □ (∀ (E' : CoPset) (j : Nat) (st : auth.AuthState), ⌜authTieReadMask ⊆ E' ∧ i ≤ j⌝ -∗
        auth.authStateAt γa j st ={E'}=∗
        ∃ L' : List EntryModel, ⌜L₀ <+: L' ∧ st = kvAuth γr.kv L'⌝ ∗ srvReqLogLb γr.raft L') := by
  unfold authHistTie
  rw [hγa]
  iintro ⟨#Hrl, ⟨⟨%stl, %R, #Hinv⟩, #Htinv⟩, #HL, #Hi⟩
  iintro !> %E' %j %st %hh #Hj
  obtain ⟨hE, hij⟩ := hh
  obtain ⟨hE0, hE1, hE2, hE3, hE4⟩ := authTieReadMask_sub E' hE
  imod auth.authStateAt_capped stl R γa j st E' hE4 $$ [Hinv Hj] with ⟨%C, #HC, %hC⟩
  · isplitl []
    · iexact Hinv
    · iexact Hj
  imod auth.authStateAt_capped stl R γa i _ E' hE4 $$ [Hinv Hi] with ⟨%C', #HC', %hC'⟩
  · isplitl []
    · iexact Hinv
    · iexact Hi
  iinv Htinv with Hti Hclose
  icases Hti with ⟨%A₀, >#HA₀, >Hcap⟩
  ihave %p1 := capAuth_lb_prefixW γa _ C $$ Hcap HC
  ihave %p2 := capAuth_lb_prefixW γa _ C' $$ Hcap HC'
  imod Hclose $$ [Hcap] with -
  · inext; iexists A₀; iframe HA₀; iexact Hcap
  imod srvReqLogLb_of_rlogLb γr.raft E' hE0 A₀ $$ Hrl HA₀ with ⟨%Lc, #HLc, %heqv⟩
  ihave #HL' := HL
  iunfold srvReqLogLb at HL' HLc
  ihave %Hcmp := mono_list_lb_valid γr.raft.raft.log L Lc $$ HL' HLc
  have hS : auth.bootState :: admStates γr.kv A₀ = srvHist γr.kv Lc := by
    unfold srvHist; rw [admStates_eqv γr.raft γr.kv A₀ Lc heqv hc]
  rw [hS] at p1 p2
  have hj' := prefix_getElem?_some p1 hC
  have hi' := prefix_getElem?_some p2 hC'
  rcases hist_floor_witness γr.kv L Lc i j st Hcmp hi' hj' hij with hst | ⟨L', hLL', hL'c, hst⟩
  · imodintro
    iexists L
    iframe HL
    ipureintro; exact ⟨hL, hst⟩
  · imodintro
    iexists L'
    isplitl []
    · ipureintro; exact ⟨hL.trans hLL', hst⟩
    iunfold srvReqLogLb
    iapply (monoListLbOwn_le L' hL'c)
    iexact HLc

/-- **R3, proved** (see the file header). -/
theorem authFloorV_M_law_holds : authFloorV_M.law (GF := GF) := by
  intro s E γr Γ mid L₀ hM hk hh hr
  have hT : ∀ (N : CoPset), N ⊆ (⊤ : CoPset) := fun _ _ _ => CoPset.mem_full
  iintro ⟨#Hrd, #HL0⟩
  ihave ⟨#Hrl, #Hkv, #Htie⟩ := isServerReadM_tie s E γr $$ Hrd
  imod kvInvOn_c0 γr.raft γr.kv ⊤ (hT _) $$ Hkv with %hc
  ihave #HL0' : srvReqLogLb γr.raft L₀ $$ [HL0]
  · iunfold srvReqLogLb; rw [hr]; iexact HL0
  imod srvRLogLb_of_reqLogLb γr.raft ⊤ (hT _) (hT _) L₀ $$ Hrl HL0' with
    ⟨%A₀, %Lf, #HA0, #HLf, %Hf⟩
  obtain ⟨hL0f, hops, hai0, hlen⟩ := Hf
  imodintro
  iexists W64 (A₀.length : Int)
  isplitl []
  · iunfold committedAtLeast
    iright
    iexists A₀
    iframe HA0
    ipureintro
    rw [hai0]
    word
  iintro !> %m Hf
  unfold authFloorAt
  icases Hf with ⟨%A, %i, #HA, %Hci, #Hst⟩
  ihave %Hcmp := srvRLogLb_prefix γr.raft A₀ A $$ [HA0 HA]
  · iframe HA0 HA
  have hA0A : A₀ <+: A := by
    have h1 : A₀.length ≤ A.length := by
      have := Hci.1; rw [hai0] at this
      have h2 : uint.Z (W64 (A₀.length : Int)) = A₀.length := by word
      omega
    rcases Hcmp with h | h
    · exact h
    · rw [h.eq_of_length (Nat.le_antisymm h.length_le h1)]
      exact List.prefix_refl _
  imod srvReqLogLb_of_rlogLb γr.raft ⊤ (hT _) A $$ Hrl HA with ⟨%L, #HL, %Heqv⟩
  ihave #HLf' := HLf
  ihave #HLx := HL
  iunfold srvReqLogLb at HLf' HLx
  ihave %Hcmp2 := mono_list_lb_valid γr.raft.raft.log Lf L $$ HLf' HLx
  have hLfL : Lf <+: L := by
    have hpre := opsOf_prefix (List.IsPrefix.map EntryModel.toLE hA0A)
    rw [hops, Heqv.2.2] at hpre
    have h1 := hpre.length_le
    have h2 := opsOf_length_le (L.map EntryModel.toLE)
    simp only [List.length_map] at h1 h2
    rcases Hcmp2 with h | h
    · exact h
    · rw [h.eq_of_length (Nat.le_antisymm h.length_le (by omega))]
      exact List.prefix_refl _
  have hL0L : L₀ <+: L := hL0f.trans hLfL
  have hst : (kvRaftOfOn γr.kv.c0 γr.kv.ch0 (srvAuthSt0, γr.kv.log0, []) A).1 = kvAuth γr.kv L := by
    -- (lease timing S5 stage B) the auth state is the unmasked fold's (`kvAuth_unmasked`)
    rw [kvAuth_unmasked]
    rw [kvRaftOfOn_eqv γr.raft γr.kv.c0 γr.kv.ch0 _ A L Heqv hc]
  rw [hst]
  ihave #Hw := authFloor_wand E γr (Γ.au mid) hM hc L₀ L i hL0L $$ [Hrl Htie HL Hst]
  · iframe Hrl Htie HL Hst
  imodintro
  unfold authFloorV
  iexists L, i
  isplitr
  · ipureintro; exact ⟨hL0L, Hci.2⟩
  isplitr
  · rw [← hr]; iexact HLx
  isplitr
  · rw [← kvAuth_kvCongr hk L]; iexact Hst
  iintro !> %E' %j %st %hj #Hj
  imod Hw $$ %E' %j %st %hj Hj with ⟨%L', %HL', #HLL'⟩
  imodintro
  iexists L'
  isplitr
  · ipureintro; exact ⟨HL'.1, HL'.2.trans (kvAuth_kvCongr hk L')⟩
  iunfold srvReqLogLb at HLL'
  rw [← hr]; iexact HLL'

/-- **Server side of `Txn` with R3 discharged** (`etcdTxnSpecVOn_M` at `authFloorV_M_law_holds`). -/
theorem etcdTxnSpecVOn_M' (hrb : receiptBound GF ≤ 2 ^ 62) (T : IProp GF) [Persistent T] (s : Loc)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (cid mid : w64) (Γ : DistView)
    (hM : E.authMode = .on (Γ.au mid)) (hk : kvCongr ρ.kv Γ.kv) (hh : ρ.kv.hist = Γ.kv.hist)
    (hr : ρ.raft.raft.log = Γ.kv.rlog) (hkr : kvCongr γr.kv Γ.kv) (hhr : γr.kv.hist = Γ.kv.hist)
    (hrr : γr.raft.raft.log = Γ.kv.rlog) :
    ∀ md t Φ Ψe, memberWV T Γ mid ∗ isServerReadM true s E γr ∗ etcdTxnSpecVOn Γ mid md t Φ Ψe ⊢
      |={⊤}=> client.etcdTxnSpecOnW T E ρ γr cid mid md t (fun m => iprop(|={⊤}=> Φ m)) Ψe :=
  etcdTxnSpecVOn_M hrb authFloorV_M_law_holds T s E ρ γr cid mid Γ hM hk hh hr hkr hhr hrr

end floor

end authon
end etcd_dist
end EtcdGrove
end Perennial
