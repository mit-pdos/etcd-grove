/-
**The auth-on lease table along the committed log** (auth-lease S3a, Draft rev 5 §5: the snapshot
path carries the leases). Lean-first (no Rocq counterpart).

The mode-`on` model's table (`kvLeases`, `appliedTableM`) steps as the off table does
(`kvTable`) or not at all (an admin entry above `c₀`, a request the auth layer refuses), so the off
table's facts along a prefix (`ImageLeases.lean`: `kvTableOf_mem`, `kvTableOf_nodup`,
`kvTableOf_mono`) hold of it, and with them the two mode facts a snapshot's `Recover` takes
(`appliedTableM_mono_mem`, `appliedTableM_rev_mem`), at either auth mode.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ImageLeases
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVModelM

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section table
variable [GooseExts]

/-- **The mode-`on` table step**: unchanged, or the off table's step. -/
theorem kvEntryOn_table_eq_or (c0 : w64) (ch : apply.Chain) (s : OnState) (m : EntryModel) :
    (kvEntryOn c0 ch s m).2.2 = s.2.2 ∨ (kvEntryOn c0 ch s m).2.2 = kvTable c0 ch s.2.2 m := by
  unfold kvEntryOn
  split
  · split
    · split
      · left; rfl
      · split
        · left; rfl
        · split
          · left; rfl
          · right; rfl
    · left; rfl
  · right; rfl

/-- **A lease of the mode-`on` table after `B` was in the table before, or granted in `B`.** -/
theorem kvRaftOfOn_table_mem (c0 : w64) (ch : apply.Chain) :
    ∀ (B : List EntryModel) (s : OnState) (q : w64 × w64), q ∈ (kvRaftOfOn c0 ch s B).2.2 →
      q ∈ s.2.2 ∨ q.1 ∈ srvGrantLog B := by
  intro B
  induction B with
  | nil => intro s q h; left; exact h
  | cons m B ih =>
    intro s q h
    have hsub : ∀ u, u ∈ srvGrantLog B → u ∈ srvGrantLog (m :: B) := fun u hu => by
      obtain ⟨e, he, hd, hg⟩ := (mem_srvGrantLog B u).1 hu
      exact (mem_srvGrantLog _ u).2 ⟨e, List.mem_cons_of_mem _ he, hd, hg⟩
    rcases ih (kvEntryOn c0 ch s m) q h with h1 | h1
    · rcases kvEntryOn_table_eq_or c0 ch s m with he | he
      · rw [he] at h1; left; exact h1
      · rw [he] at h1
        rcases kvTableOf_mem c0 ch [m] s.2.2 q h1 with h2 | h2
        · left; exact h2
        · right
          obtain ⟨e, he', hd, hg⟩ := (mem_srvGrantLog _ _).1 h2
          rw [List.mem_singleton] at he'; subst he'
          exact (mem_srvGrantLog _ _).2 ⟨e, List.mem_cons_self, hd, hg⟩
    · right; exact hsub _ h1

/-- **The mode-`on` table's ids stay distinct.** -/
theorem kvRaftOfOn_table_nodup (c0 : w64) (ch : apply.Chain) :
    ∀ (B : List EntryModel) (s : OnState), s.2.2.ids.Nodup → (kvRaftOfOn c0 ch s B).2.2.ids.Nodup := by
  intro B
  induction B with
  | nil => intro s h; exact h
  | cons m B ih =>
    intro s h
    apply ih
    rcases kvEntryOn_table_eq_or c0 ch s m with he | he
    · rw [he]; exact h
    · rw [he]; exact kvTableOf_nodup c0 ch [m] s.2.2 h

/-- **In the monotone mode no lease leaves the mode-`on` table** (no revocation is admitted). -/
theorem kvRaftOfOn_table_mono (c0 : w64) (ch : apply.Chain) :
    ∀ (B : List EntryModel) (s : OnState), plainLogOn .mono B →
      ∀ p ∈ s.2.2, p ∈ (kvRaftOfOn c0 ch s B).2.2 := by
  intro B
  induction B with
  | nil => intro s _ p h; exact h
  | cons m B ih =>
    intro s hpl p hp
    apply ih _ (fun e he => hpl e (List.mem_cons_of_mem _ he))
    rcases kvEntryOn_table_eq_or c0 ch s m with he | he
    · rw [he]; exact hp
    · rw [he]
      rcases kvTable_eq_or c0 ch s.2.2 m with he' | ⟨rq, ht, hd, hdec, he'⟩
      · rw [he']; exact hp
      · rw [he']
        rcases backendTable_cases rq s.2.2 with hb | ⟨g, -, -, -, hb⟩ | ⟨id, hk, hb⟩
        · rw [hb]; exact hp
        · rw [hb]; exact List.mem_append_left _ hp
        · exfalso
          rcases hpl m List.mem_cons_self ht hd rq hdec with (((h1 | h | h | h) | h) | h)
          · have := (plainReqL_facts _ rq h1).2.2; rw [hk] at this; simp [putgetKind] at this
          · rw [h.2.1] at hk; cases hk
          · cases h.1
          · rw [h.1] at hk; cases hk
          · have := h.1; unfold apply.adminKindOk at this; rw [hk] at this; exact this
          · rw [h.1.1] at hk; cases hk

/-- `appliedTableM` across a suffix: the mode-`on` model's from the prefix's state, over the suffix
as the fold sees it (lease timing S5 stage B: masked from the prefix's claim). -/
theorem appliedTableM_true_append (γr : ReadNames) (A B : List EntryModel) :
    appliedTableM γr (A ++ B) =
      (kvRaftOfOn γr.kv.c0 γr.kv.ch0 (kvFold γr.kv (γr.raft.pre ++ A))
        (claimMaskFrom γr.kv.c0 (kvClaim γr.kv (γr.raft.pre ++ A)) B)).2.2 := by
  rw [appliedTableM_true]; unfold kvLeases kvFold kvClaim claimMask
  rw [← List.append_assoc, claimMaskFrom_append, kvRaftOfOn_append]

theorem appliedTableM_nodup (γr : ReadNames) (A : List EntryModel) :
    (appliedTableM γr A).ids.Nodup := by
  rw [appliedTableM_true]; unfold kvLeases kvFold
  exact kvRaftOfOn_table_nodup _ _ _ _ List.nodup_nil

/-- **A lease of the snapshot's table (either mode) is granted in its log** (an empty prefix). -/
theorem appliedTableM_ids_granted (γr : ReadNames) (hpre : γr.raft.pre = [])
    (A' : List EntryModel) (u : w64) (hu : u ∈ (appliedTableM γr A').ids) : u ∈ srvGrantLog A' := by
  rw [appliedTableM_true, hpre, List.nil_append] at hu
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hu
  unfold kvLeases kvFold claimMask at hq
  rcases kvRaftOfOn_table_mem _ _ _ _ q hq with h | h
  · cases h
  · exact srvGrantLog_claimMask h

/-- **The monotone mode, at either auth mode**: the mode's plain log (`plainLogM` off, `plainLogOn`
on) keeps every lease of the applied table in the snapshot's. -/
theorem appliedTableM_mono_mem (γr : ReadNames) {A A' : List EntryModel}
    (hpre : A <+: A')
    (hpl : plainLogOn .mono A') :
    ∀ p ∈ appliedTableM γr A, p ∈ appliedTableM γr A' := by
  obtain ⟨B, rfl⟩ := hpre
  have hpl' : plainLogOn .mono (A ++ B) := hpl
  intro p hp
  rw [appliedTableM_true_append]
  rw [appliedTableM_true] at hp
  exact kvRaftOfOn_table_mono _ _ _ _ (claimMaskFrom_forall
      (fun e he => hpl' e (List.mem_append_right _ he)) (fun _ _ _ hd => absurd rfl hd)) p hp

theorem appliedTableM_mono_sub (γr : ReadNames) {A A' : List EntryModel}
    (hpre : A <+: A')
    (hpl : plainLogOn .mono A') :
    ∀ id ∈ (appliedTableM γr A).ids, id ∈ (appliedTableM γr A').ids := by
  intro id h
  obtain ⟨p, hp, rfl⟩ := List.mem_map.1 h
  exact List.mem_map.2 ⟨p, appliedTableM_mono_mem γr hpre hpl p hp, rfl⟩

/-- **The revocable mode, at either auth mode** (`appliedTable_rev_mem`'s). -/
theorem appliedTableM_rev_mem (γr : ReadNames) {A A' : List EntryModel}
    (hpre : A <+: A') (hnd : (srvGrantLog A').Nodup) (q : w64 × w64)
    (hu : q.1 ∈ srvGrantLog A) (hq : q ∈ appliedTableM γr A') : q ∈ appliedTableM γr A := by
  obtain ⟨B, rfl⟩ := hpre
  rw [appliedTableM_true_append] at hq
  rcases kvRaftOfOn_table_mem _ _ _ _ q hq with h | h
  · rw [appliedTableM_true]; exact h
  · replace h := srvGrantLog_claimMask h
    exfalso
    have he : srvGrantLog (A ++ B) = srvGrantLog A ++ srvGrantLog B := by
      unfold srvGrantLog logRevGrantIds; rw [List.filter_append, List.filterMap_append]
    rw [he] at hnd
    exact (List.nodup_append.1 hnd).2.2 _ hu _ h rfl

theorem appliedTableM_granted_live (γr : ReadNames) {A A' : List EntryModel}
    (hpre : A <+: A') (hnd : (srvGrantLog A').Nodup) (u : w64)
    (hu : u ∈ srvGrantLog A) (hu' : u ∈ (appliedTableM γr A').ids) :
    u ∈ (appliedTableM γr A).ids := by
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hu'
  exact List.mem_map.2 ⟨q, appliedTableM_rev_mem γr hpre hnd q hu hq, rfl⟩

/-- (#90 lease-timing, ledger Session 61, item 2) **The mode-`on` table's TTLs are `MaxLeaseTTL` when `nx`**, from a start
table whose are and a log whose grants are (`ttlNxLog`): a lease enters the table only by a grant, at its request's TTL
(`backendTable_cases`). -/
theorem kvRaftOfOn_table_ttlNx (c0 : w64) (ch : apply.Chain) (nx : Bool) :
    ∀ (B : List EntryModel) (s : OnState), ttlNxLog nx B →
      (∀ q ∈ s.2.2, nx = true → sint.Z q.2 = 946080000) →
      ∀ q ∈ (kvRaftOfOn c0 ch s B).2.2, nx = true → sint.Z q.2 = 946080000 := by
  intro B
  induction B with
  | nil => intro s _ hs; exact hs
  | cons m B ih =>
    intro s hB hs
    apply ih (kvEntryOn c0 ch s m) (fun e he => hB e (List.mem_cons_of_mem _ he))
    intro q hq hnx
    rcases kvEntryOn_table_eq_or c0 ch s m with he | he
    · rw [he] at hq; exact hs q hq hnx
    · rw [he] at hq
      rcases kvTable_eq_or c0 ch s.2.2 m with he' | ⟨rq, ht, hd, hdec, he'⟩
      · rw [he'] at hq; exact hs q hq hnx
      · rw [he'] at hq
        rcases backendTable_cases rq s.2.2 with hb | ⟨g, hk, hg, -, hb⟩ | ⟨id, -, hb⟩
        · rw [hb] at hq; exact hs q hq hnx
        · rw [hb] at hq
          rcases List.mem_append.1 hq with hq | hq
          · exact hs q hq hnx
          · rw [List.mem_singleton] at hq
            subst hq
            exact hB m List.mem_cons_self hnx ht hd rq g hdec hk hg
        · rw [hb] at hq
          exact hs q (List.mem_filter.1 hq).1 hnx

/-- (#90 lease-timing, ledger Session 61, item 2) **The lease table of a log whose grants are at `MaxLeaseTTL` holds only
leases at it, when `nx`** (`kvRaftOfOn_table_ttlNx` over the fold's masked log: a masked entry has no data). -/
theorem kvLeases_ttlNx (γk : KVNames) (nx : Bool) (L : List EntryModel) (h : ttlNxLog nx L) :
    ∀ q ∈ kvLeases γk L, nx = true → sint.Z q.2 = 946080000 := by
  unfold kvLeases kvFold
  apply kvRaftOfOn_table_ttlNx _ _ nx _ _ _ (fun q hq => absurd hq List.not_mem_nil)
  intro m hm
  rcases mem_claimMaskFrom (c₀ := γk.c0) (c := W64 0) hm with hm' | ⟨m', -, rfl⟩
  · exact h m hm'
  · intro _ _ hd; exact absurd rfl hd

end table

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

open Iris.ProofMode in
/-- **The applied log's grant ids have no repeat**, auth on (`kv_grantLog_nodup`'s, from `kvInv`'s
`kvGrantIds`). -/
theorem kv_grantLog_nodup_on (γ : ServerRaftNames) (γk : KVNames)
    (A : List EntryModel) :
    ⊢ kvInv (GF := GF) γ γk -∗ srvRaftLogInv γ -∗ srvRLogLb γ A ={⊤}=∗
      ⌜γk.lm = .revocable → (srvGrantLog A).Nodup⌝ := by
  iintro #Hinv #Hr #HB
  iunfold kvInv at Hinv
  icases Hinv with ⟨#Hinv, -⟩
  have HkvM := kvMainN_sub
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG, Heo⟩
  imod srvRLog_lb γ (⊤ \ ↑kvMainN) srvRaftN_kvMainN
    L A $$ Hr HL HB with ⟨HL, %Hp⟩
  ihave ⟨%hnd, HG⟩ := kvGrantDepM_nodup γk L $$ HG
  imod Hclose $$ [HL Hσ Hh HG Heo] with -
  · inext; iexists L; iframe HL Hσ Hh Hw HG Heo; ipureintro; exact Hok
  imodintro
  ipureintro
  intro hlm
  have h1 := Hp.2.2.filterMap (leRevGrantId γk.lm)
  rw [filterMap_leRevGrantId_opsOf, ← logRevGrantIds_noFill γk.lm L Hp.2.1] at h1
  have hn := hnd.sublist h1.sublist
  rw [← logRevGrantIds_filter_data, hlm] at hn
  exact hn

end lemmas

end EtcdGrove
end Perennial
