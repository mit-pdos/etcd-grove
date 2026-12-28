/-
**A state between two past ones is a past one** (#102 item 7, 2026-12-22): every committed entry adds at most one
revision to the KV's log, so the log at each revision between a past state (`kvPast`) and the KV's state now is the
model of a prefix of the committed entries (`kvPast_between`). A client whose atomic update reads the KV's state
learns there only what its own ghost state says of it (the KV's invariant is in use during the update): it turns that
into `kvPast` afterwards with this law. Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.client.v3.InvServerKV

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace client

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section pure
variable [GooseExts]

/-- An entry adds at most one revision. -/
theorem kvModel_snoc_length_le (γk : KVNames) (L : List EntryModel) (e : EntryModel) :
    (kvModel γk (L ++ [e])).length ≤ (kvModel γk L).length + 1 := by
  unfold kvModel
  rw [kvFold_snoc_mask]
  split
  · omega
  · exact kvRaftOfOn_length_le γk.c0 γk.ch0 (kvFold γk L) [capEntry γk.c0 (kvAlarms γk.c0 L) e]

/-- **Every length between the start's log and the log after `L` is that of the log after a prefix of `L`.** -/
theorem kvModel_reach (γk : KVNames) (n : Nat) (h0 : γk.log0.length ≤ n) (L : List EntryModel)
    (hn : n ≤ (kvModel γk L).length) : ∃ L₀, L₀ <+: L ∧ (kvModel γk L₀).length = n := by
  generalize hk : L.length = k
  induction k generalizing L with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.1 hk
    rw [kvModel_nil] at hn
    exact ⟨[], List.nil_prefix, by rw [kvModel_nil]; omega⟩
  | succ k ih =>
    have hne : L ≠ [] := by intro h; subst h; simp at hk
    have hL := List.dropLast_concat_getLast hne
    by_cases h : n ≤ (kvModel γk L.dropLast).length
    · obtain ⟨L₀, hp, hl⟩ := ih L.dropLast h (by simp [hk])
      exact ⟨L₀, hp.trans (List.dropLast_prefix L), hl⟩
    · have h1 := kvModel_snoc_length_le γk L.dropLast (L.getLast hne)
      rw [hL] at h1
      exact ⟨L, List.prefix_rfl, by omega⟩

/-- A state with the base of a log's state and its first changes is the state of the log's prefix. -/
theorem kvStateOf_take {l : mvcc.Log} {lt : LeaseTable} {σ : KVState} {l₀ : mvcc.Log} (hne : l₀ ≠ [])
    (hp : l₀ <+: l) (hlen : l₀.length = σ.changes.length + 1) (hc : σ.compacted = 0)
    (hb : σ.base = (kvStateOf l lt).base) (hch : σ.changes <+: (kvStateOf l lt).changes) :
    σ = kvStateOf l₀ σ.leases := by
  obtain ⟨t, rfl⟩ := hp
  obtain ⟨c, l', rfl⟩ := List.exists_cons_of_ne_nil hne
  obtain ⟨cmp, base, chs, lt'⟩ := σ
  simp only [kvStateOf, List.cons_append, List.drop_succ_cons, List.drop_zero, List.length_cons,
    Nat.add_right_cancel_iff, mvcc.stateAt] at hlen hc hb hch ⊢
  have h2 : chs = l' := by
    have h3 := List.prefix_of_prefix_length_le hch (List.prefix_append l' t) (by omega)
    exact h3.eq_of_length hlen.symm
  subst h2 hc hb
  simp

end pure

section laws
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- **The KV's state now is one of its past.** -/
theorem kvPast_now (γ : ServerRaftNames) (γk : KVNames) (E : CoPset) (hE : ↑kvN ⊆ E) (σ : KVState) :
    ⊢ kvInv (GF := GF) γ γk -∗ etcdKV γk σ ={E}=∗ etcdKV γk σ ∗ kvPast γk σ := by
  iintro #Hinv Hc
  iunfold kvInv at Hinv
  icases Hinv with ⟨#Hinv, -⟩
  have HkvM := kvMainN_sub_of hE
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG⟩
  iunfold etcdKV at Hc
  ihave %Hag := ghostVar_agree γk.st _ _ _ _ $$ Hσ Hc
  have hrl := Hok.2.2.2.2.2.2.1
  iunfold srvRLog at HL
  ihave #H0 := monoListLbOwn_get γ.raft.log _ L $$ HL
  imod Hclose $$ [HL Hσ Hh HG] with -
  · inext; iexists L; iunfold srvRLog; iframe HL Hσ Hh Hw HG; ipureintro; exact Hok
  imodintro
  iunfold etcdKV
  iframe Hc
  iunfold kvPast
  iexists kvModel γk L, kvLeases γk L
  isplitl
  · iunfold kvPastLog
    iexists L
    isplitl
    · iExactEq H0; rw [hrl]
    · ipureintro; rfl
  · ipureintro; exact Hag.symm

/-- **A state between a past one and the KV's state now is one of the past**: the same compaction revision and base,
its changes between theirs. -/
theorem kvPast_between (γ : ServerRaftNames) (γk : KVNames) (E : CoPset) (hE : ↑kvN ⊆ E) (σa σ σ' : KVState)
    (hc : σ.compacted = σa.compacted) (h1 : σa.changes <+: σ.changes)
    (hb : σ.base = σ'.base) (h2 : σ.changes <+: σ'.changes) :
    ⊢ kvInv (GF := GF) γ γk -∗ kvPast γk σa -∗ etcdKV γk σ' ={E}=∗ etcdKV γk σ' ∗ kvPast γk σ := by
  iintro #Hinv #Hp Hc
  iunfold kvInv at Hinv
  icases Hinv with ⟨#Hinv, -⟩
  have HkvM := kvMainN_sub_of hE
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG⟩
  iunfold etcdKV at Hc
  ihave %Hag := ghostVar_agree γk.st _ _ _ _ $$ Hσ Hc
  iunfold kvPast at Hp
  icases Hp with ⟨%l, %lt, #Hl, %Hs⟩
  iunfold kvPastLog at Hl
  icases Hl with ⟨%La, -, %Hm⟩
  have hrl := Hok.2.2.2.2.2.2.1
  iunfold srvRLog at HL
  ihave #H0 := monoListLbOwn_get γ.raft.log _ L $$ HL
  imod Hclose $$ [HL Hσ Hh HG] with -
  · inext; iexists L; iunfold srvRLog; iframe HL Hσ Hh Hw HG; ipureintro; exact Hok
  imodintro
  iunfold etcdKV
  iframe Hc
  have hpos : 0 < γk.log0.length := List.length_pos_iff.2 Hok.2.2.2.2.2.1.1
  have h0 : γk.log0.length ≤ σ.changes.length + 1 := by
    have ha := (kvModel_extends γk La).length_le
    rw [Hm] at ha
    have hl := h1.length_le
    rw [Hs] at hl
    simp only [kvStateOf, List.length_drop] at hl
    omega
  have hn : σ.changes.length + 1 ≤ (kvModel γk L).length := by
    have hl := h2.length_le
    have hb' := (kvModel_extends γk L).length_le
    rw [← Hag] at hl
    simp only [kvStateOf, List.length_drop] at hl
    omega
  obtain ⟨L₀, hp, hlen⟩ := kvModel_reach γk _ h0 L hn
  have hst : σ = kvStateOf (kvModel γk L₀) σ.leases :=
    kvStateOf_take (l := kvModel γk L) (lt := kvLeases γk L)
      (by intro h; rw [h] at hlen; simp at hlen) (kvModel_prefix γk _ _ hp) hlen
      (by rw [hc, Hs]; rfl) (by rw [hb, ← Hag]) (by rw [Hag]; exact h2)
  iunfold kvPast
  iexists kvModel γk L₀, σ.leases
  isplitl
  · iunfold kvPastLog
    iexists L₀
    isplitl
    · iapply (monoListLbOwn_le L₀ hp)
      iExactEq H0; rw [hrl]
    · ipureintro; rfl
  · ipureintro; exact hst

end laws
end client
end EtcdGrove
end Perennial

end
