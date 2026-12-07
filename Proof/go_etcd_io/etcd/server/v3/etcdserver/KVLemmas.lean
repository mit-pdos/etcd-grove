/-
**The KV ghost state's updates** (unit T1, 2026-10-14; unit T2, 2026-10-15: the whole state;
`notes/decisions.md`, "Every KV operation as a persistent atomic update on the whole state"): the
persistent updates the server hands raft are built from the KV invariant (`kvInv`,
`InvRequest.lean`), which they keep:

- `kv_prop_au`: a proposal's (`srvPropAu1`), for a request with no KV write, or a client's plain
  write (a put, a delete, a transaction: firing the client's `kvOpAu` at the commit, the state
  stepped by `kvOpStep`);
- `kv_qinv`: the server's result predicates, of the KV model of the log, are ones the server's
  two logs agree on (`srvQInv`; 2026-10-27, `kvModel_eqv`); (`kv_noop_au`, raft's own entries'
  standing update, is gone with raft's node API: its fillers commit without the client);
- `kv_read_compose`: one read update (`srvReadAu`) for a list of clients' read updates
  (`kvReadAu`), fired in turn at every firing (`readQs`: their results), and `readQs_get`, a
  client's own result out of the list.

Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvRequest
public import Spec.google_golang_org.protobuf.proto.MarshalIRR

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Iris.Std go_etcd_io.etcd.server.v3.etcdserver

/-! ## Pure facts of the model at the server's start -/

section pureStart
variable [GooseExts]

/-- The model of a committed log is not empty (the start log is not). -/
theorem kvModel_ne_nil (γk : KVNames) (L : List EntryModel) (h : γk.log0 ≠ []) :
    kvModel γk L ≠ [] := by
  intro he
  apply h
  have hp := kvModel_extends γk L
  rw [he] at hp
  exact List.prefix_nil.1 hp

/-- **A request's entry steps the state** by its request (`kvReqStep`), at the start's chain,
above the consistent index (unit T3, L3a: any request, the table too), after a log with no
`AuthEnable` (N1b-2: the fold's auth state is still disabled, so every check passes). -/
theorem kvModel_snoc_state (γk : KVNames) (L : List EntryModel) (e : EntryModel)
    (rq : apply.IRRModel) (hch : γk.ch0 = apply.alarmChain false false false)
    (h0 : γk.log0 ≠ []) (ht : e.typ = W32 0) (hd : e.data ≠ [])
    (hdec : apply.irrDecode e.data = some rq) (hidx : uint.Z γk.c0 < uint.Z e.index)
    (hL : noAuthEnable γk.c0 L) (hrv : apply.dispatchKind rq ≠ .leaseRevoke) :
    kvModelSt γk (L ++ [e]) = kvReqStep rq (kvModelSt γk L) := by
  have hs : (kvFold γk (L ++ [e])).2 = kvEntrySt γk.c0 γk.ch0 (kvFold γk L).2 e := by
    rw [kvFold_snoc γk L e (not_revokeSkipped_of_dec hdec hrv)]; exact kvEntryOn_snd_disabled _ _ _ e (kvFold_off γk L hL).1
  have h1 : kvModel γk (L ++ [e]) = kvEntry γk.c0 γk.ch0 (kvLeases γk L) (kvModel γk L) e := by
    unfold kvModel; rw [hs]; rfl
  have h2 : kvLeases γk (L ++ [e]) = kvTable γk.c0 γk.ch0 (kvLeases γk L) e := by
    unfold kvLeases; rw [hs]; rfl
  unfold kvModelSt
  rw [h1, h2, hch, kvEntry_base γk.c0 _ _ e rq ht hd hdec hidx,
    kvTable_base γk.c0 _ e rq ht hd hdec hidx]
  exact kvStateOf_backendLog _ rq _ (kvModel_ne_nil γk L h0)

/-- **A plain committed log's state has no lease** (unit T3, L3a). -/
theorem kvModelSt_plain (γk : KVNames) (L : List EntryModel) (h : plainLogM .none L) :
    kvModelSt γk L = kvStateOf (kvModel γk L) := by
  unfold kvModelSt
  rw [kvLeases_offM γk L h, kvTableOf_plainM _ _ _ (claimMaskFrom_forall h (fun _ _ _ hd => absurd rfl hd))]

/-- A write-free entry keeps the model's log. -/
theorem kvModel_snoc_nonwrite (γk : KVNames) (L : List EntryModel) (e : EntryModel)
    (h : e.data = [] ∨ e.typ ≠ W32 0 ∨ ∀ rq, apply.irrDecode e.data = some rq →
      ¬ writeKind (apply.dispatchKind rq)) :
    kvModel γk (L ++ [e]) = kvModel γk L := by
  unfold kvModel; rw [kvFold_snoc γk L e (not_revokeSkipped_of_nonwrite h), kvEntryOn_snd_nonwrite _ _ _ e h]

/-- A write-free entry keeps the model's lease table (unit T3, L3a). -/
theorem kvLeases_snoc_nonwrite (γk : KVNames) (L : List EntryModel) (e : EntryModel)
    (h : e.data = [] ∨ e.typ ≠ W32 0 ∨ ∀ rq, apply.irrDecode e.data = some rq →
      ¬ writeKind (apply.dispatchKind rq)) :
    kvLeases γk (L ++ [e]) = kvLeases γk L := by
  unfold kvLeases; rw [kvFold_snoc γk L e (not_revokeSkipped_of_nonwrite h), kvEntryOn_snd_nonwrite _ _ _ e h]

/-- A write-free entry keeps the model's state (unit T3, L3a). -/
theorem kvModelSt_snoc_nonwrite (γk : KVNames) (L : List EntryModel) (e : EntryModel)
    (h : e.data = [] ∨ e.typ ≠ W32 0 ∨ ∀ rq, apply.irrDecode e.data = some rq →
      ¬ writeKind (apply.dispatchKind rq)) :
    kvModelSt γk (L ++ [e]) = kvModelSt γk L := by
  unfold kvModelSt; rw [kvModel_snoc_nonwrite γk L e h, kvLeases_snoc_nonwrite γk L e h]

end pureStart

/-! ## The model reads only the requested entries (2026-10-27) -/

section opsModel
variable [GooseExts]

/-- **A requested entry's effect** on the model's state, above the consistent index. -/
def kvOpSt (ch : apply.Chain) (s : mvcc.Log × LeaseTable) (x : LogEntry) :
    mvcc.Log × LeaseTable :=
  kvEntrySt (W64 0) ch s ⟨x.term, W64 1, x.type, x.data⟩

theorem kvEntrySt_above (c₀ : w64) (ch : apply.Chain) (s : mvcc.Log × LeaseTable)
    (m : EntryModel) (h : uint.Z c₀ < uint.Z m.index) :
    kvEntrySt c₀ ch s m = kvOpSt ch s m.toLE := by
  have h1 : decide (uint.Z c₀ < uint.Z m.index) = true := decide_eq_true h
  have h2 : decide (uint.Z (W64 0) < uint.Z (W64 1)) = true := by decide
  unfold kvOpSt kvEntrySt kvEntry kvTable EntryModel.toLE
  simp only [h1, h2]

theorem kvEntrySt_filler (c₀ : w64) (ch : apply.Chain) (s : mvcc.Log × LeaseTable)
    (m : EntryModel) (h : m.toLE.isFiller) : kvEntrySt c₀ ch s m = s := by
  obtain ⟨hd, ht⟩ := h
  simp only [EntryModel.toLE] at hd ht
  unfold kvEntrySt kvEntry kvTable
  simp [ht, hd]

theorem kvEntrySt_emptyV2 (c₀ : w64) (ch : apply.Chain) (s : mvcc.Log × LeaseTable)
    (m : EntryModel) (h : m.toLE.isEmptyV2) : kvEntrySt c₀ ch s m = s := by
  obtain ⟨-, ht⟩ := h
  simp only [EntryModel.toLE] at ht
  have h0 : ¬ m.typ = W32 0 := by rw [ht]; decide
  unfold kvEntrySt kvEntry kvTable
  rw [if_neg h0, if_neg h0]

theorem kvRaftSt_ops (c₀ : w64) (ch : apply.Chain) :
    ∀ (A : List EntryModel) (s : mvcc.Log × LeaseTable),
      (∀ m ∈ A, uint.Z c₀ < uint.Z m.index) →
      kvRaftSt c₀ ch s A = (opsOf (A.map EntryModel.toLE)).foldl (kvOpSt ch) s
  | [], _, _ => rfl
  | m :: A, s, h => by
    have hA : ∀ m' ∈ A, uint.Z c₀ < uint.Z m'.index := fun m' hm' => h m' (List.mem_cons_of_mem _ hm')
    unfold kvRaftSt
    rw [List.foldl_cons]
    by_cases hf : m.toLE.isFiller
    · rw [kvEntrySt_filler c₀ ch s m hf]
      have : opsOf ((m :: A).map EntryModel.toLE) = opsOf (A.map EntryModel.toLE) := by
        simp [opsOf, hf]
      rw [this]
      exact kvRaftSt_ops c₀ ch A s hA
    by_cases hv : m.toLE.isEmptyV2
    · rw [kvEntrySt_emptyV2 c₀ ch s m hv]
      have : opsOf ((m :: A).map EntryModel.toLE) = opsOf (A.map EntryModel.toLE) := by
        simp [opsOf, hv]
      rw [this]
      exact kvRaftSt_ops c₀ ch A s hA
    · rw [kvEntrySt_above c₀ ch s m (h m (List.mem_cons_self ..))]
      have : opsOf ((m :: A).map EntryModel.toLE) =
          m.toLE :: opsOf (A.map EntryModel.toLE) := by
        simp [opsOf, hf, hv]
      rw [this, List.foldl_cons]
      exact kvRaftSt_ops c₀ ch A _ hA

/-- Every entry of a log consecutive after `ai₀` is above a consistent index at most `ai₀`. -/
theorem srvIdxOkW_above (ai₀ c₀ : w64) (A : List EntryModel) (h : srvIdxOkW ai₀ A)
    (hc : uint.Z c₀ ≤ uint.Z ai₀) : ∀ m ∈ A, uint.Z c₀ < uint.Z m.index := by
  intro m hm
  obtain ⟨n, hn⟩ := List.getElem?_of_mem hm
  have := (h n m hn).1
  omega

/-! ### The fold reads only the requested entries (2026-10-27; moved from `KVAuthModel`, N1b-2) -/

/-- **A requested entry's effect** on the mode-`on` model's state, above the consistent index. -/
def kvOpOn (ch : apply.Chain) (s : OnState) (x : LogEntry) : OnState :=
  kvEntryOn (W64 0) ch s ⟨x.term, W64 1, x.type, x.data⟩

theorem kvEntryOn_above (c₀ : w64) (ch : apply.Chain) (s : OnState)
    (m : EntryModel) (h : uint.Z c₀ < uint.Z m.index) :
    kvEntryOn c₀ ch s m = kvOpOn ch s m.toLE := by
  have h1 : decide (uint.Z c₀ < uint.Z m.index) = true := decide_eq_true h
  have h2 : uint.Z (W64 0) < uint.Z (W64 1) := by decide
  have h3 : decide (uint.Z (W64 0) < uint.Z (W64 1)) = true := by decide
  unfold kvOpOn kvEntryOn kvEntry kvTable EntryModel.toLE
  simp only [h, h2, h1, h3, true_and]

theorem kvEntryOn_filler (c₀ : w64) (ch : apply.Chain) (s : OnState)
    (m : EntryModel) (hf : m.toLE.isFiller) : kvEntryOn c₀ ch s m = s := by
  obtain ⟨hd, ht⟩ := hf
  simp only [EntryModel.toLE] at hd ht
  unfold kvEntryOn kvEntry kvTable
  simp [hd]

theorem kvEntryOn_emptyV2 (c₀ : w64) (ch : apply.Chain) (s : OnState)
    (m : EntryModel) (hv : m.toLE.isEmptyV2) : kvEntryOn c₀ ch s m = s := by
  obtain ⟨-, ht⟩ := hv
  simp only [EntryModel.toLE] at ht
  have h0 : ¬ m.typ = W32 0 := by rw [ht]; decide
  have h0' : ¬ (m.typ = W32 0 ∧ m.data ≠ []) := fun h => h0 h.1
  unfold kvEntryOn kvEntry kvTable
  simp only [if_neg h0', if_neg h0]

theorem kvRaftOfOn_ops (c₀ : w64) (ch : apply.Chain) :
    ∀ (A : List EntryModel) (s : OnState),
      (∀ m ∈ A, uint.Z c₀ < uint.Z m.index) →
      kvRaftOfOn c₀ ch s A = (opsOf (A.map EntryModel.toLE)).foldl (kvOpOn ch) s
  | [], _, _ => rfl
  | m :: A, s, h => by
    have hA : ∀ m' ∈ A, uint.Z c₀ < uint.Z m'.index := fun m' hm' => h m' (List.mem_cons_of_mem _ hm')
    unfold kvRaftOfOn
    rw [List.foldl_cons]
    by_cases hf : m.toLE.isFiller
    · rw [kvEntryOn_filler c₀ ch s m hf]
      have : opsOf ((m :: A).map EntryModel.toLE) = opsOf (A.map EntryModel.toLE) := by
        simp [opsOf, hf]
      rw [this]
      exact kvRaftOfOn_ops c₀ ch A s hA
    by_cases hv : m.toLE.isEmptyV2
    · rw [kvEntryOn_emptyV2 c₀ ch s m hv]
      have : opsOf ((m :: A).map EntryModel.toLE) = opsOf (A.map EntryModel.toLE) := by
        simp [opsOf, hv]
      rw [this]
      exact kvRaftOfOn_ops c₀ ch A s hA
    · rw [kvEntryOn_above c₀ ch s m (h m (List.mem_cons_self ..))]
      have : opsOf ((m :: A).map EntryModel.toLE) =
          m.toLE :: opsOf (A.map EntryModel.toLE) := by
        simp [opsOf, hf, hv]
      rw [this, List.foldl_cons]
      exact kvRaftOfOn_ops c₀ ch A _ hA

/-- The claim's step on a raft entry (lease timing S5 stage B): `claimStep` at an entry above the start, which
reads only its type and data (as `kvOpOn` reads `kvEntryOn`). -/
def claimStepLE (c : w64) (x : LogEntry) : w64 := claimStep (W64 0) c ⟨x.term, W64 1, x.type, x.data⟩

/-- A raft entry the latest claim `c` skips: `revokeSkipped` at an entry above the start. -/
def revokeSkippedLE (c : w64) (x : LogEntry) : Prop := revokeSkipped (W64 0) c ⟨x.term, W64 1, x.type, x.data⟩

open Classical in
/-- **The requested entries the fold sees**: the requested entries but the revocations their latest claim skips. -/
def dropSkippedFrom : w64 → List LogEntry → List LogEntry
  | _, [] => []
  | c, x :: l => (if revokeSkippedLE c x then [] else [x]) ++ dropSkippedFrom (claimStepLE c x) l

theorem claimStep_above (c₀ c : w64) (m : EntryModel) (h : uint.Z c₀ < uint.Z m.index) :
    claimStep c₀ c m = claimStepLE c m.toLE := by
  have h1 : uint.Z (W64 0) < uint.Z (W64 1) := by decide
  unfold claimStepLE claimStep EntryModel.toLE
  simp only [h, h1, and_true]

theorem revokeSkipped_above (c₀ c : w64) (m : EntryModel) (h : uint.Z c₀ < uint.Z m.index) :
    revokeSkipped c₀ c m ↔ revokeSkippedLE c m.toLE := by
  have h1 : uint.Z (W64 0) < uint.Z (W64 1) := by decide
  unfold revokeSkippedLE revokeSkipped EntryModel.toLE
  simp only [h, h1, true_and]

/-- A revocation is no claim: a skipped entry leaves the claim. -/
theorem claimStep_of_skipped {c₀ c : w64} {m : EntryModel} (h : revokeSkipped c₀ c m) :
    claimStep c₀ c m = c := by
  obtain ⟨ht, hd, hi, rq, hdec, hk, -⟩ := h
  unfold claimStep
  rw [if_pos ⟨ht, hd, hi⟩, hdec]
  simp [hk]

/-- An entry with no data, or not normal, leaves the claim and is not skipped. -/
theorem claimStep_of_noop {c₀ c : w64} {m : EntryModel} (h : m.data = [] ∨ m.typ ≠ W32 0) :
    claimStep c₀ c m = c ∧ ¬ revokeSkipped c₀ c m := by
  constructor
  · unfold claimStep
    rw [if_neg]
    rintro ⟨ht, hd, -⟩
    rcases h with h | h
    · exact hd h
    · exact h ht
  · rintro ⟨ht, hd, -⟩
    rcases h with h | h
    · exact hd h
    · exact h ht

/-- **The mask commutes with the requested entries** (lease timing S5 stage B): above the start, the requested
entries of the masked log are the requested entries but the skipped revocations, a function of the requested
entries alone (claims numbered by `LeasePrimary` entries, not by raft's indices). -/
theorem opsOf_claimMaskFrom (c₀ : w64) :
    ∀ (c : w64) (A : List EntryModel), (∀ m ∈ A, uint.Z c₀ < uint.Z m.index) →
      opsOf ((claimMaskFrom c₀ c A).map EntryModel.toLE) = dropSkippedFrom c (opsOf (A.map EntryModel.toLE))
  | _, [], _ => rfl
  | c, m :: A, h => by
    classical
    have hA : ∀ m' ∈ A, uint.Z c₀ < uint.Z m'.index := fun m' hm' => h m' (List.mem_cons_of_mem _ hm')
    have hm := h m (List.mem_cons_self ..)
    have ih := opsOf_claimMaskFrom c₀ (claimStep c₀ c m) A hA
    show opsOf ((maskEntry c₀ c m :: claimMaskFrom c₀ (claimStep c₀ c m) A).map EntryModel.toLE) = _
    by_cases hn : m.toLE.isFiller ∨ m.toLE.isEmptyV2
    · -- a filler or an empty v2 entry: neither side sees it, and it leaves the claim
      have hno : m.data = [] ∨ m.typ ≠ W32 0 := by
        rcases hn with ⟨hd, -⟩ | ⟨hd, -⟩
        · exact Or.inl hd
        · exact Or.inl hd
      obtain ⟨hc, hs⟩ := claimStep_of_noop (c₀ := c₀) (c := c) hno
      rw [hc] at ih
      rw [maskEntry_of_not hs, hc]
      have e1 : opsOf ((m :: A).map EntryModel.toLE) = opsOf (A.map EntryModel.toLE) := by
        rcases hn with h' | h' <;> simp [opsOf, h']
      have e2 : opsOf ((m :: claimMaskFrom c₀ c A).map EntryModel.toLE) =
          opsOf ((claimMaskFrom c₀ c A).map EntryModel.toLE) := by
        rcases hn with h' | h' <;> simp [opsOf, h']
      rw [e1, e2, ih]
    · have hf : ¬ m.toLE.isFiller := fun h' => hn (Or.inl h')
      have hv : ¬ m.toLE.isEmptyV2 := fun h' => hn (Or.inr h')
      have e1 : opsOf ((m :: A).map EntryModel.toLE) = m.toLE :: opsOf (A.map EntryModel.toLE) := by
        simp [opsOf, hf, hv]
      rw [e1]
      show _ = (if revokeSkippedLE c m.toLE then [] else [m.toLE]) ++
        dropSkippedFrom (claimStepLE c m.toLE) (opsOf (A.map EntryModel.toLE))
      rw [← claimStep_above c₀ c m hm, ← ih]
      by_cases hs : revokeSkipped c₀ c m
      · -- skipped: the masked entry is a filler, and the claim stays
        have hsLE : revokeSkippedLE c m.toLE := (revokeSkipped_above c₀ c m hm).1 hs
        have hfm : (({ m with data := [] } : EntryModel)).toLE.isFiller := ⟨rfl, hs.1⟩
        unfold maskEntry
        rw [if_pos hs, if_pos hsLE, claimStep_of_skipped hs]
        simp [opsOf, hfm]
      · have hsLE : ¬ revokeSkippedLE c m.toLE := fun h' => hs ((revokeSkipped_above c₀ c m hm).2 h')
        rw [maskEntry_of_not hs, if_neg hsLE]
        simp [opsOf, hf, hv]

/-- **The KV model of two logs with the same requested entries** is the same (2026-10-27): the
server's two logs (`srvEqv`), its start's consistent index at most the start index. -/
theorem kvFold_eqv (γ : ServerRaftNames) (γk : KVNames) (A B : List EntryModel)
    (h : srvEqv γ A B) (hc : uint.Z γk.c0 ≤ uint.Z γ.ai0) : kvFold γk A = kvFold γk B := by
  obtain ⟨hA, hB, hops⟩ := h
  have hst : kvFold γk A = kvFold γk B := by
    -- (lease timing S5 stage B) over the masks, which commute with `opsOf` (`opsOf_claimMaskFrom`)
    have hA' := srvIdxOkW_above _ _ A hA hc
    have hB' := srvIdxOkW_above _ _ B hB hc
    have hmA : ∀ m ∈ claimMask γk.c0 A, uint.Z γk.c0 < uint.Z m.index :=
      claimMaskFrom_forall hA' (fun m hm => hA' m hm)
    have hmB : ∀ m ∈ claimMask γk.c0 B, uint.Z γk.c0 < uint.Z m.index :=
      claimMaskFrom_forall hB' (fun m hm => hB' m hm)
    unfold kvFold
    rw [kvRaftOfOn_ops γk.c0 γk.ch0 _ _ hmA, kvRaftOfOn_ops γk.c0 γk.ch0 _ _ hmB]
    unfold claimMask
    rw [opsOf_claimMaskFrom _ _ A hA', opsOf_claimMaskFrom _ _ B hB', hops]
  exact hst

theorem kvModel_eqv (γ : ServerRaftNames) (γk : KVNames) (A B : List EntryModel)
    (h : srvEqv γ A B) (hc : uint.Z γk.c0 ≤ uint.Z γ.ai0) :
    kvModel γk A = kvModel γk B ∧ kvLeases γk A = kvLeases γk B := by
  have hst := kvFold_eqv γ γk A B h hc
  exact ⟨by unfold kvModel; rw [hst], by unfold kvLeases; rw [hst]⟩

end opsModel

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- An entry with data that decode to a plain request is plain. -/
theorem plainEntry_of_data (e : EntryModel) (d : List w8) (rq : apply.IRRModel)
    (hd : e.data = d) (hdec : apply.irrDecode d = some rq) (hp : plainReq rq) :
    plainEntry e := by
  intro _ _ rq' h
  rw [hd, hdec] at h
  cases h
  exact hp

/-- The KV invariant's pure facts, one entry on (`hpl`: the entry plain; M2's apply side: in the
mode, and its claims vacuous). -/
theorem kvInv_facts_snoc (γ : ServerRaftNames) (γk : KVNames) (L : List EntryModel)
    (e : EntryModel)
    (hok : plainLogM γk.lm L ∧ srvIdxOkW γ.ai0 L ∧ uint.Z γk.c0 ≤ uint.Z γ.ai0 ∧
      γk.ch0 = apply.alarmChain false false false ∧ (γk.log0 ≠ [] ∧ mvcc.LogNoLease γk.log0) ∧ cmpLogOk γk L ∧
      γk.rlog = γ.raft.log ∧ γ.raft.authOn = false ∧ kvLogSmall γk L)
    (hidx' : srvIdxOkW γ.ai0 (L ++ [e])) (hpl : plainEntry e) (hsz : L.length + 1 < 2 ^ 61) :
    plainLogM γk.lm (L ++ [e]) ∧ srvIdxOkW γ.ai0 (L ++ [e]) ∧
      uint.Z γk.c0 ≤ uint.Z γ.ai0 ∧
      γk.ch0 = apply.alarmChain false false false ∧ (γk.log0 ≠ [] ∧ mvcc.LogNoLease γk.log0) ∧
      cmpLogOk γk (L ++ [e]) ∧ γk.rlog = γ.raft.log ∧ γ.raft.authOn = false ∧
      kvLogSmall γk (L ++ [e]) := by
  obtain ⟨hplog, -, hc0, hch, h0, hcl, hrl, hao, hsm⟩ := hok
  refine ⟨?_, hidx', hc0, hch, h0, cmpLogOk_snoc γk L e hcl (cmpEntryOk_plain γk L e hpl), hrl,
    hao, kvLogSmall_snoc γk L e hsm hsz⟩
  rw [plainLogM_append]
  refine ⟨hplog, fun m hm => ?_⟩
  rw [List.mem_singleton] at hm
  subst hm
  exact plainEntryM_of _ _ hpl

/-- **The workload facts, one entry on** (D19c): the entry of a good shape, its id claimed. -/
theorem kvWork_snoc (cfg : SrvRaft) (γk : KVNames) (L : List EntryModel) (e : EntryModel)
    (hs : entryShape γk.lm e) (hc : e.typ ≠ W32 0 → ccPolOk cfg e.data) (hk : entryPutsOk e)
    (ha : attrEntryOk cfg.cfg e) (wl : Option KVWl) (hw : ∀ w, wl = some w → entryInW w e) :
    ⊢ kvWork (GF := GF) cfg γk L -∗ entryClaim γk.ids e -∗ kvWlIs γk wl -∗ kvWork cfg γk (L ++ [e]) := by
  iintro Hw #He #Hpin
  iunfold kvWork at Hw
  icases Hw with ⟨%Hsh, #Hcl, %wl0, #Hpin0, %Hwl0⟩
  ihave %Hag := kvWlIs_agree γk wl0 wl $$ Hpin0 Hpin
  subst Hag
  iunfold kvWork
  isplitr
  · ipureintro
    obtain ⟨hs0, hc0, hk0, hl0, ha0⟩ := Hsh
    refine ⟨?_, fun m hm => ?_, logPutsOk_snoc L e hk0 hk, hl0,
      (attrLogOk_append _ _ _).2 ⟨ha0, fun m hm => by rw [List.mem_singleton] at hm; subst hm; exact ha⟩⟩
    · rw [logShape_append]
      refine ⟨hs0, fun m hm => ?_⟩
      rw [List.mem_singleton] at hm; subst hm; exact hs
    · rw [List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | hm
      · exact hc0 m hm
      · subst hm; exact hc
  isplitr
  · iapply BigSepL.bigSepL_snoc.2
    iframe Hcl He
  · iexists wl0; iframe Hpin0; ipureintro; exact kvWlOk_snoc Hwl0 hw

/-- `kvWork_snoc` for an entry within every shape (a conf change, an empty entry, a request of neither a
put's nor a transaction's kind): the pin read off the invariant. -/
theorem kvWork_snoc' (cfg : SrvRaft) (γk : KVNames) (L : List EntryModel) (e : EntryModel)
    (hs : entryShape γk.lm e) (hc : e.typ ≠ W32 0 → ccPolOk cfg e.data) (hk : entryPutsOk e)
    (ha : attrEntryOk cfg.cfg e) (hw : ∀ w, entryInW w e) :
    ⊢ kvWork (GF := GF) cfg γk L -∗ entryClaim γk.ids e -∗ kvWork cfg γk (L ++ [e]) := by
  iintro #Hw #He
  ihave #Hpin : iprop(∃ wl, kvWlIs (GF := GF) γk wl) $$ []
  · iunfold kvWork at Hw
    icases Hw with ⟨-, -, %wl0, #Hpin0, -⟩
    iexists wl0; iexact Hpin0
  icases Hpin with ⟨%wl, #Hpin⟩
  iapply (kvWork_snoc cfg γk L e hs hc hk ha wl (fun w _ => hw w)) $$ Hw He Hpin

/-- **A KV certificate's revision, on the requested log** (item 6, review rounds 5-6; since the
client's `kv.Compact`, 2026-10-31, the step from a member's certificate to `kvRevLb`,
`kvRevLb_of_srvRevLb`): a KV certificate of a log longer than `r` gives a lower bound `L₀` of the
server's log of requested entries whose model has the revision (given the invariant's
`c0 ≤ ai0`, which `kvModel_eqv` needs). At the caller's mask: it opens the certificates' invariant
and the server's raft log's, never the KV invariant. -/
theorem kvCert_reqLb (γ : ServerRaftNames) (γk : KVNames) (E : CoPset)
    (hE1 : ↑kvcN ⊆ E) (hE2 : ↑srvRaftN ⊆ E) (r : w64) :
    ⊢ kvCertInv (GF := GF) γ γk -∗ srvRaftLogInv γ -∗
      iprop(∃ l : mvcc.Log, kvCert γk l ∗ ⌜sint.Z r < l.length⌝) ={E}=∗
      ∃ L₀, srvReqLogLb γ L₀ ∗
        ⌜uint.Z γk.c0 ≤ uint.Z γ.ai0 → sint.Z r < (kvModel γk L₀).length⌝ := by
  iintro #Hci #Hrl #Hr
  icases Hr with ⟨%l, #Hc, %Hl⟩
  ihave #Hci' := Hci
  iunfold kvCertInv at Hci'
  iunfold kvCert at Hc
  icases Hc with (%h | #He)
  · -- one of the start's two revisions: below the start log's (at least two revisions)
    iinv Hci' with >Hi Hclose
    icases Hi with ⟨%C, %hi, %Lb, HC, Hhi', #HLb, %Hok⟩
    imod Hclose $$ [HC Hhi'] with -
    · inext; iexists C, hi, Lb; iframe HC Hhi' HLb; ipureintro; exact Hok
    imod srvReqLogLb_nil γ with #H0
    imodintro
    iexists []
    iframe H0
    ipureintro
    intro _
    have h0 : kvModel γk [] = γk.log0 := rfl
    rw [h0]
    have := Hok.2
    omega
  · -- an element of the map: the model of a committed raft log, read as requested entries
    iinv Hci' with >Hi Hclose
    icases Hi with ⟨%C, %hi, %Lb, HC, Hhi', #HLb, %Hok⟩
    ihave %Hm := ghost_map_lookup $$ HC He
    imod Hclose $$ [HC Hhi'] with -
    · inext; iexists C, hi, Lb; iframe HC Hhi' HLb; ipureintro; exact Hok
    obtain ⟨-, -, -, A, hA, hm⟩ := Hok.1 _ _ Hm
    ihave #HA := srvRLogLb_mono γ A Lb hA $$ HLb
    imod (srvReqLogLb_of_rlogLb γ E hE2 A) $$ Hrl HA with ⟨%L₀, #HL0, %Heqv⟩
    imodintro
    iexists L₀
    iframe HL0
    ipureintro
    intro hc
    rw [← (kvModel_eqv γ γk A L₀ Heqv hc).1, hm]
    exact Hl

/-- **The commit step (G4): a compaction proposal's update** over the KV invariant (`reqPropOk`'s
compaction form: the cluster's mode on, in M2's scope, of a good shape, at a reached revision `r`),
for data claimed under the request's id, as `kv_prop_auW`'s arms.
The entry leaves the model (a compaction is no write: `kvModelSt_snoc_nonwrite`), is plain in the
mode (`plainLogM`), and its claim (`cmpEntryOk`) is the leading step's bound, placed below the
committed log. The result is `True`. -/
theorem kv_prop_au_cmp (γ : ServerRaftNames) (γk : KVNames) (d : List w8)
    (rq : apply.IRRModel) (hdec : apply.irrDecode d = some rq) (hk : apply.irrPutsLe etcdKeyMax rq)
    (id : w64) (γf : GName) (hid : apply.irrId rq = some id)
    (ha : attrIdOk γ.raft.cfg rq) (E : CoPset) (hE1 : ↑kvcN ⊆ E) (hE2 : ↑srvRaftN ⊆ E)
    (r : w64) (hr : rq.compaction = some r)
    (hform : compactPropOk rq ∧ rqShape γk.lm rq) :
    ⊢ kvInv (GF := GF) γ γk -∗ kvCertInv γ γk -∗ srvRaftLogInv γ -∗
      idClaim γk.ids id d γf -∗ idRegd γk.ids id -∗ kvRevLbZ γk (sint.Z r + γk.cret) ={E}=∗
      srvPropAu1 γ d (fun _ => iprop(True)) := by
  have Hdisj := kvN_raftN
  iintro #Hinv #Hci #Hrl #Hcl #Hreg #Hr
  iunfold kvRevLbZ at Hr
  icases Hr with ⟨%L₀, #HL0, %HL0r⟩
  imodintro
  unfold srvPropAu1
  iauintro
  unfold atomic_acc
  iunfold kvInv at Hinv
  icases Hinv with ⟨#Hinv, #HinvSh⟩
  have HkvM := kvMainN_sub
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%L, HL, Hσ, %Hok, #Hw, HG⟩
  -- the revision's bound, on the cluster's requested log (the invariant's tie), below the log
  have hrl : γk.rlog = γ.raft.log := Hok.2.2.2.2.2.2.1
  ihave #HL0' : srvReqLogLb γ L₀ $$ []
  · unfold srvReqLogLb; rw [← hrl]; iexact HL0
  icases srvReqLogLb_prefix γ L L₀ $$ [$HL $HL0'] with ⟨HL, %Hpre⟩
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hmask
  iexists L
  iframe HL
  isplit
  · iintro HL
    imod Hmask with -
    imod Hclose $$ [HL Hσ HG] with -
    · inext; iexists L; iframe HL Hσ Hw HG; ipureintro; exact Hok
    imodintro
    itrivial
  · iintro %e ⟨%He, HL⟩
    imod Hmask with -
    obtain ⟨het, hed, hidx, hsz⟩ := He
    have hidx' := srvIdxOkW_snoc γ.ai0 L e Hok.2.1 hidx (Or.inl het)
    have hent : kvModelSt γk (L ++ [e]) = kvModelSt γk L := by
      apply kvModelSt_snoc_nonwrite
      right; right
      intro rq' h
      rw [hed, hdec] at h
      cases h
      exact compactPropOk_nonwrite rq hform.1
    -- the entry's claim: its revision one of the model's before it
    have hclaim : cmpEntryOk γk L e := by
      intro _ _ rq' h _
      rw [hed, hdec] at h
      cases h
      refine ⟨hform.1, fun r' hr' => ?_⟩
      rw [hr] at hr'
      cases hr'
      have h1 := HL0r
      have h2 := (kvModel_prefix γk L₀ L Hpre).length_le
      omega
    -- plain in the mode: a compaction in M2's scope
    have hplain : plainEntryM γk.lm e := by
      intro _ _ rq' h
      rw [hed, hdec] at h
      cases h
      exact Or.inr (Or.inl hform.1)
    have hsh : entryShape γk.lm e :=
      ⟨fun _ => Or.inr ⟨rq, by rw [hed]; exact hdec, ⟨id, hid⟩, hform.2⟩, fun h => absurd het h⟩
    ihave #Hecl : entryClaim γk.ids e $$ []
    · iunfold entryClaim
      iright
      iexists rq, id, γf, γk.ids.key
      rw [hed]
      iunfold idClaim at Hcl
      iframe Hcl Hreg
      ipureintro; exact ⟨hdec, hid⟩
    ihave #Hw' := kvWork_snoc' γ.raft γk L e hsh (fun h => absurd het h)
      (entryPutsOk_of_data e d rq hed hdec hk) (attrEntryOk_of _ e d rq hed hdec ha)
      (fun w => entryInW_of_data w e d rq hed hdec
        (reqInW_of_nonwrite w rq (compactPropOk_nonwrite rq hform.1))) $$ Hw Hecl
    ihave Hgo := grantIdOwn_cmp (GF := GF) γk rq hform.1
    ihave HG := kvGrantIds_snoc γk L e d rq het hed hdec $$ HG Hgo
    imod Hclose $$ [HL Hσ HG] with -
    · inext
      iexists L ++ [e]
      rw [hent]
      iframe HL Hσ Hw' HG
      ipureintro
      obtain ⟨hpl, -, hc0, hch, h0, hcl, hrl', hao, hsm⟩ := Hok
      refine ⟨fun m hm => ?_, hidx', hc0, hch, h0, cmpLogOk_snoc γk L e hcl hclaim, hrl', hao,
        kvLogSmall_snoc γk L e hsm (by omega)⟩
      rw [List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | hm
      · exact hpl m hm
      · subst hm; exact hplain
    imodintro
    iintro !>
    itrivial

/-- **A write proposal's update, from the KV invariant** (see the file header): since D19c
(2026-10-18) for data claimed under the request's id (`idClaim`), which the invariant keeps with
the request's shape (`reqPropOkW`'s `rqShape`). -/
theorem kv_prop_auW (γ : ServerRaftNames) (γk : KVNames) (d : List w8) (rq : apply.IRRModel)
    (Qr : List EntryModel → IProp GF) (hd : d ≠ []) (hdec : apply.irrDecode d = some rq)
    (hk : apply.irrPutsLe etcdKeyMax rq)
    (id : w64) (γf : GName) (hid : apply.irrId rq = some id)
    (ha : attrIdOk γ.raft.cfg rq) (E : CoPset) (hE : ↑kvN ⊆ E) :
    ⊢ kvInv (GF := GF) γ γk -∗ idClaim γk.ids id d γf -∗ idRegd γk.ids id -∗ reqPropOkW γk rq Qr ={E}=∗
      srvPropAu1 γ d Qr := by
  have Hdisj := kvN_raftN
  iintro #Hinv #Hcl #Hreg Hok
  -- the entry's workload facts, whichever case
  have hsh : ∀ e : EntryModel, e.typ = W32 0 → e.data = d → rqShape γk.lm rq → entryShape γk.lm e := by
    intro e het hed hs
    refine ⟨fun _ => Or.inr ⟨rq, by rw [hed]; exact hdec, ⟨id, hid⟩, hs⟩, fun h => absurd het h⟩
  ihave #Hecl : iprop(∀ e : EntryModel, ⌜e.data = d⌝ -∗ entryClaim γk.ids e) $$ []
  · iintro %e %hed
    iunfold entryClaim
    iright
    iexists rq, id, γf, γk.ids.key
    rw [hed]
    iunfold idClaim at Hcl
    iframe Hcl Hreg
    ipureintro; exact ⟨hdec, hid⟩
  iunfold reqPropOkW at Hok
  icases Hok with (%Hno | ⟨%op, %Q, %Hop, ⟨%wl, #Hpin, %Hwl⟩, #Hau⟩ | ⟨%op, %Q, %γc, %Hop, ⟨%wl, #Hpin, %Hwl⟩, Hau⟩)
  · -- no KV write
    obtain ⟨hplain, hnw, hshape, hQr⟩ := Hno
    subst hQr
    imodintro
    unfold srvPropAu1
    iauintro
    unfold atomic_acc
    iunfold kvInv at Hinv
    icases Hinv with ⟨#Hinv, #HinvSh⟩
    have HkvM := kvMainN_sub
    iinv Hinv with >Hi Hclose
    icases Hi with ⟨%L, HL, Hσ, %Hok, #Hw, HG⟩
    isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
    iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
    iintro Hmask
    iexists L
    iframe HL
    isplit
    · iintro HL
      imod Hmask with -
      imod Hclose $$ [HL Hσ HG] with -
      · inext; iexists L; iframe HL Hσ Hw HG; ipureintro; exact Hok
      imodintro
      itrivial
    · iintro %e ⟨%He, HL⟩
      imod Hmask with -
      obtain ⟨het, hed, hidx, hsz⟩ := He
      have hidx' := srvIdxOkW_snoc γ.ai0 L e Hok.2.1 hidx (Or.inl het)
      have hent : kvModelSt γk (L ++ [e]) = kvModelSt γk L := by
        apply kvModelSt_snoc_nonwrite
        right; right
        intro rq' h
        rw [hed, hdec] at h
        cases h
        exact hnw
      ihave #Hw' := kvWork_snoc' γ.raft γk L e (hsh e het hed hshape)
        (fun h => absurd het h) (entryPutsOk_of_data e d rq hed hdec hk) (attrEntryOk_of _ e d rq hed hdec ha)
        (fun w => entryInW_of_data w e d rq hed hdec (reqInW_of_nonwrite w rq hnw)) $$ Hw (Hecl $$ %e %hed)
      ihave Hgo := grantIdOwn_plain (GF := GF) γk rq hplain
      ihave HG := kvGrantIds_snoc γk L e d rq het hed hdec $$ HG Hgo
      imod Hclose $$ [HL Hσ HG] with -
      · inext
        iexists L ++ [e]
        rw [hent]
        iframe HL Hσ Hw' HG
        ipureintro
        exact kvInv_facts_snoc γ γk L e Hok hidx' (plainEntry_of_data _ d rq hed hdec hplain) (by omega)
      imodintro
      iintro !>
      itrivial
  · -- a plain write, with its client's update
    obtain ⟨hplain, hop, hshape, hQr⟩ := Hop
    subst hQr
    iunfold kvOpAu at Hau
    iunfold kvAu at Hau
    imodintro
    unfold srvPropAu1
    iauintro
    unfold atomic_acc
    iunfold kvInv at Hinv
    icases Hinv with ⟨#Hinv, #HinvSh⟩
    have HkvM := kvMainN_sub
    iinv Hinv with >Hi Hclose
    icases Hi with ⟨%L, HL, Hσ, %Hok, #Hw, HG⟩
    imod kvShare_open γk (⊤ \ ↑srvRaftN) Hdisj $$ HinvSh with ⟨Hso, Hsb⟩
    ihave Hacc := aupd_aacc $$ Hau
    unfold atomic_acc
    imod Hacc with Hacc
    isimp only [texist_cons, texist_nil, Std.Tele.app, ULift.down] at Hacc
    icases Hacc with ⟨%σ, Hc, Hucl⟩
    iunfold etcdKV at Hc
    ihave %Hag := ghostVar_agree γk.st _ _ _ _ $$ Hσ Hc
    -- (C): a client's half refutes a granting cluster
    ihave %Hlg := kvSt_client_lg γk _ _ $$ Hso Hσ Hc
    isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
    imodintro
    iexists L
    iframe HL
    isplit
    · iintro HL
      icases Hucl with ⟨Habort, -⟩
      imod Habort $$ [Hc] with -
      · iunfold etcdKV; iexact Hc
      imod Hsb $$ Hso with -
      imod Hclose $$ [HL Hσ HG] with -
      · inext; iexists L; iframe HL Hσ Hw HG; ipureintro; exact Hok
      imodintro
      itrivial
    · iintro %e ⟨%He, HL⟩
      icases Hucl with ⟨-, Hcommit⟩
      isimp only [tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at Hcommit
      obtain ⟨het, hed, hidx, hsz⟩ := He
      have hidx' := srvIdxOkW_snoc γ.ai0 L e Hok.2.1 hidx (Or.inl het)
      imod ghostVar_update_halves (kvOpStep op σ) γk.st _ _ $$ Hσ Hc with ⟨Hσ, Hc⟩
      imod Hcommit $$ [Hc] with #HQ
      · iunfold etcdKV; isplitl [Hc]
        · iexact Hc
        · ipureintro; rw [← Hag]; exact kvRoom_model γk L Hok.2.2.2.2.2.2.2.2
      have hdata : e.data ≠ [] := by rw [hed]; exact hd
      have hidxe : uint.Z γk.c0 < uint.Z e.index := by
        have := Hok.2.2.1
        omega
      have hst : kvModelSt γk (L ++ [e]) = kvOpStep op σ := by
        rw [kvModel_snoc_state γk L e rq Hok.2.2.2.1 Hok.2.2.2.2.1.1 het hdata
          (by rw [hed]; exact hdec) hidxe (noAuthEnable_of_plainLogM _ L Hok.1)
          (fun h => by rcases hplain.2 with h' | h' | h' | h' | h' <;> rw [h'] at h <;> cases h), Hag]
        unfold kvReqStep; rw [hop]
      ihave #Hw' := kvWork_snoc γ.raft γk L e (hsh e het hed hshape)
        (fun h => absurd het h) (entryPutsOk_of_data e d rq hed hdec hk) (attrEntryOk_of _ e d rq hed hdec ha)
        wl (fun w hw => entryInW_of_data w e d rq hed hdec (Hwl w hw)) $$ Hw (Hecl $$ %e %hed) Hpin
      ihave Hgo := grantIdOwn_plain (GF := GF) γk rq hplain
      ihave HG := kvGrantIds_snoc γk L e d rq het hed hdec $$ HG Hgo
      imod Hsb $$ Hso with -
      imod Hclose $$ [HL Hσ HG] with -
      · inext
        iexists L ++ [e]
        rw [hst]
        iframe HL Hσ Hw' HG
        ipureintro
        exact kvInv_facts_snoc γ γk L e Hok hidx' (plainEntry_of_data _ d rq hed hdec hplain) (by omega)
      imodintro
      iintro !>
      rw [← kvModelSt_plain γk L (KVNames.lm_of_lg_false Hlg ▸ Hok.1), Hag]
      iexact HQ
  · -- (D21 M6) a plain write, with its client's update fired at most once, the result left at
    -- its token
    obtain ⟨hplain, hop, hshape, hQr⟩ := Hop
    subst hQr
    iunfold kvOpAu1 at Hau
    iunfold kvAu1 at Hau
    imodintro
    unfold srvPropAu1
    iauintro
    unfold atomic_acc
    iunfold kvInv at Hinv
    icases Hinv with ⟨#Hinv, #HinvSh⟩
    have HkvM := kvMainN_sub
    iinv Hinv with >Hi Hclose
    icases Hi with ⟨%L, HL, Hσ, %Hok, #Hw, HG⟩
    imod kvShare_open γk (⊤ \ ↑srvRaftN) Hdisj $$ HinvSh with ⟨Hso, Hsb⟩
    ihave Hacc := aupd_aacc $$ Hau
    unfold atomic_acc
    imod Hacc with Hacc
    isimp only [texist_cons, texist_nil, Std.Tele.app, ULift.down] at Hacc
    icases Hacc with ⟨%σ, Hc, Hucl⟩
    iunfold etcdKV at Hc
    ihave %Hag := ghostVar_agree γk.st _ _ _ _ $$ Hσ Hc
    -- (C): a client's half refutes a granting cluster
    ihave %Hlg := kvSt_client_lg γk _ _ $$ Hso Hσ Hc
    isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
    imodintro
    iexists L
    iframe HL
    isplit
    · iintro HL
      icases Hucl with ⟨Habort, -⟩
      imod Habort $$ [Hc] with Hau
      · iunfold etcdKV; iexact Hc
      imod Hsb $$ Hso with -
      imod Hclose $$ [HL Hσ HG] with -
      · inext; iexists L; iframe HL Hσ Hw HG; ipureintro; exact Hok
      imodintro
      iexact Hau
    · iintro %e ⟨%He, HL⟩
      icases Hucl with ⟨-, Hcommit⟩
      isimp only [tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at Hcommit
      obtain ⟨het, hed, hidx, hsz⟩ := He
      have hidx' := srvIdxOkW_snoc γ.ai0 L e Hok.2.1 hidx (Or.inl het)
      imod ghostVar_update_halves (kvOpStep op σ) γk.st _ _ $$ Hσ Hc with ⟨Hσ, Hc⟩
      imod Hcommit $$ [Hc] with HQ
      · iunfold etcdKV; isplitl [Hc]
        · iexact Hc
        · ipureintro; rw [← Hag]; exact kvRoom_model γk L Hok.2.2.2.2.2.2.2.2
      imod kvRes_alloc γc Q σ _ $$ HQ with #HQ
      have hdata : e.data ≠ [] := by rw [hed]; exact hd
      have hidxe : uint.Z γk.c0 < uint.Z e.index := by
        have := Hok.2.2.1
        omega
      have hst : kvModelSt γk (L ++ [e]) = kvOpStep op σ := by
        rw [kvModel_snoc_state γk L e rq Hok.2.2.2.1 Hok.2.2.2.2.1.1 het hdata
          (by rw [hed]; exact hdec) hidxe (noAuthEnable_of_plainLogM _ L Hok.1)
          (fun h => by rcases hplain.2 with h' | h' | h' | h' | h' <;> rw [h'] at h <;> cases h), Hag]
        unfold kvReqStep; rw [hop]
      ihave #Hw' := kvWork_snoc γ.raft γk L e (hsh e het hed hshape)
        (fun h => absurd het h) (entryPutsOk_of_data e d rq hed hdec hk) (attrEntryOk_of _ e d rq hed hdec ha)
        wl (fun w hw => entryInW_of_data w e d rq hed hdec (Hwl w hw)) $$ Hw (Hecl $$ %e %hed) Hpin
      ihave Hgo := grantIdOwn_plain (GF := GF) γk rq hplain
      ihave HG := kvGrantIds_snoc γk L e d rq het hed hdec $$ HG Hgo
      imod Hsb $$ Hso with -
      imod Hclose $$ [HL Hσ HG] with -
      · inext
        iexists L ++ [e]
        rw [hst]
        iframe HL Hσ Hw' HG
        ipureintro
        exact kvInv_facts_snoc γ γk L e Hok hidx' (plainEntry_of_data _ d rq hed hdec hplain) (by omega)
      imodintro
      iintro !>
      rw [← kvModelSt_plain γk L (KVNames.lm_of_lg_false Hlg ▸ Hok.1), Hag]
      iexact HQ

/-- **A client's update refutes a granting cluster** (the `Serve_dist`-cone change 1 (a), 2026-12-07):
beside the KV invariant, a client's update (`kvAu1G`) opened once and aborted shows `γk.lg = false`
(`kvSt_client_lg`: in a granting cluster the invariant and the share invariant own the state's two
halves). What refutes a leased transaction asked with auth off at the revocable mode
(`txnPermit_of_falseI`). -/
theorem kvAu1G_lg (γ : ServerRaftNames) (γk : KVNames) (f : KVState → KVState)
    (G Q : KVState → IProp GF) (E : CoPset) (hE : ⊤ \ ↑srvRaftN ⊆ E) :
    ⊢ kvInv (GF := GF) γ γk -∗ kvAu1G γk f G Q ={E}=∗ kvAu1G γk f G Q ∗ ⌜γk.lg = false⌝ := by
  have Hdisj := kvN_raftN
  have HkvM := kvMainN_sub
  have hkv : (↑kvN : CoPset) ⊆ E := fun p hp => hE p (Hdisj p hp)
  have hkvM : (↑kvMainN : CoPset) ⊆ E := fun p hp => hkv p (HkvM p hp)
  have hsub : ((⊤ \ ↑srvRaftN) \ ↑kvN : CoPset) ⊆ E \ ↑kvN := by
    intro p hp
    rw [Iris.Std.LawfulSet.mem_diff] at hp ⊢
    exact ⟨hE p hp.1, hp.2⟩
  iintro #Hinv Hau
  iunfold kvInv at Hinv
  icases Hinv with ⟨#Hinv, #HinvSh⟩
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%L, HL, Hσ, %Hok, #Hw, HG⟩
  imod kvShare_open γk E hkv $$ HinvSh with ⟨Hso, Hsb⟩
  imod (fupd_mask_subseteq hsub) with Hmask
  iunfold kvAu1G at Hau
  ihave Hacc := aupd_aacc $$ Hau
  unfold atomic_acc
  imod Hacc with Hacc
  isimp only [texist_cons, texist_nil, Std.Tele.app, ULift.down] at Hacc
  icases Hacc with ⟨%σ, Hc, Hucl⟩
  iunfold etcdKV at Hc
  ihave %Hlg := kvSt_client_lg γk _ _ $$ Hso Hσ Hc
  icases Hucl with ⟨Habort, -⟩
  imod Habort $$ [Hc] with Hau
  · iunfold etcdKV; iexact Hc
  imod Hmask with -
  imod Hsb $$ Hso with -
  imod Hclose $$ [HL Hσ HG] with -
  · inext; iexists L; iframe HL Hσ Hw HG; ipureintro; exact Hok
  imodintro
  isplitl [Hau]
  · iunfold kvAu1G
    isimp only [texist_cons, texist_nil, Std.Tele.app, ULift.down]
    iexact Hau
  ipureintro; exact Hlg


/-! ### SPIKE (#90, deposited updates): the deposits' invariant, stubbed -/

/-- SPIKE: the deposits' namespace, `kvMainN`'s sibling inside `kvN` (so outside a client update's
mask `(⊤ ∖ srvRaftN) ∖ kvN`). -/
def kvDepN : Namespace := kvN .@ "dep"

theorem kvDepN_sub : (↑kvDepN : CoPset) ⊆ ↑kvN := nclose_subseteq kvN "dep"

theorem kvDepN_kvMainN : (↑kvDepN : CoPset) ⊆ ⊤ \ ↑kvMainN :=
  mask_ndot_ne' kvN "dep" "main" (by decide)

/-- SPIKE: lease `id`'s deposited update (Upamanyu's design, #90 7475305595): the revocation's
client-style update, told the expiry evidence when it fires. -/
def depositAU (γk : KVNames) (id : w64) : IProp GF :=
  iprop(∃ Q : KVState → IProp GF,
    kvAu1G γk (kvOpStep (.leaseRevoke id)) (fun _ => expiryEv γk id) Q)

/-- SPIKE STUB: opening `kvDepInv` (`∃ D, ghostVar γk.dep ½ D ∗ [∗map] id ↦ _ ∈ D, depositAU id`, its
other half in `kvInv` with `dom D` the live revocable ids) and taking out `D[id]`, from the KV invariant
(which would hold `kvDepInv`); the closing puts back `D` without `id`. The bookkeeping (that `id ∈ dom D`
at an effective revocation, the halves' update) is the stub's. -/
theorem kvDep_take (γ : ServerRaftNames) (γk : KVNames) (id : w64) (E : CoPset)
    (hE : ↑kvDepN ⊆ E) :
    ⊢ kvInv (GF := GF) γ γk ={E, E \ ↑kvDepN}=∗
      ▷ depositAU γk id ∗ (|={E \ ↑kvDepN, E}=> True) := by
  sorry -- SPIKE STUB

/-- **A grant proposal's update, from the KV invariant** (the lease-grant stage's §2.7, 2026-11-03,
the user's (C)): in a cluster that grants leases, the invariant owns the KV state's ghost variable
whole (since the no-mode plan's N3 m4 through `kvShare_open`: its half and the share invariant's), so it steps it to the model of the log with the entry (no client's update); the
entry is plain in the modes (`plainEntryM`'s grant disjunct), of a good shape, claims nothing
(`cmpEntryOk`: no compaction). The result is `True`. (The lease-expiry stage's X7, 2026-11-04:)
likewise a revocation in the revocable mode (`plainEntryM`'s revocation disjunct). (The lease-expiry
plan's E3 (b):) The commit deposits the grant's generated id's claim right (`grantIdOwn`) in the
invariant's `kvGrantIds`. -/
theorem kv_prop_au_grant (γ : ServerRaftNames) (γk : KVNames) (d : List w8)
    (rq : apply.IRRModel) (hdec : apply.irrDecode d = some rq) (hk : apply.irrPutsLe etcdKeyMax rq)
    (id : w64) (γf : GName) (hid : apply.irrId rq = some id)
    (E : CoPset) (hE : ↑kvN ⊆ E)
    (hform : (grantPropOk γk.lm rq ∨ revokePropOk γk.lm rq) ∧ rqShape γk.lm rq) :
    ⊢ kvInv (GF := GF) γ γk -∗ idClaim γk.ids id d γf -∗ idRegd γk.ids id -∗ grantIdOwn γk rq -∗
      revokeEvOwn γk rq ={E}=∗
      srvPropAu1 γ d (fun _ => iprop(True)) := by
  have Hdisj := kvN_raftN
  -- (SPIKE) the masks of the deposit's firing
  have hdepE : (↑kvDepN : CoPset) ⊆ (⊤ \ ↑srvRaftN) \ ↑kvMainN := by
    intro p hp
    rw [Iris.Std.LawfulSet.mem_diff]
    exact ⟨Hdisj p (kvDepN_sub p hp), (Iris.Std.LawfulSet.mem_diff.1 (kvDepN_kvMainN p hp)).2⟩
  have hsub : ((⊤ \ ↑srvRaftN) \ ↑kvN : CoPset) ⊆ ((⊤ \ ↑srvRaftN) \ ↑kvMainN) \ ↑kvDepN := by
    intro p hp
    rw [Iris.Std.LawfulSet.mem_diff] at hp
    rw [Iris.Std.LawfulSet.mem_diff, Iris.Std.LawfulSet.mem_diff]
    exact ⟨⟨hp.1, fun h => hp.2 (kvMainN_sub p h)⟩, fun h => hp.2 (kvDepN_sub p h)⟩
  have hlm : γk.lm ≠ .none := by
    rcases hform.1 with hg | hr
    · exact hg.1
    · rw [hr.1]; decide
  have hlg : γk.lg = true := KVNames.lg_true_of_lm hlm
  have hkk : apply.dispatchKind rq = .leaseGrant ∨ apply.dispatchKind rq = .leaseRevoke := by
    rcases hform.1 with hg | hr
    · exact Or.inl hg.2.1
    · exact Or.inr hr.2.1
  iintro #Hinv #Hcl #Hreg Hgo Hev
  imodintro
  unfold srvPropAu1
  iauintro
  unfold atomic_acc
  ihave #Hinv0 := Hinv
  iunfold kvInv at Hinv
  icases Hinv with ⟨#Hinv, #HinvSh⟩
  have HkvM := kvMainN_sub
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%L, HL, Hσ, %Hok, #Hw, HG⟩
  imod kvShare_open γk (⊤ \ ↑srvRaftN) Hdisj $$ HinvSh with ⟨Hso, Hsb⟩
  iunfold kvShareOwn at Hso
  icases Hso with (%h | ⟨%σs, Hs⟩)
  · rw [hlg] at h; cases h
  ihave %Hags := ghostVar_agree γk.st _ _ _ _ $$ Hσ Hs
  subst Hags
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hmask
  iexists L
  iframe HL
  isplit
  · iintro HL
    imod Hmask with -
    imod Hsb $$ [Hs] with -
    · iunfold kvShareOwn; iright; iexists kvModelSt γk L; iexact Hs
    imod Hclose $$ [HL Hσ HG] with -
    · inext; iexists L; iframe HL Hσ Hw HG; ipureintro; exact Hok
    imodintro
    iframe Hgo Hev
  · iintro %e ⟨%He, HL⟩
    imod Hmask with -
    obtain ⟨het, hed, hidx, hsz⟩ := He
    have hidx' := srvIdxOkW_snoc γ.ai0 L e Hok.2.1 hidx (Or.inl het)
    -- (SPIKE) the KV state's halves stepped to the log with the entry: an expiry revocation that
    -- takes effect fires the lease's deposit (`kvDepInv`, stubbed), with the credit and evidence its
    -- proposal handed (`revokeEvOwn`); any other entry steps the share's half, as before
    ihave Hσ' : iprop(|={(⊤ \ ↑srvRaftN) \ ↑kvN, (⊤ \ ↑srvRaftN) \ ↑kvMainN}=>
        ghostVar γk.st (1 : Qp).half (kvModelSt γk (L ++ [e]))) $$ [Hσ Hs Hsb Hev]
    · rcases Classical.em (∃ lid, rqExpiryId rq = some lid ∧
          kvModelSt γk (L ++ [e]) = kvOpStep (.leaseRevoke lid) (kvModelSt γk L)) with hfire | hfire
      · obtain ⟨lid, hx, hst⟩ := hfire
        ihave ⟨Hlc, #HGe⟩ := (revokeEvOwn_some γk rq lid hx).1 $$ Hev
        -- the share back, unchanged (it goes with the design)
        imod Hsb $$ [Hs] with -
        · iunfold kvShareOwn; iright; iexists kvModelSt γk L; iexact Hs
        -- `kvDepInv` opened, `D[lid]` taken, its later stripped by the credit
        imod kvDep_take γ γk lid ((⊤ \ ↑srvRaftN) \ ↑kvMainN) hdepE $$ Hinv0 with ⟨Hdep, Hdcl⟩
        imod lc_fupd_elim_later (E := ((⊤ \ ↑srvRaftN) \ ↑kvMainN) \ ↑kvDepN) $$ Hlc Hdep with Hdep
        iunfold depositAU at Hdep
        icases Hdep with ⟨%Qd, Hau⟩
        iunfold kvAu1G at Hau
        -- fired at its mask `(⊤ ∖ srvRaftN) ∖ kvN`
        imod (fupd_mask_subseteq hsub) with Hmask2
        ihave Hacc := aupd_aacc $$ Hau
        unfold atomic_acc
        imod Hacc with Hacc
        isimp only [texist_cons, texist_nil, Std.Tele.app, ULift.down] at Hacc
        icases Hacc with ⟨%σ, Hc, Hucl⟩
        iunfold etcdKV at Hc
        ihave %Hag := ghostVar_agree γk.st _ _ _ _ $$ Hσ Hc
        subst Hag
        icases Hucl with ⟨-, Hcommit⟩
        isimp only [tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at Hcommit
        imod ghostVar_update_halves (kvModelSt γk (L ++ [e])) γk.st _ _ $$ Hσ Hc with ⟨Hσ, Hc⟩
        imod Hcommit $$ [Hc] with -
        · iunfold etcdKV
          rw [← hst]
          iframe Hc HGe
          ipureintro; exact kvRoom_model γk L Hok.2.2.2.2.2.2.2.2
        imod Hmask2 with -
        imod Hdcl with -
        imodintro
        iexact Hσ
      · iclear Hev
        imod ghostVar_update_halves (kvModelSt γk (L ++ [e])) γk.st _ _ $$ Hσ Hs with ⟨Hσ, Hs⟩
        imod Hsb $$ [Hs] with -
        · iunfold kvShareOwn; iright; iexists kvModelSt γk (L ++ [e]); iexact Hs
        imodintro
        iexact Hσ
    imod Hσ' with Hσ
    -- no compaction: the entry claims nothing
    have hclaim : cmpEntryOk γk L e := by
      intro _ _ rq' h hkd
      rw [hed, hdec] at h
      cases h
      rcases hkk with hkk | hkk <;> rw [hkk] at hkd <;> cases hkd
    -- plain in the modes: a grant in a granting cluster
    have hplain : plainEntryM γk.lm e := by
      intro _ _ rq' h
      rw [hed, hdec] at h
      cases h
      rcases hform.1 with hg | hr
      · exact Or.inr (Or.inr (Or.inl hg))
      · exact Or.inr (Or.inr (Or.inr (Or.inl hr)))
    have hsh : entryShape γk.lm e :=
      ⟨fun _ => Or.inr ⟨rq, by rw [hed]; exact hdec, ⟨id, hid⟩, hform.2⟩, fun h => absurd het h⟩
    ihave #Hecl : entryClaim γk.ids e $$ []
    · iunfold entryClaim
      iright
      iexists rq, id, γf, γk.ids.key
      rw [hed]
      iunfold idClaim at Hcl
      iframe Hcl Hreg
      ipureintro; exact ⟨hdec, hid⟩
    ihave #Hw' := kvWork_snoc' γ.raft γk L e hsh (fun h => absurd het h)
      (entryPutsOk_of_data e d rq hed hdec hk)
      (attrEntryOk_of _ e d rq hed hdec (attrIdOk_of_kind _ rq (by rcases hkk with hkk | hkk <;> rw [hkk] <;> decide)))
      (fun w => entryInW_of_data w e d rq hed hdec
        (reqInW_of_kind w rq (by rcases hkk with hkk | hkk <;> rw [hkk] <;> decide)
          (by rcases hkk with hkk | hkk <;> rw [hkk] <;> decide)
          (by rcases hkk with hkk | hkk <;> rw [hkk] <;> decide))) $$ Hw Hecl
    ihave HG := kvGrantIds_snoc γk L e d rq het hed hdec $$ HG Hgo
    imod Hclose $$ [HL Hσ HG] with -
    · inext
      iexists L ++ [e]
      iframe HL Hσ Hw' HG
      ipureintro
      obtain ⟨hpl, -, hc0, hch, h0, hcl, hrl', hao, hsm⟩ := Hok
      refine ⟨fun m hm => ?_, hidx', hc0, hch, h0, cmpLogOk_snoc γk L e hcl hclaim, hrl', hao,
        kvLogSmall_snoc γk L e hsm (by omega)⟩
      rw [List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | hm
      · exact hpl m hm
      · subst hm; exact hplain
    imodintro
    iintro !>
    itrivial

/-- **A lease-primary claim's update, from the KV invariant** (lease timing S5 stage B, ledger 2026-12-07,
"the proposal and entry predicates admit a `LeasePrimary` request"): the claim is no write, so the commit
keeps the KV state's ghost variable (`kvModelSt_snoc_nonwrite`) and needs no client's update nor the share;
the entry is plain in every mode (`plainEntryM`'s claim disjunct), of a good shape, claims nothing. The
result is `True`. -/
theorem kv_prop_au_primary (γ : ServerRaftNames) (γk : KVNames) (d : List w8)
    (rq : apply.IRRModel) (hdec : apply.irrDecode d = some rq) (hk : apply.irrPutsLe etcdKeyMax rq)
    (id : w64) (γf : GName) (hid : apply.irrId rq = some id)
    (E : CoPset) (hE : ↑kvN ⊆ E)
    (hform : primaryPropOk rq ∧ rqShape γk.lm rq) :
    ⊢ kvInv (GF := GF) γ γk -∗ idClaim γk.ids id d γf -∗ idRegd γk.ids id ={E}=∗
      srvPropAu1 γ d (fun _ => iprop(True)) := by
  have Hdisj := kvN_raftN
  have hkk : apply.dispatchKind rq = .leasePrimary := hform.1.1
  have hnw := primaryPropOk_nonwrite rq hform.1
  iintro #Hinv #Hcl #Hreg
  imodintro
  unfold srvPropAu1
  iauintro
  unfold atomic_acc
  iunfold kvInv at Hinv
  icases Hinv with ⟨#Hinv, -⟩
  have HkvM := kvMainN_sub
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%L, HL, Hσ, %Hok, #Hw, HG⟩
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hmask
  iexists L
  iframe HL
  isplit
  · iintro HL
    imod Hmask with -
    imod Hclose $$ [HL Hσ HG] with -
    · inext; iexists L; iframe HL Hσ Hw HG; ipureintro; exact Hok
    imodintro
    itrivial
  · iintro %e ⟨%He, HL⟩
    imod Hmask with -
    obtain ⟨het, hed, hidx, hsz⟩ := He
    have hidx' := srvIdxOkW_snoc γ.ai0 L e Hok.2.1 hidx (Or.inl het)
    have hst : kvModelSt γk (L ++ [e]) = kvModelSt γk L :=
      kvModelSt_snoc_nonwrite γk L e (Or.inr (Or.inr fun rq' h => by
        rw [hed, hdec] at h; cases h; exact hnw))
    -- no compaction: the entry claims nothing
    have hclaim : cmpEntryOk γk L e := by
      intro _ _ rq' h hkd
      rw [hed, hdec] at h
      cases h
      rw [hkk] at hkd; cases hkd
    -- plain in every mode: a lease-primary claim
    have hplain : plainEntryM γk.lm e := by
      intro _ _ rq' h
      rw [hed, hdec] at h
      cases h
      exact Or.inr (Or.inr (Or.inr (Or.inr hform.1)))
    have hsh : entryShape γk.lm e :=
      ⟨fun _ => Or.inr ⟨rq, by rw [hed]; exact hdec, ⟨id, hid⟩, hform.2⟩, fun h => absurd het h⟩
    ihave #Hecl : entryClaim γk.ids e $$ []
    · iunfold entryClaim
      iright
      iexists rq, id, γf, γk.ids.key
      rw [hed]
      iunfold idClaim at Hcl
      iframe Hcl Hreg
      ipureintro; exact ⟨hdec, hid⟩
    ihave #Hw' := kvWork_snoc' γ.raft γk L e hsh (fun h => absurd het h)
      (entryPutsOk_of_data e d rq hed hdec hk)
      (attrEntryOk_of _ e d rq hed hdec (attrIdOk_of_kind _ rq (by rw [hkk]; decide)))
      (fun w => entryInW_of_data w e d rq hed hdec
        (reqInW_of_kind w rq (by rw [hkk]; decide) (by rw [hkk]; decide) (by rw [hkk]; decide))) $$ Hw Hecl
    ihave Hgo : grantIdOwn γk rq $$ []
    · iapply grantIdOwn_nonGrant (GF := GF) γk rq (by rw [hkk]; decide)
    ihave HG := kvGrantIds_snoc γk L e d rq het hed hdec $$ HG Hgo
    imod Hclose $$ [HL Hσ HG] with -
    · inext
      iexists L ++ [e]
      rw [hst]
      iframe HL Hσ Hw' HG
      ipureintro
      obtain ⟨hpl, -, hc0, hch, h0, hcl, hrl', hao, hsm⟩ := Hok
      refine ⟨fun m hm => ?_, hidx', hc0, hch, h0, cmpLogOk_snoc γk L e hcl hclaim, hrl', hao,
        kvLogSmall_snoc γk L e hsm (by omega)⟩
      rw [List.mem_append, List.mem_singleton] at hm
      rcases hm with hm | hm
      · exact hpl m hm
      · subst hm; exact hplain
    imodintro
    iintro !>
    itrivial

/-- **A proposal's update, from the KV invariant** (M2's apply side, item 6): a write proposal's
(`kv_prop_auW`), or a compaction's (`kv_prop_au_cmp`: its revision read through the certificates'
invariant and the server's raft log's before the atomic update, so the mask holds `kvcN` and
`srvRaftN` too); (the lease-grant stage, §2.7) or a grant's (`kv_prop_au_grant`). -/
theorem kv_prop_au (γ : ServerRaftNames) (γk : KVNames) (d : List w8) (rq : apply.IRRModel)
    (Qr : List EntryModel → IProp GF) (hd : d ≠ []) (hdec : apply.irrDecode d = some rq)
    (hk : apply.irrPutsLe etcdKeyMax rq) (id : w64) (γf : GName) (hid : apply.irrId rq = some id)
    (ha : attrIdOk γ.raft.cfg rq) (E : CoPset) (hE : ↑kvN ⊆ E) (hE1 : ↑kvcN ⊆ E) (hE2 : ↑srvRaftN ⊆ E) :
    ⊢ kvInv (GF := GF) γ γk -∗ kvCertInv γ γk -∗ srvRaftLogInv γ -∗ idClaim γk.ids id d γf -∗
      idRegd γk.ids id -∗ reqPropOk γk rq Qr ={E}=∗ srvPropAu1 γ d Qr := by
  iintro #Hinv #Hci #Hrl #Hcl #Hreg Hok
  iunfold reqPropOk at Hok
  icases Hok with (Hok | ⟨%Hc, %r, %hr, #Hr⟩ | ⟨%Hg, Hgo⟩ | %Hl)
  rotate_right
  · obtain ⟨hl, hs, hQ⟩ := Hl
    subst hQ
    iapply (kv_prop_au_primary γ γk d rq hdec hk id γf hid E hE ⟨hl, hs⟩) $$ Hinv Hcl Hreg
  · iapply (kv_prop_auW γ γk d rq Qr hd hdec hk id γf hid ha E hE) $$ Hinv Hcl Hreg Hok
  · obtain ⟨hcp, hs, hQ⟩ := Hc
    subst hQ
    iapply (kv_prop_au_cmp γ γk d rq hdec hk id γf hid ha E hE1 hE2 r hr ⟨hcp, hs⟩)
      $$ Hinv Hci Hrl Hcl Hreg Hr
  · obtain ⟨hg, hs, hQ⟩ := Hg
    subst hQ
    icases Hgo with ⟨Hgo, Hev⟩
    iapply (kv_prop_au_grant γ γk d rq hdec hk id γf hid E hE ⟨hg, hs⟩) $$ Hinv Hcl Hreg Hgo Hev

/-- **A result predicate of the KV model of the log is one the server's two logs agree on**
(2026-10-27): the KV invariant keeps the start's consistent index at most the start index
(`kvModel_eqv`). -/
theorem kv_qinv (γ : ServerRaftNames) (γk : KVNames) (Q : mvcc.Log → IProp GF) :
    ⊢ kvInv (GF := GF) γ γk -∗ srvQInv γ (fun L => Q (kvModel γk L)) := by
  iintro #Hinv
  iunfold srvQInv
  iintro !> %A %B %Hab #HA
  iunfold kvInv at Hinv
  icases Hinv with ⟨#Hinv, #HinvSh⟩
  have HkvM := kvMainN_sub
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%L, HL, Hσ, %Hok, #Hw, HG⟩
  imod Hclose $$ [HL Hσ HG] with -
  · inext; iexists L; iframe HL Hσ Hw HG; ipureintro; exact Hok
  imodintro
  inext
  rw [← (kvModel_eqv γ γk A B Hab Hok.2.2.1).1]
  iexact HA

/-- The result predicates `reqPropOk` admits are of the KV model of the log. -/
theorem reqPropOk_shape (γk : KVNames) (rq : apply.IRRModel) (Qr : List EntryModel → IProp GF) :
    reqPropOk (GF := GF) γk rq Qr ⊢ ⌜∃ Q : mvcc.Log → IProp GF, Qr = fun L => Q (kvModel γk L)⌝ := by
  iintro Hok
  iunfold reqPropOk at Hok
  icases Hok with (Hok | ⟨%Hc, -⟩ | ⟨%Hg, -⟩ | %Hl)
  rotate_left
  · ipureintro; exact ⟨fun _ => iprop(True), Hc.2.2⟩
  · ipureintro; exact ⟨fun _ => iprop(True), Hg.2.2⟩
  · ipureintro; exact ⟨fun _ => iprop(True), Hl.2.2⟩
  iunfold reqPropOkW at Hok
  icases Hok with (%Hno | ⟨%op, %Q, %Hop, -⟩ | ⟨%op, %Q, %γc, %Hop, -⟩)
  · ipureintro; exact ⟨fun _ => iprop(True), Hno.2.2.2⟩
  · ipureintro; exact ⟨fun l => iprop(□ Q (kvStateOf l)), Hop.2.2.2⟩
  · ipureintro; exact ⟨fun l => kvRes γc Q (kvStateOf l), Hop.2.2.2⟩

theorem reqPropOk_qinv (γ : ServerRaftNames) (γk : KVNames) (rq : apply.IRRModel)
    (Qr : List EntryModel → IProp GF) :
    reqPropOk (GF := GF) γk rq Qr ⊢ reqPropOk γk rq Qr ∗ (kvInv γ γk -∗ srvQInv γ Qr) := by
  refine (persistent_entails_left (reqPropOk_shape γk rq Qr)).trans ?_
  iintro ⟨Hok, %Hq⟩
  obtain ⟨Q, rfl⟩ := Hq
  iframe Hok
  iintro #Hinv
  iapply kv_qinv γ γk Q $$ Hinv

/-! ## Reads: one update for many clients -/

/-- Firing every registered read update at the state of `L`'s model, the KV authority's half
agreeing. -/
theorem kv_fire_reads (γk : KVNames) (L : List EntryModel) (hpl : plainLogM γk.lm L)
    (hroom : kvRoom (kvModelSt γk L)) :
    ∀ gs : List GName,
      ⊢ kvShareOwn (GF := GF) γk -∗ ghostVar γk.st (1 : Qp).half (kvModelSt γk L) -∗
        ([∗list] g ∈ gs, regOk γk g) -∗
        |={(⊤ \ ↑srvRaftN) \ ↑kvN}=> kvShareOwn γk ∗ ghostVar γk.st (1 : Qp).half (kvModelSt γk L) ∗
          readQs gs L
  | [] => by
    iintro Hso Hσ -
    imodintro
    iframe Hso Hσ
    unfold readQs
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2
    itrivial
  | g :: gs => by
    iintro Hso Hσ #Hgs
    icases (BigSepL.bigSepL_cons (Φ := fun _ g => regOk (GF := GF) γk g)).1 $$ Hgs with
      ⟨#Hg, #Hgs'⟩
    iunfold regOk at Hg
    icases Hg with ⟨%Q, #HQ, #Hd⟩
    iunfold kvDep at Hd
    icases Hd with (⟨%Q0, %HQeq, #Hau⟩ | %HQeq)
    rotate_left
    · imod kv_fire_reads γk L hpl hroom gs $$ Hso Hσ Hgs' with ⟨Hso, Hσ, #Hrest⟩
      imodintro
      iframe Hso Hσ
      unfold readQs
      iapply (BigSepL.bigSepL_cons (Φ := fun _ g => iprop(∃ Q : List EntryModel → IProp GF,
        savedPredOwn (GF := GF) g DFrac.discard Q ∗ □ Q L))).2
      isplitl []
      · iexists Q
        iframe HQ
        rw [HQeq]
        iintro !>; itrivial
      · iexact Hrest
    iunfold kvReadAu at Hau
    iunfold kvAu at Hau
    ihave Hacc := aupd_aacc $$ Hau
    unfold atomic_acc
    imod Hacc with Hacc
    isimp only [texist_cons, texist_nil, Std.Tele.app, ULift.down] at Hacc
    icases Hacc with ⟨%σ, Hc, Hucl⟩
    iunfold etcdKV at Hc
    ihave %Hag := ghostVar_agree γk.st _ _ _ _ $$ Hσ Hc
    ihave %Hlg := kvSt_client_lg γk _ _ $$ Hso Hσ Hc
    icases Hucl with ⟨-, Hcommit⟩
    isimp only [tforall_cons, tforall_nil, Std.Tele.app, ULift.down] at Hcommit
    imod Hcommit $$ [Hc] with #HQ0
    · iunfold etcdKV; isplitl [Hc]
      · iexact Hc
      · ipureintro; rw [← Hag]; exact hroom
    imod kv_fire_reads γk L hpl hroom gs $$ Hso Hσ Hgs' with ⟨Hso, Hσ, #Hrest⟩
    imodintro
    iframe Hso Hσ
    unfold readQs
    iapply (BigSepL.bigSepL_cons (Φ := fun _ g => iprop(∃ Q : List EntryModel → IProp GF,
      savedPredOwn (GF := GF) g DFrac.discard Q ∗ □ Q L))).2
    isplitl []
    · iexists Q
      iframe HQ
      rw [HQeq]
      iintro !> !>
      rw [kvStOff, ← kvModelSt_plain γk L (KVNames.lm_of_lg_false Hlg ▸ hpl), Hag]
      iexact HQ0
    · iexact Hrest

/-- The clients' results at two logs of the same KV state (2026-10-27; the deposits' state
function `F`, the auth plan's E3r). -/
theorem readQs_eqv (γk : KVNames) (F : List EntryModel → KVState) (A B : List EntryModel)
    (h : F A = F B) :
    ∀ gs : List GName,
      ⊢ ([∗list] g ∈ gs, regOk (GF := GF) γk g F) -∗ readQs gs A -∗ ▷ readQs gs B
  | [] => by
    iintro - -
    inext
    unfold readQs
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2
    itrivial
  | g :: gs => by
    iintro #Hgs #HA
    icases (BigSepL.bigSepL_cons (Φ := fun _ g => regOk (GF := GF) γk g F)).1 $$ Hgs with
      ⟨#Hg, #Hgs'⟩
    iunfold readQs at HA
    icases (BigSepL.bigSepL_cons (Φ := fun _ g => iprop(∃ Q : List EntryModel → IProp GF,
      savedPredOwn (GF := GF) g DFrac.discard Q ∗ □ Q A))).1 $$ HA with ⟨⟨%Q, #HQ, #HQA⟩, #HA'⟩
    ihave #HA'' : readQs gs A $$ []
    · iunfold readQs; iexact HA'
    ihave Hrest := readQs_eqv γk F A B h gs $$ Hgs' HA''
    iunfold regOk at Hg
    icases Hg with ⟨%Q', #HQ', #Hd⟩
    ihave #Hag := saved_pred_agree g DFrac.discard DFrac.discard Q Q' A $$ HQ HQ'
    ihave %HQ'AB : ⌜Q' A = Q' B⌝ $$ [Hd]
    · iunfold kvDep at Hd
      icases Hd with (⟨%Q0, %HQeq, -⟩ | %HQeq)
      · ipureintro; rw [HQeq]; simp only [h]
      · ipureintro; rw [HQeq]
    inext
    unfold readQs
    iapply (BigSepL.bigSepL_cons (Φ := fun _ g => iprop(∃ Q : List EntryModel → IProp GF,
      savedPredOwn (GF := GF) g DFrac.discard Q ∗ □ Q B))).2
    iframe Hrest
    iexists Q'
    iframe HQ'
    ihave #Hiff := internalEq_iff _ _ $$ Hag
    icases Hiff with ⟨Hto, -⟩
    iintro !>
    rw [← HQ'AB]
    iapply Hto $$ HQA

/-- The clients' results are ones the server's two logs agree on (2026-10-27). -/
theorem readQs_qinv (γ : ServerRaftNames) (γk : KVNames) (gs : List GName) :
    ⊢ kvInv (GF := GF) γ γk -∗ ([∗list] g ∈ gs, regOk γk g) -∗ srvQInv γ (readQs gs) := by
  iintro #Hinv #Hgs
  iunfold srvQInv
  iintro !> %A %B %Hab #HA
  iunfold kvInv at Hinv
  icases Hinv with ⟨#Hinv, #HinvSh⟩
  have HkvM := kvMainN_sub
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%L, HL, Hσ, %Hok, #Hw, HG⟩
  imod Hclose $$ [HL Hσ HG] with -
  · inext; iexists L; iframe HL Hσ Hw HG; ipureintro; exact Hok
  ihave HB := readQs_eqv γk (kvStOff γk) A B
    (by simp only [kvStOff, (kvModel_eqv γ γk A B Hab Hok.2.2.1).1]) gs $$ Hgs HA
  imodintro
  inext
  iintro !>
  iexact HB

/-- **One read update for the registered clients `gs`, from the KV invariant** (see the file
header): at every firing, every client's read update is fired in turn at the current state. -/
theorem kv_read_compose (γ : ServerRaftNames) (γk : KVNames) (gs : List GName) :
    ⊢ kvInv (GF := GF) γ γk -∗ ([∗list] g ∈ gs, regOk γk g) -∗
      srvReadAu γ (readQs gs) := by
  have Hdisj := kvN_raftN
  iintro #Hinv #Hgs
  unfold srvReadAu
  isplitr
  rotate_left
  · iapply readQs_qinv γ γk gs $$ Hinv Hgs
  iintro !>
  iauintro
  unfold atomic_acc
  iunfold kvInv at Hinv
  icases Hinv with ⟨#Hinv, #HinvSh⟩
  have HkvM := kvMainN_sub
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%L, HL, Hσ, %Hok, #Hw, HG⟩
  imod kvShare_open γk (⊤ \ ↑srvRaftN) Hdisj $$ HinvSh with ⟨Hso, Hsb⟩
  imod kv_fire_reads γk L Hok.1 (kvRoom_model γk L Hok.2.2.2.2.2.2.2.2) gs $$ Hso Hσ Hgs with ⟨Hso, Hσ, #HQs⟩
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iapply fupd_mask_intro (Std.LawfulSet.empty_subset)
  iintro Hmask
  iexists L
  iframe HL
  isplit
  · iintro HL
    imod Hmask with -
    imod Hsb $$ Hso with -
    imod Hclose $$ [HL Hσ HG] with -
    · inext; iexists L; iframe HL Hσ Hw HG; ipureintro; exact Hok
    imodintro
    itrivial
  · iintro HL
    imod Hmask with -
    imod Hsb $$ Hso with -
    imod Hclose $$ [HL Hσ HG] with -
    · inext; iexists L; iframe HL Hσ Hw HG; ipureintro; exact Hok
    imodintro
    iintro !>
    iexact HQs

/-- **A client's own result out of the list** (`n`-th registered, its result predicate `Q` at
`g`): a later for the saved predicate's agreement. -/
theorem readQs_get (gs : List GName) (L : List EntryModel) (n : Nat) (g : GName)
    (Q : List EntryModel → IProp GF) (hg : gs[n]? = some g) :
    ⊢ readQs gs L -∗ savedPredOwn g DFrac.discard Q -∗ ▷ □ Q L := by
  iintro #HQs #HQ
  iunfold readQs at HQs
  ihave Hn := (BigSepL.bigSepL_lookup (Φ := fun _ g => iprop(∃ Q : List EntryModel → IProp GF,
    savedPredOwn (GF := GF) g DFrac.discard Q ∗ □ Q L)) hg) $$ HQs
  icases Hn with ⟨%Q', #HQ', #HQL⟩
  ihave #Hag := saved_pred_agree g DFrac.discard DFrac.discard Q' Q L $$ HQ' HQ
  inext
  ihave #Hiff := internalEq_iff _ _ $$ Hag
  iintro !>
  icases Hiff with ⟨Hto, -⟩
  iapply Hto $$ HQL


/-! ## A proposal's permission through the wire -/

/-- `dispatchKind` ignores the header. -/
theorem dispatchKind_withHeader (rq : apply.IRRModel) (hm : apply.HeaderModel) :
    apply.dispatchKind (apply.withHeader rq hm) = apply.dispatchKind rq := rfl

/-- A grant id's hand-over ignores the header (the lease-expiry plan's E3 (b)). -/
theorem grantIdOwn_withHeader (γk : KVNames) (rq : apply.IRRModel) (hm : apply.HeaderModel) :
    grantIdOwn (GF := GF) γk (apply.withHeader rq hm) = grantIdOwn γk rq := by
  unfold grantIdOwn rqRevGrantId; rfl

/-- SPIKE: an expiry revocation's hand-over ignores the header. -/
theorem revokeEvOwn_withHeader (γk : KVNames) (rq : apply.IRRModel) (hm : apply.HeaderModel) :
    revokeEvOwn (GF := GF) γk (apply.withHeader rq hm) = revokeEvOwn γk rq := by
  unfold revokeEvOwn rqExpiryId; rfl

/-- **The permission's fact carries to the request the wire decodes** (`reqPropOk_wire`'s). -/
theorem attrIdOk_wire (S : GSet w64) (rq rq' : apply.IRRModel) (hm : apply.HeaderModel)
    (hw : rq' = apply.withHeader rq hm) (h : attrIdOk S rq) : attrIdOk S rq' := by
  subst hw
  exact h

/-- **A proposal's permission carries to the request the wire decodes** (the stamped one). -/
theorem reqPropOk_wire (γk : KVNames) (rq rq' : apply.IRRModel) (hm : apply.HeaderModel)
    (Qr : List EntryModel → IProp GF) (hw : rq' = apply.withHeader rq hm) :
    reqPropOk γk rq Qr ⊢ reqPropOk γk rq' Qr := by
  subst hw
  unfold reqPropOk
  iintro (H | ⟨%Hc, %r, %hr, #Hr⟩ | ⟨%Hg, Hgo⟩ | %Hl)
  rotate_left
  · -- (M2's apply side, item 6) a compaction: the header is all the wire changes
    iright; ileft
    obtain ⟨hcp, hs, hQ⟩ := Hc
    isplitr
    · ipureintro; exact ⟨hcp, hs, hQ⟩
    iexists r
    iframe Hr
    ipureintro; exact hr
  · -- (the lease-grant stage) a grant: likewise
    iright; iright; ileft
    obtain ⟨hg, hs, hQ⟩ := Hg
    isplitr
    · ipureintro; exact ⟨hg, hs, hQ⟩
    rw [grantIdOwn_withHeader, revokeEvOwn_withHeader]
    iexact Hgo
  · -- (lease timing S5 stage B) a lease-primary claim: likewise
    iright; iright; iright
    ipureintro; exact Hl
  ileft
  unfold reqPropOkW
  irevert H
  iintro (%Hno | ⟨%op, %Q, %Hop, ⟨%wl, #Hpin, %Hwl⟩, #Hau⟩ | ⟨%op, %Q, %γc, %Hop, ⟨%wl, #Hpin, %Hwl⟩, Hau⟩)
  · ileft
    obtain ⟨hp, hnw, hs, hQ⟩ := Hno
    ipureintro
    exact ⟨⟨hp.1, putgetKind_header _ _ hp.2⟩, hnw, hs, hQ⟩
  · iright; ileft
    obtain ⟨hp, hop, hs, hQ⟩ := Hop
    iexists op, Q
    iframe Hau
    isplitr
    · ipureintro
      exact ⟨⟨hp.1, putgetKind_header _ _ hp.2⟩, hop, hs, hQ⟩
    · iexists wl; iframe Hpin; ipureintro; exact Hwl
  · iright; iright
    obtain ⟨hp, hop, hs, hQ⟩ := Hop
    iexists op, Q, γc
    iframe Hau
    isplitr
    · ipureintro
      exact ⟨⟨hp.1, putgetKind_header _ _ hp.2⟩, hop, hs, hQ⟩
    · iexists wl; iframe Hpin; ipureintro; exact Hwl

/-! ### The KV logs' certificates (2026-10-14, unit T1) -/

theorem w64_len_inj (a b : Nat) (ha : a < 2 ^ 63) (hb : b < 2 ^ 63)
    (h : W64 (a : Int) = W64 (b : Int)) : a = b := by
  have h' := congrArg (fun w : w64 => uint.Z w) h
  have e1 : uint.Z (W64 (a : Int)) = a := by word
  have e2 : uint.Z (W64 (b : Int)) = b := by word
  omega

/-- **The apply thread certifies the log after an entry** (`kv_cert_step`): from its state at the
raft log `A` and the KV log `l`, the entry `m` committed after `A`, the model `l'` of `A ++ [m]`
(`l` itself, or `l` and one revision) is certified, at a length above every certified one. -/
theorem kv_cert_step (γ : ServerRaftNames) (γk : KVNames) (E : CoPset) (hE : ↑kvcN ⊆ E)
    (A : List EntryModel) (m : EntryModel) (l l' : mvcc.Log)
    (hl' : l' = kvModel γk (A ++ [m])) (hg : l' = l ∨ ∃ cs, l' = l ++ [cs])
    (hlen : l'.length < 2 ^ 63) :
    ⊢ kvCertInv (GF := GF) γ γk -∗ kvAppliedL γ γk A l -∗ srvRLogLb γ (A ++ [m]) ={E}=∗
      kvAppliedL γ γk (A ++ [m]) l' := by
  iintro #Hinv Ha #Hlb
  iunfold kvAppliedL at Ha
  icases Ha with ⟨#HA, Hhi, #Hc, %Hl⟩
  rcases hg with rfl | ⟨cs, rfl⟩
  · imodintro
    iunfold kvAppliedL
    iframe Hlb Hhi Hc
    ipureintro; exact hl'
  · iunfold kvCertInv at Hinv
    iinv Hinv with >Hi Hclose
    icases Hi with ⟨%C, %hi, %Lb, HC, Hhi', #HLb, %Hok⟩
    ihave %Hhe := ghostVar_agree γk.hi _ _ _ _ $$ Hhi Hhi'
    have hfresh : C.lookup (W64 ((l ++ [cs]).length : Int)) = none := by
      cases h : C.lookup (W64 ((l ++ [cs]).length : Int)) with
      | none => rfl
      | some l'' =>
        obtain ⟨h1, h2, h3, -⟩ := Hok.1 _ _ h
        have := w64_len_inj _ _ hlen h3 h2
        simp only [List.length_append, List.length_singleton] at this
        omega
    imod ghost_map_insert_persist _ (l ++ [cs]) hfresh $$ HC with ⟨HC, #He⟩
    imod ghostVar_update_halves (l ++ [cs]).length γk.hi _ _ $$ Hhi Hhi' with ⟨Hhi, Hhi'⟩
    ihave %Hcmp := srvRLogLb_prefix γ (A ++ [m]) Lb $$ [Hlb HLb]
    · iframe Hlb HLb
    have hold : ∀ n l2, C.lookup n = some l2 → l2.length ≤ (l ++ [cs]).length := by
      intro n l2 hn
      have := (Hok.1 n l2 hn).1
      simp only [List.length_append, List.length_singleton]
      omega
    imod Hclose $$ [HC Hhi'] with -
    · inext
      rcases Hcmp with h | h
      · iexists C.insert (W64 ((l ++ [cs]).length : Int)) (l ++ [cs]), (l ++ [cs]).length, Lb
        iframe HC Hhi' HLb
        ipureintro
        refine ⟨?_, Hok.2⟩
        intro n l2 hn
        rw [GMap.lookup_insert_Some] at hn
        rcases hn with ⟨rfl, rfl⟩ | ⟨-, hn⟩
        · exact ⟨Nat.le_refl _, rfl, hlen, A ++ [m], h, hl'.symm⟩
        · obtain ⟨-, h2, h3, A', h4, h5⟩ := Hok.1 n l2 hn
          exact ⟨hold n l2 hn, h2, h3, A', h4, h5⟩
      · iexists C.insert (W64 ((l ++ [cs]).length : Int)) (l ++ [cs]), (l ++ [cs]).length, A ++ [m]
        iframe HC Hhi' Hlb
        ipureintro
        refine ⟨?_, Hok.2⟩
        intro n l2 hn
        rw [GMap.lookup_insert_Some] at hn
        rcases hn with ⟨rfl, rfl⟩ | ⟨-, hn⟩
        · exact ⟨Nat.le_refl _, rfl, hlen, A ++ [m], List.prefix_refl _, hl'.symm⟩
        · obtain ⟨-, h2, h3, A', h4, h5⟩ := Hok.1 n l2 hn
          exact ⟨hold n l2 hn, h2, h3, A', h4.trans h, h5⟩
    imodintro
    iunfold kvAppliedL
    iframe Hlb Hhi
    isplitr
    · iunfold kvCert; iright; iexact He
    ipureintro; exact hl'

/-- **What a linearizable read reads** (2026-10-14, unit T1): a log `l` with the mode off's raft
witness (`kvNxOff`), extending the log `L₀` applied through `i`, is the KV model of a committed raft
log through an index at least `i`. (Strict M1, 2026-11-06: over the store's witness `E.Nx l`, which
`srvKVInvs` ties to `kvNxOff`, in place of mvcc's certificate `certOk`; the certificates'
invariant and the short-log case gone.) -/
theorem kv_read_log (γr : ReadNames) (E : CoPset) (i : w64) (L₀ l : mvcc.Log) (hp : L₀ <+: l) :
    ⊢ kvLogAt (GF := GF) γr i L₀ -∗ kvNxOff γr.raft γr.kv l ={E}=∗
      ∃ A, srvRLogLb γr.raft A ∗
        ⌜kvModel γr.kv A = l ∧ uint.Z i ≤ uint.Z γr.raft.ai0 + A.length⌝ := by
  iintro #Hat #Hc
  iunfold kvLogAt at Hat
  icases Hat with ⟨%AR, #HAR, %HR⟩
  iunfold kvNxOff at Hc
  icases Hc with ⟨%A', #HA', %hA'⟩
  obtain ⟨hA', -⟩ := hA'
  ihave %Hcmp := srvRLogLb_prefix γr.raft AR A' $$ [HAR HA']
  · iframe HAR HA'
  imodintro
  rcases Hcmp with h | h
  · iexists A'
    iframe HA'
    ipureintro
    exact ⟨hA', by have := h.length_le; omega⟩
  · have hk := kvModel_prefix γr.kv A' AR h
    have hk' : l <+: L₀ := by
      rw [hA', ← HR.2] at hk; exact hk
    have heq : L₀ = l := hp.eq_of_length (Nat.le_antisymm hp.length_le hk'.length_le)
    iexists AR
    iframe HAR
    ipureintro; exact ⟨by rw [← heq]; exact HR.2.symm, by omega⟩

end lemmas

end EtcdGrove
end Perennial
