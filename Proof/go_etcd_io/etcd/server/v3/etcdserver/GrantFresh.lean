/-
**A revocable-mode grant's id is fresh in the history** (auth-lease S4, the thaw of 2026-11-18 approved
by the user, option (A)): in the mode-`on` model of a log `A` from a start whose log attaches no key
to a lease, every lease attached to a key at any revision is one of `A`'s revocable-mode grant ids
(`logRevGrantIds .revocable A`), and so is every lease of the table. Since the KV invariant keeps the
log's grant ids distinct (`kvGrantIds`), a grant's id is attached to no key at any revision before its
entry: what `writeGrantG` tells a grant's update (`ProposeOn.lean`).

No compaction premise is needed: the model's log keeps every revision (`kvStateOf` has `compacted =
0`), and a compaction entry does not shorten it.

Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.KVAuthModel

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode Iris.Std go_etcd_io.etcd.server.v3.etcdserver

section pure
variable [GooseExts]

/-- **The backend's table grows only by a grant's id.** -/
theorem backendTable_ids_sub (rq : apply.IRRModel) (lt : LeaseTable) :
    ∀ i ∈ (backendTable rq lt).ids,
      i ∈ lt.ids ∨ (apply.dispatchKind rq = .leaseGrant ∧ rq.leaseGrant.map (·.id) = some i) := by
  intro i hi
  unfold backendTable at hi
  revert hi
  cases hk : apply.dispatchKind rq <;> simp only [] <;> try exact Or.inl
  case leaseGrant =>
    cases hg : rq.leaseGrant with
    | none => exact Or.inl
    | some g =>
      simp only []
      split
      · intro hi
        unfold LeaseTable.ids at hi
        rw [List.map_append, List.mem_append] at hi
        rcases hi with hi | hi
        · exact Or.inl hi
        · right
          simp only [List.map_cons, List.map_nil, List.mem_singleton] at hi
          exact ⟨trivial, by simp [hi]⟩
      · exact Or.inl
  case leaseRevoke =>
    cases rq.leaseRevoke with
    | none => exact Or.inl
    | some id =>
      simp only []
      split
      · intro hi
        left
        unfold LeaseTable.ids at hi ⊢
        obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hi
        exact List.mem_map.2 ⟨p, (List.mem_filter.1 hp).1, rfl⟩
      · exact Or.inl

/-- **The chain's table grows only by a grant's id.** -/
theorem chainTable_ids_sub (rq : apply.IRRModel) :
    ∀ (c : apply.Chain) (lt : LeaseTable), ∀ i ∈ (chainTable c rq lt).ids,
      i ∈ lt.ids ∨ (apply.dispatchKind rq = .leaseGrant ∧ rq.leaseGrant.map (·.id) = some i)
  | .backend, lt, i, hi => backendTable_ids_sub rq lt i hi
  | .auth _ c, lt, i, hi => chainTable_ids_sub rq c lt i hi
  | .quota c, lt, i, hi => chainTable_ids_sub rq c lt i hi
  | .capped c, lt, i, hi => by
    simp only [chainTable] at hi; split at hi
    · exact Or.inl hi
    · exact chainTable_ids_sub rq c lt i hi
  | .corrupt c, lt, i, hi => by
    simp only [chainTable] at hi; split at hi
    · exact Or.inl hi
    · exact chainTable_ids_sub rq c lt i hi

/-- **An entry's table grows only by its revocable-mode grant id** (`entryRevGrantId .revocable`). -/
theorem kvTable_ids_sub (c₀ : w64) (ch : apply.Chain) (lt : LeaseTable) (m : EntryModel) :
    ∀ i ∈ (kvTable c₀ ch lt m).ids, i ∈ lt.ids ∨ entryRevGrantId .revocable m = some i := by
  intro i hi
  unfold kvTable at hi
  by_cases ht : m.typ = W32 0
  · simp only [ht, ↓reduceIte] at hi
    by_cases hd : m.data = []
    · simp only [hd, ↓reduceIte] at hi; exact Or.inl hi
    · simp only [hd, ↓reduceIte] at hi
      cases hdec : apply.irrDecode m.data with
      | none => rw [hdec] at hi; exact Or.inl hi
      | some rq =>
        rw [hdec] at hi
        simp only [] at hi
        unfold dispatchTable at hi
        split at hi
        · exact Or.inl hi
        · rcases chainTable_ids_sub rq ch lt i hi with h | ⟨hk, hg⟩
          · exact Or.inl h
          · right
            unfold entryRevGrantId
            simp only [ht, ↓reduceIte, hdec, Option.bind_some]
            unfold rqRevGrantId
            simp only [hk, and_self, ↓reduceIte]
            exact hg
  · simp only [ht, ↓reduceIte] at hi; exact Or.inl hi

/-- **The mode-`on` step's table grows only by the entry's revocable-mode grant id.** -/
theorem kvEntryOn_ids_sub (c₀ : w64) (ch : apply.Chain) (s : OnState) (m : EntryModel) :
    ∀ i ∈ (kvEntryOn c₀ ch s m).2.2.ids, i ∈ s.2.2.ids ∨ entryRevGrantId .revocable m = some i := by
  intro i hi
  unfold kvEntryOn at hi
  split at hi
  · split at hi
    · split at hi
      · exact Or.inl hi
      · split at hi
        · exact Or.inl hi
        · split at hi
          · exact Or.inl hi
          · exact kvTable_ids_sub c₀ ch s.2.2 m i hi
    · exact Or.inl hi
  · exact kvTable_ids_sub c₀ ch s.2.2 m i hi

/-- **The history's leases, from the grant ids `G`**: the table's ids among `G`, the current state's
leases live in the table, and every revision's leases `0` or in `G`. -/
def histLeasesIn (G : List w64) (s : OnState) : Prop :=
  (∀ i ∈ s.2.2.ids, i ∈ G) ∧ liveSt s.2.2.ids (mvcc.stateAfter s.2.1) ∧
    ∀ r < s.2.1.length, liveSt G (mvcc.stateAt s.2.1 r)

theorem histLeasesIn_kvEntryOn (c₀ : w64) (ch : apply.Chain) (G : List w64) (s : OnState)
    (m : EntryModel) (h : histLeasesIn G s) :
    histLeasesIn (G ++ (entryRevGrantId .revocable m).toList) (kvEntryOn c₀ ch s m) := by
  obtain ⟨ht, hl, hh⟩ := h
  have hG : ∀ i ∈ G, i ∈ G ++ (entryRevGrantId .revocable m).toList :=
    fun i hi => List.mem_append_left _ hi
  have ht' : ∀ i ∈ (kvEntryOn c₀ ch s m).2.2.ids, i ∈ G ++ (entryRevGrantId .revocable m).toList := by
    intro i hi
    rcases kvEntryOn_ids_sub c₀ ch s m i hi with h | h
    · exact hG i (ht i h)
    · exact List.mem_append_right _ (by rw [h]; simp)
  have hl' := liveSt_kvEntryOn c₀ ch s m hl
  refine ⟨ht', hl', fun r hr => ?_⟩
  rcases kvEntryOn_grow c₀ ch s m with he | ⟨cs, he⟩
  · rw [he] at hr ⊢; exact liveSt_mono hG (hh r hr)
  · rw [he] at hr ⊢
    by_cases hlt : r < s.2.1.length
    · rw [mvcc.stateAt_append_lt _ _ hlt]; exact liveSt_mono hG (hh r hlt)
    · rw [mvcc.stateAt_append_ge _ _ (by omega), ← mvcc.stateAfter_append, ← he]
      exact liveSt_mono ht' hl'

theorem histLeasesIn_kvRaftOfOn (c₀ : w64) (ch : apply.Chain) :
    ∀ (A : List EntryModel) (G : List w64) (s : OnState), histLeasesIn G s →
      histLeasesIn (G ++ logRevGrantIds .revocable A) (kvRaftOfOn c₀ ch s A)
  | [], G, s, h => by simpa [logRevGrantIds, kvRaftOfOn_nil] using h
  | m :: A, G, s, h => by
    have h1 := histLeasesIn_kvEntryOn c₀ ch G s m h
    have h2 := histLeasesIn_kvRaftOfOn c₀ ch A _ _ h1
    have he : logRevGrantIds .revocable (m :: A) =
        (entryRevGrantId .revocable m).toList ++ logRevGrantIds .revocable A := by
      unfold logRevGrantIds
      cases hm : entryRevGrantId .revocable m <;> simp [hm]
    rw [he, ← List.append_assoc]
    exact h2

/-- The start: a log attaching no key to a lease, the empty table. -/
theorem histLeasesIn_start (log₀ : mvcc.Log) (h : mvcc.LogNoLease log₀) :
    histLeasesIn [] (srvAuthSt0, log₀, []) := by
  refine ⟨fun i hi => by simp [LeaseTable.ids] at hi, fun kv hkv => Or.inl
    (mvcc.stateAfter_leaseZero log₀ h kv hkv), fun r _ kv hkv => Or.inl ?_⟩
  refine mvcc.stateAfter_leaseZero (log₀.take (r + 1)) (fun cs hcs => h cs (List.mem_of_mem_take hcs))
    kv hkv

/-- **An entry with no data grants no lease** (its decoding, if any, is the empty request). -/
theorem entryRevGrantId_noData (lm : lease.Mode) (m : EntryModel) (h : m.data = []) :
    entryRevGrantId lm m = none := by
  unfold entryRevGrantId
  split
  · rw [h]
    cases hd : apply.irrDecode [] with
    | none => rfl
    | some rq =>
      obtain ⟨c, hc, -, rfl⟩ := apply.irrDecode_eq_some hd
      simp [EtcdPb.irrDecodeC, EtcdPb.irrDecodeD, Wire.decode_nil, EtcdPb.irrFold] at hc
      subst hc
      simp [rqRevGrantId, apply.irrOfC, EtcdPb.irrEmpty]
  · rfl

/-- (#90 keepAliveOnce R (3)) **A raft entry's revocable grant id** (`entryRevGrantId` through `EntryModel.toLE`). -/
def leGrantId (lm : lease.Mode) (e : LogEntry) : Option w64 :=
  if e.type = W32 0 then (apply.irrDecode e.data).bind (rqRevGrantId lm) else none

theorem entryRevGrantId_toLE (lm : lease.Mode) (m : EntryModel) :
    entryRevGrantId lm m = leGrantId lm m.toLE := rfl

/-- (#90 keepAliveOnce R (3)) **A log's grant ids are its requested entries'** (fillers and empty `ConfChangeV2`s
have no data: `entryRevGrantId_noData`). -/
theorem logRevGrantIds_opsOf (lm : lease.Mode) (A : List EntryModel) :
    logRevGrantIds lm A = (opsOf (A.map EntryModel.toLE)).filterMap (leGrantId lm) := by
  induction A with
  | nil => rfl
  | cons m A ih =>
    unfold logRevGrantIds at ih ⊢
    unfold opsOf at ih ⊢
    rw [List.map_cons, List.filter_cons]
    split
    · cases h : leGrantId lm m.toLE with
      | none =>
        rw [List.filterMap_cons_none ((entryRevGrantId_toLE lm m).trans h), List.filterMap_cons_none h, ih]
      | some x =>
        rw [List.filterMap_cons_some ((entryRevGrantId_toLE lm m).trans h), List.filterMap_cons_some h, ih]
    · rename_i hn
      have hd : m.data = [] := by
        by_cases h1 : m.toLE.isFiller
        · exact h1.1
        by_cases h2 : m.toLE.isEmptyV2
        · exact h2.1
        simp [h1, h2] at hn
      rw [List.filterMap_cons_none (entryRevGrantId_noData lm m hd), ih]

/-- (#90 keepAliveOnce R (3)) **Two logs with the same requested entries have the same grant ids.** -/
theorem logRevGrantIds_eqv (γ : ServerRaftNames) (lm : lease.Mode) (A B : List EntryModel) (h : srvEqv γ A B) :
    logRevGrantIds lm A = logRevGrantIds lm B := by
  rw [logRevGrantIds_opsOf, logRevGrantIds_opsOf, h.2.2]

/-- **The masked log's grant ids are the log's** (a masked entry has no data; lease timing S5 stage B). -/
theorem mem_logRevGrantIds_claimMask {lm : lease.Mode} {c₀ c : w64} {L : List EntryModel} {x : w64}
    (h : x ∈ logRevGrantIds lm (claimMaskFrom c₀ c L)) : x ∈ logRevGrantIds lm L := by
  unfold logRevGrantIds at *
  obtain ⟨m, hm, hx⟩ := List.mem_filterMap.1 h
  rcases mem_claimMaskFrom hm with hm' | ⟨m', -, rfl⟩
  · exact List.mem_filterMap.2 ⟨m, hm', hx⟩
  · rw [entryRevGrantId_noData lm _ rfl] at hx; cases hx

/-- **Every lease attached at any revision of the mode-`on` model of `A` is one of `A`'s
revocable-mode grant ids** (from a start whose log attaches no key to a lease). -/
theorem kvRaftOfOn_hist_leases (c₀ : w64) (ch : apply.Chain) (log₀ : mvcc.Log)
    (A : List EntryModel) (h : mvcc.LogNoLease log₀) (r : Nat)
    (hr : r < (kvRaftOfOn c₀ ch (srvAuthSt0, log₀, []) A).2.1.length)
    (kv : EtcdKv) (hkv : kv ∈ mvcc.stateAt (kvRaftOfOn c₀ ch (srvAuthSt0, log₀, []) A).2.1 r)
    (h0 : kv.lease ≠ W64 0) : kv.lease ∈ logRevGrantIds .revocable A := by
  have H := histLeasesIn_kvRaftOfOn c₀ ch A [] _ (histLeasesIn_start log₀ h)
  rw [List.nil_append] at H
  rcases H.2.2 r hr kv hkv with h' | h'
  · exact absurd h' h0
  · exact h'

/-- **A grant's id is fresh in the history of the state before its entry**: at the revocable mode,
a grant id `g` not among the committed log `L`'s grant ids is the lease of no key at any revision of
`L`'s state (`kvStateOf` of the mode-`on` model). -/
theorem kvStateOf_grant_fresh (γk : KVNames) (L : List EntryModel)
    (h0 : mvcc.LogNoLease γk.log0) (hne : γk.log0 ≠ []) (hrev : γk.lm = .revocable) (g : w64)
    (hg : g ∉ logRevGrantIds γk.lm L) :
    ∀ r ≤ (kvStateOf (kvModel γk L) (kvLeases γk L)).rev,
      ∀ kv ∈ ((kvStateOf (kvModel γk L) (kvLeases γk L)).at r).kvs,
        kv.lease ≠ W64 0 → kv.lease ≠ g := by
  intro r hr kv hkv hk0 he
  rw [kvStateOf_rev] at hr
  have hlen : 0 < (kvModel γk L).length := by
    have h1 := (kvRaftOfOn_extends γk.c0 γk.ch0 (srvAuthSt0, γk.log0, []) (claimMask γk.c0 L)).length_le
    have h2 := List.length_pos_iff.2 hne
    unfold kvModel kvFold; simp only at h1; omega
  rw [kvStateOf_at_kvs _ r hr] at hkv
  have := kvRaftOfOn_hist_leases γk.c0 γk.ch0 γk.log0 (claimMask γk.c0 L) h0 r
    (by unfold kvModel kvFold at hr hlen; omega) kv hkv hk0
  rw [hrev] at hg
  exact hg (he ▸ mem_logRevGrantIds_claimMask this)

/-- (#90 pg71) **A grant's id is fresh in the lease table before its entry**: at the revocable mode, every lease of
the fold's table is one of the log's grant ids (`histLeasesIn`'s first part). -/
theorem kvLeases_grant_fresh (γk : KVNames) (L : List EntryModel) (h0 : mvcc.LogNoLease γk.log0)
    (hrev : γk.lm = .revocable) (g : w64) (hg : g ∉ logRevGrantIds γk.lm L) : g ∉ (kvLeases γk L).ids := by
  intro hin
  have H := histLeasesIn_kvRaftOfOn γk.c0 γk.ch0 (claimMask γk.c0 L) [] _ (histLeasesIn_start γk.log0 h0)
  rw [List.nil_append] at H
  have := H.1 g (by unfold kvLeases kvFold at hin; exact hin)
  rw [hrev] at hg
  exact hg (mem_logRevGrantIds_claimMask this)

/-- (#90 pg71) **A revocable grant's lease is in the table through its entry**, at a TTL the apply accepts: the
entry steps the table by the grant (`hT`), whose id is not `0` and fresh (the log's grant ids distinct, `hnd`;
`kvLeases_grant_fresh`), so `leaseGrantOk` holds (`eoGsInvK_snocK_grant`'s `hls`). -/
theorem grant_lease_in (γk : KVNames) (L : List EntryModel) (m : EntryModel) (rq : apply.IRRModel) (op : KVOp)
    (h0 : mvcc.LogNoLease γk.log0) (hop : reqKVOp rq = some op)
    (hT : kvLeases γk (L ++ [m]) = (kvOpStep op (kvModelSt γk L)).leases)
    (hm : entryRevGrantId γk.lm m = rqRevGrantId γk.lm rq)
    (hnd : (logRevGrantIds γk.lm (L ++ [m])).Nodup)
    (hk0 : apply.dispatchKind rq = .leaseGrant → ∀ g, rq.leaseGrant = some g → g.id ≠ W64 0) :
    ∀ (id : w64) (g : apply.LeaseGrantModel), rqRevGrantId γk.lm rq = some id → rq.leaseGrant = some g →
      sint.Z g.ttl ≤ maxLeaseTTL → (id, g.ttl) ∈ kvLeases γk (L ++ [m]) := by
  intro id g hr hg httl
  have hr' := hr
  unfold rqRevGrantId at hr'
  split at hr'
  · rename_i hrk
    rw [hg] at hr'
    have hid : g.id = id := Option.some.inj hr'
    subst hid
    have hop' : op = .leaseGrant g.id g.ttl := by
      unfold reqKVOp at hop
      rw [hrk.2, hg] at hop
      exact (Option.some.inj hop).symm
    subst hop'
    have hm' : entryRevGrantId γk.lm m = some g.id := by rw [hm, hr]
    have e1 : List.filterMap (entryRevGrantId γk.lm) [m] = [g.id] := by simp [hm']
    have hnd' : (logRevGrantIds γk.lm L ++ [g.id]).Nodup := by
      have h := hnd
      unfold logRevGrantIds at h ⊢
      rw [List.filterMap_append, e1] at h
      exact h
    have hfresh : g.id ∉ logRevGrantIds γk.lm L := fun hin =>
      (List.pairwise_append.1 hnd').2.2 g.id hin g.id (List.mem_singleton_self _) rfl
    have hnot : g.id ∉ (kvModelSt γk L).leases.ids := kvLeases_grant_fresh γk L h0 hrk.1 g.id hfresh
    rw [hT]
    simp only [kvOpStep]
    rw [if_pos ⟨hk0 hrk.2 g hg, httl, hnot⟩]
    exact List.mem_append_right _ (List.mem_singleton_self _)
  · cases hr'

/-- Induction on a list of entries from its end (`claims_snoc_ind`'s, without its section's instances). -/
theorem entries_snoc_ind {Q : List EntryModel → Prop} (nil : Q []) (snoc : ∀ L m, Q L → Q (L ++ [m])) :
    ∀ L, Q L := by
  intro L
  rw [← List.reverse_reverse L]
  generalize L.reverse = K
  induction K with
  | nil => exact nil
  | cons m K ih => rw [List.reverse_cons]; exact snoc _ _ ih

/-- (#90 S8c, ledger pg70 text 4′, pg74) **A log whose claim is `ε ≠ 0` has a prefix ending at its claim's entry**
(`lastIsClaim`): the claim starts at `0` (`kvClaim γk [] = 0`) and moves by at most one per entry (`claimStep_cases`);
the move to `ε ≠ 0` does not wrap. -/
theorem lastIsClaim_pfx (γk : KVNames) (ε : Nat) (hε : ε ≠ 0) (P : List EntryModel)
    (h : uint.nat (kvClaim γk P) = ε) : ∃ Pc, Pc <+: P ∧ lastIsClaim γk Pc ε := by
  induction P using entries_snoc_ind with
  | nil =>
    exfalso
    have e0 : kvClaim γk [] = W64 0 := rfl
    rw [e0] at h
    apply hε
    rw [← h]
    rfl
  | snoc P' e ih =>
    rcases claimStep_cases γk.c0 (kvClaim γk P') e with hs | hs
    · have h' : uint.nat (kvClaim γk P') = ε := by rw [kvClaim_snoc, hs] at h; exact h
      obtain ⟨Pc, hp, hl⟩ := ih h'
      exact ⟨Pc, hp.trans (List.prefix_append _ _), hl⟩
    · refine ⟨P' ++ [e], List.prefix_refl _, h, P', e, rfl, ?_⟩
      rw [kvClaim_snoc, hs] at h
      subst h
      have hne : uint.nat (kvClaim γk P' + W64 1) ≠ 0 := hε
      word

/-- (#90 S9) **A lease out of the table stays out** along entries that do not grant it. -/
theorem kvRaftOfOn_ids_out (c₀ : w64) (ch : apply.Chain) (i : w64) :
    ∀ (B : List EntryModel) (s : OnState), i ∉ s.2.2.ids → i ∉ logRevGrantIds .revocable B →
      i ∉ (kvRaftOfOn c₀ ch s B).2.2.ids
  | [], _, h, _ => h
  | m :: B, s, h, hB => by
    have he : logRevGrantIds .revocable (m :: B) =
        (entryRevGrantId .revocable m).toList ++ logRevGrantIds .revocable B := by
      unfold logRevGrantIds
      cases hm : entryRevGrantId .revocable m <;> simp [hm]
    rw [he] at hB
    have h1 : i ∉ (kvEntryOn c₀ ch s m).2.2.ids := by
      intro hi
      rcases kvEntryOn_ids_sub c₀ ch s m i hi with h' | h'
      · exact h h'
      · exact hB (List.mem_append_left _ (by rw [h']; simp))
    exact kvRaftOfOn_ids_out c₀ ch i B _ h1 (fun h' => hB (List.mem_append_right _ h'))

/-- (#90 S9) A revocation of a lease in the table takes it out. -/
theorem kvOpStep_revoke_out (σ : KVState) (i : w64) (h : i ∈ σ.leases.ids) :
    i ∉ (kvOpStep (.leaseRevoke i) σ).leases.ids := by
  simp only [kvOpStep, if_pos h]
  intro hi
  simp [LeaseTable.ids] at hi

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

/-- (#90 S9, `expiryEvK_of_commit`'s `hgone`) **A revoked lease is gone for good**: at the revocable mode, a lease of
the table that the entry `e` revokes is in no later prefix's table whose grant ids are distinct (its grant is in the
log before `e`, `kvLeases_grant_fresh`, so no later entry grants it again). -/
theorem kvLeases_revoked_gone (γk : KVNames) (L : List EntryModel) (e : EntryModel) (lid : w64)
    (h0 : mvcc.LogNoLease γk.log0) (hrev : γk.lm = .revocable)
    (hlive : lid ∈ (kvModelSt γk L).leases.ids)
    (hst : kvModelSt γk (L ++ [e]) = kvOpStep (.leaseRevoke lid) (kvModelSt γk L)) :
    ∀ P, L ++ [e] <+: P → (logRevGrantIds γk.lm P).Nodup → lid ∉ (kvLeases γk P).ids := by
  intro P hP hnd
  have hg : lid ∈ logRevGrantIds γk.lm (L ++ [e]) := by
    rw [logRevGrantIds_snoc]
    refine List.mem_append_left _ ?_
    exact Classical.byContradiction fun hn => kvLeases_grant_fresh γk L h0 hrev lid hn hlive
  have hout : lid ∉ (kvLeases γk (L ++ [e])).ids := by
    have h1 : kvLeases γk (L ++ [e]) = (kvModelSt γk (L ++ [e])).leases := rfl
    rw [h1, hst]
    exact kvOpStep_revoke_out _ lid hlive
  obtain ⟨B, rfl⟩ := hP
  have hsplit : logRevGrantIds γk.lm (L ++ [e] ++ B) =
      logRevGrantIds γk.lm (L ++ [e]) ++ logRevGrantIds γk.lm B := by
    unfold logRevGrantIds; exact List.filterMap_append
  rw [hsplit] at hnd
  have hB : lid ∉ logRevGrantIds γk.lm B := fun h => (List.nodup_append.1 hnd).2.2 lid hg lid h rfl
  rw [hrev] at hB
  unfold kvLeases kvFold claimMask
  rw [claimMaskFrom_append, kvRaftOfOn_append]
  refine kvRaftOfOn_ids_out _ _ lid _ _ ?_ ?_
  · unfold kvLeases kvFold claimMask at hout; exact hout
  · intro h; exact hB (mem_logRevGrantIds_claimMask h)

/-- (#90 keepAliveOnce N) **A lease not live stays out while not granted again**: at the revocable mode, an id out of
the table of `A` is out of the table of `A ++ B` when `B` grants it not (`kvLeases_revoked_gone`'s last step). -/
theorem kvLeases_out_append (γk : KVNames) (A B : List EntryModel) (lid : w64) (hrev : γk.lm = .revocable)
    (hout : lid ∉ (kvLeases γk A).ids) (hB : lid ∉ logRevGrantIds γk.lm B) :
    lid ∉ (kvLeases γk (A ++ B)).ids := by
  rw [hrev] at hB
  unfold kvLeases kvFold claimMask
  rw [claimMaskFrom_append, kvRaftOfOn_append]
  refine kvRaftOfOn_ids_out _ _ lid _ _ ?_ ?_
  · unfold kvLeases kvFold claimMask at hout; exact hout
  · intro h; exact hB (mem_logRevGrantIds_claimMask h)

/-- (#90 keepAliveOnce N, `gsInvK`'s admission at a refused grant) **A lease never live has its expiry evidence**,
vacuously: a grant id of the committed log `A` (a lower bound of `γk.rlog`) live at no prefix of `A` has no promise (a
promise's witness is a committed prefix, with distinct grant ids, where it is live: below `A` excluded by `hnever`,
past it by `kvLeases_out_append`). -/
theorem expiryEvK_of_never (γk : KVNames) (A : List EntryModel) (id : w64) (hrev : γk.lm = .revocable)
    (hgA : id ∈ logRevGrantIds γk.lm A) (hnever : ∀ P, P <+: A → id ∉ (kvLeases γk P).ids) :
    monoListLbOwn (GF := GF) γk.rlog A ⊢ expiryEvK γk id := by
  iintro #Hlb
  iunfold expiryEvK
  imodintro
  iintro %_ %X Hv
  iunfold validUntilK at Hv
  icases Hv with ⟨%c, Hv⟩
  iunfold validUntilUnderK at Hv
  icases Hv with ⟨-, Hw⟩
  iunfold promiseWitK at Hw
  icases Hw with ⟨%P, #HP, %hP⟩
  ihave %hc := mono_list_lb_valid γk.rlog P A $$ HP Hlb
  rcases hc with hc | ⟨B, rfl⟩
  · exact (hnever P hc hP.2.1).elim
  · have hB : id ∉ logRevGrantIds γk.lm B := by
      have hnd := hP.2.2
      unfold logRevGrantIds at hnd hgA
      rw [List.filterMap_append] at hnd
      exact fun h => (List.nodup_append.1 hnd).2.2 id hgA id h rfl
    exact (kvLeases_out_append γk A B id hrev (hnever A (List.prefix_refl A)) hB hP.2.1).elim

/-- The log's grant ids are distinct (`kvGrantIds_nodup_of`), the resource kept. -/
theorem kvGrantIds_nodup (γk : KVNames) (L : List EntryModel) :
    kvGrantIds (GF := GF) γk L ⊢ ⌜(logRevGrantIds γk.lm L).Nodup⌝ ∗ kvGrantIds γk L := by
  iintro HG
  iunfold kvGrantIds at HG
  icases HG with ⟨%U, %HU, HUs⟩
  isplitr
  · ipureintro; exact kvGrantIds_nodup_of HU
  iunfold kvGrantIds
  iexists U
  iframe HUs
  ipureintro; exact HU

/-- (#90 S8c, pg74) **A revocable grant id's stamp** out of the grant stamps' invariant (`gsInvK`), which is kept: every
revocable grant id of the log is stamped. -/
theorem gsInvK_stamp (γk : KVNames) (L : List EntryModel) (id : w64) (hlm : γk.lm = .revocable)
    (h : id ∈ logRevGrantIds γk.lm L) :
    gsInvK (GF := GF) γk L ⊢ gsInvK γk L ∗ ∃ τ0 : Rat, id ↪[γk.lt.gs]□ τ0 ∗ realTimeLbK γk τ0 := by
  unfold gsInvK
  rw [if_pos hlm]
  iintro ⟨%G, %O, HG, HO, %HdG, %HdO, HR, #Hl, #Hrv⟩
  obtain ⟨i, hi⟩ := List.mem_iff_getElem?.1 h
  ihave #Hs := BigSepL.bigSepL_lookup (Φ := fun (_ : Nat) (j : w64) => iprop(∃ τ0 : Rat, j ↪[γk.lt.gs]□ τ0 ∗ realTimeLbK γk τ0)) hi $$ Hl
  iframe Hs
  iexists G, O
  iframe HG HO
  isplitr
  · ipureintro; exact HdG
  isplitr
  · ipureintro; exact HdO
  iframe HR
  isplitl []
  · iexact Hl
  · iexact Hrv

/-- (#90 S8c, ledger pg70 text 4′, pg74) **A revocable grant's evidence at the KV invariant** (what the server's
`srvGrantEv` asks): for a committed entry `m` after `A` (a lower bound of raft's committed log through it) whose
revocable grant id is `id`, a committed prefix `P` of the requested log through `m`'s entry (`kv_claimPfx_on`'s split, `opsOf_split_last`),
at the claim `kvClaim γk A` (a grant moves none) and with the table of `A ++ [m]`, its grant ids distinct; at a claim
past `0`, a prefix `Pc` of it ending at the claim's entry (`lastIsClaim_pfx`) at which `id` is not live (`P`'s grant
ids distinct, `kvLeases_grant_fresh`); and `id`'s grant stamp (`gsInvK_stamp`). -/
theorem kv_grantPfx_on (γ : ServerRaftNames) (γk : KVNames) (A : List EntryModel) (m : EntryModel) (id : w64)
    (hlm : γk.lm = .revocable) (hid : entryRevGrantId γk.lm m = some id) (hd : m.data ≠ []) :
    ⊢ kvInv (GF := GF) γ γk -∗ srvRaftLogInv γ -∗ srvRLogLb γ (A ++ [m]) ={⊤}=∗
      ∃ P : List EntryModel, monoListLbOwn γk.rlog P ∗
        ⌜uint.nat (kvClaim γk P) = uint.nat (kvClaim γk A) ∧ kvLeases γk P = kvLeases γk (A ++ [m]) ∧
          (logRevGrantIds γk.lm P).Nodup ∧
          (uint.nat (kvClaim γk A) ≠ 0 → ∃ Pc : List EntryModel, Pc <+: P ∧
            lastIsClaim γk Pc (uint.nat (kvClaim γk A)) ∧ id ∉ (kvLeases γk Pc).ids)⌝ ∗
        ∃ τ0 : Rat, id ↪[γk.lt.gs]□ τ0 ∗ realTimeLbK γk τ0 := by
  iintro #Hinv #Hr #HA
  imod (srvReqLogLb_of_rlogLb γ ⊤ (fun _ _ => CoPset.mem_full) (A ++ [m])) $$ Hr HA with ⟨%L₀, #HL0, %Heqv⟩
  -- the split of the requested log at `m`'s entry (as `kv_claimPfx_on`)
  obtain ⟨Pg, e, hpfx, hidxP, hidxPc, hP, he⟩ : ∃ (Pg : List EntryModel) (e : EntryModel), Pg ++ [e] <+: L₀ ∧
      srvIdxOkW γ.ai0 Pg ∧ srvIdxOkW γ.ai0 (Pg ++ [e]) ∧ opsOf (Pg.map EntryModel.toLE) = opsOf (A.map EntryModel.toLE) ∧
      e.toLE = m.toLE := by
    obtain ⟨hA', hL₀, hops⟩ := Heqv
    have hmf : ¬ m.toLE.isFiller := fun h => hd h.1
    have hmv : ¬ m.toLE.isEmptyV2 := fun h => hd h.1
    have hopsA : opsOf ((A ++ [m]).map EntryModel.toLE) = opsOf (A.map EntryModel.toLE) ++ [m.toLE] := by
      simp [opsOf, List.filter_append, hmf, hmv]
    obtain ⟨P, e, R, hL, he, hP⟩ := opsOf_split_last m.toLE _ L₀ (by rw [← hops, hopsA])
    have hpfx : P ++ [e] <+: L₀ := ⟨R, by rw [hL]; simp⟩
    have hidxPc := srvIdxOkW_prefix _ _ _ hL₀ hpfx
    have hidxP := srvIdxOkW_prefix _ P _ hidxPc (List.prefix_append _ _)
    exact ⟨P, e, hpfx, hidxP, hidxPc, hP, he⟩
  obtain ⟨hA', -, hops⟩ := Heqv
  have hidxA := srvIdxOkW_prefix _ A _ hA' (List.prefix_append _ _)
  have hmf : ¬ m.toLE.isFiller := fun h => hd h.1
  have hmv : ¬ m.toLE.isEmptyV2 := fun h => hd h.1
  have hef : ¬ e.toLE.isFiller := by rw [he]; exact hmf
  have hev : ¬ e.toLE.isEmptyV2 := by rw [he]; exact hmv
  have hopsA : opsOf ((A ++ [m]).map EntryModel.toLE) = opsOf (A.map EntryModel.toLE) ++ [m.toLE] := by
    simp [opsOf, List.filter_append, hmf, hmv]
  have hopsPc : opsOf ((Pg ++ [e]).map EntryModel.toLE) = opsOf (Pg.map EntryModel.toLE) ++ [e.toLE] := by
    simp [opsOf, List.filter_append, hef, hev]
  have hEq1 : srvEqv γ (Pg ++ [e]) (A ++ [m]) := ⟨hidxPc, hA', by rw [hopsPc, hP, he, hopsA]⟩
  have hEq0 : srvEqv γ Pg A := ⟨hidxP, hidxA, hP⟩
  have het : e.typ = m.typ := by
    have := congrArg LogEntry.type he
    simpa [EntryModel.toLE] using this
  have hed : e.data = m.data := by
    have := congrArg LogEntry.data he
    simpa [EntryModel.toLE] using this
  have hidE : entryRevGrantId γk.lm e = some id := by
    unfold entryRevGrantId at hid ⊢
    rw [het, hed]
    exact hid
  -- the invariant: the requested log's authority, its grant ids distinct, the stamps
  iunfold kvInv at Hinv
  icases Hinv with ⟨#Hinv, -⟩
  have HkvM := kvMainN_sub
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG, Heo, Hgs⟩
  have hr : γk.rlog = γ.raft.log := Hok.2.2.2.2.2.2.1
  have hc : uint.Z γk.c0 ≤ uint.Z γ.ai0 := Hok.2.2.2.1
  have h0 : mvcc.LogNoLease γk.log0 := Hok.2.2.2.2.2.1.2
  ihave #HP : monoListLbOwn γk.rlog (Pg ++ [e]) $$ []
  · rw [hr]
    iunfold srvReqLogLb at HL0
    iapply monoListLbOwn_le _ hpfx $$ HL0
  have e' : monoListLbOwn (GF := GF) γk.rlog (Pg ++ [e]) ⊢ monoListLbOwn γ.raft.log (Pg ++ [e]) := by rw [hr]
  ihave #Hlb' := e' $$ HP
  iunfold srvRLog at HL
  ihave %Hp := mono_list_auth_lb_valid γ.raft.log _ L (Pg ++ [e]) $$ HL Hlb'
  ihave ⟨%Hnd, HG⟩ := kvGrantDepM_nodup γk L $$ HG
  obtain ⟨R, hR⟩ := Hp.2
  have hndP : (logRevGrantIds γk.lm (Pg ++ [e])).Nodup := by
    have h := Hnd
    rw [← hR] at h
    unfold logRevGrantIds at h ⊢
    rw [List.filterMap_append] at h
    exact h.sublist (List.sublist_append_left _ _)
  have hmemP : id ∈ logRevGrantIds γk.lm (Pg ++ [e]) := by
    rw [logRevGrantIds_snoc, hidE]
    simp
  have hmemL : id ∈ logRevGrantIds γk.lm L := by
    rw [← hR]
    unfold logRevGrantIds at hmemP ⊢
    rw [List.filterMap_append]
    exact List.mem_append_left _ hmemP
  ihave ⟨Hgs, #Hst⟩ := gsInvK_stamp γk L id hlm hmemL $$ Hgs
  imod Hclose $$ [HL Hσ Hh HG Heo Hgs] with -
  · inext; iexists L; iunfold srvRLog; iframe HL Hσ Hh Hw HG Heo Hgs; ipureintro; exact Hok
  imodintro
  -- the pure facts
  have hclA : kvClaim γk (A ++ [m]) = kvClaim γk A := kvClaim_snoc_grant γk A m id hid
  have hcl1 : kvClaim γk (Pg ++ [e]) = kvClaim γk A := by rw [kvClaim_eqv γ γk _ _ hEq1 hc, hclA]
  have hcl0 : kvClaim γk Pg = kvClaim γk A := kvClaim_eqv γ γk _ _ hEq0 hc
  have hfreshPg : id ∉ logRevGrantIds γk.lm Pg := by
    have hnd' := hndP
    rw [logRevGrantIds_snoc, hidE] at hnd'
    intro hin
    exact (List.pairwise_append.1 hnd').2.2 id hin id (by simp) rfl
  iexists (Pg ++ [e])
  iframe HP Hst
  ipureintro
  refine ⟨by rw [hcl1], (kvModel_eqv γ γk _ _ hEq1 hc).2, hndP, fun hε => ?_⟩
  obtain ⟨Pc, hPc, hlast⟩ := lastIsClaim_pfx γk _ hε Pg (by rw [hcl0])
  have hfreshPc : id ∉ logRevGrantIds γk.lm Pc := by
    intro hin
    apply hfreshPg
    obtain ⟨R', hR'⟩ := hPc
    rw [← hR']
    unfold logRevGrantIds at hin ⊢
    rw [List.filterMap_append]
    exact List.mem_append_left _ hin
  exact ⟨Pc, hPc.trans (List.prefix_append _ _), hlast, kvLeases_grant_fresh γk Pc h0 hlm id hfreshPc⟩

/-- (#90 E2 (ii-b), ledger Session 46) **A recorded grant-once name is a grant of the log**: in a revocable deployment
`gsInvK`'s authority of `go` is over exactly the log's revocable grant ids. -/
theorem gsInvK_go_mem (γk : KVNames) (L : List EntryModel) (id : w64) (γt : GName) (hlm : γk.lm = .revocable) :
    gsInvK (GF := GF) γk L ∗ id ↪[γk.lt.go]□ γt ⊢ ⌜id ∈ logRevGrantIds γk.lm L⌝ := by
  unfold gsInvK
  rw [if_pos hlm]
  iintro ⟨⟨%G, %O, -, HO, -, %HdO, -⟩, #Hel⟩
  ihave %Hl := ghost_map_lookup $$ HO Hel
  ipureintro
  exact (HdO id).1 (by rw [Hl]; simp)

/-- (#90 E2 (ii-b), ledger Session 46) **A grant seen at the KV level is in a committed prefix**, at the member's
names: the grant-once name `grantSeenK` is of a grant of the KV invariant's committed requested log `L`
(`gsInvK_go_mem`), whose lower bound is covered by a committed prefix `Pg` of raft's log (`srvRLogLb_of_reqLogLb`),
which then has `id` among its grant ids (`logRevGrantIds_opsOf`). -/
theorem srvRLogLb_of_grantSeen (γ : ServerRaftNames) (γk : KVNames) (id : w64) (hlm : γk.lm = .revocable) :
    ⊢ kvInv (GF := GF) γ γk -∗ srvRaftLogInv γ -∗ grantSeenK γk id ={⊤}=∗
      ∃ Pg : List EntryModel, srvRLogLb γ Pg ∗ ⌜id ∈ logRevGrantIds γk.lm Pg⌝ := by
  iintro #Hinv #Hr #Hg
  iunfold grantSeenK at Hg
  icases Hg with ⟨%γt, #Hel⟩
  iunfold kvInv at Hinv
  icases Hinv with ⟨#Hinv, -⟩
  have HkvM := kvMainN_sub
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG, Heo, Hgs⟩
  iunfold srvRLog at HL
  ihave #HLb := monoListLbOwn_get γ.raft.log _ L $$ HL
  ihave %Hmem := gsInvK_go_mem γk L id γt hlm $$ [Hgs Hel]
  · iframe Hgs Hel
  imod Hclose $$ [HL Hσ Hh HG Heo Hgs] with -
  · inext; iexists L; iunfold srvRLog; iframe HL Hσ Hh Hw HG Heo Hgs; ipureintro; exact Hok
  ihave #HLb' : srvReqLogLb γ L $$ []
  · iunfold srvReqLogLb; iexact HLb
  imod srvRLogLb_of_reqLogLb γ ⊤ (fun _ _ => CoPset.mem_full) (fun _ _ => CoPset.mem_full) L $$ Hr HLb'
    with ⟨%A, %Lf, #HA, -, %Hf⟩
  imodintro
  iexists A
  iframe HA
  ipureintro
  have hLf : id ∈ logRevGrantIds γk.lm Lf := by
    obtain ⟨R, hR⟩ := Hf.1
    rw [← hR]
    unfold logRevGrantIds at Hmem ⊢
    rw [List.filterMap_append]
    exact List.mem_append_left _ Hmem
  have hc : (leGrantId γk.lm ∘ EntryModel.toLE) = entryRevGrantId γk.lm :=
    funext fun m => (entryRevGrantId_toLE γk.lm m).symm
  rw [logRevGrantIds_opsOf, Hf.2.1, List.filterMap_map, hc]
  exact hLf

/-- (#90 keepAliveOnce R (3), ledger Sessions 34 (4) and 36) **A revoked grant id's admission** out of the grant
stamps' invariant (`gsInvK`), which is kept: auth on, or the id revoked with its evidence. -/
theorem gsInvK_revoked (γk : KVNames) (L : List EntryModel) (id : w64) (hlm : γk.lm = .revocable)
    (h : id ∈ logRevokedIds γk L) :
    gsInvK (GF := GF) γk L ⊢ gsInvK γk L ∗ (⌜γk.au = true⌝ ∨ revokedK γk id) := by
  unfold gsInvK
  rw [if_pos hlm]
  iintro ⟨%G, %O, HG, HO, %HdG, %HdO, HR, #Hl, #Hrv⟩
  isplitl [HG HO HR]
  · iexists G, O
    iframe HG HO
    isplitr
    · ipureintro; exact HdG
    isplitr
    · ipureintro; exact HdO
    iframe HR
    isplitl []
    · iexact Hl
    · iexact Hrv
  · iapply (BigSepL.bigSepL_mem (PROP := IProp GF) h) $$ Hrv

/-- (#90 keepAliveOnce R (3), ledger Sessions 34 (4) and 36) **A revoked grant id of a committed prefix is revoked
with its evidence** (or auth is on): at the revocable mode, an id of `logRevokedIds γk Q` for a lower bound `Q` of
raft's committed log is in `logRevokedIds` of the requested log now (the same grant ids and table through the
requested prefix, `logRevGrantIds_eqv`, `kvModel_eqv`; not granted again past it, the grant ids being distinct, so
still out of the table, `kvLeases_out_append`), whose admission `gsInvK` keeps (`gsInvK_revoked`). -/
theorem revokedK_of_logRevoked (γ : ServerRaftNames) (γk : KVNames) (Q : List EntryModel) (id : w64)
    (hlm : γk.lm = .revocable) (hid : id ∈ logRevokedIds γk Q) :
    ⊢ kvInv (GF := GF) γ γk -∗ srvRaftLogInv γ -∗ srvRLogLb γ Q ={⊤}=∗ ⌜γk.au = true⌝ ∨ revokedK γk id := by
  iintro #Hinv #Hr #HQ
  imod (srvReqLogLb_of_rlogLb γ ⊤ (fun _ _ => CoPset.mem_full) Q) $$ Hr HQ with ⟨%L₀, #HL0, %Heqv⟩
  iunfold kvInv at Hinv
  icases Hinv with ⟨#Hinv, -⟩
  have HkvM := kvMainN_sub
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG, Heo, Hgs⟩
  have hr : γk.rlog = γ.raft.log := Hok.2.2.2.2.2.2.1
  have hc : uint.Z γk.c0 ≤ uint.Z γ.ai0 := Hok.2.2.2.1
  ihave #HP : monoListLbOwn γk.rlog L₀ $$ []
  · rw [hr]
    iunfold srvReqLogLb at HL0
    iexact HL0
  have e' : monoListLbOwn (GF := GF) γk.rlog L₀ ⊢ monoListLbOwn γ.raft.log L₀ := by rw [hr]
  ihave #Hlb' := e' $$ HP
  iunfold srvRLog at HL
  ihave %Hp := mono_list_auth_lb_valid γ.raft.log _ L L₀ $$ HL Hlb'
  ihave ⟨%Hnd, HG⟩ := kvGrantDepM_nodup γk L $$ HG
  obtain ⟨R, hR⟩ := Hp.2
  have hidL : id ∈ logRevokedIds γk L := by
    unfold logRevokedIds at hid ⊢
    obtain ⟨hg, hout⟩ := List.mem_filter.1 hid
    have hout' : id ∉ (kvLeases γk Q).ids := by simpa using hout
    have hg0 : id ∈ logRevGrantIds γk.lm L₀ := by rw [← logRevGrantIds_eqv γ γk.lm Q L₀ Heqv]; exact hg
    have hout0 : id ∉ (kvLeases γk L₀).ids := by rw [← (kvModel_eqv γ γk Q L₀ Heqv hc).2]; exact hout'
    have hgL : id ∈ logRevGrantIds γk.lm L := by
      rw [← hR]
      unfold logRevGrantIds at hg0 ⊢
      rw [List.filterMap_append]
      exact List.mem_append_left _ hg0
    have hR' : id ∉ logRevGrantIds γk.lm R := by
      have h := Hnd
      rw [← hR] at h
      unfold logRevGrantIds at h hg0
      rw [List.filterMap_append] at h
      exact fun hin => (List.nodup_append.1 h).2.2 id hg0 id hin rfl
    have houtL : id ∉ (kvLeases γk L).ids := by
      rw [← hR]; exact kvLeases_out_append γk L₀ R id hlm hout0 hR'
    exact List.mem_filter.2 ⟨hgL, by simpa using houtL⟩
  ihave ⟨Hgs, Hev⟩ := gsInvK_revoked γk L id hlm hidL $$ Hgs
  imod Hclose $$ [HL Hσ Hh HG Heo Hgs] with -
  · inext; iexists L; iunfold srvRLog; iframe HL Hσ Hh Hw HG Heo Hgs; ipureintro; exact Hok
  imodintro
  iexact Hev

/-- (#90 keepAliveOnce R (3), ledger Session 38) **The KV invariant's base log has no lease** (`kvInv`'s pure
conjunct, read and closed). -/
theorem kvInv_log0NoLease (γ : ServerRaftNames) (γk : KVNames) :
    ⊢ kvInv (GF := GF) γ γk ={⊤}=∗ ⌜mvcc.LogNoLease γk.log0⌝ := by
  iintro #Hinv
  iunfold kvInv at Hinv
  icases Hinv with ⟨#Hinv, -⟩
  have HkvM := kvMainN_sub
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG, Heo, Hgs⟩
  iunfold srvRLog at HL
  imod Hclose $$ [HL Hσ Hh HG Heo Hgs] with -
  · inext; iexists L; iunfold srvRLog; iframe HL Hσ Hh Hw HG Heo Hgs; ipureintro; exact Hok
  imodintro
  ipureintro
  exact Hok.2.2.2.2.2.1.2

instance ltPsi_timeless (γr : ReadNames) (aD : Nat × List w64) : Timeless (ltPsi (GF := GF) γr aD) := by
  unfold ltPsi; infer_instance

/-- (#90 keepAliveOnce R (3), ledger Session 38) **An anchor's certificate at the server's handle is `ltPsi` at it**
(the saved predicates agree under a later; `ltPsi` is timeless). -/
theorem ltCert_ltPsi (γl : GName) (γr : ReadNames) (x : lease.LtAnc) :
    lease.ltPsiPin (GF := GF) γl (ltPsi γr) ∗ lease.ltCert γl x ⊢ ▷ ltPsi γr x.2 := by
  iintro ⟨#Hpin, #Hc⟩
  iunfold lease.ltPsiPin at Hpin
  iunfold lease.ltCert at Hc
  iunfold lease.ltCertAt at Hc
  icases Hpin with ⟨%γt, #Hp, #Hs⟩
  icases Hc with ⟨%γt', %Ψ, #Hp', #Hs', #HΨ⟩
  ihave %Eq := lease.lessorPinT_agree γl γt γt' $$ [$Hp $Hp']
  subst Eq
  ihave #Hag := saved_pred_agree γt.ψ DFrac.discard DFrac.discard (ltPsi γr) Ψ x.2 $$ Hs Hs'
  inext
  ihave #Hiff := internalEq_iff _ _ $$ Hag
  icases Hiff with ⟨-, #Hfrom⟩
  ihave #H := Hfrom $$ HΨ
  iexact H

/-- (#90 keepAliveOnce R (3), ledger Session 38) **A revoked lease's anchors give its revocation** (or auth is on),
with no grant witness: `ltRevAnc`'s anchors `y`, `x` (`y.a < x.a`) have committed prefixes `Py`, `Px` (`ltPsi`'s),
so `Py <+: Px` (`srvRLogLb_prefix`); `id` is live at `Py`, so granted in it (`kvLeases_grant_fresh`), and not at `Px`:
`id ∈ logRevokedIds γk Px`, and `revokedK_of_logRevoked`. -/
theorem revokedK_of_revAnc (γr : ReadNames) (γl : GName) (id : w64) (hlm : γr.kv.lm = .revocable) :
    ⊢ kvInv (GF := GF) γr.raft γr.kv -∗ srvRaftLogInv γr.raft -∗ lease.ltPsiPin γl (ltPsi γr) -∗
      lease.ltRevAnc γl id ={⊤}=∗ ⌜γr.kv.au = true⌝ ∨ revokedK γr.kv id := by
  iintro #Hinv #Hr #Hpin #Hra
  iunfold lease.ltRevAnc at Hra
  icases Hra with ⟨%ans, %y, %x, -, #Hcy, #Hcx, %hyx⟩
  obtain ⟨hiny, houtx, hlt⟩ := hyx
  ihave Hy := ltCert_ltPsi γl γr y $$ [Hpin Hcy]
  · iframe Hpin Hcy
  ihave Hx := ltCert_ltPsi γl γr x $$ [Hpin Hcx]
  · iframe Hpin Hcx
  icases Hy with >#Hy
  icases Hx with >#Hx
  iunfold ltPsi at Hy
  iunfold ltPsi at Hx
  icases Hy with ⟨#HyD, %Py, #HPy, %hPy⟩
  icases Hx with ⟨#HxD, %Px, #HPx, %hPx⟩
  ihave %hy := HyD $$ HPy %hPy
  ihave %hx := HxD $$ HPx %hPx
  ihave %Hpf := srvRLogLb_prefix γr.raft Py Px $$ [$HPy $HPx]
  have hpre : Py <+: Px := by
    rcases Hpf with h | h
    · exact h
    · have := h.length_le; omega
  imod kvInv_log0NoLease γr.raft γr.kv $$ Hinv with %h0
  have hidRev : id ∈ logRevokedIds γr.kv Px := by
    have hg : id ∈ logRevGrantIds γr.kv.lm Py := by
      apply Classical.byContradiction
      intro hn
      exact kvLeases_grant_fresh γr.kv Py h0 hlm id hn ((hy id).2 hiny)
    have hg' : id ∈ logRevGrantIds γr.kv.lm Px := by
      obtain ⟨R, hR⟩ := hpre
      rw [← hR]
      unfold logRevGrantIds at hg ⊢
      rw [List.filterMap_append]
      exact List.mem_append_left _ hg
    have hout : id ∉ (kvLeases γr.kv Px).ids := fun h => houtx ((hx id).1 h)
    unfold logRevokedIds
    exact List.mem_filter.2 ⟨hg', by simpa using hout⟩
  iapply (revokedK_of_logRevoked γr.raft γr.kv Px id hlm hidRev) $$ Hinv Hr HPx

/-- (#90 keepAliveOnce R (4), ledger Session 41) **A granted lease gone at an anchor past LT's mark is revoked** (or
auth is on): `id` granted in a committed prefix `Pg` through at most the mark's index `a`, the mark's anchors `ans`
(last `xm`, its domain constant over the committed prefixes through `[xm.a, a]`), and `ltGone` past them (last anchor
`x`, `id ∉ x.D`, certified: a committed prefix `Px` through `x.a`). If `ai0 + |Pg| ≤ x.a`, `Pg <+: Px` and `id` is out
of `Px`'s table; else `xm.a ≤ x.a < ai0 + |Pg| ≤ a` (the anchors' order), so the constancy gives `xm.D = x.D` (at
`Px`) and `id` out of `Pg`'s table. Either way `id ∈ logRevokedIds`, and `revokedK_of_logRevoked`. -/
theorem revokedK_of_gone (γr : ReadNames) (γl : GName) (id : w64) (hlm : γr.kv.lm = .revocable)
    (Pg : List EntryModel) (a : Nat) (ans : List lease.LtAnc) (xm : lease.LtAnc)
    (hg : id ∈ logRevGrantIds γr.kv.lm Pg) (hlast : ans.getLast? = some xm)
    (hca : uint.nat γr.raft.ai0 + Pg.length ≤ a) :
    ⊢ kvInv (GF := GF) γr.raft γr.kv -∗ srvRaftLogInv γr.raft -∗ lease.ltPsiPin γl (ltPsi γr) -∗
      srvRLogLb γr.raft Pg -∗
      (□ ∀ P : List EntryModel, srvRLogLb γr.raft P -∗
        ⌜xm.2.1 ≤ uint.nat γr.raft.ai0 + P.length ∧ uint.nat γr.raft.ai0 + P.length ≤ a⌝ -∗
        ⌜∀ id, id ∈ (kvLeases γr.kv P).ids ↔ id ∈ xm.2.2⌝) -∗
      lease.ltGone γl ans id ={⊤}=∗ ⌜γr.kv.au = true⌝ ∨ revokedK γr.kv id := by
  iintro #Hinv #Hr #Hpin #HPg #Hcst #Hg
  iunfold lease.ltGone at Hg
  icases Hg with ⟨%ans', %x, -, #Hcx, %hgx⟩
  obtain ⟨hpre, hlast', hout, hpw⟩ := hgx
  have hord := lease.ltLast_ord hpre hlast hlast' hpw
  ihave Hx := ltCert_ltPsi γl γr x $$ [Hpin Hcx]
  · iframe Hpin Hcx
  icases Hx with >#Hx
  iunfold ltPsi at Hx
  icases Hx with ⟨#HxD, %Px, #HPx, %hPx⟩
  ihave %hx := HxD $$ HPx %hPx
  have hrev : ∀ Q : List EntryModel, Pg <+: Q → id ∉ (kvLeases γr.kv Q).ids → id ∈ logRevokedIds γr.kv Q := by
    intro Q hQ hn
    have hg' : id ∈ logRevGrantIds γr.kv.lm Q := by
      obtain ⟨R, hR⟩ := hQ
      rw [← hR]
      unfold logRevGrantIds at hg ⊢
      rw [List.filterMap_append]
      exact List.mem_append_left _ hg
    unfold logRevokedIds
    exact List.mem_filter.2 ⟨hg', by simpa using hn⟩
  by_cases hc : uint.nat γr.raft.ai0 + Pg.length ≤ x.2.1
  · ihave %Hpf := srvRLogLb_prefix γr.raft Pg Px $$ [$HPg $HPx]
    have hpre' : Pg <+: Px := by
      rcases Hpf with h | h
      · exact h
      · have hl := h.length_le
        rw [h.eq_of_length (by omega)]
        exact List.prefix_refl _
    have hn : id ∉ (kvLeases γr.kv Px).ids := fun h => hout ((hx id).1 h)
    iapply (revokedK_of_logRevoked γr.raft γr.kv Px id hlm (hrev Px hpre' hn)) $$ Hinv Hr HPx
  · have hxm : xm.2.1 ≤ x.2.1 := by
      rcases hord with h | h
      · subst h; omega
      · omega
    have h1 : xm.2.1 ≤ uint.nat γr.raft.ai0 + Px.length ∧ uint.nat γr.raft.ai0 + Px.length ≤ a :=
      ⟨by omega, by omega⟩
    have h2 : xm.2.1 ≤ uint.nat γr.raft.ai0 + Pg.length ∧ uint.nat γr.raft.ai0 + Pg.length ≤ a :=
      ⟨by omega, by omega⟩
    ihave %hcx := Hcst $$ HPx %h1
    ihave %hcg := Hcst $$ HPg %h2
    have hn : id ∉ (kvLeases γr.kv Pg).ids := fun h => hout ((hx id).1 ((hcx id).2 ((hcg id).1 h)))
    iapply (revokedK_of_logRevoked γr.raft γr.kv Pg id hlm (hrev Pg (List.prefix_refl _) hn)) $$ Hinv Hr HPg

/-- (#90 lease-timing, ledger Session 63) **`ttlNxLog` passes to a committed prefix** given as
`srvRLog_lb`'s `opsOf` prefix (an entry dropped by `opsOf`, a filler or an empty `ConfChangeV2`, has no data, so
`ttlNxEntry` holds of it vacuously; `logRevGrantIds_opsOf`'s argument). -/
theorem ttlNxLog_of_opsPrefix (nx : Bool) (A L : List EntryModel) (hL : ttlNxLog nx L)
    (hp : opsOf (A.map EntryModel.toLE) <+: L.map EntryModel.toLE) : ttlNxLog nx A := by
  intro m hm
  by_cases hd : m.data = []
  · intro _ _ hne; exact absurd hd hne
  have hmem : m.toLE ∈ opsOf (A.map EntryModel.toLE) := by
    unfold opsOf
    refine List.mem_filter.2 ⟨List.mem_map.2 ⟨m, hm, rfl⟩, ?_⟩
    simp [LogEntry.isFiller, LogEntry.isEmptyV2, EntryModel.toLE, hd]
  obtain ⟨m', hm', he⟩ := List.mem_map.1 (hp.subset hmem)
  have ht : m'.typ = m.typ := congrArg LogEntry.type he
  have hdd : m'.data = m.data := congrArg LogEntry.data he
  have h' := hL m' hm'
  unfold ttlNxEntry at h' ⊢
  rw [← ht, ← hdd]
  exact h'

/-- (#90 lease-timing, the TTL tie, ledger Session 62) **THE KV FACT: a committed log's grants are at
`MaxLeaseTTL` in a deployment that grants only it (`γk.lt.cap`), and the cluster's minimum TTL is at most it** (`ttlNxLog`, with `kvLeases_ttlNx`
for its table). The one point the server's TTL pin (`srvWlt`, `srvGrantTtlEv`) takes the KV leg from: proved from
`kvInv`'s conjuncts (the committed log's `ttlNxLog`, from `reqPropOkL`'s TTL conjunct and the grant permit; the
minimum's bound, `kvInv_capMt`). -/
theorem kv_ttlNx_lb (γ : ServerRaftNames) (γk : KVNames) (P : List EntryModel) :
    ⊢ kvInv (GF := GF) γ γk -∗ srvRaftLogInv γ -∗ srvRLogLb γ P ={⊤}=∗
      ⌜(γk.lt.cap = true → sint.Z γk.lt.mt ≤ 946080000) ∧ ttlNxLog γk.lt.cap P⌝ := by
  iintro #Hinv #Hr #HP
  ihave %hmt := kvInv_capMt γ γk $$ Hinv
  iunfold kvInv at Hinv
  icases Hinv with ⟨#Hinv, -⟩
  have HkvM := kvMainN_sub
  iinv Hinv with >Hi Hclose
  icases Hi with ⟨%L, HL, Hσ, Hh, %Hok, #Hw, HG, Heo⟩
  imod srvRLog_lb γ (⊤ \ ↑kvMainN) srvRaftN_kvMainN
    L P $$ Hr HL HP with ⟨HL, %Hp⟩
  imod Hclose $$ [HL Hσ Hh HG Heo] with -
  · inext; iexists L; iframe HL Hσ Hh Hw HG Heo; ipureintro; exact Hok
  imodintro
  ipureintro
  exact ⟨hmt, ttlNxLog_of_opsPrefix _ P L Hok.2.2.2.2.2.2.2.2.2.2 Hp.2.2⟩

/-- (#90 S8c, 5e texts 3 and 4′, ledger pg70; pg74) **A grant entry's evidence at the KV invariant**: for a committed
grant `m` after `A`, the server's grant evidence (`srvGrantEv`) at the claim `kvClaim γk A` and TTL evidence
(`srvGrantTtlEv`) of its grant `g`, given (in a revocable deployment) that the table after `m` holds `g`
(`kv_grantPfx_on`; `True` outside the revocable mode, and the grant evidence `True` at claim `0`). -/
theorem kv_grantEvs_on (γ : ServerRaftNames) (γk : KVNames) (A : List EntryModel) (m : EntryModel)
    (rq : apply.IRRModel) (hdec : apply.irrDecode m.data = some rq) (hk : apply.dispatchKind rq = .leaseGrant)
    (ht : m.typ = W32 0) (hd : m.data ≠ []) (T : List w64) (i : Nat) :
    ⊢ kvInv (GF := GF) γ γk -∗ srvRaftLogInv γ -∗ srvRLogLb γ (A ++ [m]) ={⊤}=∗
      ∀ g : apply.LeaseGrantModel, ⌜rq.leaseGrant = some g⌝ -∗
        ⌜γk.lm = .revocable → (g.id, g.ttl) ∈ kvLeases γk (A ++ [m])⌝ -∗
        srvGrantEv γk g.id (uint.nat (kvClaim γk A)) ∗ srvGrantTtlEv γk g.id g.ttl T i := by
  iintro #Hinv #Hr #HA
  -- (#90 lease-timing, the TTL tie) the grant's lessor TTL at the cap when `γk.lt.cap` (the KV fact, `kv_ttlNx_lb`)
  imod kv_ttlNx_lb γ γk (A ++ [m]) $$ Hinv Hr HA with %hnxL
  have hcap : ∀ g : apply.LeaseGrantModel, rq.leaseGrant = some g → γk.lt.cap = true →
      sint.Z (lease.grantTTL γk.lt.mt g.ttl) = 946080000 := fun g hg hnx =>
    grantTTL_cap _ _ (hnxL.1 hnx)
      (hnxL.2 m (List.mem_append_right _ (List.mem_singleton_self _)) hnx ht hd rq g hdec hk hg)
  by_cases hrev : γk.lm = .revocable
  · cases hgl : rq.leaseGrant with
    | none =>
      imodintro
      iintro %g %hg
      cases hg
    | some g0 =>
      have hid : entryRevGrantId γk.lm m = some g0.id := by
        unfold entryRevGrantId rqRevGrantId
        rw [if_pos ht, hdec]
        simp [hrev, hk, hgl]
      imod kv_grantPfx_on γ γk A m g0.id hrev hid hd $$ Hinv Hr HA with ⟨%P, #HP, %hP, #Hst⟩
      obtain ⟨h1, h5, h6, h7⟩ := hP
      imodintro
      iintro %g %hg %hmem
      cases hg
      have hm := hmem hrev
      isplitr
      · unfold srvGrantEv
        by_cases hε : uint.nat (kvClaim γk A) = 0
        · rw [if_neg (fun h => h.2 hε)]
          itrivial
        · rw [if_pos ⟨hrev, hε⟩]
          obtain ⟨Pc, hPc, hlast, hfresh⟩ := h7 hε
          iframe Hst
          iexists P, Pc
          iframe HP
          ipureintro
          refine ⟨h1, hPc, hlast, hfresh, ?_, h6⟩
          rw [h5]
          unfold LeaseTable.ids
          exact List.mem_map.2 ⟨_, hm, rfl⟩
      · unfold srvGrantTtlEv
        rw [if_pos hrev]
        iexists P
        iframe HP
        ipureintro
        refine ⟨?_, hcap g0 hgl⟩
        rw [h5]
        exact hm
  · imodintro
    iintro %g %hg %hmem
    isplitr
    · unfold srvGrantEv
      rw [if_neg (fun h => hrev h.1)]
      itrivial
    · unfold srvGrantTtlEv
      rw [if_neg hrev]
      ipureintro; exact hcap g hg

end defs
