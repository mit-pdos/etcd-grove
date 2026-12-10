/- Lean-first (no Rocq counterpart).

# Catch-up's tie, the code side (M5; S0 lazy tie, coordinator-E #84 7581368028, batch text 7587415329)

What the code's step at `catchUpWithBackend` (etcd fork `94728676f`, `bootstrap.go:759-819`) needs to keep `compArmII`'s
opened arm (`CompLaws.lean`) across its writes, when the backend's consistent index `ci` is above the WAL's commit
`c0`. The restart has read the history `H0` (`walRead H0 = some σ`, with its drop record, so `walNoDangling H0`), and
every prefix from the synced mark `m0` on is tied to raft's state `S`. Catch-up then appends:

* case (A) (`inLog`, `bootstrap.go:792-799`: the log holds `(ci, ciTerm)`): `Save(st, nil)`, then `Sync`. The prefixes
  past `H0` are `H0 ++ [save st []]`, which reads `σ` with the hard state `st` (`walRead_snoc_save_above`);
* case (B) (`bootstrap.go:802-811`): `SaveSnapshot{ci, ciTerm, cs}` (synced by itself), `Save(st, nil)`, then `Sync`.
  The prefixes past `H0` are `H0 ++ [snap ci]`, which reads `σ` (`walRead_snoc_snap_above`), and
  `H0 ++ [snap ci, save st []]`, which reads `⟨st, snap ci, base (ciTerm, ci), []⟩` (`walRead_snoc_snap_save`).

In both cases `st` is `raftBootFix`'s hard state (`bootstrap.go:778-781`: the term raised to `max(ciTerm, raftTerm)`
with the vote cleared when above the WAL's term; the commit `ci`). The prefix reading `st` is tied by `bootFixOf`;
the others keep their tie at `S`. This file proves:

* `bootFixOf_catchupA`, `bootFixOf_catchupB`: `bootFixOf` at the prefix reading `st`. Its three ingredients:
  (i) the records' snapshot certificate (`walSnapCert`): case (A) the old records' (base and snapshot unchanged);
      case (B) the premise `snapshotValid cl (SnapshotM.mk [] m)` of the record catch-up writes (see the end of the
      file for where it comes from);
  (ii) the committed log the durable log agrees with (`DurAgrees`): case (A) the old image's (`DurAgrees` reads only
      the base and the entries, which case (A) keeps); case (B) the snapshot's committed log, whose last entry is the
      new base;
  (iii) the read facts (`walReadFacts`): case (A) the old records', with `ci ≤ σ.last` (Go's `inLog`); case (B) the
      empty log at the base `ci < 2^61` (the snapshot's committed log is shorter than `2^61`).
* `raftState_bootFixB_commit`: raft's case-(B) premise `plogTermAt S.base S.ents ci ≠ some e.term → S.commit < ci`,
  from raft's durable log through its commit (`raftState_logViewE`) and the committed log holding `e` at `ci`.
* `catchupTieA`, `catchupTieB`: the per-prefix tie over the extended history, from the old one and `bootFixOf`.

Defs tier (no `wp_proof`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BootFixTie
public import Proof.go_etcd_io.etcd.server.v3.storage.WalCatchupPrefix
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.ReplaySeed
public import Proof.go_etcd_io.raft.v3.DurableLogView

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section pure
variable [GooseExts]

/-- `raftBootFix`'s case (B): the empty log at the base `(t, ci)`, the commit `ci`. -/
theorem raftBootFix_B {S : RaftState} {ci : Nat} {t rt : w64} (h : plogTermAt S.base S.ents (W64 ci) ≠ some t) :
    (raftBootFix S ci t rt).base = entryID.mk t (W64 ci) ∧ (raftBootFix S ci t rt).ents = [] ∧
      (raftBootFix S ci t rt).commit = W64 ci := by
  unfold raftBootFix; simp only [if_neg h]; try simp

/-- `raftBootFix`'s case (A): the log kept, the commit raised to `ci`. -/
theorem raftBootFix_A {S : RaftState} {ci : Nat} {t rt : w64} (h : plogTermAt S.base S.ents (W64 ci) = some t) :
    (raftBootFix S ci t rt).base = S.base ∧ (raftBootFix S ci t rt).ents = S.ents ∧
      (raftBootFix S ci t rt).commit = (if uint.nat S.commit < ci then W64 ci else S.commit) := by
  unfold raftBootFix; simp only [if_pos h]; try simp

/-- `DurAgrees` reads only the base and the entries. -/
theorem DurAgrees_congr {S S' : RaftState} {l : List LogEntry} (hb : S'.base = S.base) (he : S'.ents = S.ents)
    (h : DurAgrees S l) : DurAgrees S' l := by
  unfold DurAgrees at h ⊢; rw [hb, he]; exact h

/-- **Case (B)'s records hold the moved state and meet the read facts** ((iii)): the empty log at the snapshot
record's base `ci`, below `2 ^ 61`. -/
theorem catchupB_pure (S : RaftState) (m : SnapshotMetadataM) (st : HardStateM) (rt : w64)
    (h61 : uint.nat m.Index' < 2 ^ 61)
    (hB : plogTermAt S.base S.ents m.Index' ≠ some m.Term')
    (hst : st.Commit' = m.Index' ∧ st.Term' = (raftBootFix S (uint.nat m.Index') m.Term' rt).term ∧
      st.Vote' = (raftBootFix S (uint.nat m.Index') m.Term' rt).vote) :
    StorageHoldsHF (raftBootFix S (uint.nat m.Index') m.Term' rt)
        ⟨st, some (SnapshotM.mk [] m), entryID.mk m.Term' m.Index', []⟩ ∧
      walReadFacts ⟨st, some (SnapshotM.mk [] m), entryID.mk m.Term' m.Index', []⟩ := by
  have hW : W64 (uint.nat m.Index') = m.Index' := by word
  obtain ⟨hb, he, hc⟩ := raftBootFix_B (S := S) (rt := rt) (ci := uint.nat m.Index') (t := m.Term')
    (by rw [hW]; exact hB)
  obtain ⟨hsc, hsT, hsV⟩ := hst
  rw [hW] at hb hc
  refine ⟨⟨?_, ?_, ?_, hsT, hsV, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rw [hb]; simp
  · rw [hb, he]; unfold plogTermAt; simp
  · simp only [RaftState.entsFrom, he, List.drop_nil]
  · simp only [StorContents.b, StorContents.commit, hsc]; exact Nat.le_refl _
  · simp only [StorContents.commit, hsc, hc]; exact Nat.le_refl _
  · intro sv hsv
    simp only [Option.some.injEq] at hsv
    subst hsv
    simp only [StorContents.b, StorContents.commit, hsc]
    exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  · intro _; rfl
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro j e hj; simp at hj
    · simp only [StorContents.last, StorContents.b, List.length_nil, Nat.add_zero]; omega
    · simp only [StorContents.b, StorContents.commit, hsc]; exact Nat.le_refl _
    · simp only [StorContents.last, StorContents.b, StorContents.commit, hsc, List.length_nil, Nat.add_zero]
      exact Nat.le_refl _
    · right; exact ⟨m, rfl, rfl⟩

/-- **Case (B)'s committed log** ((ii)): the snapshot's committed log `l`, of length `ci` with its last entry
`e` of the base's term, is the one the moved state's (empty) log agrees with. -/
theorem catchupB_durAgrees (S : RaftState) (m : SnapshotMetadataM) (rt : w64) (l : List LogEntry) (e : LogEntry)
    (hB : plogTermAt S.base S.ents m.Index' ≠ some m.Term')
    (hlen : l.length = uint.nat m.Index') (hl : l[uint.nat m.Index' - 1]? = some e) (het : e.term = m.Term') :
    DurAgrees (raftBootFix S (uint.nat m.Index') m.Term' rt) l := by
  have hW : W64 (uint.nat m.Index') = m.Index' := by word
  obtain ⟨hb, he, -⟩ := raftBootFix_B (S := S) (rt := rt) (ci := uint.nat m.Index') (t := m.Term')
    (by rw [hW]; exact hB)
  rw [hW] at hb
  intro i e' hi he'
  rw [hb] at hi
  simp only at hi
  have hlt : i < l.length := (List.getElem?_eq_some_iff.mp he').1
  have hieq : i = uint.nat m.Index' - 1 := by omega
  subst hieq
  rw [hl] at he'
  cases he'
  rw [hb, he]
  have hI : W64 (((uint.nat m.Index' - 1 : Nat) : Int) + 1) = m.Index' := by
    have : ((uint.nat m.Index' - 1 : Nat) : Int) + 1 = uint.Z m.Index' := by
      have := uint_nat_eq m.Index'; omega
    rw [this]; word
  rw [hI, het]
  unfold plogTermAt; simp

/-- **Case (A)'s records hold the moved state and meet the read facts** ((iii)): the old records with the hard
state `st` (commit `ci`, Go's `inLog`: `ci` within the records' log). -/
theorem catchupA_pure (S : RaftState) (σ : StorContents) (ci : Nat) (t rt : w64) (st : HardStateM)
    (hold : StorageHoldsHF S σ) (hrf : walReadFacts σ)
    (hA : plogTermAt S.base S.ents (W64 ci) = some t) (hc0 : σ.commit < ci) (hlast : ci ≤ σ.last)
    (hci : ci < 2 ^ 64)
    (hst : st.Commit' = W64 ci ∧ st.Term' = (raftBootFix S ci t rt).term ∧ st.Vote' = (raftBootFix S ci t rt).vote) :
    StorageHoldsHF (raftBootFix S ci t rt) { σ with hs := st } ∧ walReadFacts { σ with hs := st } := by
  obtain ⟨hb, he, hc⟩ := raftBootFix_A (S := S) (rt := rt) hA
  obtain ⟨hsc, hsT, hsV⟩ := hst
  have hWc : uint.nat (W64 ci) = ci := by word
  obtain ⟨h1, h2, h3, -, -, h6, -, h8, h9⟩ := hold
  obtain ⟨r1, r2, -, -, r4⟩ := hrf
  refine ⟨⟨?_, ?_, ?_, hsT, hsV, ?_, ?_, ?_, ?_⟩, ⟨r1, r2, ?_, ?_, r4⟩⟩
  · rw [hb]; exact h1
  · rw [hb, he]; exact h2
  · simp only [RaftState.entsFrom, hb, he]
    rw [RaftState.entsFrom] at h3; exact h3
  · simp only [StorContents.b, StorContents.commit, hsc, hWc] at h6 hc0 ⊢; omega
  · simp only [StorContents.commit, hsc, hWc, hc]
    split
    · rw [hWc]; omega
    · omega
  · intro sv hsv
    have := h8 sv hsv
    simp only [StorContents.b, StorContents.commit, hsc, hWc] at this hc0 ⊢
    omega
  · rw [hb]; exact h9
  · simp only [StorContents.b, StorContents.commit, hsc, hWc] at h6 hc0 ⊢; omega
  · simp only [StorContents.last, StorContents.b, StorContents.commit, hsc, hWc] at hlast ⊢; omega

/-- **Go's `inLog` over the records is raft's case split over `S`** (`bootstrap.go:774-777` reads the records' entries,
`wal.ents[ci-snapi-1]`; `raftBootFix` splits on `S`'s log): above the records' base, the records' log and `S`'s have
the same terms (`StorageHoldsHF`: the records' entries are `S`'s from the records' base on). -/
theorem plogTermAt_of_storageHolds {S : RaftState} {σ : StorContents} (hold : StorageHoldsHF S σ) (i : w64)
    (hi : uint.Z σ.base.index' < uint.Z i) :
    plogTermAt σ.base σ.ents i = plogTermAt S.base S.ents i := by
  obtain ⟨h1, -, h3, -⟩ := hold
  unfold plogTermAt
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), h3, RaftState.entsFrom,
    List.getElem?_drop]
  congr 2
  omega

end pure

section iprop
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **`bootFixOf` at case (B)'s prefix `H0 ++ [snap ci, save st []]`** (M5's code step; S0 lazy tie): from the
snapshot record's validity (i) and raft's certificate of a commit through `c ≥ ci` at the saved raft term `rt ≠ 0`
(the backend's `srvRtCert`), with the moved state's case-(B) facts: the base below `ci`, the log not holding
`(ci, ciTerm)` (Go's `!inLog`, `bootstrap.go:776-777`), raft's commit below `ci` (`raftState_bootFixB_commit`), and `st`
`raftBootFix`'s hard state (`bootstrap.go:778-781`, the commit `ci`). -/
theorem bootFixOf_catchupB (cl : Cluster) (S : RaftState) (m : SnapshotMetadataM) (st : HardStateM) (rt c : w64)
    (hbase : uint.Z S.base.index' < uint.nat m.Index')
    (hB : plogTermAt S.base S.ents m.Index' ≠ some m.Term')
    (hcB : uint.nat S.commit < uint.nat m.Index')
    (hle : uint.nat m.Index' ≤ uint.nat c) (hrt : rt ≠ W64 0)
    (hst : st.Commit' = m.Index' ∧ st.Term' = (raftBootFix S (uint.nat m.Index') m.Term' rt).term ∧
      st.Vote' = (raftBootFix S (uint.nat m.Index') m.Term' rt).vote) :
    ⊢ snapshotValid (GF := GF) cl (SnapshotM.mk [] m) -∗ committedAtTerm cl srvClusterN rt c -∗
      bootFixOf cl S ⟨st, some (SnapshotM.mk [] m), entryID.mk m.Term' m.Index', []⟩ := by
  iintro #Hv #Hct
  ihave #Hv' := Hv
  iunfold snapshotValid at Hv'
  icases Hv' with ⟨%l, %mem, #Hl, -, -, %Hp⟩
  obtain ⟨hlen, hpos, hlt, -, h61, -⟩ := Hp
  obtain ⟨e, hge, het⟩ : ∃ e, l.getLast? = some e ∧ e.term = m.Term' := by
    cases hg : l.getLast? with
    | none => rw [hg] at hlt; cases hlt
    | some e => rw [hg] at hlt; exact ⟨e, rfl, Option.some.inj hlt⟩
  have hl1 : l[uint.nat m.Index' - 1]? = some e := by
    rw [← hlen, ← List.getLast?_eq_getElem?]; exact hge
  have hlen' : l.length = uint.nat m.Index' := hlen
  have hp := catchupB_pure S m st rt (by omega) hB hst
  have hda := catchupB_durAgrees S m rt l e hB hlen' hl1 het
  unfold bootFixOf
  iexists l, uint.nat m.Index', e, rt, c
  rw [het]
  isplitr
  · ipureintro
    refine ⟨by omega, by word, hl1, hbase, fun _ => hcB, hle, hrt⟩
  isplitr
  · iexact Hl
  isplitr
  · iexact Hct
  unfold wal.crashImageR
  isplitr
  · ipureintro; exact hp
  isplitr
  · unfold walSnapCert
    iright
    iexists m
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    · iexact Hv
  · iexists l
    isplitr
    · iexact Hl
    · ipureintro
      refine ⟨?_, hda⟩
      simp only [StorContents.b]; omega

/-- **`bootFixOf` at case (A)'s prefix `H0 ++ [save st []]`** (M5's code step; S0 lazy tie): from the old tie at `S`
(`wal.crashImageR cl S σ`: its snapshot certificate (i) and committed log (ii) are kept, the base and the log being
unchanged), the committed log holding `e` at `ci` with raft's certificate through `c ≥ ci` at `rt ≠ 0` (the backend's
`srvCIPair` and `srvRtCert`, `srvCIPair_rtCert_bridge`), and Go's `inLog` (`bootstrap.go:774-777`: `ci` above the
base, within the log, of term `e.term`; as raft's `plogTermAt`), the old commit below `ci` (catch-up's guard,
`bootstrap.go:763`). -/
theorem bootFixOf_catchupA (cl : Cluster) (S : RaftState) (σ : StorContents) (l : List LogEntry) (ci : Nat)
    (e : LogEntry) (st : HardStateM) (rt c : w64)
    (hpos : 0 < ci) (hci : ci < 2 ^ 64) (hl : l[ci - 1]? = some e) (hbase : uint.Z S.base.index' < ci)
    (hA : plogTermAt S.base S.ents (W64 ci) = some e.term) (hc0 : σ.commit < ci) (hlast : ci ≤ σ.last)
    (hle : ci ≤ uint.nat c) (hrt : rt ≠ W64 0)
    (hst : st.Commit' = W64 ci ∧ st.Term' = (raftBootFix S ci e.term rt).term ∧
      st.Vote' = (raftBootFix S ci e.term rt).vote) :
    ⊢ wal.crashImageR (GF := GF) cl S σ -∗ isCommittedLogLb cl l -∗ committedAtTerm cl srvClusterN rt c -∗
      bootFixOf cl S { σ with hs := st } := by
  iintro Hci #Hl #Hct
  unfold wal.crashImageR
  icases Hci with ⟨%Hp, #Hsc, ⟨%l', #Hl', %Hl'p⟩⟩
  obtain ⟨hold, hrf⟩ := Hp
  have hp := catchupA_pure S σ ci e.term rt st hold hrf hA hc0 hlast hci hst
  obtain ⟨hb, he, -⟩ := raftBootFix_A (S := S) (rt := rt) hA
  unfold bootFixOf
  iexists l, ci, e, rt, c
  isplitr
  · ipureintro
    exact ⟨hpos, hci, hl, hbase, fun h => absurd hA h, hle, hrt⟩
  isplitr
  · iexact Hl
  isplitr
  · iexact Hct
  unfold wal.crashImageR
  isplitr
  · ipureintro; exact hp
  isplitr
  · iExactEq Hsc; unfold walSnapCert; rfl
  · iexists l'
    isplitr
    · iexact Hl'
    · ipureintro
      exact ⟨Hl'p.1, DurAgrees_congr hb he Hl'p.2⟩

/-- **The per-prefix tie across case (B)'s writes** (`compArmII`'s opened arm): every prefix from the synced mark
`m0 ≤ |H0|` of `H0 ++ [snap ci, save st []]` reads a state tied to `S` (the prefixes of `H0`, and `H0 ++ [snap ci]`
which reads as `H0`, `walRead_snoc_snap_above`) or `bootFixOf` (the whole, `walRead_snoc_snap_save`, given
`walNoDangling H0`, the restart's drop record's). -/
theorem catchupTieB (cl : Cluster) (S : RaftState) (H0 : WalHist) (m0 : Nat) (σ : StorContents)
    (m : SnapshotMetadataM) (al : Bool) (st : HardStateM)
    (hr : walRead H0 = some σ) (hm0 : m0 ≤ H0.length)
    (hm : uint.nat (walLastHS H0).Commit' < uint.nat m.Index') (hsc : st.Commit' = m.Index')
    (hND : walNoDangling H0) :
    ⊢ (∀ j : Nat, ⌜m0 ≤ j ∧ j ≤ H0.length⌝ -∗
        ∃ σ0 : StorContents, ⌜walRead (H0.take j) = some σ0⌝ ∗
          (wal.crashImageR (GF := GF) cl S σ0 ∨ bootFixOf cl S σ0)) -∗
      bootFixOf cl S ⟨st, some (SnapshotM.mk [] m), entryID.mk m.Term' m.Index', []⟩ -∗
      ∀ j : Nat, ⌜m0 ≤ j ∧ j ≤ (H0 ++ [WalOpG.snap m al, WalOpG.save st []]).length⌝ -∗
        ∃ σ0 : StorContents, ⌜walRead ((H0 ++ [WalOpG.snap m al, WalOpG.save st []]).take j) = some σ0⌝ ∗
          (wal.crashImageR cl S σ0 ∨ bootFixOf cl S σ0) := by
  iintro Hold #Hbf %j %hj
  have hL : (H0 ++ [WalOpG.snap m al, WalOpG.save st []]).length = H0.length + 2 := by simp
  by_cases hj0 : j ≤ H0.length
  · rw [List.take_append_of_le_length hj0]
    iapply Hold
    ipureintro; exact ⟨hj.1, hj0⟩
  · by_cases hj1 : j = H0.length + 1
    · subst hj1
      have hX : walRead ((H0 ++ [WalOpG.snap m al, WalOpG.save st []]).take (H0.length + 1)) =
          walRead (H0.take H0.length) := by
        have : (H0 ++ [WalOpG.snap m al, WalOpG.save st []]).take (H0.length + 1) = H0 ++ [.snap m al] := by
          rw [List.take_append, List.take_of_length_le (by omega)]; simp
        rw [this, walRead_snoc_snap_above H0 m al hm, List.take_length]
      rw [hX]
      iapply Hold
      ipureintro; exact ⟨hm0, Nat.le_refl _⟩
    · have hj2 : j = H0.length + 2 := by omega
      subst hj2
      rw [← hL, List.take_length,
        walRead_snoc_snap_save H0 m al st σ hr hm hsc hND]
      iexists _
      isplitr
      · ipureintro; rfl
      · iright; iexact Hbf

/-- **The per-prefix tie across case (A)'s write** (`compArmII`'s opened arm): every prefix from the synced mark
`m0` of `H0 ++ [save st []]` reads a state tied to `S` (the prefixes of `H0`) or `bootFixOf` (the whole,
`walRead_snoc_save_above`, given `walNoDangling H0`). -/
theorem catchupTieA (cl : Cluster) (S : RaftState) (H0 : WalHist) (m0 : Nat) (σ : StorContents)
    (st : HardStateM)
    (hr : walRead H0 = some σ)
    (hm : uint.nat (walLastHS H0).Commit' < uint.nat st.Commit')
    (hND : walNoDangling H0) :
    ⊢ (∀ j : Nat, ⌜m0 ≤ j ∧ j ≤ H0.length⌝ -∗
        ∃ σ0 : StorContents, ⌜walRead (H0.take j) = some σ0⌝ ∗
          (wal.crashImageR (GF := GF) cl S σ0 ∨ bootFixOf cl S σ0)) -∗
      bootFixOf cl S { σ with hs := st } -∗
      ∀ j : Nat, ⌜m0 ≤ j ∧ j ≤ (H0 ++ [WalOpG.save st ([] : List EntryM)]).length⌝ -∗
        ∃ σ0 : StorContents, ⌜walRead ((H0 ++ [WalOpG.save st ([] : List EntryM)]).take j) = some σ0⌝ ∗
          (wal.crashImageR cl S σ0 ∨ bootFixOf cl S σ0) := by
  iintro Hold #Hbf %j %hj
  have hL : (H0 ++ [WalOpG.save st []]).length = H0.length + 1 := by simp
  have hne : ¬ (st.Term' = W64 0 ∧ st.Vote' = W64 0 ∧ st.Commit' = W64 0) := by
    rintro ⟨-, -, h0⟩
    rw [h0] at hm; simp at hm
  by_cases hj0 : j ≤ H0.length
  · rw [List.take_append_of_le_length hj0]
    iapply Hold
    ipureintro; exact ⟨hj.1, hj0⟩
  · have hj1 : j = H0.length + 1 := by omega
    subst hj1
    rw [← hL, List.take_length, walRead_snoc_save_above H0 st σ hr (Nat.le_of_lt hm) hne hND]
    iexists _
    isplitr
    · ipureintro; rfl
    · iright; iexact Hbf

end iprop

section raft
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- **Raft's case-(B) premise from its durable log** ((ii), case (B); law 3's `plogTermAt S.base S.ents ci ≠ some
e.term → S.commit < ci`): raft's durable log through its commit is committed (`raftState_logViewE`) and agrees
with `S` (`replayDurAgrees`); committed logs are prefix-comparable (`isCommittedLogLb_agree`), so a commit at or
past `ci` puts the committed entry `e` at `ci` in `S`'s log. -/
theorem raftState_bootFixB_commit (cl : Cluster) (id : w64) (S : RaftState) (N : Namespace) (Em : CoPset)
    (hEm : ↑N ⊆ Em) (l : List LogEntry) (ci : Nat) (e : LogEntry)
    (hpos : 0 < ci) (hl : l[ci - 1]? = some e) (hbase : uint.Z S.base.index' < ci) :
    isCluster (GF := GF) cl N ∗ raftState cl id S ∗ isCommittedLogLb cl l ⊢ |={Em}=>
      raftState cl id S ∗ ⌜plogTermAt S.base S.ents (W64 ci) ≠ some e.term → uint.nat S.commit < ci⌝ := by
  iintro ⟨#Hcl, HrS, #Hl⟩
  imod raftState_logViewE cl id S N Em hEm $$ [Hcl HrS] with ⟨HrS, %fp, %hf, -, #Hc⟩
  · iframe Hcl HrS
  ihave %Hag := isCommittedLogLb_agree cl l (strip ((fp ++ S.ents).take (uint.nat S.commit))) $$ [$Hl $Hc]
  imodintro
  iframe HrS
  ipureintro
  intro hne
  apply Classical.byContradiction
  intro hge
  apply hne
  have hge' : ci ≤ uint.nat S.commit := by omega
  have hlen : (strip ((fp ++ S.ents).take (uint.nat S.commit))).length = uint.nat S.commit := by
    simp only [strip, List.length_map, List.length_take, Nat.min_eq_left hf.2.2]
  have hda := replayDurAgrees S fp _ hf.1 hf.2.1 (List.prefix_refl _)
  have hlS : (strip ((fp ++ S.ents).take (uint.nat S.commit)))[ci - 1]? = some e := by
    rcases Hag with h | h
    · exact prefix_lookup_Some hl h
    · have hlt : ci - 1 < (strip ((fp ++ S.ents).take (uint.nat S.commit))).length := by omega
      obtain ⟨x, hx⟩ : ∃ x, (strip ((fp ++ S.ents).take (uint.nat S.commit)))[ci - 1]? = some x :=
        ⟨_, List.getElem?_eq_getElem hlt⟩
      have := prefix_lookup_Some hx h
      rw [hl] at this
      cases this
      exact hx
  have hb : uint.nat S.base.index' ≤ ci - 1 + 1 := by
    have := uint_nat_eq S.base.index'; omega
  have := hda (ci - 1) e hb hlS
  have hI : W64 (((ci - 1 : Nat) : Int) + 1) = W64 ci := by
    congr 1; omega
  rw [hI] at this
  exact this

end raft

/-! ## Where (i), case (B), comes from: the snapshot record's validity

`bootFixOf_catchupB` takes `snapshotValid cl (SnapshotM.mk [] m)` for the record catch-up writes
(`m = ⟨cs, ci, ciTerm⟩`, `cs = buildConfStateFromV3store(be)`, `bootstrap.go:802`). Over existing lemmas it is
`srv_snap_make` (`etcdserver/SnapCert.lean`) at the cluster's server names `⟨C.γ, [], W64 0⟩` (`clusterFacts`'s
`srvRaftLogInv`, in `memberClusterFacts C`), at `ai := ci` and the image's applied log `A` (`srvCrashImageAt`'s
`srvRLogLb ρ.rd.raft A`, `uint.Z i = ai0 + |A|` with `ai0 = 0`), its last term `ciTerm` (`lastTermIs A ciTerm`:
the image's `srvCIPair cl i (metaTermOf D)` and `srvRLogLb` agree, `isCommittedLogLb_agree`), and `cs`'s
`confStateIs cs (Membership.simple cfg)` (the restart's `restModel_confState`, `RestConf.lean`, as `walSnapCS_valid`
takes it: the static cluster's caveat, `wal.stopImage`'s "Margin"). It registers the snapshot in the cluster's registry
(`srvSnapsReg`, data `[]`): a ghost update at the code's step, under `⊤`. Not proved here: it needs the code's boot
context (the image's rows at the catch-up), M5's. -/

end Robust
end etcd_dist
end EtcdGrove
end Perennial
