/- Lean-first (no Rocq counterpart).

# The lazy tie's ahead disjunct (S0, findings 1 and 8; coordinator-E #84 7581368028, batch text 7587415329, approved
7587429808)

`compArmII`'s per-prefix tie (`CompLaws.lean`) is `wal.crashImageR cl S σ0 ∨ bootFixOf cl S σ0`: a prefix a crash may
keep reads either a state raft's `S` holds, or, after catch-up's `SaveSnapshot` and `Save` (`catchUpWithBackend`, etcd
fork `94728676f`, `bootstrap.go:759-819`), the state raft's boot law (law 3, `raftBootFixC.law`) moves `S` to. The
witnesses of `bootFixOf` are exactly `raftBootFixC.law`'s premises, so a crash applies the law (`bootFixOf_crash`).
The prefixes' reads are `storage/WalCatchupPrefix.lean`'s.

Defs tier: definitions and lemmas over the law as a hypothesis (no `wp_proof`).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvCrashImage
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SrvRaftLog
public import Spec.go_etcd_io.raft.v3.RaftBootFix
public import Proof.go_etcd_io.etcd.server.v3.storage.WalCatchupPrefix

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A prefix read ahead of raft's state `S`** (S0 lazy tie, coordinator-E #84 7587415329): the records `σ0` are the
WAL's crash image of `raftBootFix S ci e.term rt`, the state catch-up writes (`catchUpWithBackend`, etcd fork
`94728676f`, `bootstrap.go:759-819`: the backend's consistent index `ci`, its entry `e` in the committed log `l`, the
raft term `rt` saved with it, committed through `c ≥ ci`), with `raftBootFixC.law`'s premises. -/
def bootFixOf (cl : Cluster) (S : RaftState) (σ0 : StorContents) : IProp GF :=
  iprop(∃ (l : List LogEntry) (ci : Nat) (e : LogEntry) (rt c : w64),
    ⌜0 < ci ∧ ci < 2 ^ 64 ∧ l[ci - 1]? = some e ∧ uint.Z S.base.index' < ci ∧
      (plogTermAt S.base S.ents (W64 ci) ≠ some e.term → uint.nat S.commit < ci) ∧ ci ≤ uint.nat c ∧ rt ≠ W64 0⌝ ∗
    isCommittedLogLb cl l ∗ committedAtTerm cl srvClusterN rt c ∗
    wal.crashImageR cl (raftBootFix S ci e.term rt) σ0)

instance bootFixOf_persistent (cl : Cluster) (S : RaftState) (σ0 : StorContents) :
    Persistent (bootFixOf (GF := GF) cl S σ0) := by
  unfold bootFixOf wal.crashImageR; infer_instance

end defs

section tie
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

instance crashImageR_persistent (cl : Cluster) (S : RaftState) (σ0 : StorContents) :
    Persistent (wal.crashImageR (GF := GF) cl S σ0) := by
  unfold wal.crashImageR; infer_instance

/-- **I-CU, the per-prefix tie** (persistent; raftcrash's keep arm text, `KEEP-ARM.md`, 2026-12-11): every prefix of
the WAL's history `Hs` a crash may keep, from the synced mark `m0` on, reads as records that hold raft's restart
state `S` or that raft's boot law moves `S` to (`bootFixOf`; catch-up's `SaveSnapshot` and `Save` before their
`Sync`, etcd fork `8b012706e4ed`, `bootstrap.go:782-846`). The keep's open pre-raft and closed arms carry it; a crash
applies `bootFixOf_crash` at the kept prefix. -/
def keepTie (cl : Cluster) (S : RaftState) (Hs : WalHist) (m0 : Nat) : IProp GF :=
  iprop(□ ∀ j : Nat, ⌜m0 ≤ j ∧ j ≤ Hs.length⌝ -∗
    ∃ σ0 : StorContents, ⌜walRead (Hs.take j) = some σ0⌝ ∗
      (wal.crashImageR cl S σ0 ∨ bootFixOf cl S σ0))

instance keepTie_persistent (cl : Cluster) (S : RaftState) (Hs : WalHist) (m0 : Nat) :
    Persistent (keepTie (GF := GF) cl S Hs m0) := by
  unfold keepTie; infer_instance

/-- A `Sync` raises the synced mark: fewer prefixes to tie. -/
theorem keepTie_raise {cl : Cluster} {S : RaftState} {Hs : WalHist} {m0 m1 : Nat} (h : m0 ≤ m1) :
    keepTie (GF := GF) cl S Hs m0 ⊢ keepTie cl S Hs m1 := by
  iintro #Ht
  iunfold keepTie at Ht
  iunfold keepTie
  imodintro
  iintro %j %hj
  iapply Ht
  ipureintro; omega

/-- The tie at the history's end (the read a restart at the whole history makes). -/
theorem keepTie_last {cl : Cluster} {S : RaftState} {Hs : WalHist} {m0 : Nat} (hm : m0 ≤ Hs.length) :
    keepTie (GF := GF) cl S Hs m0 ⊢ ∃ σ0 : StorContents, ⌜walRead Hs = some σ0⌝ ∗
      (wal.crashImageR cl S σ0 ∨ bootFixOf cl S σ0) := by
  iintro #Ht
  iunfold keepTie at Ht
  have hj : m0 ≤ Hs.length ∧ Hs.length ≤ Hs.length := ⟨hm, Nat.le_refl _⟩
  ihave Hl := Ht $$ %Hs.length %hj
  isimp only [List.take_length] at Hl
  iexact Hl

/-- **A write extends the tie** (I-CU): the new prefix `Hs ++ [o]` reads `σ`, which holds `S` or is `S` moved by
the boot law. -/
theorem keepTie_snoc {cl : Cluster} {S : RaftState} {Hs : WalHist} {m0 : Nat} (o : WalOp) (σ : StorContents)
    (hr : walRead (Hs ++ [o]) = some σ) :
    keepTie (GF := GF) cl S Hs m0 ∗ (wal.crashImageR cl S σ ∨ bootFixOf cl S σ) ⊢ keepTie cl S (Hs ++ [o]) m0 := by
  iintro ⟨#Ht, #Hn⟩
  iunfold keepTie at Ht
  iunfold keepTie
  imodintro
  iintro %j %hj
  by_cases hle : j ≤ Hs.length
  · rw [List.take_append_of_le_length hle]
    iapply Ht
    ipureintro; omega
  · have hj' : j = (Hs ++ [o]).length := by simp at hj ⊢; omega
    rw [hj', List.take_length]
    iexists σ
    isplitr
    · ipureintro; exact hr
    · iexact Hn

/-- A write that does not change the read (a record a restart skips) keeps the tie. -/
theorem keepTie_snoc_same {cl : Cluster} {S : RaftState} {Hs : WalHist} {m0 : Nat} (o : WalOp)
    (hm : m0 ≤ Hs.length) (hr : walRead (Hs ++ [o]) = walRead Hs) :
    keepTie (GF := GF) cl S Hs m0 ⊢ keepTie cl S (Hs ++ [o]) m0 := by
  iintro #Ht
  ihave Hl := keepTie_last hm $$ Ht
  icases Hl with ⟨%σ, %hσ, #Hn⟩
  iapply keepTie_snoc o σ (by rw [hr]; exact hσ)
  isplitl
  · iexact Ht
  · iexact Hn

/-- **C12 arm A's `Save(st, nil)`** (I-CU; `bootstrap.go:815-817`): `st` raises the commit above the old one; the
new prefix reads the old records at `st` (`walRead_snoc_save_raise`), which must be `S` moved by the boot law. -/
theorem keepTie_save_raise {cl : Cluster} {S : RaftState} {Hs : WalHist} {m0 : Nat} (st : HardStateM)
    (σ : StorContents) (hr : walRead Hs = some σ)
    (hm : uint.nat (walLastHS Hs).Commit' < uint.nat st.Commit')
    (hlive : ∀ m' al', WalOpG.snap m' al' ∈ walLive Hs → uint.nat m'.Index' ≤ uint.nat (walLastHS Hs).Commit') :
    keepTie (GF := GF) cl S Hs m0 ∗ bootFixOf cl S { σ with hs := st } ⊢
      keepTie cl S (Hs ++ [.save st []]) m0 := by
  iintro ⟨#Ht, #Hb⟩
  iapply keepTie_snoc (.save st []) { σ with hs := st } (walRead_snoc_save_raise Hs st σ hr hm hlive)
  isplitl
  · iexact Ht
  · iright; iexact Hb

/-- **C12 arm B's `SaveSnapshot`** (I-CU; `bootstrap.go:826`): a snapshot record above the commit reads as before
(`walRead_snoc_snap_above`): the tie at the old end. -/
theorem keepTie_snap_above {cl : Cluster} {S : RaftState} {Hs : WalHist} {m0 : Nat} (m : SnapshotMetadataM)
    (al : Bool) (hm0 : m0 ≤ Hs.length) (hm : uint.nat (walLastHS Hs).Commit' < uint.nat m.Index') :
    keepTie (GF := GF) cl S Hs m0 ⊢ keepTie cl S (Hs ++ [.snap m al]) m0 :=
  keepTie_snoc_same (.snap m al) hm0 (walRead_snoc_snap_above Hs m al hm)

/-- **C12 arm B's `Save(st, nil)` after its `SaveSnapshot`** (I-CU; `bootstrap.go:829-831`): the prefix reads the
state at the new snapshot with the hard state `st` (`walRead_snoc_snap_save`), which must be `S` moved by the boot
law. -/
theorem keepTie_snap_save {cl : Cluster} {S : RaftState} {Hs : WalHist} {m0 : Nat} (m : SnapshotMetadataM)
    (al : Bool) (st : HardStateM) (σ : StorContents) (hr : walRead Hs = some σ)
    (hm : uint.nat (walLastHS Hs).Commit' < uint.nat m.Index') (hst : st.Commit' = m.Index')
    (hlive : ∀ m' al', WalOpG.snap m' al' ∈ walLive Hs → uint.nat m'.Index' ≤ uint.nat (walLastHS Hs).Commit') :
    keepTie (GF := GF) cl S (Hs ++ [.snap m al]) m0 ∗
      bootFixOf cl S ⟨st, some (SnapshotM.mk [] m), entryID.mk m.Term' m.Index', []⟩ ⊢
      keepTie cl S (Hs ++ [.snap m al] ++ [.save st []]) m0 := by
  iintro ⟨#Ht, #Hb⟩
  iapply keepTie_snoc (.save st []) _ (by
    rw [List.append_assoc]; exact walRead_snoc_snap_save Hs m al st σ hr hm hst hlive)
  isplitl
  · iexact Ht
  · iright; iexact Hb

end tie

section armA
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **The hard state catch-up saves** (`bootstrap.go:810-813`): commit `ci`; the term raised to `max t rt` (the
backend's consistent term and the raft term saved with it) with the vote cleared when that is above the WAL's term,
and the WAL's term and vote otherwise. (I-CU; `raftBootFix`'s term and vote, `RaftBootFix.lean`.) -/
def catchUpHS (hs : HardStateM) (ci : Nat) (t rt : w64) : HardStateM :=
  let T := if uint.Z t ≤ uint.Z rt then rt else t
  if uint.Z hs.Term' < uint.Z T then ⟨T, W64 0, W64 ci⟩ else ⟨hs.Term', hs.Vote', W64 ci⟩

theorem catchUpHS_commit (hs : HardStateM) (ci : Nat) (t rt : w64) :
    (catchUpHS hs ci t rt).Commit' = W64 ci := by
  unfold catchUpHS; dsimp only; split <;> split <;> rfl

/-- A storage restarted at a base `b` at or above `S`'s reads `S`'s terms above `b`. -/
theorem plogTermAt_entsFrom (S : RaftState) (b : entryID) (j : w64)
    (hb : uint.Z S.base.index' ≤ uint.Z b.index') (hj : uint.Z b.index' < uint.Z j) :
    plogTermAt b (S.entsFrom b) j = plogTermAt S.base S.ents j := by
  unfold plogTermAt RaftState.entsFrom
  rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega), List.getElem?_drop]
  congr 2
  omega

/-- **C12 arm A's raised records are tied by the boot law** (I-CU, E7-CU; `bootstrap.go:815-817`): the WAL's last
read `σ` holds raft's `S` (`crashImageR`, walOpen's tie), the backend's consistent index `ci` is above its commit and
its log holds `(ci, t)` (Go's `inLog`); `(ci, t)` is a committed entry (`srvCIPair`, the image certificate's) and
`rt ≠ 0` is certified for `ci` (`srvRtCert`, `dsRt`'s second arm). Then the read after `Save(st, nil)`, `σ` at
`catchUpHS`, is the crash image of `raftBootFix S ci t rt`, with the boot law's premises: `bootFixOf`. -/
theorem bootFixOf_armA (cl : Cluster) (S : RaftState) (σ : StorContents) (ci : Nat) (t rt : w64)
    (hci : 0 < ci) (hci64 : ci < 2 ^ 64) (hcom : σ.commit < ci)
    (hin : plogTermAt σ.base σ.ents (W64 ci) = some t) :
    wal.crashImageR (GF := GF) cl S σ ∗ srvCIPair cl (W64 ci) t ∗ ⌜rt ≠ W64 0⌝ ∗ srvRtCert cl (W64 ci) rt ⊢
      bootFixOf cl S { σ with hs := catchUpHS σ.hs ci t rt } := by
  iintro ⟨Hci, Hpair, %hrt, Hrt⟩
  iunfold wal.crashImageR at Hci
  icases Hci with ⟨%hpure, #Hsc, %l', #Hl', %hl'⟩
  obtain ⟨hSH, hRF⟩ := hpure
  obtain ⟨hbl, hag⟩ := hl'
  iunfold srvCIPair at Hpair
  icases Hpair with ⟨%l, %e, #Hl, %hle⟩
  obtain ⟨-, hle, het⟩ := hle
  iunfold srvRtCert at Hrt
  icases Hrt with ⟨%c, #Hct, %hcc⟩
  have hn : uint.nat (W64 (ci : Int)) = ci := by word
  have hz : uint.Z (W64 (ci : Int)) = ci := by word
  rw [hn] at hle
  rw [hz] at hcc
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := hSH
  have hbz : uint.Z σ.base.index' < uint.Z (W64 (ci : Int)) := by
    rw [hz]; simp only [StorContents.b, StorContents.commit] at h6 hcom; have := uint_nat_eq σ.base.index'; omega
  have hS : plogTermAt S.base S.ents (W64 (ci : Int)) = some e.term := by
    rw [het, ← plogTermAt_entsFrom S σ.base _ h1 hbz, ← h3]; exact hin
  -- Go's `inLog` puts `ci` within the records
  have hlast : ci ≤ σ.last := by
    unfold plogTermAt at hin
    rw [if_neg (by omega), if_neg (by omega)] at hin
    simp only [StorContents.last, StorContents.b]
    have := uint_nat_eq σ.base.index'
    rcases Nat.lt_or_ge ((uint.Z (W64 (ci : Int)) - uint.Z σ.base.index' - 1).toNat) σ.ents.length with hk | hk
    · rw [hz] at hk; omega
    · rw [List.getElem?_eq_none hk] at hin; simp at hin
  iunfold bootFixOf
  iexists l, ci, e, rt, c
  isplitr
  · ipureintro
    refine ⟨hci, hci64, hle, ?_, fun h => absurd hS h, by have := uint_nat_eq c; omega, hrt⟩
    have := uint_nat_eq σ.base.index'
    simp only [StorContents.b, StorContents.commit] at h6 hcom
    omega
  isplitr
  · iexact Hl
  isplitr
  · iexact Hct
  iunfold wal.crashImageR
  have hfix : raftBootFix S ci e.term rt =
      { S with term := (catchUpHS σ.hs ci t rt).Term', vote := (catchUpHS σ.hs ci t rt).Vote',
               commit := if uint.nat S.commit < ci then W64 ci else S.commit } := by
    unfold raftBootFix catchUpHS
    rw [if_pos (by rw [hS]), ← het, h4, h5]
    by_cases hT : uint.Z S.term < uint.Z (if uint.Z e.term ≤ uint.Z rt then rt else e.term)
    · simp only [hT, ↓reduceIte]
    · simp only [hT, ↓reduceIte]
  rw [hfix]
  have hcm := catchUpHS_commit σ.hs ci t rt
  have hsc : walSnapCert (GF := GF) cl { σ with hs := catchUpHS σ.hs ci t rt } = walSnapCert cl σ := rfl
  rw [hsc]
  isplitr
  · ipureintro
    obtain ⟨r1, r2, r3, r4, r5⟩ := hRF
    simp only [StorContents.b, StorContents.commit, StorContents.last] at h6 h8 hcom hlast r2 r3 r4
    have hb := uint_nat_eq σ.base.index'
    refine ⟨⟨h1, h2, h3, rfl, rfl, ?_, ?_, ?_, h9⟩, ⟨r1, ?_, ?_, ?_, r5⟩⟩
    · simp only [StorContents.b, StorContents.commit, hcm, hn]; omega
    · simp only [StorContents.commit, hcm, hn]; split <;> word
    · intro sv hsv
      obtain ⟨ha, hb'⟩ := h8 sv hsv
      simp only [StorContents.b, StorContents.commit, hcm, hn]; exact ⟨ha, by omega⟩
    · exact r2
    · simp only [StorContents.b, StorContents.commit, hcm, hn]; omega
    · simp only [StorContents.last, StorContents.b, StorContents.commit, hcm, hn]; omega
  isplitr
  · iexact Hsc
  · iexists l'
    iframe Hl'
    ipureintro
    exact ⟨hbl, hag⟩

/-- **C12 arm B's records at the new snapshot are tied by the boot law** (I-CU, E7-CU; `bootstrap.go:826-831`): as
`bootFixOf_armA`, but the log does not hold `(ci, t)` (Go's `!inLog`), so the read after `SaveSnapshot(ci)` and
`Save(st, nil)` is the snapshot record's state; it is the crash image of `raftBootFix S ci t rt`'s case (B) (the
empty log at the base `(t, ci)`), given the snapshot's certificate (`snapshotValid`, the data side's, which also
bounds `ci`) and raft's commit below `ci` (`hcl`, the keep's `cu.commitLt`, `raftState_bootFixCommit`). -/
theorem bootFixOf_armB (cl : Cluster) (S : RaftState) (σ : StorContents) (ci : Nat) (t rt : w64)
    (md : SnapshotMetadataM) (hci : 0 < ci) (hci64 : ci < 2 ^ 64) (hcom : σ.commit < ci)
    (hnot : plogTermAt σ.base σ.ents (W64 ci) ≠ some t) (hmi : md.Index' = W64 ci) (hmt : md.Term' = t)
    (hcl : plogTermAt S.base S.ents (W64 ci) ≠ some t → uint.nat S.commit < ci) :
    wal.crashImageR (GF := GF) cl S σ ∗ srvCIPair cl (W64 ci) t ∗ ⌜rt ≠ W64 0⌝ ∗ srvRtCert cl (W64 ci) rt ∗
      snapshotValid cl (SnapshotM.mk [] md) ⊢
      bootFixOf cl S ⟨catchUpHS σ.hs ci t rt, some (SnapshotM.mk [] md), entryID.mk md.Term' md.Index', []⟩ := by
  iintro ⟨Hci, Hpair, %hrt, Hrt, #Hsv⟩
  iunfold wal.crashImageR at Hci
  icases Hci with ⟨%hpure, -, -⟩
  obtain ⟨hSH, -⟩ := hpure
  iunfold srvCIPair at Hpair
  icases Hpair with ⟨%l, %e, #Hl, %hle⟩
  obtain ⟨-, hle, het⟩ := hle
  iunfold srvRtCert at Hrt
  icases Hrt with ⟨%c, #Hct, %hcc⟩
  have hn : uint.nat (W64 (ci : Int)) = ci := by word
  have hz : uint.Z (W64 (ci : Int)) = ci := by word
  rw [hn] at hle
  rw [hz] at hcc
  obtain ⟨h1, -, h3, h4, h5, h6, -, -, -⟩ := hSH
  have hbz : uint.Z σ.base.index' < uint.Z (W64 (ci : Int)) := by
    rw [hz]; simp only [StorContents.b, StorContents.commit] at h6 hcom; have := uint_nat_eq σ.base.index'; omega
  have hS : plogTermAt S.base S.ents (W64 (ci : Int)) ≠ some e.term := by
    rw [het, ← plogTermAt_entsFrom S σ.base _ h1 hbz, ← h3]; exact hnot
  have hSc := hcl (by rw [← het]; exact hS)
  -- the snapshot's certificate bounds `ci`
  iunfold snapshotValid at Hsv
  icases Hsv with ⟨%ls, %m, #Hls, #Hconf, #Hmade, %hsv⟩
  have hsv' := hsv
  obtain ⟨hlen, -, -, -, h61, -⟩ := hsv'
  simp only [hmi, hn] at hlen
  have hlc : ci ≤ l.length := (List.getElem?_eq_some_iff.mp hle).1 |> fun h => by omega
  iunfold bootFixOf
  iexists l, ci, e, rt, c
  isplitr
  · ipureintro
    refine ⟨hci, hci64, hle, ?_, fun _ => hSc, by have := uint_nat_eq c; omega, hrt⟩
    have := uint_nat_eq σ.base.index'
    simp only [StorContents.b, StorContents.commit] at h6 hcom
    omega
  isplitr
  · iexact Hl
  isplitr
  · iexact Hct
  have hfix : raftBootFix S ci e.term rt =
      { term := (catchUpHS σ.hs ci t rt).Term', vote := (catchUpHS σ.hs ci t rt).Vote',
        base := entryID.mk md.Term' md.Index', ents := [], commit := W64 ci } := by
    unfold raftBootFix catchUpHS
    rw [if_neg hS, ← het, h4, h5, hmi, hmt, het]
    by_cases hT : uint.Z S.term < uint.Z (if uint.Z t ≤ uint.Z rt then rt else t)
    · simp only [hT, ↓reduceIte]
    · simp only [hT, ↓reduceIte]
  rw [hfix]
  have hcm := catchUpHS_commit σ.hs ci t rt
  iunfold wal.crashImageR
  isplitr
  · ipureintro
    refine ⟨⟨?_, ?_, ?_, rfl, rfl, ?_, ?_, ?_, fun _ => rfl⟩, ⟨?_, ?_, ?_, ?_, ?_⟩⟩
    · exact Int.le_refl _
    · unfold plogTermAt; simp
    · simp [RaftState.entsFrom]
    · simp only [StorContents.b, StorContents.commit, hcm, hn, hmi]; omega
    · simp only [StorContents.commit, hcm, hn]; omega
    · intro sv hsv
      simp only [Option.some.injEq] at hsv
      subst hsv
      simp only [StorContents.b, StorContents.commit, hcm, hn, hmi]; omega
    · intro j e' h; simp at h
    · simp only [StorContents.last, StorContents.b, hmi, hn]; simp; omega
    · simp only [StorContents.b, StorContents.commit, hcm, hn, hmi]; omega
    · simp only [StorContents.last, StorContents.b, StorContents.commit, hcm, hn, hmi]; simp
    · right; exact ⟨md, rfl, rfl⟩
  isplitr
  · iunfold walSnapCert
    iright
    iexists md
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    · iunfold snapshotValid
      iexists ls, m
      iframe Hls Hconf Hmade
      ipureintro; exact hsv
  · iexists l.take ci
    isplitr
    · iapply isCommittedLogLb_mono cl (l.take ci) l (List.take_prefix _ _)
      iexact Hl
    · ipureintro
      refine ⟨by simp only [StorContents.b, hmi, hn, List.length_take]; omega, ?_⟩
      intro i e' hi he'
      rw [List.getElem?_take] at he'
      by_cases hic : i < ci
      · rw [if_pos hic] at he'
        simp only [hmi, hn] at hi
        have hi' : i = ci - 1 := by have := uint_nat_eq md.Index'; omega
        subst hi'
        rw [hle] at he'
        cases he'
        unfold plogTermAt
        have hz' : uint.Z (W64 ((↑(ci - 1) : Int) + 1)) = ci := by
          have : ((↑(ci - 1) : Int) + 1) = ci := by omega
          rw [this]; exact hz
        simp only [hz', hmi, hz]
        simp [hmt, het]
      · rw [if_neg hic] at he'; cases he'

end armA

section crash
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [StorageModel GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]
variable [CrashGS GF]

/-- **The lazy tie at a crash** (S0, coordinator-E #84 7587415329): over raft's boot law in its crash form
(`raftBootFixC.law`), a tie read ahead of `S` (`bootFixOf`) moves raft's durable state to the one the prefix holds;
a tie at `S` keeps it. -/
theorem bootFixOf_crash (hBF : raftBootFixC.law (GF := GF)) (cl : Cluster) (id : w64) (S : RaftState)
    (σ0 : StorContents) (E : CoPset) (hE : ↑srvClusterN ⊆ E) :
    ⊢ isCluster (GF := GF) cl srvClusterN -∗ nodeVacant cl id -∗ raftState cl id S -∗
      (wal.crashImageR cl S σ0 ∨ bootFixOf cl S σ0) ={E}=∗
      nodeVacant cl id ∗ ∃ S', raftState cl id S' ∗ wal.crashImageR cl S' σ0 := by
  iintro #Hcl Hv HS Ht
  icases Ht with (Hci | Hbf)
  · imodintro
    isplitl [Hv]
    · iexact Hv
    · iexists S
      isplitl [HS]
      · iexact HS
      · iexact Hci
  · unfold bootFixOf
    icases Hbf with ⟨%l, %ci, %e, %rt, %c, %hp, #Hl, #Hct, Hci⟩
    obtain ⟨h0, h1, h2, h3, h4, h5, h6⟩ := hp
    ihave Hm := hBF cl srvClusterN id S l ci e rt c E hE h0 h1 h2 h3 h4 h5 h6 $$ Hcl Hv Hl Hct HS
    imod Hm with ⟨Hv, HS⟩
    imodintro
    isplitl [Hv]
    · iexact Hv
    · iexists raftBootFix S ci e.term rt
      isplitl [HS]
      · iexact HS
      · iexact Hci

end crash

end Robust
end etcd_dist
end EtcdGrove
end Perennial
