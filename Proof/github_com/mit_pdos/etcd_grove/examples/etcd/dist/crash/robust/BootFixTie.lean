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
