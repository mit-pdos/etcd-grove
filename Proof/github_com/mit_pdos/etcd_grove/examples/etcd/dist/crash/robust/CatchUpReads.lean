/- Lean-first (no Rocq counterpart).

# C12's new reads are committed (E8-CU, I-W/I-S; walcu, 2026-12-12)

`catchUpWithBackend` (etcd fork `8b012706e4ed`, `bootstrap.go:782-846`) appends reads to the WAL; C12's post certifies
them (`walReadOk`, the C10/C11 read certificate: committed in some committed log, `ReadCmt`, and the snapshot record's
data certificate, `walSnapDur`):
- arm A: the old read `σ` at the hard state `catchUpHS` (commit `ci`): its entries through `ci` are raft's durable
  log's, committed through `ci` (raft's `raftState_bootFixLog`, from the keep), and its snapshot is `σ`'s;
- arm B: the empty read at the new snapshot `(t, ci)`: committed by the image certificate's `srvCIPair` (base =
  commit = `ci`), its snapshot certified by the data side's record at `ci`.

Defs tier: lemmas, no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BootFixTie
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvWalCrash

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver

section reads
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **Arm B's read is committed** (E8-CU; `bootstrap.go:826-831`): the read at the new snapshot `md` (index `ci`, its
base and commit) has no entries; `(ci, t)` is a committed entry (`srvCIPair`), and the data side certifies the
record at `ci` (`sd`). -/
theorem walReadOk_armB (cl : Cluster) (sd : w64 → IProp GF) (σ : StorContents) (ci : Nat) (t rt : w64)
    (md : SnapshotMetadataM) (hci64 : ci < 2 ^ 64) (hmi : md.Index' = W64 ci) :
    srvCIPair (GF := GF) cl (W64 ci) t ∗ □ sd md.Index' ⊢
      walReadOk cl sd ⟨catchUpHS σ.hs ci t rt, some (SnapshotM.mk [] md), entryID.mk md.Term' md.Index', []⟩ := by
  iintro ⟨Hpair, #Hsd⟩
  iunfold srvCIPair at Hpair
  icases Hpair with ⟨%l, %e, #Hl, %hle⟩
  obtain ⟨-, hle, -⟩ := hle
  have hn : uint.nat (W64 (ci : Int)) = ci := by word
  rw [hn] at hle
  have hlc : ci ≤ l.length := by have := (List.getElem?_eq_some_iff.mp hle).1; omega
  have hcm := catchUpHS_commit σ.hs ci t rt
  iunfold walReadOk
  isplitr
  · iexists l
    iframe Hl
    ipureintro
    refine ⟨?_, ?_, ?_⟩
    · simp only [StorContents.b, StorContents.commit, hcm, hmi, hn]; omega
    · simp only [StorContents.commit, hcm, hn]; omega
    · intro i hb hc
      simp only [StorContents.b, StorContents.commit, hcm, hmi, hn] at hb hc
      omega
  · iunfold walSnapDur
    iright
    iexists md
    isplitr
    · ipureintro; rfl
    · iexact Hsd

/-- **Arm A's read is committed** (E8-CU; `bootstrap.go:815-817`): the old read `σ` (certified, `walReadOk`) at the
hard state `catchUpHS` with commit `ci` (Go's `inLog`: `ci` within its entries); raft's durable log `fp ++ S.ents`
committed through `ci` (`raftState_bootFixLog`'s view, from the keep), whose entries above `σ`'s base are `σ`'s
(`StorageHoldsHF`: `σ.ents = S.entsFrom σ.base`). -/
theorem walReadOk_armA (cl : Cluster) (sd : w64 → IProp GF) (S : RaftState) (σ : StorContents) (ci : Nat)
    (t rt : w64) (fp : List EntryM) (hci : ci < 2 ^ 64) (hcom : σ.commit < ci) (hlast : ci ≤ σ.last)
    (hfull : FullOk S.base fp) (hlen : ci ≤ (fp ++ S.ents).length)
    (h1 : uint.Z S.base.index' ≤ uint.Z σ.base.index') (h3 : σ.ents = S.entsFrom σ.base) :
    walReadOk (GF := GF) cl sd σ ∗ isCommittedLogLb cl (strip ((fp ++ S.ents).take ci)) ⊢
      walReadOk cl sd { σ with hs := catchUpHS σ.hs ci t rt } := by
  iintro ⟨Hold, #Hlb⟩
  iunfold walReadOk at Hold
  icases Hold with ⟨⟨%l0, -, %hc0⟩, #Hsd⟩
  have hn : uint.nat (W64 (ci : Int)) = ci := by word
  have hcm := catchUpHS_commit σ.hs ci t rt
  obtain ⟨hb0, -, -⟩ := hc0
  have hfl : (fp.length : Int) = uint.Z S.base.index' := hfull.1
  iunfold walReadOk
  isplitr
  · iexists strip ((fp ++ S.ents).take ci)
    iframe Hlb
    ipureintro
    refine ⟨?_, ?_, ?_⟩
    · simp only [StorContents.b, StorContents.commit, hcm, hn] at hb0 hcom ⊢; omega
    · simp only [StorContents.commit, hcm, hn]; unfold strip; rw [List.length_map, List.length_take]; omega
    · intro i hb hc
      simp only [StorContents.b, StorContents.commit, hcm, hn] at hb hc
      simp only [StorContents.b]
      unfold strip
      rw [List.getElem?_map, List.getElem?_take_of_lt (by omega), h3]
      unfold RaftState.entsFrom
      rw [List.getElem?_drop, List.getElem?_append_right (by have := uint_nat_eq σ.base.index'; omega)]
      congr 2
      have := uint_nat_eq σ.base.index'
      have := uint_nat_eq S.base.index'
      omega
  · have hsd : walSnapDur (GF := GF) sd { σ with hs := catchUpHS σ.hs ci t rt } = walSnapDur sd σ := rfl
    rw [hsd]
    iexact Hsd

end reads

end Robust
end etcd_dist
end EtcdGrove
end Perennial
