/-
**Encoding and merging a `walpb.Snapshot`, as the generated `PbModelSize`/`PbModelAppend`/
`PbModelMergeFrom` do** (#37 stage S3d, 2026-12-03): the vocabulary of their specs, in the WAL's
(`WalEnc.WalSnapC`, `walSnapRoC`, `wsnapDecSt`), over raft's `ConfState` methods for the nested conf
state (the content as raft's `CSC`, `WalCsC.toCSC`).

- `csEnc_length` (over `csEnc_toCSC`, `PbSnapshotDecCore.lean`): the WAL's conf state encoding has raft's
  `csSize`, what `ConfState.PbModelSize` computes; `snapEnc_unfold`, `walSnapSize_eq`: the snapshot's
  encoding and size field by field, as `PbModelAppend` writes it and `PbModelSize` sums it.
- `wsnapMergeC c src`: a snapshot holding `src` merged into one holding `c` (`proto.Merge`): `Index` and
  `Term` overwritten if set, a set conf state merged into `c`'s (empty if none, raft's `csMergeC`), the
  unknown fields appended; `wsnapMergeC_empty`: into the empty snapshot (`Clone`), `src` itself.
- `walCsRoC_csPtsCC`: a frozen conf state (the WAL's `walCsRoC`) is raft's `csPtsCC` at `DFrac.discard`,
  what raft's `ConfState` methods take.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.walpb.PbSnapshotDec
public import Proof.go_etcd_io.raft.v3.PbEncLoop
public import Proof.go_etcd_io.raft.v3.PbSnapEnc

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage.wal go_etcd_io.raft.v3 WalEnc

section pure
variable [GooseExts]

theorem WalEnc.csEnc_length (c : WalCsC) : (csEnc c).length = csSize c.toCSC := by
  rw [csEnc_toCSC, csEncC_length]

/-- **`snapEnc` field by field**, as `PbModelAppend` writes it. -/
theorem WalEnc.snapEnc_unfold (s : WalSnapC) :
    snapEnc s =
      (match s.index with | none => [] | some v => Wire.tag 1 0 ++ varintEnc v.toNat) ++
      (match s.term with | none => [] | some v => Wire.tag 2 0 ++ varintEnc v.toNat) ++
      (match s.csC with
        | none => [] | some c => Wire.tag 3 2 ++ varintEnc (csEncC c).length ++ csEncC c) ++ s.uf := by
  rcases s with ⟨ix, tm, cs, uf⟩
  cases ix <;> cases tm <;> cases cs <;>
    simp [snapEnc, optVarintField, optBytesField, WalSnapC.csC, Wire.tag, uint.nat, csEnc_toCSC]

/-- **`walSnapSize` field by field**, as `PbModelSize` sums it. -/
theorem WalEnc.walSnapSize_eq (s : WalSnapC) :
    walSnapSize s =
      optW64Size s.index + optW64Size s.term +
      (match s.csC with | none => 0 | some c => lenSize (csSize c)) + s.uf.length := by
  unfold walSnapSize
  rw [snapEnc_unfold]
  have h8 : (varintEnc 8).length = 1 := by rw [Wire.varintEnc_lt128 (by decide)]; rfl
  have h16 : (varintEnc 16).length = 1 := by rw [Wire.varintEnc_lt128 (by decide)]; rfl
  have h26 : (varintEnc 26).length = 1 := by rw [Wire.varintEnc_lt128 (by decide)]; rfl
  rcases s with ⟨ix, tm, cs, uf⟩
  cases ix <;> cases tm <;> cases cs <;>
    (simp [WalSnapC.csC, optW64Size, optVarintSize, lenSize, varintSize, Wire.tag, csEncC_length,
      h8, h16, h26]; try omega)

/-- A snapshot's conf state's size is at most the snapshot's. -/
theorem WalEnc.walSnapSize_cs_le (c : WalSnapC) (w : WalCsC) (h : c.confState = some w) :
    csSize w.toCSC ≤ walSnapSize c := by
  rw [walSnapSize_eq]
  simp only [WalSnapC.csC, h, Option.map_some, lenSize]
  omega

/-- **A snapshot holding `src` merged into one holding `c`** (see the file header). -/
def wsnapMergeC (c src : WalSnapC) : WalSnapC :=
  ⟨src.index.or c.index, src.term.or c.term,
   match src.confState with
    | none => c.confState
    | some s => some (WalCsC.ofCSC (csMergeC (c.csC.getD csEmpty) s.toCSC)),
   c.uf ++ src.uf⟩

theorem wsnapMergeC_empty (src : WalSnapC) : wsnapMergeC wsnapEmpty src = src := by
  rcases src with ⟨ix, tm, cs, uf⟩
  cases cs <;>
    simp [wsnapMergeC, wsnapEmpty, WalSnapC.csC, csMergeC_empty, WalCsC.ofCSC_toCSC]

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]

/-- **A frozen conf state is raft's `csPtsCC` at `DFrac.discard`** (see the file header). -/
theorem walCsRoC_csPtsCC (p : Loc) (c : WalCsC) :
    walCsRoC (GF := GF) p c ⊢ csPtsCC p DFrac.discard c.toCSC false := by
  unfold walCsRoC csPtsCC walCsHidden
  iintro ⟨%sv, %sl, %so, %sn, %pa, %Hn, #H1, #H2, #H3, #H4, #H5, #H6, #H7, #H8, #H9, #Ha, #Hh⟩
  iexists sv, sl, so, sn, pa
  rcases c with ⟨v, l, vo, ln, al, uf⟩
  have hc : ∀ o : Option Bool, recCell (GF := GF) pa o = optCell pa o := by
    intro o; cases o <;> rfl
  rw [hc]
  simp only [WalCsC.toCSC]
  iframe #
  isplitr
  · ipureintro; exact Hn
  ipureintro; intro h; cases h

/-- **The conf state's part of a snapshot's witness**: if it has a conf state, the conf state's
`csFresh`, at the pointer the snapshot's frozen `ConfState` field holds. -/
def snapCsFresh (l : Loc) (c : WalSnapC) : IProp GF :=
  match c.confState with
  | none => iprop(True)
  | some w => iprop(∃ pc : Loc, l.[walpb.Snapshot, go!"ConfState"] ↦□ pc ∗ csFresh pc w.toCSC)

instance snapCsFresh_persistent (l : Loc) (c : WalSnapC) : Persistent (snapCsFresh (GF := GF) l c) := by
  unfold snapCsFresh; split <;> infer_instance

/-- **A snapshot's size caches are fresh, for good** (persistent; 2026-12-03): the flag of its `pbMsg`
invariant set to its size (`pbFresh`), and its conf state's to the conf state's (`snapCsFresh`). Left by
an uncached `PbModelSize` of the frozen snapshot; what a cached one needs (a cached recompute reads the
conf state's cache). -/
def snapFresh (l : Loc) (c : WalSnapC) : IProp GF :=
  iprop(pbFresh walpb.Snapshot l c.uf (walSnapSize c) ∗ snapCsFresh l c)

instance snapFresh_persistent (l : Loc) (c : WalSnapC) : Persistent (snapFresh (GF := GF) l c) := by
  unfold snapFresh; infer_instance

open Iris.ProofMode in
/-- The witness, if held, split into its two levels. -/
theorem snapFresh_split (l : Loc) (c : WalSnapC) (fr : Bool) :
    (if fr then snapFresh (GF := GF) l c else iprop(True)) ⊢
      (if fr then pbFresh walpb.Snapshot l c.uf (walSnapSize c) else iprop(True)) ∗
      (if fr then snapCsFresh l c else iprop(True)) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro -
    isplitl <;> itrivial
  · simp only [↓reduceIte]
    unfold snapFresh
    iintro ⟨H1, H2⟩
    iframe H1 H2

open Iris.ProofMode in
/-- The conf state's witness, if held, at the pointer the snapshot's `ConfState` field holds. -/
theorem snapCsFresh_child (l : Loc) (c : WalSnapC) (fr : Bool) (w : WalCsC) (pc : Loc)
    (h : c.confState = some w) :
    (l.[walpb.Snapshot, go!"ConfState"] ↦□ pc : IProp GF) ⊢
      (if fr then snapCsFresh l c else iprop(True)) -∗ (if fr then csFresh pc w.toCSC else iprop(True)) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro - -
    itrivial
  · simp only [↓reduceIte]
    unfold snapCsFresh
    rw [h]
    dsimp only
    iintro #HC ⟨%pc', #HC', #Hf⟩
    ihave %he := typedPointsto_agree_wand _ _ _ _ _ $$ HC HC'
    subst he
    iexact Hf

end defs

end EtcdGrove
end Perennial
