/-
**Encoding and merging a `walpb.Snapshot`, as the generated `PbModelSize`/`PbModelAppend`/
`PbModelMergeFrom` do** (#37 stage S3d, 2026-12-03): the vocabulary of their specs, in the WAL's
(`WalEnc.WalSnapC`, `walSnapRoC`, `wsnapDecSt`), over raft's `ConfState` methods for the nested conf
state (the content as raft's `CSC`, `WalCsC.toCSC`).

- `csEnc_toCSC`: the WAL's conf state encoding `csEnc` is raft's `csEncC` of the same content, so
  `ConfState.PbModelSize`/`PbModelAppend` compute it; `snapEnc_unfold`, `walSnapSize_eq`: the snapshot's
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

theorem WalEnc.WalCsC.ofCSC_toCSC (c : WalCsC) : WalCsC.ofCSC c.toCSC = c := rfl

theorem WalEnc.repVarintField_eq (k : Nat) (vs : List w64) :
    repVarintField k vs = repW64Enc k vs := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    simp only [repVarintField, List.flatMap_cons, repW64Enc, List.map_cons, List.flatten_cons] at ih ⊢
    rw [ih]
    simp [Wire.tag, uint.nat]

/-- **The WAL's conf state encoding is raft's** (`csEncC`, what `ConfState.PbModelAppend` writes). -/
theorem WalEnc.csEnc_toCSC (c : WalCsC) : csEnc c = csEncC c.toCSC := by
  rw [csEncC_unfold]
  rcases c with ⟨v, l, vo, ln, al, uf⟩
  simp only [csEnc, WalCsC.toCSC, repVarintField_eq, List.append_assoc]
  cases al with
  | none => simp [optVarintField]
  | some b => cases b <;> simp [optVarintField, Wire.tag, boolVarint]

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

end defs

end EtcdGrove
end Perennial
