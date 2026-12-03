/-
**The encoder side of `raftpb.ConfState`'s, `SnapshotMetadata`'s and `Snapshot`'s generated methods**
(#37 stage S3d, `PbModelMergeFrom`, `PbModelClone`): the vocabulary of their specs beyond the decoders'
(`PbConfStateDec.lean`, `PbSnapDec.lean`) and the content forms (`PbContentOwn.lean`: `csPtsCC`,
`smPtsCC`, `ownSnapCC`, at a fraction, `DFrac.discard` frozen).

- `csMergeC c src` (`smMergeC`, `snapMergeC`): protobuf-go's `mergePointer` of `src` into `c`: a
  repeated field appended to, a set scalar or bytes field overwriting (bytes copied into a fresh non-nil
  slice), a set message field merged into the destination's (allocated empty if nil), `src`'s unknown
  fields appended. `…MergeC_empty`: merged into the empty message (a clone), it is `src`.
- `csOptCC_ro`: a nested conf state at a fraction or frozen, as the field mergers read it.
-/
module

public import Proof.go_etcd_io.raft.v3.PbSnapDec
public import Proof.go_etcd_io.raft.v3.PbConfChangeEnc

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.raft.v3

section pure
variable [GooseExts]

/-- **A conf state holding `src` merged into one holding `c`**: the four lists appended to, `AutoLeave`
overwritten if set, the unknown fields appended. -/
def csMergeC (c src : CSC) : CSC :=
  ⟨c.voters ++ src.voters, c.learners ++ src.learners, c.votersOutgoing ++ src.votersOutgoing,
    c.learnersNext ++ src.learnersNext, src.autoLeave.or c.autoLeave, c.uf ++ src.uf⟩

/-- **A snapshot metadata holding `src` merged into one holding `c`**: a set conf state merged into
`c`'s (empty if none). -/
def smMergeC (c src : SnapMetaC) : SnapMetaC :=
  ⟨match src.confState with
    | none => c.confState
    | some s => some (csMergeC (c.confState.getD csEmpty) s),
   src.index.or c.index, src.term.or c.term, c.uf ++ src.uf⟩

/-- **A snapshot holding `src` merged into one holding `c`**: `Data` overwritten if set, a set
metadata merged into `c`'s (empty if none). -/
def snapMergeC (c src : SnapC) : SnapC :=
  ⟨src.data.or c.data,
   match src.metadata with
    | none => c.metadata
    | some m => some (smMergeC (c.metadata.getD smEmpty) m),
   c.uf ++ src.uf⟩

theorem csMergeC_empty (src : CSC) : csMergeC csEmpty src = src := by
  rcases src with ⟨v, l, vo, ln, a, u⟩
  simp [csMergeC, csEmpty, Option.or_none]

theorem smMergeC_empty (src : SnapMetaC) : smMergeC smEmpty src = src := by
  rcases src with ⟨cs, i, t, u⟩
  cases cs <;> simp [smMergeC, smEmpty, Option.or_none, csMergeC_empty]

theorem snapMergeC_empty (src : SnapC) : snapMergeC snapEmpty src = src := by
  rcases src with ⟨d, m, u⟩
  cases m <;> simp [snapMergeC, snapEmpty, Option.or_none, smMergeC_empty]

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

/-- Folding `csPtsCC` back from its fields (the methods' proofs open it). -/
theorem csPtsCC_fold (p : Loc) (dq : DFrac) (c : CSC) (al : Bool) (sv sl so sn : GoSlice) (pa : Loc)
    (hp : p ≠ null) (hal : al = true → pa ≠ null) :
    (p.[raftpb.ConfState, go!"Voters"] ↦{dq} sv : IProp GF) -∗ sv ↦*{dq} c.voters -∗
    p.[raftpb.ConfState, go!"Learners"] ↦{dq} sl -∗ sl ↦*{dq} c.learners -∗
    p.[raftpb.ConfState, go!"VotersOutgoing"] ↦{dq} so -∗ so ↦*{dq} c.votersOutgoing -∗
    p.[raftpb.ConfState, go!"LearnersNext"] ↦{dq} sn -∗ sn ↦*{dq} c.learnersNext -∗
    p.[raftpb.ConfState, go!"AutoLeave"] ↦{dq} pa -∗ optCell pa c.autoLeave -∗
    pbMsg raftpb.ConfState p c.uf -∗ csPtsCC p dq c al := by
  iintro HV Hv HL Hl HO Ho HN Hn HA HAc Hpb
  unfold csPtsCC
  iexists sv, sl, so, sn, pa
  iframe
  ipureintro; exact ⟨hp, hal⟩

/-- Folding `smPtsCC` back from its fields. -/
theorem smPtsCC_fold (p : Loc) (dq : DFrac) (m : SnapMetaC) (pc pi pt : Loc) (hp : p ≠ null) :
    (p.[raftpb.SnapshotMetadata, go!"ConfState"] ↦{dq} pc : IProp GF) -∗ csOptCC pc dq m.confState -∗
    p.[raftpb.SnapshotMetadata, go!"Index"] ↦{dq} pi -∗ optCell pi m.index -∗
    p.[raftpb.SnapshotMetadata, go!"Term"] ↦{dq} pt -∗ optCell pt m.term -∗
    pbMsg raftpb.SnapshotMetadata p m.uf -∗ smPtsCC p dq m := by
  iintro HC Hc HI HIc HT HTc Hpb
  unfold smPtsCC
  iexists pc, pi, pt
  iframe
  ipureintro; exact hp

/-- Folding `ownSnapCC` back from its fields. -/
theorem ownSnapCC_fold (p : Loc) (dq : DFrac) (s : SnapC) (ds : GoSlice) (pm : Loc) (hp : p ≠ null) :
    (p.[raftpb.Snapshot, go!"Data"] ↦{dq} ds : IProp GF) -∗ bytesCC ds dq s.data -∗
    p.[raftpb.Snapshot, go!"Metadata"] ↦{dq} pm -∗ smOptCC pm dq s.metadata -∗
    pbMsg raftpb.Snapshot p s.uf -∗ ownSnapCC p dq s := by
  iintro HD Hd HM Hm Hpb
  unfold ownSnapCC
  iexists ds, pm
  iframe
  ipureintro; exact hp

/-- `ownSnapCC_fold` at a literal content. -/
theorem ownSnapCC_fold' (p : Loc) (dq : DFrac) (data : Option (List w8)) (md : Option SnapMetaC)
    (uf : List w8) (ds : GoSlice) (pm : Loc) (hp : p ≠ null) :
    (p.[raftpb.Snapshot, go!"Data"] ↦{dq} ds : IProp GF) -∗ bytesCC ds dq data -∗
    p.[raftpb.Snapshot, go!"Metadata"] ↦{dq} pm -∗ smOptCC pm dq md -∗
    pbMsg raftpb.Snapshot p uf -∗ ownSnapCC p dq ⟨data, md, uf⟩ :=
  ownSnapCC_fold p dq ⟨data, md, uf⟩ ds pm hp

theorem csPtsCC_ne_null (p : Loc) (dq : DFrac) (c : CSC) (al : Bool) :
    csPtsCC (GF := GF) p dq c al ⊢ ⌜p ≠ null⌝ := by
  unfold csPtsCC
  iintro ⟨%sv, %sl, %so, %sn, %pa, %Hnn, -⟩
  ipureintro; exact Hnn

theorem smPtsCC_ne_null (p : Loc) (dq : DFrac) (m : SnapMetaC) :
    smPtsCC (GF := GF) p dq m ⊢ ⌜p ≠ null⌝ := by
  unfold smPtsCC
  iintro ⟨%pc, %pi, %pt, %Hnn, -⟩
  ipureintro; exact Hnn

theorem csDecSt_ne_null (p : Loc) (c : CSC) : csDecSt (GF := GF) p c ⊢ ⌜p ≠ null⌝ := by
  unfold csDecSt
  iintro ⟨%v, Hl, -⟩
  iapply typedPointsto_not_null $$ Hl

theorem smDecSt_ne_null (p : Loc) (c : SnapMetaC) : smDecSt (GF := GF) p c ⊢ ⌜p ≠ null⌝ := by
  unfold smDecSt
  iintro ⟨%v, Hl, -⟩
  iapply typedPointsto_not_null $$ Hl

end defs

end EtcdGrove
end Perennial
