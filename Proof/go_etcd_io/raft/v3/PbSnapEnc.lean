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

omit package_sem in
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

omit package_sem in
theorem csPtsCC_ne_null (p : Loc) (dq : DFrac) (c : CSC) (al : Bool) :
    csPtsCC (GF := GF) p dq c al ⊢ ⌜p ≠ null⌝ := by
  unfold csPtsCC
  iintro ⟨%sv, %sl, %so, %sn, %pa, %Hnn, -⟩
  ipureintro; exact Hnn

/-- **A conf state's size cache is fresh, for good** (persistent): the flag of its `pbMsg` invariant set to
its size (`pbFresh`). Left by an uncached `PbModelSize` of the frozen conf state (2026-12-03). -/
def csFresh (l : Loc) (c : CSC) : IProp GF :=
  pbFresh raftpb.ConfState l c.uf (csSize c)

instance csFresh_persistent (l : Loc) (c : CSC) : Persistent (csFresh (GF := GF) l c) := by
  unfold csFresh; infer_instance

/-- A conf state's fields at `dq`, and its unknown fields frozen (what its size proof holds when it
stores the cache). -/
def csFieldsAt (l : Loc) (dq : DFrac) (sv sl so sn : GoSlice) (pa : Loc) (c : CSC) : IProp GF :=
  iprop(l.[raftpb.ConfState, go!"Voters"] ↦{dq} sv ∗ sv ↦*{dq} c.voters ∗
    l.[raftpb.ConfState, go!"Learners"] ↦{dq} sl ∗ sl ↦*{dq} c.learners ∗
    l.[raftpb.ConfState, go!"VotersOutgoing"] ↦{dq} so ∗ so ↦*{dq} c.votersOutgoing ∗
    l.[raftpb.ConfState, go!"LearnersNext"] ↦{dq} sn ∗ sn ↦*{dq} c.learnersNext ∗
    l.[raftpb.ConfState, go!"AutoLeave"] ↦{dq} pa ∗ optCell pa c.autoLeave ∗
    (∃ us : GoSlice, l.[raftpb.ConfState, go!"unknownFields"] ↦□ us ∗ us ↦*□ c.uf))

/-- **The fields at any fraction agree with every carrier of the conf state** (`pbCacheSt_store`'s
`hag`). -/
theorem csFieldsAt_agree (l : Loc) (dq : DFrac) (sv sl so sn : GoSlice) (pa : Loc) (c : CSC) :
    csFieldsAt (GF := GF) l dq sv sl so sn pa c ⊢
      ∀ n, pbCells raftpb.ConfState l c.uf n -∗ ⌜n = csSize c⌝ ∗ csFieldsAt l dq sv sl so sn pa c := by
  simp only [pbCells_confState]
  unfold csFieldsAt csFieldCells
  iintro ⟨HV, Hv, HL, Hl, HO, Ho, HN, Hn, HA, #HAc, #HUu⟩ %n
    ⟨%c', ⟨%sv', %sl', %so', %sn', %pa', %us', #HV', #Hv', #HL', #Hl', #HO', #Ho', #HN', #Hn', #HA',
      #HAc', -, -⟩, %Hc'⟩
  icombine HV' HV gives %h1
  icombine HL' HL gives %h2
  icombine HO' HO gives %h3
  icombine HN' HN gives %h4
  icombine HA' HA gives %h5
  subst h1 h2 h3 h4 h5
  icombine Hv' Hv gives %e1
  icombine Hl' Hl gives %e2
  icombine Ho' Ho gives %e3
  icombine Hn' Hn gives %e4
  ihave %e5 := optCell_agree _ _ _ $$ HAc' HAc
  iframe HV Hv HL Hl HO Ho HN Hn HA HAc HUu
  ipureintro
  obtain ⟨hu, hn⟩ := Hc'
  subst hn
  obtain ⟨_, _, _, _, _, u'⟩ := c'
  obtain ⟨_, _, _, _, _, u⟩ := c
  simp only at e1 e2 e3 e4 e5 hu
  subst e1 e2 e3 e4 e5 hu
  rfl

/-- **Frozen fields are a carrier of the conf state** (`pbCacheSt_store`'s `hset`). -/
theorem csFieldsAt_cells (l : Loc) (sv sl so sn : GoSlice) (pa : Loc) (c : CSC) :
    csFieldsAt (GF := GF) l DFrac.discard sv sl so sn pa c ⊢
      pbCells raftpb.ConfState l c.uf (csSize c) ∗ csFieldsAt l DFrac.discard sv sl so sn pa c := by
  rw [pbCells_confState]
  unfold csFieldsAt
  iintro ⟨#HV, #Hv, #HL, #Hl, #HO, #Ho, #HN, #Hn, #HA, #HAc, ⟨%us, #HU, #Hu⟩⟩
  isplitl
  · iexists c
    isplitl
    · unfold csFieldCells
      iexists sv, sl, so, sn, pa, us
      iframe HV Hv HL Hl HO Ho HN Hn HA HAc HU Hu
    · ipureintro; exact ⟨rfl, rfl⟩
  · iframe HV Hv HL Hl HO Ho HN Hn HA HAc
    iexists us
    iframe HU Hu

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


/-! ## The nested carriers (2026-12-03): agreement, freezing, and the witnesses -/

open Iris.ProofMode in
/-- A field at `dq`, and, if `dq` is `discard`, its persistent copy (to build a witness that names the
field's pointer, under the premise that the level is frozen). -/
theorem ptsTo_discard_dup {V : Type} [TypedPointsto (GF := GF) V] (p : Loc) (dq : DFrac) (v : V) :
    (p ↦{dq} v : IProp GF) ⊢ p ↦{dq} v ∗ (⌜dq = DFrac.discard⌝ -∗ p ↦□ v) := by
  by_cases h : dq = DFrac.discard
  · subst h
    iintro #H
    isplitl
    · iexact H
    · iintro _; iexact H
  · iintro H
    iframe H
    iintro %h'; exact absurd h' h

open Iris.ProofMode in
/-- A slice at `dq`, and, if `dq` is `discard`, its persistent copy. -/
theorem ownSlice_discard_dup {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V] (s : GoSlice) (dq : DFrac)
    (vs : List V) :
    (s ↦*{dq} vs : IProp GF) ⊢ s ↦*{dq} vs ∗ (⌜dq = DFrac.discard⌝ -∗ s ↦*□ vs) := by
  by_cases h : dq = DFrac.discard
  · subst h
    iintro #H
    isplitl
    · iexact H
    · iintro _; iexact H
  · iintro H
    iframe H
    iintro %h'; exact absurd h' h

open Iris.ProofMode in
/-- A `bytes` field at `dq` agrees with a frozen view of it. -/
theorem bytesCC_fcAgree (ds : GoSlice) (dq : DFrac) (o o' : Option (List w8)) :
    bytesCC (GF := GF) ds dq o ⊢ bytesC ds o' -∗ ⌜o' = o⌝ ∗ bytesCC ds dq o := by
  cases o <;> cases o' <;> simp only [bytesCC, bytesC]
  · iintro %h _; ipureintro; exact ⟨trivial, h⟩
  · iintro %h ⟨%h', -⟩; exact absurd h h'
  · iintro ⟨%h', H⟩ %h; exact absurd h h'
  · iintro ⟨%h, H⟩ ⟨-, #H'⟩
    icombine H' H gives %e
    iframe H
    ipureintro; exact ⟨by rw [e], h⟩

theorem bytesCC_cells (ds : GoSlice) (o : Option (List w8)) :
    bytesCC (GF := GF) ds DFrac.discard o ⊢ bytesC ds o := by
  cases o <;> simp only [bytesCC, bytesC] <;> exact .rfl

open Iris.ProofMode in
/-- **A conf state at `dq` agrees with every frozen view of its fields** (its unknown fields from its
`pbMsg`). -/
theorem csPtsCC_fcAgree (p : Loc) (dq : DFrac) (c c' : CSC) (al : Bool) :
    csPtsCC (GF := GF) p dq c al ⊢ csFieldCells p c' -∗ ⌜c' = c⌝ ∗ csPtsCC p dq c al := by
  unfold csPtsCC csFieldCells
  iintro ⟨%sv, %sl, %so, %sn, %pa, %Hl, HV, Hv, HL, Hl2, HO, Ho, HN, Hn2, HA, #HAc, %Hal, #Hpb⟩
    ⟨%sv', %sl', %so', %sn', %pa', %us', #HV', #Hv', #HL', #Hl', #HO', #Ho', #HN', #Hn', #HA', #HAc', #HU',
      #Hu'⟩
  ihave #Hpb0 := Hpb
  iunfold pbMsg at Hpb0
  icases Hpb0 with ⟨-, ⟨%us, #HU, #Hu⟩, -⟩
  icombine HV' HV gives %h1
  icombine HL' HL gives %h2
  icombine HO' HO gives %h3
  icombine HN' HN gives %h4
  icombine HA' HA gives %h5
  ihave %h6 := typedPointsto_agree_wand _ _ _ _ _ $$ HU' HU
  subst h1 h2 h3 h4 h5 h6
  icombine Hv' Hv gives %e1
  icombine Hl' Hl2 gives %e2
  icombine Ho' Ho gives %e3
  icombine Hn' Hn2 gives %e4
  ihave %e5 := optCell_agree _ _ _ $$ HAc' HAc
  ihave %e6 := ownSlice_agree _ _ _ _ _ $$ Hu' Hu
  isplitr
  · ipureintro
    obtain ⟨_, _, _, _, _, _⟩ := c'
    obtain ⟨_, _, _, _, _, _⟩ := c
    simp only at e1 e2 e3 e4 e5 e6
    subst e1 e2 e3 e4 e5 e6
    rfl
  iexists sv', sl', so', sn', pa'
  iframe HV Hv HL Hl2 HO Ho HN Hn2 HA HAc Hpb
  ipureintro; exact ⟨Hl, Hal⟩

open Iris.ProofMode in
/-- A frozen conf state's fields are a frozen view of it. -/
theorem csPtsCC_cells (p : Loc) (c : CSC) (al : Bool) :
    csPtsCC (GF := GF) p DFrac.discard c al ⊢ csFieldCells p c := by
  unfold csPtsCC csFieldCells
  iintro ⟨%sv, %sl, %so, %sn, %pa, %Hl, #HV, #Hv, #HL, #Hl2, #HO, #Ho, #HN, #Hn2, #HA, #HAc, %Hal, #Hpb⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #Hu⟩, -⟩
  iexists sv, sl, so, sn, pa, us
  iframe HV Hv HL Hl2 HO Ho HN Hn2 HA HAc HU Hu

open Iris.ProofMode in
theorem csOptCC_fcAgree (p : Loc) (dq : DFrac) : ∀ o o' : Option CSC,
    csOptCC (GF := GF) p dq o ⊢ csOptCells p o' -∗ ⌜o' = o⌝ ∗ csOptCC p dq o
  | none, none => by
    simp only [csOptCC, csOptCells]; iintro %h _; ipureintro; exact ⟨trivial, h⟩
  | none, some _ => by
    simp only [csOptCC, csOptCells]; iintro %h ⟨%h', -⟩; exact absurd h h'
  | some c, none => by
    simp only [csOptCC, csOptCells]
    iintro H %h
    ihave %hn : ⌜p ≠ null⌝ $$ [H]
    · icases H with (H | H) <;> iapply csPtsCC_ne_null $$ H
    exact absurd h hn
  | some c, some c' => by
    simp only [csOptCC, csOptCells]
    iintro H ⟨-, #Hc⟩
    icases H with (H | H)
    · ihave ⟨%e, H⟩ := csPtsCC_fcAgree p dq c c' false $$ H Hc
      iframe; ipureintro; rw [e]
    · ihave ⟨%e, H⟩ := csPtsCC_fcAgree p DFrac.discard c c' true $$ H Hc
      iframe; ipureintro; rw [e]

open Iris.ProofMode in
theorem csOptCC_cells (p : Loc) : ∀ o : Option CSC,
    csOptCC (GF := GF) p DFrac.discard o ⊢ csOptCells p o
  | none => by simp only [csOptCC, csOptCells]; exact .rfl
  | some c => by
    simp only [csOptCC, csOptCells]
    iintro H
    icases H with (#H | #H)
    · ihave %hn := csPtsCC_ne_null _ _ _ _ $$ H
      isplitr
      · ipureintro; exact hn
      iapply csPtsCC_cells; iexact H
    · ihave %hn := csPtsCC_ne_null _ _ _ _ $$ H
      isplitr
      · ipureintro; exact hn
      iapply csPtsCC_cells; iexact H

open Iris.ProofMode in
/-- **A metadata at `dq` agrees with every frozen view of its fields.** -/
theorem smPtsCC_fcAgree (p : Loc) (dq : DFrac) (m m' : SnapMetaC) :
    smPtsCC (GF := GF) p dq m ⊢ metaFieldCells p m' -∗ ⌜m' = m⌝ ∗ smPtsCC p dq m := by
  unfold smPtsCC metaFieldCells
  iintro ⟨%pc, %pi, %pt, %Hl, HC, Hc, HI, #HIc, HT, #HTc, #Hpb⟩
    ⟨%pc', %pi', %pt', %us', #HC', #Hc', #HI', #HIc', #HT', #HTc', #HU', #Hu'⟩
  ihave #Hpb0 := Hpb
  iunfold pbMsg at Hpb0
  icases Hpb0 with ⟨-, ⟨%us, #HU, #Hu⟩, -⟩
  icombine HC' HC gives %h1
  icombine HI' HI gives %h2
  icombine HT' HT gives %h3
  ihave %h4 := typedPointsto_agree_wand _ _ _ _ _ $$ HU' HU
  subst h1 h2 h3 h4
  ihave ⟨%e1, Hc⟩ := csOptCC_fcAgree pc' dq _ _ $$ Hc Hc'
  ihave %e2 := optCell_agree _ _ _ $$ HIc' HIc
  ihave %e3 := optCell_agree _ _ _ $$ HTc' HTc
  ihave %e4 := ownSlice_agree _ _ _ _ _ $$ Hu' Hu
  isplitr
  · ipureintro
    obtain ⟨_, _, _, _⟩ := m'
    obtain ⟨_, _, _, _⟩ := m
    simp only at e1 e2 e3 e4
    subst e1 e2 e3 e4
    rfl
  iexists pc', pi', pt'
  iframe HC Hc HI HIc HT HTc Hpb
  ipureintro; exact Hl

open Iris.ProofMode in
theorem smPtsCC_cells (p : Loc) (m : SnapMetaC) :
    smPtsCC (GF := GF) p DFrac.discard m ⊢ metaFieldCells p m := by
  unfold smPtsCC metaFieldCells
  iintro ⟨%pc, %pi, %pt, %Hl, #HC, #Hc, #HI, #HIc, #HT, #HTc, #Hpb⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #Hu⟩, -⟩
  ihave #Hc' := csOptCC_cells pc _ $$ Hc
  iexists pc, pi, pt, us
  iframe HC Hc' HI HIc HT HTc HU Hu

open Iris.ProofMode in
/-- **The metadata's fields at any fraction agree with every carrier of it** (`pbCacheSt_store`'s `hag`). -/
theorem smPtsCC_agree (p : Loc) (dq : DFrac) (m : SnapMetaC) :
    smPtsCC (GF := GF) p dq m ⊢
      ∀ n, pbCells raftpb.SnapshotMetadata p m.uf n -∗ ⌜n = metaSize m⌝ ∗ smPtsCC p dq m := by
  simp only [pbCells_snapshotMetadata]
  iintro H %n ⟨%m', #Hc, %Hm⟩
  ihave ⟨%e, H⟩ := smPtsCC_fcAgree p dq m m' $$ H Hc
  iframe H
  ipureintro; rw [← Hm.2, e]

open Iris.ProofMode in
/-- **A frozen metadata is a carrier of it** (`pbCacheSt_store`'s `hset`). -/
theorem smPtsCC_pbCells (p : Loc) (m : SnapMetaC) :
    smPtsCC (GF := GF) p DFrac.discard m ⊢
      pbCells raftpb.SnapshotMetadata p m.uf (metaSize m) ∗ smPtsCC p DFrac.discard m := by
  simp only [pbCells_snapshotMetadata]
  iintro #H
  iframe H
  iexists m
  isplitl
  · iapply smPtsCC_cells; iexact H
  · ipureintro; exact ⟨rfl, rfl⟩

open Iris.ProofMode in
theorem smOptCC_fcAgree (p : Loc) (dq : DFrac) : ∀ o o' : Option SnapMetaC,
    smOptCC (GF := GF) p dq o ⊢ metaOptCells p o' -∗ ⌜o' = o⌝ ∗ smOptCC p dq o
  | none, none => by
    simp only [smOptCC, metaOptCells]; iintro %h _; ipureintro; exact ⟨trivial, h⟩
  | none, some _ => by
    simp only [smOptCC, metaOptCells]; iintro %h ⟨%h', -⟩; exact absurd h h'
  | some c, none => by
    simp only [smOptCC, metaOptCells]
    iintro H %h
    ihave %hn := smPtsCC_ne_null _ _ _ $$ H
    exact absurd h hn
  | some c, some c' => by
    simp only [smOptCC, metaOptCells]
    iintro H ⟨-, #Hc⟩
    ihave ⟨%e, H⟩ := smPtsCC_fcAgree p dq c c' $$ H Hc
    iframe; ipureintro; rw [e]

open Iris.ProofMode in
theorem smOptCC_cells (p : Loc) : ∀ o : Option SnapMetaC,
    smOptCC (GF := GF) p DFrac.discard o ⊢ metaOptCells p o
  | none => by simp only [smOptCC, metaOptCells]; exact .rfl
  | some m => by
    simp only [smOptCC, metaOptCells]
    iintro #H
    ihave %hn := smPtsCC_ne_null _ _ _ $$ H
    isplitr
    · ipureintro; exact hn
    iapply smPtsCC_cells; iexact H

open Iris.ProofMode in
theorem ownSnapCC_ne_null' (p : Loc) (dq : DFrac) (s : SnapC) :
    ownSnapCC (GF := GF) p dq s ⊢ ⌜p ≠ null⌝ := by
  unfold ownSnapCC
  iintro ⟨%ds, %pm, %Hnn, -⟩
  ipureintro; exact Hnn

open Iris.ProofMode in
/-- **A snapshot at `dq` agrees with every frozen view of its fields.** -/
theorem ownSnapCC_fcAgree (p : Loc) (dq : DFrac) (s s' : SnapC) :
    ownSnapCC (GF := GF) p dq s ⊢ snapCCells p s' -∗ ⌜s' = s⌝ ∗ ownSnapCC p dq s := by
  unfold ownSnapCC snapCCells
  iintro ⟨%ds, %pm, %Hl, HD, Hd, HM, Hm, #Hpb⟩ ⟨%ds', %pm', %us', #HD', #Hd', #HM', #Hm', #HU', #Hu'⟩
  ihave #Hpb0 := Hpb
  iunfold pbMsg at Hpb0
  icases Hpb0 with ⟨-, ⟨%us, #HU, #Hu⟩, -⟩
  icombine HD' HD gives %h1
  icombine HM' HM gives %h2
  ihave %h3 := typedPointsto_agree_wand _ _ _ _ _ $$ HU' HU
  subst h1 h2 h3
  ihave ⟨%e1, Hd⟩ := bytesCC_fcAgree ds' dq _ _ $$ Hd Hd'
  ihave ⟨%e2, Hm⟩ := smOptCC_fcAgree pm' dq _ _ $$ Hm Hm'
  ihave %e3 := ownSlice_agree _ _ _ _ _ $$ Hu' Hu
  isplitr
  · ipureintro
    obtain ⟨_, _, _⟩ := s'
    obtain ⟨_, _, _⟩ := s
    simp only at e1 e2 e3
    subst e1 e2 e3
    rfl
  iexists ds', pm'
  iframe HD Hd HM Hm Hpb
  ipureintro; exact Hl

open Iris.ProofMode in
theorem ownSnapCC_cells (p : Loc) (s : SnapC) :
    ownSnapCC (GF := GF) p DFrac.discard s ⊢ snapCCells p s := by
  unfold ownSnapCC snapCCells
  iintro ⟨%ds, %pm, %Hl, #HD, #Hd, #HM, #Hm, #Hpb⟩
  iunfold pbMsg at Hpb
  icases Hpb with ⟨-, ⟨%us, #HU, #Hu⟩, -⟩
  ihave #Hd' := bytesCC_cells ds _ $$ Hd
  ihave #Hm' := smOptCC_cells pm _ $$ Hm
  iexists ds, pm, us
  iframe HD Hd' HM Hm' HU Hu

open Iris.ProofMode in
theorem ownSnapCC_agree (p : Loc) (dq : DFrac) (s : SnapC) :
    ownSnapCC (GF := GF) p dq s ⊢
      ∀ n, pbCells raftpb.Snapshot p s.uf n -∗ ⌜n = snapSize s⌝ ∗ ownSnapCC p dq s := by
  simp only [pbCells_snapshot]
  iintro H %n ⟨%s', #Hc, %Hs⟩
  ihave ⟨%e, H⟩ := ownSnapCC_fcAgree p dq s s' $$ H Hc
  iframe H
  ipureintro; rw [← Hs.2, e]

open Iris.ProofMode in
theorem ownSnapCC_pbCells (p : Loc) (s : SnapC) :
    ownSnapCC (GF := GF) p DFrac.discard s ⊢
      pbCells raftpb.Snapshot p s.uf (snapSize s) ∗ ownSnapCC p DFrac.discard s := by
  simp only [pbCells_snapshot]
  iintro #H
  iframe H
  iexists s
  isplitl
  · iapply ownSnapCC_cells; iexact H
  · ipureintro; exact ⟨rfl, rfl⟩

/-- **The metadata's conf state's witness**, at the pointer its frozen `ConfState` field holds. -/
def smCsFresh (l : Loc) (m : SnapMetaC) : IProp GF :=
  match m.confState with
  | none => iprop(True)
  | some c => iprop(∃ pc : Loc, l.[raftpb.SnapshotMetadata, go!"ConfState"] ↦□ pc ∗ csFresh pc c)

instance smCsFresh_persistent (l : Loc) (m : SnapMetaC) : Persistent (smCsFresh (GF := GF) l m) := by
  unfold smCsFresh; split <;> infer_instance

/-- **A metadata's size caches are fresh, for good** (persistent): the flag of its `pbMsg` invariant set to
its size (`pbFresh`), and its conf state's (`smCsFresh`). Left by an uncached `PbModelSize` of the frozen
metadata (2026-12-03); what a cached one needs (a cached recompute reads the conf state's cache). -/
def smFresh (l : Loc) (m : SnapMetaC) : IProp GF :=
  iprop(pbFresh raftpb.SnapshotMetadata l m.uf (metaSize m) ∗ smCsFresh l m)

instance smFresh_persistent (l : Loc) (m : SnapMetaC) : Persistent (smFresh (GF := GF) l m) := by
  unfold smFresh; infer_instance

/-- **The snapshot's metadata's witness**, at the pointer its frozen `Metadata` field holds. -/
def rsnapMetaFresh (l : Loc) (s : SnapC) : IProp GF :=
  match s.metadata with
  | none => iprop(True)
  | some m => iprop(∃ pm : Loc, l.[raftpb.Snapshot, go!"Metadata"] ↦□ pm ∗ smFresh pm m)

instance rsnapMetaFresh_persistent (l : Loc) (s : SnapC) :
    Persistent (rsnapMetaFresh (GF := GF) l s) := by
  unfold rsnapMetaFresh; split <;> infer_instance

/-- **A raftpb snapshot's size caches are fresh, for good** (persistent): its own flag, its metadata's
(`smFresh`, with the conf state's). -/
def rsnapFresh (l : Loc) (s : SnapC) : IProp GF :=
  iprop(pbFresh raftpb.Snapshot l s.uf (snapSize s) ∗ rsnapMetaFresh l s)

instance rsnapFresh_persistent (l : Loc) (s : SnapC) : Persistent (rsnapFresh (GF := GF) l s) := by
  unfold rsnapFresh; infer_instance

/-- A witness the caller may hold is persistent. -/
instance ifTrue_persistent (fr : Bool) (P : IProp GF) [Persistent P] :
    Persistent (if fr = true then P else iprop(True)) := by
  cases fr <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> infer_instance

open Iris.ProofMode in
/-- A witness, if the caller holds one, split into the level's own part and its children's. -/
theorem if_sep (fr : Bool) (P Q : IProp GF) :
    (if fr then iprop(P ∗ Q) else iprop(True)) ⊢
      (if fr then P else iprop(True)) ∗ (if fr then Q else iprop(True)) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]; iintro _; isplitl <;> itrivial
  · simp only [↓reduceIte]; exact .rfl



open Iris.ProofMode in
/-- The conf state's witness, at the pointer a metadata's `ConfState` field (at `dq`) holds. -/
theorem smCsFresh_at (l pc : Loc) (dq : DFrac) (m : SnapMetaC) (c : CSC) (hm : m.confState = some c)
    (fr : Bool) :
    (l.[raftpb.SnapshotMetadata, go!"ConfState"] ↦{dq} pc : IProp GF) ⊢
      (if fr then smCsFresh l m else iprop(True)) -∗
      l.[raftpb.SnapshotMetadata, go!"ConfState"] ↦{dq} pc ∗ (if fr then csFresh pc c else iprop(True)) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro H _
    iframe H
  · simp only [↓reduceIte]
    unfold smCsFresh
    rw [hm]
    iintro H ⟨%pc', #H', #Hf⟩
    icombine H' H gives %e
    subst e
    iframe H Hf

open Iris.ProofMode in
/-- **The conf state's witness, from the conf state's size call** (an uncached one, whose witness wand, as
the call's post gives it, has the premise `Pc`): on a frozen metadata, the field's persistent copy and the conf
state's own witness. -/
theorem smCsFresh_mk (l pc : Loc) (dq : DFrac) (m : SnapMetaC) (c : CSC) (hm : m.confState = some c)
    (Pc : Prop) (hP : dq = DFrac.discard → csSize c < 2 ^ 63 → Pc) :
    (⌜dq = DFrac.discard⌝ -∗ l.[raftpb.SnapshotMetadata, go!"ConfState"] ↦□ pc : IProp GF) ⊢
      (⌜Pc⌝ -∗ csFresh pc c) -∗
      (⌜dq = DFrac.discard ∧ metaSize m < 2 ^ 63⌝ -∗ smCsFresh l m) := by
  iintro Hp Hw %h
  unfold smCsFresh
  rw [hm]
  obtain ⟨h2, h3⟩ := h
  have hb : csSize c < 2 ^ 63 := by simp only [metaSize, hm, lenSize] at h3; omega
  iexists pc
  isplitl [Hp]
  · iapply Hp; ipureintro; exact h2
  · iapply Hw; ipureintro; exact hP h2 hb

theorem smCsFresh_none (l : Loc) (m : SnapMetaC) (hm : m.confState = none) :
    (⊢ smCsFresh (GF := GF) l m) := by
  unfold smCsFresh; rw [hm]; exact BI.true_intro

open Iris.ProofMode in
/-- The metadata's witness, at the pointer a snapshot's `Metadata` field (at `dq`) holds. -/
theorem rsnapMetaFresh_at (l pm : Loc) (dq : DFrac) (s : SnapC) (m : SnapMetaC) (hs : s.metadata = some m)
    (fr : Bool) :
    (l.[raftpb.Snapshot, go!"Metadata"] ↦{dq} pm : IProp GF) ⊢
      (if fr then rsnapMetaFresh l s else iprop(True)) -∗
      l.[raftpb.Snapshot, go!"Metadata"] ↦{dq} pm ∗ (if fr then smFresh pm m else iprop(True)) := by
  cases fr
  · simp only [Bool.false_eq_true, ↓reduceIte]
    iintro H _
    iframe H
  · simp only [↓reduceIte]
    unfold rsnapMetaFresh
    rw [hs]
    iintro H ⟨%pm', #H', #Hf⟩
    icombine H' H gives %e
    subst e
    iframe H Hf

open Iris.ProofMode in
theorem rsnapMetaFresh_mk (l pm : Loc) (dq : DFrac) (s : SnapC) (m : SnapMetaC) (hs : s.metadata = some m)
    (Pm : Prop) (hP : dq = DFrac.discard → metaSize m < 2 ^ 63 → Pm) :
    (⌜dq = DFrac.discard⌝ -∗ l.[raftpb.Snapshot, go!"Metadata"] ↦□ pm : IProp GF) ⊢
      (⌜Pm⌝ -∗ smFresh pm m) -∗
      (⌜dq = DFrac.discard ∧ snapSize s < 2 ^ 63⌝ -∗ rsnapMetaFresh l s) := by
  iintro Hp Hw %h
  unfold rsnapMetaFresh
  rw [hs]
  obtain ⟨h2, h3⟩ := h
  have hb : metaSize m < 2 ^ 63 := by simp only [snapSize, hs, lenSize] at h3; omega
  iexists pm
  isplitl [Hp]
  · iapply Hp; ipureintro; exact h2
  · iapply Hw; ipureintro; exact hP h2 hb

theorem rsnapMetaFresh_none (l : Loc) (s : SnapC) (hs : s.metadata = none) :
    (⊢ rsnapMetaFresh (GF := GF) l s) := by
  unfold rsnapMetaFresh; rw [hs]; exact BI.true_intro


end defs

end EtcdGrove
end Perennial
