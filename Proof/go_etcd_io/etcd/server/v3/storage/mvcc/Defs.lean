/-
The Go values of the mvcc KV core's model (`Model.lean`): `mvcc.Revision` as `Rev`, and the
representation predicates of a key index (`keyIndex`, `generation`). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Base
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.Model

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace mvcc

open Iris Iris.BI go_etcd_io.etcd.server.v3.storage.mvcc

section defs
variable [GooseExts] [GoGlobalContext]

/-- The model of a Go `Revision` value. -/
def revOf (r : Revision) : Rev := ⟨r.Main', r.Sub'⟩

/-- The Go `Revision` value of a model revision. -/
def revVal (r : Rev) : Revision := ⟨r.main, r.sub⟩

@[simp] theorem revOf_revVal (r : Rev) : revOf (revVal r) = r := rfl
@[simp] theorem revVal_revOf (r : Revision) : revVal (revOf r) = r := rfl
@[simp] theorem revVal_main (r : Rev) : (revVal r).Main' = r.main := rfl
@[simp] theorem revVal_sub (r : Rev) : (revVal r).Sub' = r.sub := rfl

@[simp] theorem revVal_zero : revVal Rev.zero = zero_val Revision := rfl
@[simp] theorem revVal_mk (a b : w64) : revVal ⟨a, b⟩ = Revision.mk a b := rfl
theorem revVal_eta (r : Revision) : revVal ⟨r.Main', r.Sub'⟩ = r := by cases r; rfl
@[simp] theorem revOf_main (r : Revision) : (revOf r).main = r.Main' := rfl
@[simp] theorem revOf_sub (r : Revision) : (revOf r).sub = r.Sub' := rfl

/-- What `treeIndex.Get` returns (`modified, created, ver, err`), with `e` the value of
`ErrRevisionNotFound` and `cs` the sub-revision of the generation's `created` field, which the
model leaves out (`Gen`). -/
def kiGetVal (ki : KeyIndex) (atRev : w64) (e : GoInterface) (cs : w64) : val :=
  match kiGet ki atRev with
  | some (m, c, v) => PairV (PairV (PairV #(revVal m) #(revVal ⟨c, cs⟩)) #v) #(GoInterface.nil)
  | none => PairV (PairV (PairV #(zero_val Revision) #(zero_val Revision)) #(W64 0)) #e

/-- What `keyIndex.get` returns (`modified, created, ver, leaseID, err`): `kiGetVal`'s, with the
lease `l` stored with the revision found (etcd#22245), which the model leaves out (`ownGen`: no
proof here needs it); `lease.NoLease` when there is none. -/
def kiGetValL (ki : KeyIndex) (atRev : w64) (e : GoInterface) (cs l : w64) : val :=
  match kiGet ki atRev with
  | some (m, c, v) => PairV (PairV (PairV (PairV #(revVal m) #(revVal ⟨c, cs⟩)) #v) #l) #(GoInterface.nil)
  | none => PairV (PairV (PairV (PairV #(zero_val Revision) #(zero_val Revision)) #(W64 0)) #(W64 0)) #e

end defs

section addrs
variable [GooseExts] [GoGlobalContext] [GoSemanticsFunctions]

/-- The pointer `findGeneration` returns: `nil`, or the address of the generation at `i`. -/
def genPtr (gs : GoSlice) : Option Nat → Loc
  | none => null
  | some i => sliceIndexRef generation (i : Int) gs

end addrs

section inj
variable [GooseExts] [GoGlobalContext] [GoLocalContext] [GoSemanticsFunctions]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- A `Revision` value determines its fields (its fields' loads are deterministic): the
`available` map's keys (`map[Revision]struct{}`) are compared by value. -/
instance revision_intoValInj : go.IntoValInj Revision where
  intoVal_inj x y h := by
    have hm : ∀ z : Revision, is_go_step_pure (StructFieldGet Revision.underlying go!"Main")
        #z = Eq (Val #(z.Main')) := fun z =>
      (Revision.TypeAssumptions.get_Main z).isGoStep_det_internal.isGoStep_pure_det
    have hs : ∀ z : Revision, is_go_step_pure (StructFieldGet Revision.underlying go!"Sub")
        #z = Eq (Val #(z.Sub')) := fun z =>
      (Revision.TypeAssumptions.get_Sub z).isGoStep_det_internal.isGoStep_pure_det
    have e1 := hm x
    rw [h, hm y] at e1
    have e2 := hs x
    rw [h, hs y] at e2
    have f1 : Val #(x.Main') = Val #(y.Main') := by
      have := congrFun e1 (Val #(x.Main')); simp only [eq_iff_iff, iff_true] at this; exact this.symm
    have f2 : Val #(x.Sub') = Val #(y.Sub') := by
      have := congrFun e2 (Val #(x.Sub')); simp only [eq_iff_iff, iff_true] at this; exact this.symm
    injection f1 with f1
    injection f2 with f2
    cases x; cases y
    simp only [Revision.mk.injEq]
    exact ⟨GoGlobalContext.intoVal_inj_w64 f1, GoGlobalContext.intoVal_inj_w64 f2⟩

end inj

/-! ## Key indexes (`key_index.go`) -/

section reprs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]

/-- The Go `generation` value `gv` holds the model generation `gm`: its `ver` and `created`'s
main revision (`Gen`: its sub-revision is the field's own), and its revisions in the slice `revs`
(at fraction `dq`, with the slice's capacity at the same fraction: `put` appends to it), each
with a lease (etcd#22245's `revisionLease`) the model leaves out: no proof here reads it. -/
def ownGen (gv : generation) (gm : Gen) (dq : DFrac) : IProp GF :=
  iprop(⌜gv.ver' = gm.ver ∧ gv.created'.Main' = gm.created⌝ ∗
    ∃ rls : List revisionLease, ⌜rls.map revisionLease.revision' = gm.revs.map revVal⌝ ∗
      gv.revs' ↦*{dq} rls ∗ ownSliceCap revisionLease gv.revs' dq)

/-- `ownGen` from its parts. -/
theorem ownGen_intro (gv : generation) (gm : Gen) (dq : DFrac) (rls : List revisionLease)
    (h1 : gv.ver' = gm.ver ∧ gv.created'.Main' = gm.created)
    (h2 : rls.map revisionLease.revision' = gm.revs.map revVal) :
    gv.revs' ↦*{dq} rls ∗ ownSliceCap revisionLease gv.revs' dq ⊢ ownGen (GF := GF) gv gm dq := by
  iintro ⟨Hr, Hc⟩
  unfold ownGen
  isplitl []
  · ipureintro; exact h1
  iexists rls
  iframe Hr Hc
  ipureintro; exact h2

/-- The revisions of a generation's slice, with their leases. -/
theorem rls_lookup {rls : List revisionLease} {revs : List Rev}
    (h : rls.map revisionLease.revision' = revs.map revVal) {i : Nat} {r : Rev}
    (hr : revs[i]? = some r) : ∃ rl : revisionLease, rls[i]? = some rl ∧ rl.revision' = revVal r := by
  have := congrArg (fun l => l[i]?) h
  simp only [List.getElem?_map, hr, Option.map_some] at this
  cases hx : rls[i]? with
  | none => rw [hx] at this; simp at this
  | some rl => rw [hx] at this; simp only [Option.map_some, Option.some.injEq] at this; exact ⟨rl, rfl, this⟩

/-- A lookup in the generation's revisions (as `Revision` values) is one in its slice's
elements. -/
theorem rls_lookup_map {rls : List revisionLease} {revs : List Rev}
    (h : rls.map revisionLease.revision' = revs.map revVal) {i : Nat} {v : Revision}
    (hv : (revs.map revVal)[i]? = some v) :
    ∃ rl : revisionLease, rls[i]? = some rl ∧ rl.revision' = v := by
  rw [← h, List.getElem?_map] at hv
  cases hx : rls[i]? with
  | none => rw [hx] at hv; simp at hv
  | some rl => rw [hx] at hv; simp only [Option.map_some, Option.some.injEq] at hv; exact ⟨rl, rfl, hv⟩

theorem rls_length {rls : List revisionLease} {revs : List Rev}
    (h : rls.map revisionLease.revision' = revs.map revVal) : rls.length = revs.length := by
  simpa using congrArg List.length h

/-- A `generation` points-to as its fields (loads through a fractional struct points-to need
the field's own points-to). -/
theorem gen_split (g : Loc) (gv : generation) (dq : DFrac) :
    (g ↦{dq} gv : IProp GF) ⊢
      g.[generation, go!"ver"] ↦{dq} gv.ver' ∗ g.[generation, go!"created"] ↦{dq} gv.created' ∗
      g.[generation, go!"revs"] ↦{dq} gv.revs' ∗ ⌜g ≠ null⌝ := by
  iintro H
  ihave %Hn := typedPointsto_not_null _ _ _ $$ H
  icases typedPointsto_split _ _ _ $$ H with H
  simp only [TypedPointsto.typedPointstoDef]
  iNamed H
  iframe ver created revs
  ipureintro; exact Hn

/-- The fields of a `generation` as its points-to. -/
theorem gen_combine (g : Loc) (gv : generation) (dq : DFrac) (h : g ≠ null) :
    g.[generation, go!"ver"] ↦{dq} gv.ver' ∗ g.[generation, go!"created"] ↦{dq} gv.created' ∗
      g.[generation, go!"revs"] ↦{dq} gv.revs' ⊢ (g ↦{dq} gv : IProp GF) := by
  iintro ⟨Hv, Hc, Hr⟩
  iapply typedPointsto_combine _ _ _ h
  simp only [TypedPointsto.typedPointstoDef]
  iframe Hv Hc Hr

/-- The fields of a `generation`, by value, as its points-to. -/
theorem gen_combine' (g : Loc) (a : w64) (b : Revision) (c : GoSlice) (dq : DFrac) (h : g ≠ null) :
    g.[generation, go!"ver"] ↦{dq} a ∗ g.[generation, go!"created"] ↦{dq} b ∗
      g.[generation, go!"revs"] ↦{dq} c ⊢ (g ↦{dq} (generation.mk a b c) : IProp GF) :=
  gen_combine g (generation.mk a b c) dq h

/-- A `Revision` points-to as its fields. -/
theorem rev_split (l : Loc) (r : Revision) (dq : DFrac) :
    (l ↦{dq} r : IProp GF) ⊢
      l.[Revision, go!"Main"] ↦{dq} r.Main' ∗ l.[Revision, go!"Sub"] ↦{dq} r.Sub' ∗ ⌜l ≠ null⌝ := by
  iintro H
  ihave %Hn := typedPointsto_not_null _ _ _ $$ H
  icases typedPointsto_split _ _ _ $$ H with H
  simp only [TypedPointsto.typedPointstoDef]
  iNamed H
  iframe Main Sub
  ipureintro; exact Hn

/-- The fields of a `Revision` as its points-to. -/
theorem rev_combine (l : Loc) (r : Revision) (dq : DFrac) (h : l ≠ null) :
    l.[Revision, go!"Main"] ↦{dq} r.Main' ∗ l.[Revision, go!"Sub"] ↦{dq} r.Sub' ⊢
      (l ↦{dq} r : IProp GF) := by
  iintro ⟨Hm, Hs⟩
  iapply typedPointsto_combine _ _ _ h
  simp only [TypedPointsto.typedPointstoDef]
  iframe Hm Hs

/-- The Go values `gvs` hold the model generations `gens`, in order. -/
def ownGensL (dq : DFrac) : List generation → List Gen → IProp GF
  | [], [] => iprop(True)
  | gv :: gvs, gm :: gens => iprop(ownGen gv gm dq ∗ ownGensL dq gvs gens)
  | [], _ :: _ => iprop(False)
  | _ :: _, [] => iprop(False)

theorem ownGensL_len (dq : DFrac) : ∀ (gvs : List generation) (gens : List Gen),
    ownGensL (GF := GF) dq gvs gens ⊢ ⌜gvs.length = gens.length⌝
  | [], [] => by simp [ownGensL]
  | gv :: gvs, gm :: gens => by
    simp only [ownGensL]
    iintro ⟨-, H⟩
    ihave %H := ownGensL_len dq gvs gens $$ H
    ipureintro; simp [H]
  | [], _ :: _ => by simp [ownGensL]
  | _ :: _, [] => by simp [ownGensL]

/-- The `i`-th generation, borrowed; given back with a new value and model, the lists are
`set`. -/
theorem ownGensL_acc (dq : DFrac) : ∀ (gvs : List generation) (gens : List Gen) (i : Nat)
    (gv : generation) (gm : Gen), gvs[i]? = some gv → gens[i]? = some gm →
    ownGensL (GF := GF) dq gvs gens ⊢ ownGen gv gm dq ∗
      (∀ (gv' : generation) (gm' : Gen), ownGen gv' gm' dq -∗
        ownGensL dq (gvs.set i gv') (gens.set i gm'))
  | gv0 :: gvs, gm0 :: gens, 0, gv, gm, h1, h2 => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at h1 h2
    subst h1 h2
    simp only [ownGensL, List.set_cons_zero]
    iintro ⟨H, Hrest⟩
    iframe H
    iintro %gv' %gm' H'
    iframe H' Hrest
  | gv0 :: gvs, gm0 :: gens, i + 1, gv, gm, h1, h2 => by
    simp only [List.getElem?_cons_succ] at h1 h2
    simp only [ownGensL, List.set_cons_succ]
    iintro ⟨H0, Hrest⟩
    icases ownGensL_acc dq gvs gens i gv gm h1 h2 $$ Hrest with ⟨H, Hback⟩
    iframe H
    iintro %gv' %gm' H'
    iframe H0
    iapply Hback $$ H'
  | [], _, _, _, _, h1, _ => by simp at h1
  | _ :: _, [], _, _, _, _, h2 => by simp at h2

/-- A generation appended to the lists. -/
theorem ownGensL_app (dq : DFrac) : ∀ (gvs : List generation) (gens : List Gen) (gv : generation)
    (gm : Gen),
    ownGensL (GF := GF) dq gvs gens ∗ ownGen gv gm dq ⊢ ownGensL dq (gvs ++ [gv]) (gens ++ [gm])
  | [], [], gv, gm => by
    simp only [List.nil_append, ownGensL]
    iintro ⟨-, H⟩
    iframe H
  | gv0 :: gvs, gm0 :: gens, gv, gm => by
    simp only [List.cons_append, ownGensL]
    iintro ⟨⟨H0, Hrest⟩, H⟩
    iframe H0
    iapply ownGensL_app dq gvs gens gv gm
    iframe Hrest H
  | [], _ :: _, _, _ => by
    simp only [ownGensL]
    iintro ⟨%h, -⟩
    exact h.elim
  | _ :: _, [], _, _ => by
    simp only [ownGensL]
    iintro ⟨%h, -⟩
    exact h.elim

/-- The generations slice `gs` holds the model generations `gens`, in order. -/
def ownGens (gs : GoSlice) (gens : List Gen) (dq : DFrac) : IProp GF :=
  iprop(∃ gvs : List generation,
    gs ↦*{dq} gvs ∗ ownSliceCap generation gs dq ∗ ownGensL dq gvs gens)

theorem ownGens_len (gs : GoSlice) (gens : List Gen) (dq : DFrac) :
    ownGens (GF := GF) gs gens dq ⊢ ⌜gens.length = sint.nat gs.len ∧ 0 ≤ sint.Z gs.len⌝ := by
  unfold ownGens
  iintro ⟨%gvs, Hgvs, -, H⟩
  ihave %Hlen := ownGensL_len _ _ _ $$ H
  ihave %Hl := ownSlice_len _ _ _ $$ Hgvs
  ipureintro; rw [← Hlen]; exact Hl

/-- The `i`-th generation, borrowed: its Go value's points-to (the address `&gs[i]`) and its
model; given back with a new value holding a new model `gm'`, the slice holds `gens.set i gm'`. -/
theorem ownGens_acc (gs : GoSlice) (gens : List Gen) (dq : DFrac) (i : Nat) (gm : Gen)
    (h : gens[i]? = some gm) :
    ownGens (GF := GF) gs gens dq ⊢ ∃ gv : generation,
      sliceIndexRef generation (i : Int) gs ↦{dq} gv ∗ ownGen gv gm dq ∗
      (∀ (gv' : generation) (gm' : Gen), sliceIndexRef generation (i : Int) gs ↦{dq} gv' -∗
        ownGen gv' gm' dq -∗ ownGens gs (gens.set i gm') dq) := by
  unfold ownGens
  iintro ⟨%gvs, Hgvs, Hcap, Hall⟩
  ihave %Hlen := ownGensL_len _ _ _ $$ Hall
  have hi : i < gvs.length := by
    rw [Hlen]; exact (List.getElem?_eq_some_iff.1 h).1
  obtain ⟨gv, hgv⟩ : ∃ gv, gvs[i]? = some gv := ⟨_, List.getElem?_eq_getElem hi⟩
  icases ownSlice_elem_acc (i : Int) gv gs dq gvs (by omega) (by simpa using hgv) $$ Hgvs
    with ⟨Hel, Hback⟩
  icases ownGensL_acc dq gvs gens i gv gm hgv h $$ Hall with ⟨Hg, Hrest⟩
  iexists gv
  iframe Hel Hg
  iintro %gv' %gm' Hel' Hg'
  iexists gvs.set i gv'
  ispecialize Hback $$ %gv' Hel'
  rw [show ((i : Int)).toNat = i from rfl]
  iframe Hback Hcap
  iapply Hrest $$ Hg'

/-- `ownGens_acc` at a Go index (an `Int`). -/
theorem ownGens_acc_z (gs : GoSlice) (gens : List Gen) (dq : DFrac) (i : Int) (gm : Gen)
    (hi : 0 ≤ i) (h : gens[i.toNat]? = some gm) :
    ownGens (GF := GF) gs gens dq ⊢ ∃ gv : generation,
      sliceIndexRef generation i gs ↦{dq} gv ∗ ownGen gv gm dq ∗
      (∀ (gv' : generation) (gm' : Gen), sliceIndexRef generation i gs ↦{dq} gv' -∗
        ownGen gv' gm' dq -∗ ownGens gs (gens.set i.toNat gm') dq) := by
  have e : i = ((i.toNat : Nat) : Int) := by omega
  rw [e]
  exact ownGens_acc gs gens dq i.toNat gm h

/-- The `i`-th element of a slice, borrowed and given back unchanged (a field of it is read). -/
theorem slice_elem_borrow {V : Type} [ZeroVal V] [TypedPointsto (GF := GF) V]
    (s : GoSlice) (dq : DFrac) (vs : List V) (i : Int) (v : V)
    (hpos : 0 ≤ i) (hlk : vs[i.toNat]? = some v) :
    (s ↦*{dq} vs : IProp GF) ⊢
      typedPointsto (sliceIndexRef V i s) v dq ∗
      (typedPointsto (sliceIndexRef V i s) v dq -∗ s ↦*{dq} vs) := by
  iintro Hs
  icases ownSlice_elem_acc i v s dq vs hpos hlk $$ Hs with ⟨Hv, Hback⟩
  iframe Hv
  iintro Hv
  ihave Hs := Hback $$ %v Hv
  rw [list_set_lookup_self vs i.toNat v hlk]
  iexact Hs

/-- A `revisionLease` points-to as its fields. -/
theorem rl_split (l : Loc) (rl : revisionLease) (dq : DFrac) :
    (l ↦{dq} rl : IProp GF) ⊢
      l.[revisionLease, go!"revision"] ↦{dq} rl.revision' ∗
        l.[revisionLease, go!"leaseID"] ↦{dq} rl.leaseID' ∗ ⌜l ≠ null⌝ := by
  iintro H
  ihave %Hn := typedPointsto_not_null _ _ _ $$ H
  icases typedPointsto_split _ _ _ $$ H with H
  simp only [TypedPointsto.typedPointstoDef]
  iNamed H
  iframe revision leaseID
  ipureintro; exact Hn

/-- The fields of a `revisionLease` as its points-to. -/
theorem rl_combine (l : Loc) (rl : revisionLease) (dq : DFrac) (h : l ≠ null) :
    l.[revisionLease, go!"revision"] ↦{dq} rl.revision' ∗
      l.[revisionLease, go!"leaseID"] ↦{dq} rl.leaseID' ⊢ (l ↦{dq} rl : IProp GF) := by
  iintro ⟨Hr, Hl⟩
  iapply typedPointsto_combine _ _ _ h
  simp only [TypedPointsto.typedPointstoDef]
  iframe Hr Hl

/-- The fields of the `i`-th `revisionLease` of a slice, borrowed and given back unchanged (they
are read): its revision and its lease. -/
theorem rls_fields_borrow (s : GoSlice) (dq : DFrac) (rls : List revisionLease) (i : Int)
    (rl : revisionLease) (hpos : 0 ≤ i) (hlk : rls[i.toNat]? = some rl) :
    (s ↦*{dq} rls : IProp GF) ⊢
      (sliceIndexRef revisionLease i s).[revisionLease, go!"revision"] ↦{dq} rl.revision' ∗
      (sliceIndexRef revisionLease i s).[revisionLease, go!"leaseID"] ↦{dq} rl.leaseID' ∗
      ((sliceIndexRef revisionLease i s).[revisionLease, go!"revision"] ↦{dq} rl.revision' -∗
        (sliceIndexRef revisionLease i s).[revisionLease, go!"leaseID"] ↦{dq} rl.leaseID' -∗
        s ↦*{dq} rls) := by
  iintro Hs
  icases slice_elem_borrow s dq rls i rl hpos hlk $$ Hs with ⟨Hel, Hback⟩
  icases rl_split _ _ _ $$ Hel with ⟨Hr, Hl, %Hnn⟩
  iframe Hr Hl
  iintro Hr Hl
  iapply Hback
  iapply rl_combine _ _ _ Hnn
  iframe Hr Hl

/-- The main revision of the `i`-th `revisionLease` of a slice, borrowed and given back. -/
theorem rls_main_borrow (s : GoSlice) (dq : DFrac) (rls : List revisionLease) (i : Int)
    (rl : revisionLease) (hpos : 0 ≤ i) (hlk : rls[i.toNat]? = some rl) :
    (s ↦*{dq} rls : IProp GF) ⊢
      (sliceIndexRef revisionLease i s).[revisionLease, go!"revision"].[Revision, go!"Main"] ↦{dq}
        rl.revision'.Main' ∗
      ((sliceIndexRef revisionLease i s).[revisionLease, go!"revision"].[Revision, go!"Main"] ↦{dq}
        rl.revision'.Main' -∗ s ↦*{dq} rls) := by
  iintro Hs
  icases rls_fields_borrow s dq rls i rl hpos hlk $$ Hs with ⟨Hr, Hl, Hback⟩
  icases rev_split _ _ _ $$ Hr with ⟨Hm, Hsb, %Hnn⟩
  iframe Hm
  iintro Hm
  iapply Hback $$ [Hm Hsb] Hl
  iapply rev_combine _ _ _ Hnn
  iframe Hm Hsb

/-- The last revision of a generation, as the slice holds it. -/
theorem revs_last (revs : List Rev) (len : w64) (hne : revs ≠ [])
    (hlen : revs.length = sint.nat len) :
    (revs.map revVal)[(sint.Z (len - W64 1)).toNat]? = some (revVal (revs.getLastD Rev.zero)) := by
  rw [List.getElem?_map, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]
  have hpos : 0 < revs.length := List.length_pos_iff.2 hne
  rw [show (sint.Z (len - W64 1)).toNat = revs.length - 1 by rw [hlen]; word]
  obtain ⟨r, hr⟩ : ∃ r, revs[revs.length - 1]? = some r := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  rw [hr]; rfl

/-- The first revision of a generation, as the slice holds it. -/
theorem revs_first (revs : List Rev) (hne : revs ≠ []) :
    (revs.map revVal)[(sint.Z (W64 0)).toNat]? = some (revVal (revs.headD Rev.zero)) := by
  rw [List.getElem?_map, List.headD_eq_head?, List.head?_eq_getElem?]
  obtain ⟨r, hr⟩ : ∃ r, revs[0]? = some r :=
    ⟨_, List.getElem?_eq_getElem (List.length_pos_iff.2 hne)⟩
  rw [show (sint.Z (W64 0)).toNat = 0 from rfl, hr]; rfl

/-- `p` is a `*keyIndex` of key `k`, for good: the key is set by `&keyIndex{key: k}` and
never written. -/
def kiKey (p : Loc) (k : GoString) : IProp GF :=
  iprop(∃ ks : GoSlice, p.[keyIndex, go!"key"] ↦□ ks ∗ ks ↦*□ k)

instance kiKey_persistent (p : Loc) (k : GoString) : Persistent (kiKey (GF := GF) p k) := by
  unfold kiKey; infer_instance

/-- The mutable part of the `*keyIndex` `p`: `modified` and its generations slice `gs`
(`ownGens`), holding `ki`, at fraction `dq`. -/
def ownKi (p : Loc) (gs : GoSlice) (ki : KeyIndex) (dq : DFrac) : IProp GF :=
  iprop(p.[keyIndex, go!"modified"] ↦{dq} revVal ki.modified ∗
    p.[keyIndex, go!"generations"] ↦{dq} gs ∗ ownGens gs ki.gens dq)

/-- `Revision`s are compared by their fields (the `available` map's keys). -/
instance revision_decEq : DecidableEq Revision := fun a b =>
  if h : a.Main' = b.Main' ∧ a.Sub' = b.Sub' then
    isTrue (by cases a; cases b; simp only at h; rw [h.1, h.2])
  else isFalse (by intro e; subst e; exact h ⟨rfl, rfl⟩)

/-- A `Revision` is a safe map key: comparing it with another (field by field) does not panic and
is equality of values. -/
instance revision_safeMapKey (r : Revision) : SafeMapKey (GF := GF) Revision.ty r where
  key_ok := trivial
  wp_go_eq_map_key k' _ s E Φ := by
    iintro HΦ
    wp_pures
    by_cases h1 : r.Main' = k'.Main'
    · rw [decide_eq_true h1]
      wp_pures
      rw [show decide (r.Sub' = k'.Sub') = decide (r = k') by cases r; cases k'; simp_all]
      iapply HΦ
    · rw [decide_eq_false h1]
      wp_pures
      rw [show (false : Bool) = decide (r = k') by cases r; cases k'; simp_all]
      iapply HΦ

/-- The triple of the function `walk` is given (`get`'s closure): on a revision, it returns
whether the predicate `p` holds of it. -/
def walkFnSpec (f : GoFunc) (p : Rev → Bool) : IProp GF :=
  iprop(□ ∀ r : Revision, {{ True }} (App (Val #f) (Val #r)) {{ RET #(p (revOf r)); True }})

/-- The triple of an effectful function given to `walk` (`doCompact`'s closure writes the
`available` map): on a revision for which the predicate `p` holds it returns true and keeps the
resource `R`; on one where `p` fails it returns false, turning `R` into `Q` of that revision
(`walk` stops there). -/
def walkFnSpecR (f : GoFunc) (p : Rev → Bool) (R : IProp GF) (Q : Rev → IProp GF) : IProp GF :=
  iprop(□ ∀ r : Revision, {{ R }} (App (Val #f) (Val #r))
    {{ RET #(p (revOf r)); if p (revOf r) then R else Q (revOf r) }})

instance walkFnSpecR_persistent (f : GoFunc) (p : Rev → Bool) (R : IProp GF) (Q : Rev → IProp GF) :
    Persistent (walkFnSpecR (GF := GF) f p R Q) := by
  unfold walkFnSpecR; infer_instance

/-- What `walk` leaves of the closure's resource: `R` if every revision passed `p`, else `Q` of
the revision where it stopped (the last one failing `p`, at `genWalk`). -/
def walkPost (revs : List Rev) (p : Rev → Bool) (R : IProp GF) (Q : Rev → IProp GF) : IProp GF :=
  if genWalk revs p = -1 then R else Q (revs.getD (genWalk revs p).toNat Rev.zero)

/-- A pure closure (`walkFnSpec`) is an effectful one with no resource. -/
theorem walkFnSpecR_of_pure (f : GoFunc) (p : Rev → Bool) :
    walkFnSpec (GF := GF) f p ⊢ walkFnSpecR f p iprop(True) (fun _ => iprop(True)) := by
  unfold walkFnSpec walkFnSpecR
  iintro #Hf
  imodintro
  iintro %r
  wp_start
  wp_apply Hf $$ %r
  iapply HΦ
  split <;> itrivial

end reprs

end mvcc
end EtcdGrove
end Perennial
