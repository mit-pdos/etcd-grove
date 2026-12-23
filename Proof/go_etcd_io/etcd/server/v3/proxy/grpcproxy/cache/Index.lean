/- Reverse index ownership. A reference can outlive its LRU entry, so the
   stored keys need no membership proof for the current LRU. -/
module

public import Proof.go_etcd_io.etcd.server.v3.proxy.grpcproxy.cache.Defs
public import Spec.go_etcd_io.etcd.pkg.v3.adt.ownIvt_split
public import Perennial.Golang.Theory.Map
public import Perennial.IrisLib.BI

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProofMode
variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [sem : go.Semantics]

abbrev keySetTy := go.GoType.MapType go.string (go.GoType.StructType [])

def cacheKeysAt (z : adt.Entry) (q : Qp) : IProp GF :=
  iprop(∃ (m : GoMap) (keys : GMap GoString Unit),
    ⌜z.2 = interface.mkOk keySetTy #m⌝ ∗ ownMap m (DFrac.own q) keys)

theorem cacheKeysAt_fractional (z : adt.Entry) :
    Fractional (cacheKeysAt (GF := GF) z) := by
  unfold cacheKeysAt
  refine fractional_exists_agree (fun (m : GoMap) (q : Qp) =>
    iprop(∃ keys : GMap GoString Unit, ⌜z.2 = interface.mkOk keySetTy #m⌝ ∗
      ownMap m (DFrac.own q) keys)) (fun m => ?_) ?_
  · refine fractional_exists_agree (fun (keys : GMap GoString Unit) (q : Qp) =>
      iprop(⌜z.2 = interface.mkOk keySetTy #m⌝ ∗ ownMap m (DFrac.own q) keys))
      (fun keys => by
        haveI : Fractional (fun _ : Qp => (iprop(⌜z.2 = interface.mkOk keySetTy #m⌝) : IProp GF)) :=
          ⟨fun _ _ => ⟨persistent_sep_dup.1, sep_elim_left⟩⟩
        haveI := ownMap_fractional (GF := GF) m keys
        infer_instance) ?_
    intro x y a b
    iintro ⟨⟨-, Hx⟩, -, Hy⟩
    iapply ownMap_agree (K := GoString) (V := Unit) m _ _ _ _ $$ [$Hx $Hy]
  intro x y a b
  iintro ⟨⟨%_, %hx, -⟩, %_, %hy, -⟩
  ipureintro
  have h := hx.symm.trans hy
  unfold interface.mkOk at h
  simp only [GoInterface.ok.injEq, GoInterfaceOk.mk.injEq, true_and] at h
  exact go.intoVal_inj h


def reverseIndex (t : Loc) (q : Qp) : IProp GF :=
  iprop(∃ L : List adt.Entry, adt.ownIvt t L q ∗ [∗list] z ∈ L, cacheKeysAt z q)

theorem reverseIndex_empty (t : Loc) :
    adt.ownIvt (GF := GF) t [] 1 ⊢ reverseIndex t 1 := by
  iintro H
  unfold reverseIndex
  iexists []
  iframe H
  iapply BigSepL.bigSepL_nil_intro; iempintro

theorem reverseIndex_fractional (hs : adt.ownIvt_split.spec (GF := GF) (hG := hG)) (t : Loc) :
    Fractional (reverseIndex (GF := GF) t) := by
  unfold reverseIndex
  refine fractional_exists_agree (fun (L : List adt.Entry) (q : Qp) =>
    iprop(adt.ownIvt t L q ∗ [∗list] z ∈ L, cacheKeysAt z q)) (fun L => by
    haveI : Fractional (adt.ownIvt (GF := GF) t L) := ⟨hs.1 t L⟩
    haveI : Fractional (fun q => (iprop([∗list] z ∈ L, cacheKeysAt z q) : IProp GF)) := by
      constructor
      intro a b
      have split := fun z => (cacheKeysAt_fractional (GF := GF) z).fractional a b
      exact ⟨(BigSepL.bigSepL_mono fun _ => (split _).1).trans BigSepL.bigSepL_sep_eqv.1,
        BigSepL.bigSepL_sep_eqv.2.trans (BigSepL.bigSepL_mono fun _ => (split _).2)⟩
    infer_instance) ?_
  intro x y a b
  iintro ⟨⟨Hx, -⟩, Hy, -⟩
  iapply hs.2 t x y a b $$ [$Hx $Hy]

omit [GooseSemantics] sem in
theorem cacheKeysAt_insert (L : List adt.Entry) (z : adt.Entry) :
    cacheKeysAt (GF := GF) z 1 ∗ ([∗list] w ∈ L, cacheKeysAt w 1) ⊢
      [∗list] w ∈ adt.ivtInsert z L, cacheKeysAt w 1 :=
  BigSepL.bigSepL_cons.2.trans (BigSepL.bigSepL_perm (Φ := fun w => cacheKeysAt w 1)
    (adt.ivtInsert_perm z L)).2

omit [GooseSemantics] sem in
private theorem sets_sublist {L L' : List adt.Entry} (hs : L'.Sublist L) :
    ([∗list] w ∈ L, cacheKeysAt (GF := GF) w 1) ⊢ [∗list] w ∈ L', cacheKeysAt w 1 := by
  induction hs with
  | slnil => exact .rfl
  | cons _ _ ih =>
    exact BigSepL.bigSepL_cons.1.trans (sep_elim_right.trans ih)
  | cons_cons _ _ ih =>
    exact BigSepL.bigSepL_cons.1.trans ((sep_mono_right ih).trans (BigSepL.bigSepL_cons (Φ := fun _ w => cacheKeysAt w 1)).2)

theorem reverseIndex_of_delete (t : Loc) (L L' : List adt.Entry) (b e : GoString)
    (hd : if (b,e) ∈ L.map Prod.fst then
      ∃ (i : Nat) (z : adt.Entry), L[i]? = some z ∧ z.1 = (b,e) ∧ L' = L.eraseIdx i
      else L' = L) :
    adt.ownIvt (GF := GF) t L' 1 ∗ ([∗list] w ∈ L, cacheKeysAt w 1) ⊢ reverseIndex t 1 := by
  have hs : L'.Sublist L := by
    split at hd
    · obtain ⟨i, _, _, _, rfl⟩ := hd
      exact List.eraseIdx_sublist _ _
    · subst L'; exact List.Sublist.refl L
  iintro ⟨Ht, Hsets⟩
  unfold reverseIndex
  iexists L'
  iframe Ht
  iapply sets_sublist hs $$ Hsets

end Perennial.EtcdGrove.grpcproxy
