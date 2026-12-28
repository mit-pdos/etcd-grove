/- Invalidation only needs to read the entries actually visited, even for
an empty or reversed interval. The visitor returns a sublist in tree order. -/
module

public import Proof.go_etcd_io.etcd.pkg.v3.adt.VisitL
public import Proof.go_etcd_io.etcd.pkg.v3.adt.StrKey

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.grpcproxy
open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.pkg.v3.adt

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]
variable [go_etcd_io.etcd.pkg.v3.adt.Assumptions]

def lentValues (ps : List Loc) (es : List adt.Entry) : IProp GF :=
  iprop([∗list] x ∈ ps.zip es,
    x.1 ↦ ({ Ivl' := adt.affIvl x.2.1.1 x.2.1.2, Val' := x.2.2 } : IntervalValue))

abbrev stabAny : Prop :=
  ∀ (t : Loc) (L : List adt.Entry) (b e : GoString),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.adt ∗ adt.ownIvt t L 1 }}
    (App (Val (t @!! go.GoType.PointerType intervalTree.ty @!! go!"Stab"))
      (Val #(adt.affIvl b e)))
  {{ (sl : GoSlice) (ps : List Loc) (es : List adt.Entry), RET #sl;
     sl ↦* ps ∗ ⌜es.Sublist L ∧ ps.length = es.length⌝ ∗ lentValues ps es ∗
     (lentValues ps es -∗ adt.ownIvt t L 1) }}

theorem wp_stabAny (visit : adt.intervalTree.Visit_gen.spec (GF := GF) (hG := hG))
    (compare : adt.StringAffineComparable.Compare.spec (GF := GF) (hG := hG)) :
    stabAny (GF := GF) := by
  intro t L b e
  unfold adt.ownIvt
  rw [adt.affIvl_eq (GF := GF)]
  wp_start as Ht
  icases adt.ownIvtK_read adt.strKey _ _ _ $$ Ht with ⟨%tv, %T, Hr, Hc, Hs, Hn, %_, Hback⟩
  wp_auto
  ihave Ht := Hback $$ [$Hr $Hc $Hs $Hn]
  wp_if_destruct
  · ispecialize HΦ $$ %slice.nil %([] : List Loc) %([] : List adt.Entry)
    iapply HΦ
    isplitl []
    · iapply ownSlice_nil
    isplitl []
    · ipureintro; simp
    isplitl []
    · iunfold lentValues; simp only [List.zip_nil_left]; iapply BigSepL.bigSepL_nil.2; itrivial
    iintro -
    iexact Ht
  let I : List (Loc × adt.Entry) → IProp GF := fun acc =>
    iprop(∃ sl : GoSlice, ivs_ptr ↦ sl ∗ sl ↦* acc.map Prod.fst ∗ ownSliceCap Loc sl (.own 1) ∗
      [∗list] x ∈ acc, (adt.strKey (GF := GF)).ivAt x.1 (.own 1) x.2)
  wp_apply (adt.Visit_gen_L visit adt.strKey (adt.strKey_ok compare) t L #b #e .discard .discard
    b e (.own 1) _ I (fun _ => iprop(False))) $$ [Ht ivs] as ⟨-, -, %ps, %es, %r, %hp, HI, Hw⟩
  · iframe Ht
    simp only [adt.strKey_keyAt]
    isplitl []
    · ipureintro; trivial
    isplitl []
    · ipureintro; trivial
    isplitr [ivs]
    · iunfold adt.ivVisitorOkK
      imodintro
      iintro %pv %z %acc %Φ'
      imodintro
      iintro ⟨-, ⟨%sl, Hivs, Hsl, Hcap, Hacc⟩, Hpv⟩ HΦ'
      wp_auto
      wp_apply wp_slice_literal (l := [pv])
      isplitr
      · ipureintro; rfl
      iintro %zsl ⟨Hz, -⟩
      wp_auto
      wp_apply wp_slice_append $$ [$Hsl $Hcap $Hz] as %sl1 ⟨Hsl, Hcap, -⟩
      ispecialize HΦ' $$ %true
      iapply HΦ'
      simp only [↓reduceIte]
      iexists sl1
      simp only [List.map_append, List.map_cons, List.map_nil]
      iframe Hivs Hsl Hcap
      iapply BigSepL.bigSepL_snoc.2
      iframe Hacc Hpv
    iexists slice.nil
    simp only [List.map_nil]
    iframe ivs
    isplitl []
    · iapply ownSlice_nil
    isplitl []
    · iapply ownSliceCap_nil
    iapply BigSepL.bigSepL_nil.2; itrivial
  cases r with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    iexfalso; iexact HI
  | true =>
  simp only [↓reduceIte]
  obtain ⟨hsub, hlen, -⟩ := hp
  icases HI with ⟨%sl, Hivs, Hsl, -, Hacc⟩
  wp_auto
  rw [List.map_fst_zip (by omega)]
  ispecialize HΦ $$ %sl %ps %es
  iapply HΦ
  iframe Hsl
  isplitl []
  · ipureintro; exact ⟨hsub.trans List.filter_sublist, hlen⟩
  isplitl [Hacc]
  · iunfold lentValues
    iapply (adt.strKey_bigSep_ivAt _ _).1 $$ Hacc
  iintro Hvals
  iunfold lentValues at Hvals
  iapply Hw
  iapply (adt.strKey_bigSep_ivAt _ _).2 $$ Hvals

end Perennial.EtcdGrove.grpcproxy
