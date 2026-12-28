/-
The proof of `Spec/go_etcd_io/bbolt/DB__View.lean` (B2 of `notes/bbolt-etcdapi-gap.md`): `DB.Begin`'s
read; the transaction split in halves, the `managed` field set (`mgOwn`: the halves' tokens go to
the callback's half, so that `View`'s half, kept open, and the callback's never make a whole with the
field set); `fn` on its half; the field cleared, the halves joined, `Rollback` (the internal
`Tx.Rollback_r`, whose post gives the `db` field nil that the deferred check reads).
-/
module

public import Spec.go_etcd_io.bbolt.DB__View
public import Proof.go_etcd_io.bbolt.Txn.BeginErrSpec
public import Proof.go_etcd_io.bbolt.ViewPrivate
import all Spec.go_etcd_io.bbolt.ApiCrash
public import Proof.go_etcd_io.bbolt.Txn.RollbackRSpec
import all Spec.go_etcd_io.bbolt.Api

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt

open Fs

open Iris Iris.BI Iris.ProofMode go_etcd_io.bbolt

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.bbolt.Assumptions]

/-- Two registrations of one transaction agree. -/
private theorem reg_agree_v [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (tx : Loc) (B : BNs)
    (r1 r2 : TxReg) : reg (GF := GF) tx B r1 ∗ reg tx B r2 ⊢ ⌜r1 = r2⌝ := by
  unfold reg
  iintro ⟨⟨#H1, -⟩, ⟨#H2, -⟩⟩
  icombine H1 H2 gives %h
  ipureintro; exact h.2

private theorem DB.View.wp_proofWith
    (wp_Begin : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt],
      DB.Begin_err.spec (GF := GF) (hG := hG))
    (wp_Rollback_r : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt],
      Tx.Rollback_r.spec (GF := GF) (hG := hG)) (g : Bool) :
  ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt] (nc : Bool) (db : Loc) (γ : BoltName) (fn : GoFunc)
    (P : Data × Nat → IProp GF) (R : GoInterface → IProp GF),
  {{ isBolt (GF := GF) db γ ∗ levelTok γ.lvl ∗ readGuard (bnsOf γ.gs γ.lvl) g ∗
      ncAUd nc (fun P' => iprop(AU <{ ∃∃ (q : Qp) (D : Data) (ν : Nat), boltStateV γ q D ν }> @ ⊤ \ ↑γ.ns, ∅
        <{ boltStateV γ q D ν, COMM P' (D, ν) }>)) P ∗
      (∀ (tx : Loc) (D : Data) (ν : Nat),
        txDB tx γ db -∗ boltTx tx γ (1 : Qp).half (TxView.ro D) -∗ P (D, ν) -∗ boltSynced γ ν -∗
        WP (App (Val #fn) (Val #tx)) {{ v, ∃ err : GoInterface, ⌜v = #err⌝ ∗
          boltTx tx γ (1 : Qp).half (TxView.ro D) ∗ R err }}) }}
    (App (Val (db @!! go.GoType.PointerType DB.ty @!! go!"View")) (Val #fn))
  {{ (err : GoInterface), RET #err; levelTok γ.lvl ∗
      ((R err ∗ readGuard (bnsOf γ.gs γ.lvl) g) ∨
       (⌜err ≠ GoInterface.nil ∧ g = false⌝ ∗ fmtErrorOk err ∗
        ncAUd nc (fun P' => iprop(AU <{ ∃∃ (q : Qp) (D : Data) (ν : Nat), boltStateV γ q D ν }> @ ⊤ \ ↑γ.ns, ∅
          <{ boltStateV γ q D ν, COMM P' (D, ν) }>)) P)) }} := by
  intro _ _ _ nc db γ fn P R
  wp_start as ⟨#Hdb, Htok, HG, Hau, Hfn⟩
  wp_auto
  wp_bind (App (Val wrapDefer) _)
  wp_apply wp_with_defer as %defer defer
  try wp_auto
  wp_apply wp_Begin g nc db γ false P 1 false false false $$ [Htok HG Hau] as %tx %err Hpost
  · iframe #
    isimp only [Bool.false_eq_true, ↓reduceIte]
    iframe
  try wp_auto
  isimp only [Bool.false_eq_true, ↓reduceIte] at Hpost
  icases Hpost with (⟨%He, #Htd, %D, Ht, HG, %ν, HP, #Hsy⟩ | ⟨%Herr, Hfe, %hg, Htok, Hau⟩)
  · -- `Begin` succeeded
    subst He
    unfold boltTx boltSynced
    ihave ⟨Ha, Hb⟩ := ((boltTxDef_fractional (bnsOf γ.gs γ.lvl) γ.ns tx (TxView.ro D)).fractional
      (1 : Qp).half (1 : Qp).half).1 $$ [Ht]
    · rw [Qp.half_add_half]; iexact Ht
    icases boltTxDef_mg_open _ _ tx _ _ rfl $$ Ha with ⟨%r, %m1, #Hr1, Hm1, Hc1⟩
    icases boltTxDef_mg_open _ _ tx _ _ rfl $$ Hb with ⟨%r2, %m2, #Hr2, Hm2, Hc2⟩
    ihave %hr2 := reg_agree_v tx _ r r2 $$ [Hr1 Hr2]
    · iframe #
    subst hr2
    ihave H := mgOwn_agree r tx _ _ m1 m2 $$ [Hm1 Hm2]
    · iframe
    icases H with ⟨%e12, Hm1, Hm2⟩
    subst e12
    ihave Hm := ((mgOwn_fractional r tx m1).fractional (1 : Qp).half (1 : Qp).half).2 $$ [Hm1 Hm2]
    · iframe
    isimp only [Qp.half_add_half] at Hm
    icases mgOwn_whole r tx m1 $$ Hm with ⟨%hm1, Hm⟩
    subst hm1
    iunfold mgOwn at Hm
    icases Hm with ⟨Hmf, #Hmd, Hmo⟩
    wp_auto
    -- the callback's half: half the field, set, and the whole of the token's owned part
    ihave ⟨Hmf1, Hmf2⟩ := (typedPointsto_half_split _ _ 1).1 $$ Hmf
    ihave Hmgfn : mgOwn r tx (1 : Qp).half true $$ [Hmf1 Hmo]
    · iunfold mgOwn
      isimp only [Bool.false_eq_true, ↓reduceIte] at Hmo
      isimp only [↓reduceIte]
      iframe; iframe #
    ihave Hfa := Hc1 $$ %true Hmgfn
    wp_bind (App (Val #fn) (Val #tx))
    iapply wp_wand $$ [Hfn Hfa HP]
    · iapply Hfn $$ %tx %D %ν Htd Hfa HP Hsy
    iintro %v ⟨%err', %Hv, Hfa, HR⟩
    subst Hv
    -- the callback's half back: the field cleared, the halves joined
    icases boltTxDef_mg_open _ _ tx _ _ rfl $$ Hfa with ⟨%r3, %m3, #Hr3, Hm3, Hc3⟩
    ihave %hr3 := reg_agree_v tx _ r r3 $$ [Hr1 Hr3]
    · iframe #
    subst hr3
    iunfold mgOwn at Hm3
    icases Hm3 with ⟨Hmf3, -, Hmo3⟩
    icombine Hmf2 Hmf3 gives %e3
    have e3' : true = m3 := by first | exact e3.2 | exact e3
    subst e3'
    ihave Hmf := (typedPointsto_half_split _ _ 1).2 $$ [Hmf2 Hmf3]
    · iframe
    wp_auto
    -- the field cleared: each half takes half of the token's owned part back
    ihave ⟨Hmf1, Hmf2⟩ := (typedPointsto_half_split _ _ 1).1 $$ Hmf
    isimp only [↓reduceIte] at Hmo3
    ihave ⟨Ho1, Ho2⟩ := ((dghostVar_fractional r.n.mg ()).fractional (1 : Qp).half.half
      (1 : Qp).half.half).1 $$ [Hmo3]
    · rw [Qp.half_add_half]; iexact Hmo3
    ihave Hma : mgOwn r tx (1 : Qp).half false $$ [Hmf1 Ho1]
    · iunfold mgOwn; isimp only [Bool.false_eq_true, ↓reduceIte]; iframe; iframe #
    ihave Hmb : mgOwn r tx (1 : Qp).half false $$ [Hmf2 Ho2]
    · iunfold mgOwn; isimp only [Bool.false_eq_true, ↓reduceIte]; iframe; iframe #
    ihave Ha := Hc3 $$ %false Hma
    ihave Hb := Hc2 $$ %false Hmb
    ihave Ht := ((boltTxDef_fractional (bnsOf γ.gs γ.lvl) γ.ns tx (TxView.ro D)).fractional
      (1 : Qp).half (1 : Qp).half).2 $$ [Ha Hb]
    · iframe
    isimp only [Qp.half_add_half] at Ht
    ihave Ht := (boltTx_rdTx _ _ tx 1 _ rfl).1 $$ Ht
    icases Ht with ⟨%db', Hrd, -⟩
    ihave Hrd := (rdTx_rdTxK _ _ tx .loan 1 _).1 $$ Hrd
    icases Hrd with ⟨%K, %v, %HK, Hrd⟩
    obtain ⟨hB, -⟩ := HK
    have hl : K.B.lvl = γ.lvl := by rw [hB]; try rfl
    cases err' with
    | nil =>
      wp_auto
      wp_apply wp_Rollback_r K tx .loan _ v $$ [Hrd] as %e2 ⟨%He2, -, Hpb, Hnil⟩
      · iexact Hrd
      subst He2
      try wp_auto
      iapply HΦ
      unfold pairBack
      isimp only [↓reduceIte] at Hpb
      isplitl [Hpb]
      · rw [← hl]; iexact Hpb
      ileft; iframe HR HG
    | ok ii =>
      wp_auto
      wp_apply wp_Rollback_r K tx .loan _ v $$ [Hrd] as %e2 ⟨%He2, -, Hpb, Hnil⟩
      · iexact Hrd
      subst He2
      try wp_auto
      iapply HΦ
      unfold pairBack
      isimp only [↓reduceIte] at Hpb
      isplitl [Hpb]
      · rw [← hl]; iexact Hpb
      ileft; iframe HR HG
  · -- `Begin` failed: `fn` is not called
    obtain ⟨hne, rfl⟩ := Herr
    obtain ⟨ii, rfl⟩ : ∃ ii, err = GoInterface.ok ii := by
      cases err with
      | nil => exact absurd rfl hne
      | ok ii => exact ⟨ii, rfl⟩
    simp only
    try wp_auto
    iapply HΦ
    iframe Htok
    iright
    iframe Hau
    isplitr
    · ipureintro; exact ⟨hne, hg⟩
    iapply storageErr_fmt _ $$ Hfe

theorem DB.View.wp_proof
    (wp_Begin : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt],
      DB.Begin_err.spec (GF := GF) (hG := hG))
    (wp_Rollback_r : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt],
      Tx.Rollback_r.spec (GF := GF) (hG := hG)) :
    DB.View.spec (GF := GF) (hG := hG) := by
  intro _ _ _ nc db γ fn P R
  wp_start_folded as ⟨#Hdb, Htok, Hau, Hfn⟩
  wp_apply DB.View.wp_proofWith wp_Begin wp_Rollback_r false nc db γ fn P R
    $$ [Htok Hau Hfn] as %err ⟨Htok, Hres⟩
  · isimp only [readGuard, Bool.false_eq_true, ↓reduceIte]
    iframe Hdb Htok Hau Hfn
  iapply HΦ
  iframe Htok
  icases Hres with (⟨HR, -⟩ | ⟨%he, Hfe, Hau⟩)
  · ileft; iexact HR
  iright; iframe Hfe Hau
  ipureintro; exact he

theorem DB.View.wp_proofPrivate
    (wp_Begin : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt],
      DB.Begin_err.spec (GF := GF) (hG := hG))
    (wp_Rollback_r : ∀ [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt],
      Tx.Rollback_r.spec (GF := GF) (hG := hG)) :
    DB.View.spec_private (GF := GF) (hG := hG) := by
  intro _ _ _ nc db γ fn P R
  wp_start_folded as ⟨#Hdb, Htok, Hcl, Hwr, Hau, Hfn⟩
  unfold boltCloser boltWrM
  icases Hcl with ⟨Hcl, Hpath⟩
  wp_apply DB.View.wp_proofWith wp_Begin wp_Rollback_r true nc db γ fn P R
    $$ [Htok Hcl Hwr Hau Hfn] as %err ⟨Htok, Hres⟩
  · isimp only [readGuard, ↓reduceIte]
    iframe Hdb Htok Hcl Hwr Hau Hfn
  icases Hres with (⟨HR, HG⟩ | ⟨%he, -⟩)
  · isimp only [readGuard, ↓reduceIte] at HG
    icases HG with ⟨Hcl, -⟩
    iapply HΦ
    iframe Htok Hcl Hpath HR
  · exact he.elim

end proof

end bbolt
end EtcdGrove
end Perennial
