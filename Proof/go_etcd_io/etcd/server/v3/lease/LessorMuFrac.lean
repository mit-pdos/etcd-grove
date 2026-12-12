/-
**`le.mu`'s resource is fractional** (prove-ps2-newlessor3, 2026-11-21): `lessorMu lp γl` is a
`Fractional` family, what `sync.init_RWMutex` takes to make `le.mu`'s reader slots (`newLessor`). The
split direction is the pieces' fractions; the combine direction needs every existential of the two
shares to agree: the fields' and maps' values (their points-to agree), the live set (`leaseFrag`'s
element), the names (the ghost map's authority, `lessorGhost`; the pins), the history (its
authority), the checkpoint heap's items (its slice and its items' read-only ids). Lean-first.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.lease.NotifCell

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace lease

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.lease

section frac
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.lease.Assumptions]

theorem pt_frac {V : Type} [TypedPointsto (GF := GF) V] (l : Loc) (v : V) (q1 q2 : Qp) :
    (l ↦{DFrac.own (q1 + q2)} v : IProp GF) ⊣⊢ l ↦{DFrac.own q1} v ∗ l ↦{DFrac.own q2} v :=
  (typedPointsto_dfractional (GF := GF) l v).dfractional (DFrac.own q1) (DFrac.own q2)

theorem pt_frac_half {V : Type} [TypedPointsto (GF := GF) V] (l : Loc) (v : V) (q1 q2 : Qp) :
    (l ↦{DFrac.own (q1 + q2).half} v : IProp GF) ⊣⊢
      l ↦{DFrac.own q1.half} v ∗ l ↦{DFrac.own q2.half} v := by
  rw [Qp_half_add]; exact pt_frac l v _ _

theorem map_frac {K V : Type} [ZeroVal K] [DecidableEq K] [ZeroVal V] [go.IntoValInj K]
    (m : Loc) (A : GMap K V) (q1 q2 : Qp) :
    (ownMap (GF := GF) m (DFrac.own (q1 + q2)) A : IProp GF) ⊣⊢
      ownMap m (DFrac.own q1) A ∗ ownMap m (DFrac.own q2) A :=
  (ownMap_fractional (GF := GF) m A).fractional q1 q2

theorem map_frac_half {K V : Type} [ZeroVal K] [DecidableEq K] [ZeroVal V] [go.IntoValInj K]
    (m : Loc) (A : GMap K V) (q1 q2 : Qp) :
    (ownMap (GF := GF) m (DFrac.own (q1 + q2).half) A : IProp GF) ⊣⊢
      ownMap m (DFrac.own q1.half) A ∗ ownMap m (DFrac.own q2.half) A := by
  rw [Qp_half_add]; exact map_frac m A _ _

theorem keep_pure {P : IProp GF} {φ : Prop} (h : P ⊢ ⌜φ⌝) : P ⊢ ⌜φ⌝ ∗ P :=
  (and_intro h .rfl).trans persistent_and_sep_mp

theorem ownMap_agree_k {K V : Type} [ZeroVal K] [DecidableEq K] [ZeroVal V] [go.IntoValInj K]
    [go.IntoValInj V] (m : Loc) (dq1 dq2 : DFrac) (A B : GMap K V) :
    ownMap (GF := GF) m dq1 A ∗ ownMap m dq2 B ⊢ ⌜A = B⌝ ∗ ownMap m dq1 A ∗ ownMap m dq2 B :=
  keep_pure (ownMap_agree m dq1 dq2 A B)

theorem ghostMapAuth_agree_k {K V : Type} [DecidableEq K] [Pos.Countable K] [Pos.Countable V]
    (γ : GName) (q1 q2 : Qp) (A B : GMap K V) :
    ghostMapAuth (GF := GF) γ q1 A ∗ ghostMapAuth γ q2 B ⊢
      ⌜A = B⌝ ∗ ghostMapAuth γ q1 A ∗ ghostMapAuth γ q2 B :=
  keep_pure (by iintro ⟨H1, H2⟩; iapply ghostMapAuth_agree γ q1 q2 A B $$ H1 H2)

theorem monoListAuthOwn_agree_k {A : Type} [Pos.Countable A] (γ : GName) (q1 q2 : Qp) (l1 l2 : List A) :
    monoListAuthOwn (GF := GF) γ q1 l1 ∗ monoListAuthOwn γ q2 l2 ⊢
      ⌜l1 = l2⌝ ∗ monoListAuthOwn γ q1 l1 ∗ monoListAuthOwn γ q2 l2 :=
  keep_pure (by
    iintro ⟨H1, H2⟩
    ihave %H := monoListAuthOwn_agree γ q1 q2 l1 l2 $$ H1 H2
    ipureintro; exact H.2)

/-- A queue item's share. -/
instance lwtAt_fractional (p : Loc) (id k : w64) : Fractional (fun q => lwtAt (GF := GF) p id k q) where
  fractional q1 q2 := by
    unfold lwtAt
    refine ⟨?_, ?_⟩
    · iintro ⟨#Hid, ⟨%t, Ht⟩, Hk⟩
      icases (pt_frac _ t q1 q2).1 $$ Ht with ⟨Ht1, Ht2⟩
      icases (pt_frac _ k q1 q2).1 $$ Hk with ⟨Hk1, Hk2⟩
      isplitl [Ht1 Hk1]
      · iframe Hid Hk1; iexists t; iexact Ht1
      · iframe Hid Hk2; iexists t; iexact Ht2
    · iintro ⟨⟨#Hid, ⟨%t1, Ht1⟩, Hk1⟩, ⟨-, ⟨%t2, Ht2⟩, Hk2⟩⟩
      icombine Ht1 Ht2 gives %He
      subst He
      iframe Hid
      isplitl [Ht1 Ht2]
      · iexists t1; iapply (pt_frac _ t1 q1 q2).2; iframe
      iapply (pt_frac _ k q1 q2).2; iframe

/-- A queue's share, at its items. -/
instance queueAt_fractional (s : GoSlice) (xs : List (Loc × w64)) :
    Fractional (fun q => queueAt (GF := GF) s xs q) where
  fractional q1 q2 := by
    unfold queueAt
    have hc := (ownSliceCap_dfractional (GF := GF) (V := Loc) s).dfractional (DFrac.own q1) (DFrac.own q2)
    rw [DFrac.op_own] at hc
    have hs := (ownSlice_fractional (GF := GF) s (xs.map Prod.fst)).fractional q1 q2
    have hl := (fractional_bigSepL (PROP := IProp GF) (l := xs)
      (Ψ := fun k x q => lwtAt (GF := GF) x.1 x.2 (W64 k) q)).fractional q1 q2
    refine ⟨?_, ?_⟩
    · iintro ⟨Hs, Hc, Hl⟩
      icases hs.1 $$ Hs with ⟨Hs1, Hs2⟩
      icases hc.1 $$ Hc with ⟨Hc1, Hc2⟩
      icases hl.1 $$ Hl with ⟨Hl1, Hl2⟩
      isplitl [Hs1 Hc1 Hl1]
      · iframe
      · iframe
    · iintro ⟨⟨Hs1, Hc1, Hl1⟩, ⟨Hs2, Hc2, Hl2⟩⟩
      isplitl [Hs1 Hs2]
      · iapply hs.2; iframe
      isplitl [Hc1 Hc2]
      · iapply hc.2; iframe
      iapply hl.2; iframe

/-- A queue's items' read-only ids. -/
theorem lwts_ids (xs : List (Loc × w64)) (q : Qp) :
    ([∗list] k ↦ x ∈ xs, lwtAt (GF := GF) x.1 x.2 (W64 k) q) ⊢
      ([∗list] k ↦ x ∈ xs, lwtAt (GF := GF) x.1 x.2 (W64 k) q) ∗
        [∗list] x ∈ xs, lwF go!"id" x.1 ↦□ x.2 := by
  refine (BigSepL.bigSepL_mono_of_forall (Ψ := fun k x =>
    iprop(lwtAt (GF := GF) x.1 x.2 (W64 k) q ∗ lwF go!"id" x.1 ↦□ x.2)) ?_).trans
    BigSepL.bigSepL_sep_eqv.1
  intro k x
  iintro H
  (try iunfold lwtAt at H)
  icases H with ⟨#Hid, Ht, Hk⟩
  (try iunfold lwtAt)
  iframe Hid Ht Hk

/-- Two lists of items at the same pointers, each item's id read-only, are equal. -/
theorem ids_agree (xs ys : List (Loc × w64)) (h : xs.map Prod.fst = ys.map Prod.fst) :
    ([∗list] x ∈ xs, (lwF go!"id" x.1 ↦□ x.2 : IProp GF)) ∗
      ([∗list] x ∈ ys, (lwF go!"id" x.1 ↦□ x.2 : IProp GF)) ⊢ ⌜xs = ys⌝ := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => iintro -; ipureintro; rfl
    | cons y ys => simp at h
  | cons x xs ih =>
    cases ys with
    | nil => simp at h
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at h
      obtain ⟨h1, h2⟩ := h
      iintro ⟨H1, H2⟩
      icases BigSepL.bigSepL_cons.1 $$ H1 with ⟨Hx, H1⟩
      icases BigSepL.bigSepL_cons.1 $$ H2 with ⟨Hy, H2⟩
      rw [h1]
      icombine Hx Hy gives %Hid
      ihave %Hr := ih ys h2 $$ [$H1 $H2]
      ipureintro
      rw [Hr, show x = y from Prod.ext h1 Hid]

/-- Two shares of a queue at the same slice agree on its items. -/
theorem queueAt_agree (s : GoSlice) (xs ys : List (Loc × w64)) (q1 q2 : Qp) :
    queueAt (GF := GF) s xs q1 ∗ queueAt s ys q2 ⊢ ⌜xs = ys⌝ ∗ queueAt s xs q1 ∗ queueAt s ys q2 := by
  unfold queueAt
  iintro ⟨⟨Hs1, Hc1, Hl1⟩, ⟨Hs2, Hc2, Hl2⟩⟩
  icombine Hs1 Hs2 gives %Hf
  icases lwts_ids xs q1 $$ Hl1 with ⟨Hl1, Hi1⟩
  icases lwts_ids ys q2 $$ Hl2 with ⟨Hl2, Hi2⟩
  ihave %Hxy := ids_agree xs ys Hf $$ [$Hi1 $Hi2]
  iframe
  ipureintro; exact Hxy

/-- A share of a lease's recorded expiry (milestone 2d). -/
instance xexpFrag_fractional (γl : GName) (id : w64) (v : w64 × w64) :
    Fractional (fun q => xexpFrag (GF := GF) γl id q v) where
  fractional q1 q2 := by
    unfold xexpFrag
    refine ⟨?_, ?_⟩
    · iintro ⟨%γt, #Hp, Hx⟩
      icases ((ghostMapElem_fractional (GF := GF) id γt.xe v).fractional q1 q2).1 $$ Hx with ⟨Hx1, Hx2⟩
      isplitl [Hx1]
      · iexists γt; iframe Hp Hx1
      · iexists γt; iframe Hp Hx2
    · iintro ⟨⟨%γt, #Hp, Hx1⟩, ⟨%γt', #Hp', Hx2⟩⟩
      ihave %E := lessorPinT_agree γl γt γt' $$ [$Hp $Hp']
      subst E
      iexists γt
      iframe Hp
      iapply ((ghostMapElem_fractional (GF := GF) id γt.xe v).fractional q1 q2).2; iframe

/-- A lease's state under `le.mu`. -/
instance leaseMeta_fractional (γl : GName) (id : w64) (l : Loc) :
    Fractional (fun q => leaseMeta (GF := GF) γl id l q) where
  fractional q1 q2 := by
    unfold leaseMeta
    refine ⟨?_, ?_⟩
    · iintro ⟨#Hid, #Ht, #Hc, Hr, ⟨%e, %oa, He, #Ha, Hx⟩, #Hg⟩
      icases (pt_frac _ (W64 0) q1 q2).1 $$ Hr with ⟨Hr1, Hr2⟩
      icases (pt_frac_half _ e q1 q2).1 $$ He with ⟨He1, He2⟩
      icases ((xexpFrag_fractional γl id (xv e)).fractional q1 q2).1 $$ Hx with ⟨Hx1, Hx2⟩
      isplitl [Hr1 He1 Hx1]
      · iframe Hid Ht Hc Hg; isplitl [Hr1]; · iexact Hr1
        iexists e, oa; iframe He1 Ha Hx1
      · iframe Hid Ht Hc Hg; isplitl [Hr2]; · iexact Hr2
        iexists e, oa; iframe He2 Ha Hx2
    · iintro ⟨⟨#Hid, #Ht, #Hc, Hr1, ⟨%e1, %oa1, He1, #Ha1, Hx1⟩, #Hg⟩,
        ⟨-, -, -, Hr2, ⟨%e2, %oa2, He2, -, Hx2⟩, -⟩⟩
      icombine He1 He2 gives %He
      subst He
      iframe Hid Ht Hc Hg
      isplitl [Hr1 Hr2]
      · iapply (pt_frac _ (W64 0) q1 q2).2; iframe
      iexists e1, oa1; iframe Ha1
      isplitl [He1 He2]
      · iapply (pt_frac_half _ e1 q1 q2).2; iframe
      iapply ((xexpFrag_fractional γl id (xv e1)).fractional q1 q2).2; iframe

/-- `le.mu`'s share of the expiry notifier's cell. -/
instance notifShare_fractional (lp : Loc) (γl : GName) : Fractional (fun q => notifShare (GF := GF) lp γl q) where
  fractional q1 q2 := by
    unfold notifShare
    refine ⟨?_, ?_⟩
    · iintro ⟨%γr, #Hp, Hx, #Hi⟩
      icases (ghostVar_split _ () q1 q2) $$ Hx with ⟨Hx1, Hx2⟩
      isplitl [Hx1]
      · iexists γr; iframe Hp Hx1 Hi
      · iexists γr; iframe Hp Hx2 Hi
    · iintro ⟨⟨%γr, #Hp, Hx1, #Hi⟩, ⟨%γr', #Hp', Hx2, -⟩⟩
      ihave %Hγ := lessorPinR_agree γl γr γr' $$ [$Hp $Hp']
      subst Hγ
      iexists γr
      iframe Hp Hi
      iapply ((ghostVar_fractional (GF := GF) _ ()).fractional q1 q2).2
      iframe

/-- `le.mu`'s share of `demotec`'s variable. -/
instance demoteTie_fractional (γl : GName) (dc : GoChan) : Fractional (fun q => demoteTie (GF := GF) γl q dc) where
  fractional q1 q2 := by
    unfold demoteTie
    refine ⟨?_, ?_⟩
    · iintro ⟨%γr, #Hp, Hx, #Hi⟩
      icases ((ghostVar_half_fractional (GF := GF) _ dc).fractional q1 q2).1 $$ Hx with ⟨Hx1, Hx2⟩
      isplitl [Hx1]
      · iexists γr; iframe Hp Hx1 Hi
      · iexists γr; iframe Hp Hx2 Hi
    · iintro ⟨⟨%γr, #Hp, Hx1, #Hi⟩, ⟨%γr', #Hp', Hx2, -⟩⟩
      ihave %Hγ := lessorPinR_agree γl γr γr' $$ [$Hp $Hp']
      subst Hγ
      iexists γr
      iframe Hp Hi
      iapply ((ghostVar_half_fractional (GF := GF) _ dc).fractional q1 q2).2
      iframe

/-- `le.mu`'s share of an expiry history (milestone 2e): the shares agree on the history. -/
instance xhistMu_fractional (γx : GName) (φ : List XEntry → Prop) (id : w64) (γh : GName) :
    Fractional (fun q => xhistMu (GF := GF) γx φ id γh q) where
  fractional q1 q2 := by
    unfold xhistMu
    have hf := fun (h : List XEntry) =>
      (monoListAuthOwn_fractional (GF := GF) γh h).fractional q1.half q2.half
    refine ⟨?_, ?_⟩
    · iintro ⟨#He, %h, Ha, %Hφ⟩
      rw [Qp_half_add]
      icases (hf h).1 $$ Ha with ⟨Ha1, Ha2⟩
      isplitl [Ha1]
      · iframe He; iexists h; iframe Ha1; ipureintro; exact Hφ
      · iframe He; iexists h; iframe Ha2; ipureintro; exact Hφ
    · iintro ⟨⟨#He, %h, Ha1, %Hφ⟩, ⟨-, %h', Ha2, -⟩⟩
      icases monoListAuthOwn_agree_k γh q1.half q2.half h h' $$ [$Ha1 $Ha2] with ⟨%E, Ha1, Ha2⟩
      subst E
      iframe He
      iexists h
      rw [Qp_half_add]
      isplitl [Ha1 Ha2]
      · iapply (hf h).2; iframe
      ipureintro; exact Hφ

/-- (#90 r23) `le.mu`'s share of the epochs' primacy elements splits (the elements agree). -/
instance epochEeMu_fractional (γt : LessorTimeNames) (b : Nat) :
    Fractional (fun q => epochEeMu (GF := GF) γt q b) where
  fractional q1 q2 := by
    unfold epochEeMu
    have hs := fun (Ee : GMap Nat Unit) =>
      (ghostMapAuth_fractional (GF := GF) γt.ee Ee).fractional q1.half q2.half
    refine ⟨?_, ?_⟩
    · iintro ⟨%Ee, Ha, %HEe⟩
      rw [Qp_half_add]
      icases (hs Ee).1 $$ Ha with ⟨Ha1, Ha2⟩
      isplitl [Ha1]
      · iexists Ee; iframe Ha1; ipureintro; exact HEe
      · iexists Ee; iframe Ha2; ipureintro; exact HEe
    · iintro ⟨⟨%Ee, Ha1, %HEe⟩, ⟨%Ee', Ha2, -⟩⟩
      icases ghostMapAuth_agree_k γt.ee q1.half q2.half Ee Ee' $$ [$Ha1 $Ha2] with ⟨%E, Ha1, Ha2⟩
      subst E
      iexists Ee
      rw [Qp_half_add]
      isplitl [Ha1 Ha2]
      · iapply (hs Ee).2; iframe
      ipureintro; exact HEe

/-- (#90 r11) `le.mu`'s share of the epochs' starts splits (the starts agree); (#90 r23) with the primacy
elements'. -/
instance epochEsMu_fractional (γt : LessorTimeNames) (b : Nat) :
    Fractional (fun q => epochEsMu (GF := GF) γt q b) where
  fractional q1 q2 := by
    unfold epochEsMu
    have hs := fun (Es : GMap Nat (Rat × Int × Int)) =>
      (ghostMapAuth_fractional (GF := GF) γt.es Es).fractional q1.half q2.half
    have he := (epochEeMu_fractional (GF := GF) γt b).fractional q1 q2
    refine ⟨?_, ?_⟩
    · iintro ⟨%Es, Ha, %HEs, He⟩
      rw [Qp_half_add]
      icases (hs Es).1 $$ Ha with ⟨Ha1, Ha2⟩
      icases he.1 $$ He with ⟨He1, He2⟩
      isplitl [Ha1 He1]
      · iexists Es; iframe Ha1 He1; ipureintro; exact HEs
      · iexists Es; iframe Ha2 He2; ipureintro; exact HEs
    · iintro ⟨⟨%Es, Ha1, %HEs, He1⟩, ⟨%Es', Ha2, -, He2⟩⟩
      icases ghostMapAuth_agree_k γt.es q1.half q2.half Es Es' $$ [$Ha1 $Ha2] with ⟨%E, Ha1, Ha2⟩
      subst E
      iexists Es
      rw [Qp_half_add]
      isplitl [Ha1 Ha2]
      · iapply (hs Es).2; iframe
      isplitr
      · ipureintro; exact HEs
      iapply he.2; iframe

/-- `le.mu`'s share of the time ghost (lease timing stage B): the epoch's share and (milestone 2d) the expiry map's
authority, at agreeing values; (milestone 2e) the histories' names' authority and the histories, likewise. -/
instance lessorTimeMu_fractional (γl : GName) (M : GMap w64 Loc) (dc : GoChan) :
    Fractional (fun q => lessorTimeMu (GF := GF) γl M dc q) where
  fractional q1 q2 := by
    unfold lessorTimeMu
    have hf := fun (γ : GName) (n : Nat) =>
      (monoNatAuthOwn_fractional (GF := GF) γ n).fractional q1.half q2.half
    have hx := fun (γ : GName) (X : GMap w64 (w64 × w64)) =>
      (ghostMapAuth_fractional (GF := GF) γ X).fractional q1 q2
    have hh := fun (γ : GName) (H : GMap w64 GName) =>
      (ghostMapAuth_fractional (GF := GF) γ H).fractional q1.half q2.half
    have hm := fun (γx : GName) (H : GMap w64 GName) (φ : w64 → List XEntry → Prop) =>
      (fractional_bigSepM (PROP := IProp GF) (m := H)
      (Ψ := fun id γh q => xhistMu (GF := GF) γx (φ id) id γh q)).fractional q1 q2
    have he := fun (γt : LessorTimeNames) (b : Nat) => (epochEsMu_fractional (GF := GF) γt b).fractional q1 q2
    refine ⟨?_, ?_⟩
    · iintro ⟨%γt, %ε, %X, %H, #Hp, Ha, HX, %HXM, Hxh, Hhs, Hes⟩
      rw [Qp_half_add]
      icases (hf γt.ep ε).1 $$ Ha with ⟨Ha1, Ha2⟩
      icases (hx γt.xe X).1 $$ HX with ⟨HX1, HX2⟩
      icases (hh γt.xh H).1 $$ Hxh with ⟨Hxh1, Hxh2⟩
      icases (hm γt.xh H (fun _ => epochBelow (ε + 1))).1 $$ Hhs with ⟨Hhs1, Hhs2⟩
      icases (he γt (ε + 1)).1 $$ Hes with ⟨Hes1, Hes2⟩
      isplitl [Ha1 HX1 Hxh1 Hhs1 Hes1]
      · iexists γt, ε, X, H; iframe Hp Ha1 HX1 Hxh1 Hhs1 Hes1; ipureintro; exact HXM
      · iexists γt, ε, X, H; iframe Hp Ha2 HX2 Hxh2 Hhs2 Hes2; ipureintro; exact HXM
    · iintro ⟨⟨%γt, %ε, %X, %H, #Hp, Ha1, HX1, %HXM, Hxh1, Hhs1, Hes1⟩,
        ⟨%γt', %ε', %X', %H', #Hp', Ha2, HX2, -, Hxh2, Hhs2, Hes2⟩⟩
      ihave %E := lessorPinT_agree γl γt γt' $$ [$Hp $Hp']
      subst E
      ihave %E2 := monoNatAuthOwn_agree γt.ep q1.half q2.half ε ε' $$ Ha1 Ha2
      obtain ⟨-, rfl⟩ := E2
      icases ghostMapAuth_agree_k γt.xe q1 q2 X X' $$ [$HX1 $HX2] with ⟨%E3, HX1, HX2⟩
      subst E3
      icases ghostMapAuth_agree_k γt.xh q1.half q2.half H H' $$ [$Hxh1 $Hxh2] with ⟨%E4, Hxh1, Hxh2⟩
      subst E4
      iexists γt, ε, X, H
      iframe Hp
      isplitl [Ha1 Ha2]
      · rw [Qp_half_add]
        iapply (hf γt.ep ε).2; iframe
      isplitl [HX1 HX2]
      · iapply (hx γt.xe X).2; iframe
      isplitr
      · ipureintro; exact HXM
      isplitl [Hxh1 Hxh2]
      · rw [Qp_half_add]
        iapply (hh γt.xh H).2; iframe
      isplitl [Hhs1 Hhs2]
      · iapply (hm γt.xh H (fun _ => epochBelow (ε + 1))).2; iframe
      iapply (he γt (ε + 1)).2; iframe

theorem xhistMu_mono (γx : GName) (φ ψ : List XEntry → Prop) (id : w64) (γh : GName) (q : Qp)
    (h : ∀ l, φ l → ψ l) : xhistMu (GF := GF) γx φ id γh q ⊢ xhistMu γx ψ id γh q := by
  unfold xhistMu
  iintro ⟨#He, %l, Ha, %Hφ⟩
  iframe He; iexists l; iframe Ha; ipureintro; exact h l Hφ

theorem xhists_mono (γx : GName) (H : GMap w64 GName) (Φ Ψ : w64 → List XEntry → Prop) (q : Qp)
    (h : ∀ id l, Φ id l → Ψ id l) :
    ([∗map] id ↦ γh ∈ H, xhistMu (GF := GF) γx (Φ id) id γh q) ⊢
      [∗map] id ↦ γh ∈ H, xhistMu γx (Ψ id) id γh q :=
  BigSepM.bigSepM_mono_of_forall (fun {k x} => xhistMu_mono γx (Φ k) (Ψ k) k x q (h k))

instance epochEsMuW_fractional (γt : LessorTimeNames) (ε : Nat) (P R : Prop) :
    Fractional (fun q => epochEsMuW (GF := GF) γt q ε P R) where
  fractional q1 q2 := by
    unfold epochEsMuW
    have hs := fun (Es : GMap Nat (Rat × Int × Int)) =>
      (ghostMapAuth_fractional (GF := GF) γt.es Es).fractional q1.half q2.half
    have he := (epochEeMu_fractional (GF := GF) γt (ε + 1)).fractional q1 q2
    refine ⟨?_, ?_⟩
    · iintro ⟨%Es, Ha, %HEs, %HP, He, #Hst⟩
      rw [Qp_half_add]
      icases (hs Es).1 $$ Ha with ⟨Ha1, Ha2⟩
      icases he.1 $$ He with ⟨He1, He2⟩
      isplitl [Ha1 He1]
      · iexists Es; iframe Ha1 He1 Hst; ipureintro; exact ⟨HEs, HP⟩
      · iexists Es; iframe Ha2 He2 Hst; ipureintro; exact ⟨HEs, HP⟩
    · iintro ⟨⟨%Es, Ha1, %HEs, %HP, He1, #Hst⟩, ⟨%Es', Ha2, -, -, He2, -⟩⟩
      icases ghostMapAuth_agree_k γt.es q1.half q2.half Es Es' $$ [$Ha1 $Ha2] with ⟨%E, Ha1, Ha2⟩
      subst E
      iexists Es
      rw [Qp_half_add]
      isplitl [Ha1 Ha2]
      · iapply (hs Es).2; iframe
      isplitr
      · ipureintro; exact HEs
      isplitr
      · ipureintro; exact HP
      isplitl [He1 He2]
      · iapply he.2; iframe
      iexact Hst

/-! ### `lessorTimeMuT` is fractional (the swap into `lessorMu`, whose `lessorExtra` splits under the read lock) -/

/-- Two TTL maps of the same live leases agree on them (their `l.ttl`s, `↦□`). -/
theorem xTtlTie_agree (T1 T2 : GMap w64 Int) (M : GMap w64 Loc) :
    xTtlTie (GF := GF) M T1 ∗ xTtlTie M T2 ⊢
      ⌜∀ id : w64, (M.lookup id).isSome → T1.lookup id = T2.lookup id⌝ := by
  induction M using GMap.map_ind with
  | h0 =>
    iintro -
    ipureintro; intro id h; simp at h
  | hins k v m hk ih =>
    unfold xTtlTie at ih ⊢
    iintro ⟨H1, H2⟩
    icases (BigSepM.bigSepM_insert (Φ := fun i l => xTtlAt (GF := GF) T1 i l) hk).1 $$ H1 with ⟨Ha1, H1⟩
    icases (BigSepM.bigSepM_insert (Φ := fun i l => xTtlAt (GF := GF) T2 i l) hk).1 $$ H2 with ⟨Ha2, H2⟩
    iunfold xTtlAt at Ha1 Ha2
    icases Ha1 with ⟨%t1, #Ht1, %HT1⟩
    icases Ha2 with ⟨%t2, #Ht2, %HT2⟩
    icombine Ht1 Ht2 gives %E
    subst E
    ihave %Hr := ih $$ [$H1 $H2]
    ipureintro
    intro id hid
    by_cases hki : k = id
    · subst hki; rw [HT1, HT2]
    · rw [GMap.lookup_insert_ne _ _ hki] at hid; exact Hr id hid

/-- The primacy tie splits: the epoch's primacy element (`q`), or its persisted form. -/
instance primTie_fractional (γt : LessorTimeNames) (ε : Nat) (dc : GoChan) :
    Fractional (fun q => primTie (GF := GF) γt ε dc q) where
  fractional q1 q2 := by
    unfold primTie
    by_cases hdc : dc = chan.nil
    · simp only [if_pos hdc]
      refine ⟨?_, ?_⟩
      · iintro #H
        isplitl []
        · iexact H
        · iexact H
      · iintro ⟨#H, -⟩
        iexact H
    · simp only [if_neg hdc]
      exact (ghostMapElem_fractional (GF := GF) ε γt.ee ()).fractional q1 q2

/-- **`le.mu`'s time share with the ties splits** (what `lessorExtra`'s splitting under the read lock needs once
`lessorTimeMuT` replaces `lessorTimeMu` in it): as `lessorTimeMu`'s, the epoch, the expiry map's and the histories'
authorities at agreeing values, the primacy element and the freeze's half; `startNano`'s value agrees (`↦□`); the
TTL maps agree on the live leases (`xTtlTie_agree`), the only ones whose tie reads them (a lease not live has no
record). -/
instance lessorTimeMuX_fractional (γl : GName) (M : GMap w64 Loc) (dc : GoChan) (Z : w64 → Prop) :
    Fractional (fun q => lessorTimeMuX (GF := GF) γl M dc q Z) where
  fractional q1 q2 := by
    unfold lessorTimeMuX
    have hf := fun (γ : GName) (n : Nat) =>
      (monoNatAuthOwn_fractional (GF := GF) γ n).fractional q1.half q2.half
    have hx := fun (γ : GName) (X : GMap w64 (w64 × w64)) =>
      (ghostMapAuth_fractional (GF := GF) γ X).fractional q1 q2
    have hh := fun (γ : GName) (H : GMap w64 GName) =>
      (ghostMapAuth_fractional (GF := GF) γ H).fractional q1.half q2.half
    have hm := fun (γx : GName) (H : GMap w64 GName) (Φ : w64 → List XEntry → Prop) =>
      (fractional_bigSepM (PROP := IProp GF) (m := H)
        (Ψ := fun id γh q => xhistMu (GF := GF) γx (Φ id) id γh q)).fractional q1 q2
    have hp := fun (γt : LessorTimeNames) (ε : Nat) =>
      (primTie_fractional (GF := GF) γt ε dc).fractional q1 q2
    have hz := fun (γ : GName) =>
      (dghostVar_fractional (GF := GF) γ (none : Option w64)).fractional q1.half q2.half
    have he := fun (γt : LessorTimeNames) (ε : Nat) (P R : Prop) =>
      (epochEsMuW_fractional (GF := GF) γt ε P R).fractional q1 q2
    refine ⟨?_, ?_⟩
    · iintro ⟨%γt, %ε, %X, %H, %s, %T, #Hp, Ha, HX, %HXM, Hxh, Hhs, %HXH, %HPF, #HT, #Hs, Hpt, Hfz, Hes⟩
      rw [Qp_half_add]
      icases (hf γt.ep ε).1 $$ Ha with ⟨Ha1, Ha2⟩
      icases (hx γt.xe X).1 $$ HX with ⟨HX1, HX2⟩
      icases (hh γt.xh H).1 $$ Hxh with ⟨Hxh1, Hxh2⟩
      icases (hm γt.xh H (fun i => xTieAt (sint.Z s) ε (dc ≠ chan.nil) ((T.lookup i).getD 0) (X.lookup i))).1
        $$ Hhs with ⟨Hhs1, Hhs2⟩
      icases (hp γt ε).1 $$ Hpt with ⟨Hpt1, Hpt2⟩
      icases (hz γt.fz).1 $$ Hfz with ⟨Hfz1, Hfz2⟩
      icases (he γt ε (xWallOk X) (xS3 ∧ ¬ leasesNoExpiry ∧ dc ≠ chan.nil)).1 $$ Hes with ⟨Hes1, Hes2⟩
      isplitl [Ha1 HX1 Hxh1 Hhs1 Hpt1 Hfz1 Hes1]
      · iexists γt, ε, X, H, s, T
        iframe Hp Ha1 HX1 Hxh1 Hhs1 HT Hs Hpt1 Hfz1 Hes1
        ipureintro; exact ⟨HXM, HXH, HPF⟩
      · iexists γt, ε, X, H, s, T
        iframe Hp Ha2 HX2 Hxh2 Hhs2 HT Hs Hpt2 Hfz2 Hes2
        ipureintro; exact ⟨HXM, HXH, HPF⟩
    · iintro ⟨⟨%γt, %ε, %X, %H, %s, %T, #Hp, Ha1, HX1, %HXM, Hxh1, Hhs1, %HXH, %HPF, #HT, #Hs, Hpt1, Hfz1, Hes1⟩,
        ⟨%γt', %ε', %X', %H', %s', %T', #Hp', Ha2, HX2, -, Hxh2, Hhs2, -, -, #HT', #Hs', Hpt2, Hfz2, Hes2⟩⟩
      ihave %E := lessorPinT_agree γl γt γt' $$ [$Hp $Hp']
      subst E
      ihave %E2 := monoNatAuthOwn_agree γt.ep q1.half q2.half ε ε' $$ Ha1 Ha2
      obtain ⟨-, rfl⟩ := E2
      icases ghostMapAuth_agree_k γt.xe q1 q2 X X' $$ [$HX1 $HX2] with ⟨%E3, HX1, HX2⟩
      subst E3
      icases ghostMapAuth_agree_k γt.xh q1.half q2.half H H' $$ [$Hxh1 $Hxh2] with ⟨%E4, Hxh1, Hxh2⟩
      subst E4
      icombine Hs Hs' gives %E5
      subst E5
      ihave %HTT := xTtlTie_agree T T' M $$ [$HT $HT']
      ihave Hhs2 := xhists_mono (GF := GF) γt.xh H
        (fun k => xTieAt (sint.Z s) ε (dc ≠ chan.nil) ((T'.lookup k).getD 0) (X.lookup k))
        (fun k => xTieAt (sint.Z s) ε (dc ≠ chan.nil) ((T.lookup k).getD 0) (X.lookup k)) q2 ?_ $$ Hhs2
      · intro k l hk
        refine ⟨fun v hv => ?_, hk.2⟩
        have hMk : (M.lookup k).isSome := by rw [← HXM k, hv]; rfl
        rw [HTT k hMk]; exact hk.1 v hv
      iexists γt, ε, X, H, s, T
      iframe Hp HT Hs
      isplitl [Ha1 Ha2]
      · rw [Qp_half_add]
        iapply (hf γt.ep ε).2; iframe
      isplitl [HX1 HX2]
      · iapply (hx γt.xe X).2; iframe
      isplitr
      · ipureintro; exact HXM
      isplitl [Hxh1 Hxh2]
      · rw [Qp_half_add]
        iapply (hh γt.xh H).2; iframe
      isplitl [Hhs1 Hhs2]
      · iapply (hm γt.xh H
          (fun i => xTieAt (sint.Z s) ε (dc ≠ chan.nil) ((T.lookup i).getD 0) (X.lookup i))).2
        iframe
      isplitr
      · ipureintro; exact HXH
      isplitr
      · ipureintro; exact HPF
      isplitl [Hpt1 Hpt2]
      · iapply (hp γt ε).2; iframe
      isplitl [Hfz1 Hfz2]
      · rw [Qp_half_add]
        iapply (hz γt.fz).2; iframe
      iapply (he γt ε (xWallOk X) (xS3 ∧ ¬ leasesNoExpiry ∧ dc ≠ chan.nil)).2; iframe

instance lessorTimeMuT_fractional (γl : GName) (M : GMap w64 Loc) (dc : GoChan) :
    Fractional (fun q => lessorTimeMuT (GF := GF) γl M dc q) :=
  lessorTimeMuX_fractional γl M dc (fun _ => False)

/-- The lessor's apply-side fields. -/
instance lessorExtra_fractional (lp : Loc) (γl : GName) (M : GMap w64 Loc) :
    Fractional (fun q => lessorExtra (GF := GF) lp γl M q) where
  fractional q1 q2 := by
    unfold lessorExtra
    have hm := (fractional_bigSepM (PROP := IProp GF) (m := M)
      (Ψ := fun id l q => leaseMeta (GF := GF) γl id l q)).fractional q1 q2
    refine ⟨?_, ?_⟩
    · iintro ⟨%dc, %np, %h, %hx, %b, Hdc, Hnp, Hns, Hh, Hq, Hcp, Hm, Hb, Hdt, ⟨#Hs, #Hmtt⟩, Htm⟩
      icases (pt_frac _ dc q1 q2).1 $$ Hdc with ⟨Hdc1, Hdc2⟩
      icases (pt_frac_half _ np q1 q2).1 $$ Hnp with ⟨Hnp1, Hnp2⟩
      icases ((notifShare_fractional lp γl).fractional q1 q2).1 $$ Hns with ⟨Hns1, Hns2⟩
      icases (pt_frac _ h q1 q2).1 $$ Hh with ⟨Hh1, Hh2⟩
      icases ((queueAt_fractional h hx).fractional q1 q2).1 $$ Hq with ⟨Hq1, Hq2⟩
      icases (pt_frac _ func.nil q1 q2).1 $$ Hcp with ⟨Hcp1, Hcp2⟩
      icases hm.1 $$ Hm with ⟨Hm1, Hm2⟩
      icases (pt_frac_half _ b q1 q2).1 $$ Hb with ⟨Hb1, Hb2⟩
      icases ((demoteTie_fractional γl dc).fractional q1 q2).1 $$ Hdt with ⟨Hdt1, Hdt2⟩
      icases ((lessorTimeMuT_fractional γl M dc).fractional q1 q2).1 $$ Htm with ⟨Htm1, Htm2⟩
      isplitl [Hdc1 Hnp1 Hns1 Hh1 Hq1 Hcp1 Hm1 Hb1 Hdt1 Htm1]
      · iexists dc, np, h, hx, b; iframe; iframe #
      · iexists dc, np, h, hx, b; iframe; iframe #
    · iintro ⟨⟨%dc, %np, %h, %hx, %b, Hdc, Hnp, Hns, Hh, Hq, Hcp, Hm, Hb, Hdt, ⟨#Hs, #Hmtt⟩, Htm⟩,
        ⟨%dc', %np', %h', %hx', %b', Hdc', Hnp', Hns', Hh', Hq', Hcp', Hm', Hb', Hdt', -, Htm'⟩⟩
      icombine Hdc Hdc' gives %E1
      icombine Hnp Hnp' gives %E2
      icombine Hh Hh' gives %E3
      icombine Hb Hb' gives %E4
      subst E1 E2 E3 E4
      icases queueAt_agree h hx hx' q1 q2 $$ [$Hq $Hq'] with ⟨%E5, Hq, Hq'⟩
      subst E5
      iexists dc, np, h, hx, b
      iframe Hs Hmtt
      isplitl [Hdc Hdc']
      · iapply (pt_frac _ dc q1 q2).2; iframe
      isplitl [Hnp Hnp']
      · iapply (pt_frac_half _ np q1 q2).2; iframe
      isplitl [Hns Hns']
      · iapply ((notifShare_fractional lp γl).fractional q1 q2).2; iframe
      isplitl [Hh Hh']
      · iapply (pt_frac _ h q1 q2).2; iframe
      isplitl [Hq Hq']
      · iapply ((queueAt_fractional h hx).fractional q1 q2).2; iframe
      isplitl [Hcp Hcp']
      · iapply (pt_frac _ func.nil q1 q2).2; iframe
      isplitl [Hm Hm']
      · iapply hm.2; iframe
      isplitl [Hb Hb']
      · iapply (pt_frac_half _ b q1 q2).2; iframe
      isplitl [Hdt Hdt']
      · iapply ((demoteTie_fractional γl dc).fractional q1 q2).2; iframe
      iapply ((lessorTimeMuT_fractional γl M dc).fractional q1 q2).2; iframe

/-- The lessor's ghost map's contents name its names. -/
theorem lessorGhost_inj (lp lp' : Loc) (a b a' b' : GName) (r r' : LessorRdNames) (L L' : List w64)
    (h : lessorGhost lp a b r L = lessorGhost lp' a' b' r' L') : lp = lp' ∧ a = a' ∧ b = b' ∧ r = r' := by
  have h1 := congrArg (fun m => GMap.lookup m false) h
  unfold lessorGhost at h1
  simp [GMap.lookup_insert_eq_iff] at h1
  obtain ⟨h1, h2, h3, h4⟩ := h1
  exact ⟨h1, h2, h3, h4⟩

/-- The lessor's share of its ghost maps' authority. -/
instance lessorAuth_fractional (γl : GName) (lp : Loc) (L : List w64) (M : GMap w64 Loc) :
    Fractional (fun q => lessorAuth (GF := GF) γl q lp L M) where
  fractional q1 q2 := by
    unfold lessorAuth
    refine ⟨?_, ?_⟩
    · iintro ⟨%a, %b, %r, Ha, Hc, #Hg⟩
      icases ((ghostMapAuth_fractional (GF := GF) γl _).fractional q1 q2).1 $$ Ha with ⟨Ha1, Ha2⟩
      icases ((ghostMapAuth_fractional (GF := GF) b M).fractional q1 q2).1 $$ Hc with ⟨Hc1, Hc2⟩
      isplitl [Ha1 Hc1]
      · iexists a, b, r; iframe; iframe #
      · iexists a, b, r; iframe; iframe #
    · iintro ⟨⟨%a, %b, %r, Ha, Hc, #Hg⟩, ⟨%a', %b', %r', Ha', Hc', -⟩⟩
      ihave %E := ghostMapAuth_agree _ _ _ _ _ $$ Ha Ha'
      obtain ⟨-, E1, E2, E3⟩ := lessorGhost_inj _ _ _ _ _ _ _ _ _ _ E
      subst E1 E2 E3
      iexists a, b, r
      iframe Hg
      isplitl [Ha Ha']
      · iapply ((ghostMapAuth_fractional (GF := GF) γl _).fractional q1 q2).2; iframe
      iapply ((ghostMapAuth_fractional (GF := GF) b M).fractional q1 q2).2; iframe

/-- (LT) **The lock's anchors' share is fractional** at a fixed history (what `lessorMu`'s split needs). -/
instance lessorLtMu_fractional (γl : GName) (hs : List LSnap) :
    Fractional (fun q => lessorLtMu (GF := GF) γl q hs) where
  fractional q1 q2 := by
    unfold lessorLtMu
    have hh : ∀ (γ : GName) (ans : List LtAnc), (monoListAuthOwn γ (q1 + q2).half ans : IProp GF) ⊣⊢
        monoListAuthOwn γ q1.half ans ∗ monoListAuthOwn γ q2.half ans := fun γ ans => by
      rw [Qp_half_add]
      exact (monoListAuthOwn_fractional (GF := GF) γ ans).fractional _ _
    refine ⟨?_, ?_⟩
    · iintro ⟨%γt, %ans, #Hp, Ha, %Hok, #Hc⟩
      icases (hh γt.an ans).1 $$ Ha with ⟨Ha1, Ha2⟩
      isplitl [Ha1]
      · iexists γt, ans; iframe Hp Ha1 Hc; ipureintro; exact Hok
      · iexists γt, ans; iframe Hp Ha2 Hc; ipureintro; exact Hok
    · iintro ⟨⟨%γt, %ans, #Hp, Ha, %Hok, #Hc⟩, ⟨%γt', %ans', #Hp', Ha', -, -⟩⟩
      ihave %E := lessorPinT_agree γl γt γt' $$ [$Hp $Hp']
      subst E
      icases monoListAuthOwn_agree_k γt.an _ _ ans ans' $$ [$Ha $Ha'] with ⟨%E2, Ha, Ha'⟩
      subst E2
      iexists γt, ans
      iframe Hp Hc
      isplitl [Ha Ha']
      · iapply (hh γt.an ans).2; iframe
      ipureintro; exact Hok

/-- **`le.mu`'s resource is fractional**: what `init_RWMutex` takes. -/
instance lessorMu_fractional (lp : Loc) (γl : GName) : Fractional (lessorMu (GF := GF) lp γl) where
  fractional q1 q2 := by
    unfold lessorMu
    have hfr : ∀ L : List w64, leaseFrag (GF := GF) γl (q1 + q2).half L ⊣⊢
        leaseFrag γl q1.half L ∗ leaseFrag γl q2.half L := fun L => by
      unfold leaseFrag; rw [Qp_half_add]
      exact (ghostMapElem_fractional (GF := GF) true γl (Sum.inr L : LessorGV)).fractional q1.half q2.half
    have hhl : ∀ (γ : GName) (hs : List LSnap), (monoListAuthOwn γ (q1 + q2).half.half hs : IProp GF) ⊣⊢
        monoListAuthOwn γ q1.half.half hs ∗ monoListAuthOwn γ q2.half.half hs := fun γ hs => by
      rw [Qp_half_add, Qp_half_add]
      exact (monoListAuthOwn_fractional (GF := GF) γ hs).fractional _ _
    refine ⟨?_, ?_⟩
    · iintro ⟨%lm, %im, %M, %I, %rd, %L, Hlm, HM, Him, HI, Hrd, Ha, Hg, %HL, #Hsz, #Hls, Hx,
        ⟨%γr, %hs, #Hp, Hh, %Hhs, HLt⟩⟩
      icases (pt_frac _ lm q1 q2).1 $$ Hlm with ⟨Hlm1, Hlm2⟩
      icases (map_frac lm M q1 q2).1 $$ HM with ⟨HM1, HM2⟩
      icases (pt_frac_half _ im q1 q2).1 $$ Him with ⟨Him1, Him2⟩
      icases (map_frac_half im I q1 q2).1 $$ HI with ⟨HI1, HI2⟩
      icases (pt_frac_half _ rd q1 q2).1 $$ Hrd with ⟨Hrd1, Hrd2⟩
      icases ((lessorAuth_fractional γl lp L M).fractional q1 q2).1 $$ Ha with ⟨Ha1, Ha2⟩
      icases (hfr L).1 $$ Hg with ⟨Hg1, Hg2⟩
      icases ((lessorExtra_fractional lp γl M).fractional q1 q2).1 $$ Hx with ⟨Hx1, Hx2⟩
      icases (hhl γr.1 hs).1 $$ Hh with ⟨Hh1, Hh2⟩
      icases ((lessorLtMu_fractional γl hs).fractional q1 q2).1 $$ HLt with ⟨HLt1, HLt2⟩
      isplitl [Hlm1 HM1 Him1 HI1 Hrd1 Ha1 Hg1 Hx1 Hh1 HLt1]
      · iexists lm, im, M, I, rd, L; iframe; iframe #
        all_goals first
          | (isplitr; · ipureintro; exact HL)
          | skip
        all_goals first
          | (iexists γr, hs; iframe; iframe #; ipureintro; exact Hhs)
          | (ipureintro; exact Hhs)
          | (ipureintro; exact HL)
      · iexists lm, im, M, I, rd, L; iframe; iframe #
        all_goals first
          | (isplitr; · ipureintro; exact HL)
          | skip
        all_goals first
          | (iexists γr, hs; iframe; iframe #; ipureintro; exact Hhs)
          | (ipureintro; exact Hhs)
          | (ipureintro; exact HL)
    · iintro ⟨⟨%lm, %im, %M, %I, %rd, %L, Hlm, HM, Him, HI, Hrd, Ha, Hg, %HL, #Hsz, #Hls, Hx,
          ⟨%γr, %hs, #Hp, Hh, %Hhs, HLt⟩⟩,
        ⟨%lm', %im', %M', %I', %rd', %L', Hlm', HM', Him', HI', Hrd', Ha', Hg', -, -, -, Hx',
          ⟨%γr', %hs', #Hp', Hh', -, HLt'⟩⟩⟩
      icombine Hlm Hlm' gives %E1
      subst E1
      icases ownMap_agree_k lm _ _ M M' $$ [$HM $HM'] with ⟨%E2, HM, HM'⟩
      subst E2
      icombine Him Him' gives %E3
      subst E3
      icases ownMap_agree_k im _ _ I I' $$ [$HI $HI'] with ⟨%E4, HI, HI'⟩
      subst E4
      icombine Hrd Hrd' gives %E5
      subst E5
      iunfold leaseFrag at Hg Hg'
      icombine Hg Hg' gives %E6
      obtain ⟨-, E6⟩ := E6
      cases E6
      ihave %E7 := lessorPinR_agree γl γr γr' $$ [$Hp $Hp']
      subst E7
      icases monoListAuthOwn_agree_k γr.1 _ _ hs hs' $$ [$Hh $Hh'] with ⟨%E8, Hh, Hh'⟩
      subst E8
      iexists lm, im, M, I, rd, L
      isplitl [Hlm Hlm']
      · iapply (pt_frac _ lm q1 q2).2; iframe
      isplitl [HM HM']
      · iapply (map_frac lm M q1 q2).2; iframe
      isplitl [Him Him']
      · iapply (pt_frac_half _ im q1 q2).2; iframe
      isplitl [HI HI']
      · iapply (map_frac_half im I q1 q2).2; iframe
      isplitl [Hrd Hrd']
      · iapply (pt_frac_half _ rd q1 q2).2; iframe
      isplitl [Ha Ha']
      · iapply ((lessorAuth_fractional γl lp L M).fractional q1 q2).2; iframe
      isplitl [Hg Hg']
      · iapply (hfr L).2; iunfold leaseFrag; iframe
      iframe Hsz Hls
      isplitr
      · ipureintro; exact HL
      isplitl [Hx Hx']
      · iapply ((lessorExtra_fractional lp γl M).fractional q1 q2).2; iframe
      iexists γr, hs
      iframe Hp
      isplitl [Hh Hh']
      · iapply (hhl γr.1 hs).2; iframe
      isplitr
      · ipureintro; exact Hhs
      iapply ((lessorLtMu_fractional γl hs).fractional q1 q2).2; iframe

end frac

end lease
end EtcdGrove
end Perennial
