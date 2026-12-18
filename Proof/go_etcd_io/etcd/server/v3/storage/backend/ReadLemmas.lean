/-
Lemmas on the read side's predicates (`InvBackend.lean`): the slices a read returns
(`rdSlices`, `kvsOutRd`), and the clients' lemmas on a held read transaction (`rtHeldN_view`,
`rtHeldN_read`, `crtSnap_read`) and on a single-key range (`rtRange_single`). Lean-first (no Rocq
counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBackend
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.RangeLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.backend.BksLemmas
public import Perennial.Golang.Theory.Map
public import Perennial.Ghost.GhostVar
public import Perennial.Ghost.GhostMap
public import Perennial.IrisLib.BI
import all Proof.go_etcd_io.etcd.server.v3.storage.backend.InvBackend

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace backend

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.backend

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]

/-! ## The read side's states -/

theorem keyLe_refl (k : w64 × Nat) : keyLe k k := Or.inr ⟨rfl, Nat.le_refl _⟩

theorem keyLe_next_ver {k : w64 × Nat} {v : w64} {i : Nat} (h : keyLe k (v, i))
    (hv : uint.Z v + 1 < 2 ^ 64) : keyLe k (v + W64 1, 0) := by
  left
  show uint.Z k.1 < uint.Z (v + W64 1)
  have : uint.Z (v + W64 1) = uint.Z v + 1 := by word
  rcases h with h | ⟨h1, _⟩
  · simp only at h; omega
  · simp only at h1; rw [h1]; omega

theorem keyLe_next_idx {k : w64 × Nat} {v : w64} {i : Nat} (h : keyLe k (v, i)) :
    keyLe k (v, i + 1) := by
  rcases h with h | ⟨h1, h2⟩
  · left; exact h
  · right; exact ⟨h1, by simp only at h2 ⊢; omega⟩

theorem fresh_next_ver {V : Type} (M : GMap (w64 × Nat) V) (v : w64) (i : Nat)
    (hall : ∀ k x, M.lookup k = some x → keyLe k (v, i)) (hv : uint.Z v + 1 < 2 ^ 64) :
    M.lookup (v + W64 1, 0) = none := by
  cases h : M.lookup (v + W64 1, 0) with
  | none => rfl
  | some x =>
    exfalso
    have := hall _ x h
    have hz : uint.Z (v + W64 1) = uint.Z v + 1 := by word
    rcases this with h1 | ⟨h1, _⟩
    · simp only at h1; omega
    · simp only at h1
      have := congrArg (fun x : w64 => uint.Z x) h1; omega

theorem fresh_next_idx {V : Type} (M : GMap (w64 × Nat) V) (v : w64) (i : Nat)
    (hall : ∀ k x, M.lookup k = some x → keyLe k (v, i)) : M.lookup (v, i + 1) = none := by
  cases h : M.lookup (v, i + 1) with
  | none => rfl
  | some x =>
    exfalso
    rcases hall _ x h with h1 | ⟨_, h2⟩
    · simp only at h1; omega
    · simp only at h2; omega

theorem idsOk_reset {P : BParams} {R : RBuf} (hR : idsOk P R.bks) : idsOk P R.reset.bks := by
  intro i es h
  simp only [RBuf.reset, bksReset] at h
  rw [GMap.lookup_fmap] at h
  cases h' : R.bks.lookup i with
  | none =>
    rw [GMap.lookup_filter] at h
    simp only [h'] at h
    cases h
  | some es' => exact hR i es' h'

/-! ## The readers' view across a commit -/

theorem bkOf_bksReset (B : GMap w64 (List Ent)) (i : w64) : bkOf (bksReset B) i = [] := by
  unfold bkOf bksReset
  rw [GMap.lookup_fmap]
  cases (GMap.filter (fun _ es => !es.isEmpty) B) !! i <;> rfl

theorem vOf_reset (P : BParams) (D : Data) (R : RBuf) (n k : GoString) :
    vOf P (D, R.reset) n k = dget D n k := by
  unfold vOf ovB
  simp only [RBuf.reset, bkOf_bksReset]
  cases P.BT.lookup n <;> simp [lastVal]

theorem vData_lookup (P : BParams) (rv : RView) (nk : GoString × GoString) :
    (vData P rv).lookup nk = if P.HB nk.1 then none else vOf P rv nk.1 nk.2 := rfl

/-- Over the new data of a commit, a cached copy `X` reads at each key either as it did over the
old data, or as the new state `(C', R.reset)` (the thin view's rebase, below: no hypothesis on the
commit). -/
theorem vData_rebase_or' (P : BParams) (C C' : Data) (X R : RBuf) (nk : GoString × GoString) :
    (vData P (C', X)).lookup nk = (vData P (C, X)).lookup nk ∨
      (vData P (C', X)).lookup nk = (vData P (C', R.reset)).lookup nk := by
  simp only [vData_lookup]
  split
  · left; rfl
  · rw [vOf_reset]
    unfold vOf ovB
    cases hA : (P.BT.lookup nk.1).bind (fun i => lastVal (bkOf X.bks i) nk.2) with
    | none => right; simp
    | some x => left; simp

/-- **A cached copy thin of the view stays thin after a commit** (the thin-view Draft round:
the rebase over `thinV`; review round 4, R4-3: no hypothesis that the commit kept the view, so
the deleting commit uses it too), the new state `(C', R.reset)` itself thin of the view. -/
theorem thinV_rebase {hlc : HasLC} {GF : BundledGFunctors} [HeapGS hlc GF] (γ : BNames)
    (P : BParams) (C C' : Data) (X R : RBuf) (L : VData) :
    thinV (GF := GF) γ (vData P (C, X)) L ∗ thinV γ (vData P (C', R.reset)) L ⊢
      thinV γ (vData P (C', X)) L := by
  iunfold thinV
  iintro ⟨⟨%Hsub, #Hdel⟩, ⟨%Hsub2, #Hdel2⟩⟩
  isplitr
  · ipureintro
    intro nk v hv
    rcases vData_rebase_or' P C C' X R nk with h | h
    · rw [h] at hv; exact Hsub nk v hv
    · rw [h] at hv; exact Hsub2 nk v hv
  · iintro !> %nk %h
    rcases vData_rebase_or' P C C' X R nk with h' | h'
    · iapply Hdel
      ipureintro
      exact ⟨h.1, h'.symm.trans h.2⟩
    · iapply Hdel2
      ipureintro
      exact ⟨h.1, h'.symm.trans h.2⟩

/-! ## Map points-to fractions -/

section maps
variable {K V : Type} [ZeroVal K] [DecidableEq K] [ZeroVal V] [go.IntoValInj K]

theorem ownMap_split (l : Loc) (q1 q2 : Qp) (m : GMap K V) :
    ownMap (GF := GF) l (DFrac.own (q1 + q2)) m ⊢
      ownMap l (DFrac.own q1) m ∗ ownMap l (DFrac.own q2) m := by
  rw [ownMap_unseal]
  iintro H
  unfold ownMapDef
  icases H with ⟨%mv, %ps, Hown, %Hrepr⟩
  icases ((heapPointsto_fractional l mv).fractional q1 q2).1 $$ Hown
    with ⟨H1, H2⟩
  isplitl [H1]
  · iexists mv, ps; iframe H1; ipureintro; exact Hrepr
  · iexists mv, ps; iframe H2; ipureintro; exact Hrepr

theorem ownMap_combine (l : Loc) (q1 q2 : Qp) (m : GMap K V) :
    ownMap (GF := GF) l (DFrac.own q1) m ∗ ownMap l (DFrac.own q2) m ⊢
      ownMap l (DFrac.own (q1 + q2)) m := by
  rw [ownMap_unseal]
  unfold ownMapDef
  iintro ⟨⟨%mv, %ps, H1, %Hrepr⟩, ⟨%mv2, %ps2, H2, -⟩⟩
  ihave %Hv := heapPointsto_agree _ _ _ _ _ $$ [H1 H2]
  · iframe
  subst Hv
  iexists mv2, ps
  isplitl
  · iapply ((heapPointsto_fractional l mv2).fractional q1 q2).2
    iframe
  ipureintro; exact Hrepr

theorem ownMap_valid (l : Loc) (q : Qp) (m : GMap K V) :
    ownMap (GF := GF) l (DFrac.own q) m ⊢ ⌜q.val ≤ 1⌝ := by
  rw [ownMap_unseal]
  unfold ownMapDef
  iintro ⟨%mv, %ps, H1, -⟩
  iapply heapPointsto_frac_valid $$ H1

end maps

/-! ## The receipts' sum -/

theorem toList_insert_perm {V : Type} (m : GMap Nat V) (k : Nat) (v : V) (h : m.lookup k = none) :
    (GMap.insert k v m).toList.Perm ((k, v) :: m.toList) := by
  have hn1 : (GMap.insert k v m).toList.Nodup :=
    list_nodup_of_map Prod.fst _ (GMap.toList_keys_nodup _)
  have hn2 : ((k, v) :: m.toList).Nodup := by
    refine List.nodup_cons.2 ⟨fun hm => ?_, list_nodup_of_map Prod.fst _ (GMap.toList_keys_nodup _)⟩
    have := (GMap.mem_toList m k v).1 hm
    rw [show m !! k = m.lookup k from rfl, h] at this; cases this
  apply (List.perm_ext_iff_of_nodup hn1 hn2).2
  intro ⟨k', v'⟩
  rw [GMap.mem_toList, List.mem_cons, GMap.mem_toList]
  by_cases hk : k = k'
  · subst hk
    rw [GMap.lookup_insert]
    constructor
    · intro h'; cases h'; left; rfl
    · rintro (h' | h')
      · cases h'; rfl
      · rw [show m !! k = m.lookup k from rfl, h] at h'; cases h'
  · rw [GMap.lookup_insert_ne _ _ hk]
    constructor
    · intro h'; right; exact h'
    · rintro (h' | h')
      · cases h'; exact absurd rfl hk
      · exact h'

theorem perm_sum_rat {l l' : List Rat} (h : l.Perm l') : l.sum = l'.sum := by
  induction h with
  | nil => rfl
  | cons x _ ih => simp [ih]
  | swap x y l => simp; grind
  | trans _ _ ih1 ih2 => rw [ih1, ih2]

theorem le_sum_of_mem_nat {l : List Nat} {x : Nat} (h : x ∈ l) : x ≤ l.sum := by
  induction l with
  | nil => cases h
  | cons a t ih =>
    simp only [List.sum_cons]
    rcases List.mem_cons.1 h with h | h
    · omega
    · have := ih h; omega

theorem gmap_fresh_nat {V : Type} (m : GMap Nat V) : ∃ k, m.lookup k = none := by
  refine ⟨m.domList.sum + 1, ?_⟩
  cases h : m.lookup (m.domList.sum + 1) with
  | none => rfl
  | some v =>
    exfalso
    have hm := (GMap.mem_dom_list m _).2 (by show (m !! _).isSome; rw [show m !! _ = m.lookup _ from rfl, h]; rfl)
    have := le_sum_of_mem_nat hm
    omega

theorem qsum_empty : qsum (∅ : GMap Nat Qp) = 0 := by
  unfold qsum; rw [GMap.toList_empty]; rfl

theorem qsum_insert (m : GMap Nat Qp) (k : Nat) (v : Qp) (h : m.lookup k = none) :
    qsum (GMap.insert k v m) = qsum m + (v : Rat) := by
  unfold qsum
  rw [perm_sum_rat ((toList_insert_perm m k v h).map _)]
  simp only [List.map_cons, List.sum_cons]
  grind

theorem qsum_delete (m : GMap Nat Qp) (k : Nat) (v : Qp) (h : m.lookup k = some v) :
    qsum m = qsum (GMap.delete k m) + (v : Rat) := by
  have h1 : m = GMap.insert k v (GMap.delete k m) := (GMap.delete_insert_id m k v h).symm
  conv => lhs; rw [h1]
  exact qsum_insert _ _ _ (GMap.lookup_delete m k)

/-! ## The buckets map's and `txMu`'s first token's parts -/

theorem qp_add_mk (a : Rat) (ha : 0 < a) (r : Qp) (h : 0 < a + r.val) :
    (⟨a, ha⟩ : Qp) + r = ⟨a + r.val, h⟩ := rfl

theorem ghostVar_le_one {A : Type} [Pos.Countable A] (γ : GName) (q : Qp) (a : A) :
    ghostVar (GF := GF) γ q a ⊢ ⌜q.val ≤ 1⌝ := by
  iintro H
  have hq : q = q.half + q.half := (Qp.half_add_half q).symm
  rw [hq]
  icases ((ghostVar_fractional (GF := GF) γ a).fractional q.half q.half).1 $$ H with ⟨H1, H2⟩
  ihave %Hv := ghostVar_valid_2 γ a q.half a q.half $$ H1 H2
  ipureintro
  exact Hv.1

theorem mapPart_split (cm : GoMap) (qm : Rat) (r : Qp) (M : GMap w64 Loc) (h : r.val ≤ qm) :
    mapPart (GF := GF) cm qm M ⊢ mapPart cm (qm - r.val) M ∗ cm ↦${DFrac.own r} M := by
  have hr := r.2
  have hq : 0 < qm := by grind
  unfold mapPart
  rw [dif_pos hq]
  by_cases h0 : 0 < qm - r.val
  · rw [dif_pos h0]
    have : (⟨qm, hq⟩ : Qp) = ⟨qm - r.val, h0⟩ + r := by
      rw [qp_add_mk _ _ _ (by grind)]; congr 1; grind
    rw [this]
    iintro H
    iapply ownMap_split $$ H
  · rw [dif_neg h0]
    have : (⟨qm, hq⟩ : Qp) = r := Subtype.ext (by show qm = r.val; grind)
    rw [this]
    iintro H; iframe

theorem tokPart_split (γ : BNames) (a : Rat) (r : Qp) (h : r.val ≤ a) :
    tokPart (GF := GF) γ a ⊢ tokPart γ (a - r.val) ∗ ghostVar γ.txa r () := by
  have hr := r.2
  have hq : 0 < a := by grind
  unfold tokPart
  rw [dif_pos hq]
  by_cases h0 : 0 < a - r.val
  · rw [dif_pos h0]
    have : (⟨a, hq⟩ : Qp) = ⟨a - r.val, h0⟩ + r := by
      rw [qp_add_mk _ _ _ (by grind)]; congr 1; grind
    rw [this]
    iintro H
    iapply ((ghostVar_fractional (GF := GF) γ.txa ()).fractional _ _).1 $$ H
  · rw [dif_neg h0]
    have : (⟨a, hq⟩ : Qp) = r := Subtype.ext (by show a = r.val; grind)
    rw [this]
    iintro H; iframe

theorem tokPart_join (γ : BNames) (a : Rat) (r : Qp) (h : 0 ≤ a) :
    tokPart (GF := GF) γ a ∗ ghostVar γ.txa r () ⊢ tokPart γ (a + r.val) := by
  have hr := r.2
  unfold tokPart
  rw [dif_pos (show 0 < a + r.val by grind)]
  by_cases h0 : 0 < a
  · rw [dif_pos h0, ← qp_add_mk _ h0]
    iintro ⟨H1, H2⟩
    iapply ((ghostVar_fractional (GF := GF) γ.txa ()).fractional _ _).2; iframe
  · rw [dif_neg h0]
    have : (⟨a + r.val, by grind⟩ : Qp) = r := Subtype.ext (by show a + r.val = r.val; grind)
    rw [this]
    iintro ⟨_, H⟩; iexact H

/-- The token's part is at most the whole token. -/
theorem tokPart_le (γ : BNames) (a : Rat) :
    tokPart (GF := GF) γ a ⊢ ⌜a ≤ 1⌝ ∗ tokPart γ a := by
  unfold tokPart
  by_cases h : 0 < a
  · rw [dif_pos h]
    iintro H
    ihave %Hb := ghostVar_le_one $$ H
    iframe; ipureintro; exact Hb
  · rw [dif_neg h]
    iintro _; iframe; ipureintro; grind

/-- A fraction of the map, out of the invariant against the same fraction of the token. -/
theorem intv_borrow (γ : BNames) (P : BParams) (rtx : Loc) {nm : DBNames} (cm : GoMap) (D : Data) (r : Qp)
    (E : CoPset) (hE : ↑(bN.@"intv") ⊆ E) :
    intvInv (GF := GF) γ P rtx nm cm D ∗ ghostVar γ.txa r () ⊢
      |={E}=> ∃ M : GMap w64 Loc, cm ↦${DFrac.own r} M ∗ □ cmFacts γ P rtx nm D M := by
  iintro ⟨Hinv, Ht⟩
  unfold intvInv
  icases Hinv with #Hi
  iinv Hi with ⟨%M, %qm, >#Hf, >%Hq, >Hm, >Htp⟩ Hclose
  ihave Htp := tokPart_join γ (1 - qm) r (by grind) $$ [Htp Ht]
  · iframe
  icases tokPart_le γ _ $$ Htp with ⟨%Hb, Htp⟩
  icases mapPart_split cm qm r M (by grind) $$ Hm with ⟨Hm, Hr⟩
  imod Hclose $$ [Hm Htp] with -
  · inext
    iexists M, qm - r.val
    rw [show 1 - (qm - r.val) = 1 - qm + r.val by grind]
    iframe; iframe #
    ipureintro; have := r.2; grind
  imodintro
  iexists M
  iframe; iframe #

/-- A fraction of the map back into the invariant (the writer's whole map possibly changed,
with its facts), for the same fraction of the token. -/
theorem intv_return (γ : BNames) (P : BParams) (rtx : Loc) {nm : DBNames} (cm : GoMap) (D : Data) (r : Qp)
    (M : GMap w64 Loc) (E : CoPset) (hE : ↑(bN.@"intv") ⊆ E) :
    intvInv (GF := GF) γ P rtx nm cm D ∗ cm ↦${DFrac.own r} M ∗ □ cmFacts γ P rtx nm D M ⊢
      |={E}=> ghostVar γ.txa r () := by
  iintro ⟨Hinv, Hr, #Hf⟩
  unfold intvInv
  icases Hinv with #Hi
  iinv Hi with ⟨%M', %qm, Hf', >%Hq, >Hm, >Htp⟩ Hclose
  ihave %Hrv := ownMap_valid cm r M $$ Hr
  -- the map's parts agree (when the invariant holds any) and fit in the whole map
  have hr := r.2
  by_cases h0 : 0 < qm
  · unfold mapPart
    rw [dif_pos h0]
    ihave %HM := ownMap_agree cm _ _ M' M $$ [Hm Hr]
    · iframe
    subst HM
    ihave Hm := ownMap_combine cm ⟨qm, h0⟩ r M' $$ [Hm Hr]
    · iframe
    rw [qp_add_mk _ h0 r (by grind)]
    ihave %Hv := ownMap_valid cm _ M' $$ Hm
    icases tokPart_split γ (1 - qm) r (by simp at Hv; grind) $$ Htp with ⟨Htp, Ht⟩
    imod Hclose $$ [Hm Htp] with -
    · inext
      iexists M', qm + r.val
      rw [show 1 - (qm + r.val) = 1 - qm - r.val by grind]
      iframe; iframe #
      rw [dif_pos (show 0 < qm + r.val by grind)]
      iframe
      ipureintro; simp at Hv; grind
    imodintro; iframe
  · have hq0 : qm = 0 := by grind
    subst hq0
    icases tokPart_split γ (1 - 0) r (by grind) $$ Htp with ⟨Htp, Ht⟩
    imod Hclose $$ [Hr Htp] with -
    · inext
      iexists M, r.val
      rw [show 1 - r.val = 1 - 0 - r.val by grind]
      iframe; iframe #
      unfold mapPart
      rw [dif_pos hr]
      iframe
      ipureintro; grind
    imodintro; iframe


/-! ## A cursor's entry -/

theorem curAt_some (tx : Loc) (γd : DBNames) (es : List Ent) (n : Nat) (k v : GoSlice) (e : Ent)
    (h : es[n]? = some e) :
    curAt (GF := GF) tx γd es n k v ⊢ ⌜k ≠ slice.nil⌝ ∗ txBytes tx γd k e.1 ∗ txBytes tx γd v e.2 := by
  unfold curAt; rw [h]

theorem curAt_none (tx : Loc) (γd : DBNames) (es : List Ent) (n : Nat) (k v : GoSlice)
    (h : es[n]? = none) :
    curAt (GF := GF) tx γd es n k v ⊢ ⌜k = slice.nil ∧ v = slice.nil⌝ := by
  unfold curAt; rw [h]

/-! ## The slices a read returns -/

instance rdSlices_persistent (γd : DBNames) (rtx : Loc) (ss : List GoSlice) (bs : List GoString) :
    Persistent (rdSlices (GF := GF) γd rtx ss bs) := by
  unfold rdSlices; infer_instance

theorem rdSlices_nil (γd : DBNames) (rtx : Loc) : ⊢ rdSlices (GF := GF) γd rtx [] [] := by
  unfold rdSlices
  simp only [List.zip_nil_left]
  iintro
  isplitr
  · ipureintro; rfl
  iapply BigSepL.bigSepL_nil.2; iempintro

theorem rdSlices_length (γd : DBNames) (rtx : Loc) (ss : List GoSlice) (bs : List GoString) :
    rdSlices (GF := GF) γd rtx ss bs ⊢ ⌜ss.length = bs.length⌝ := by
  unfold rdSlices; iintro ⟨%H, _⟩; ipureintro; exact H

theorem rdSlices_snoc (γd : DBNames) (rtx : Loc) (ss : List GoSlice) (bs : List GoString) (s : GoSlice)
    (b : GoString) :
    rdSlices (GF := GF) γd rtx ss bs ∗ rdB γd rtx s b ⊢ rdSlices γd rtx (ss ++ [s]) (bs ++ [b]) := by
  unfold rdSlices
  iintro ⟨⟨%Hlen, H⟩, #Hs⟩
  isplitr
  · ipureintro; simp [Hlen]
  rw [List.zip_append Hlen]
  iapply BigSepL.bigSepL_append.2
  iframe H
  simp only [List.zip_cons_cons, List.zip_nil_left]
  iapply BigSepL.bigSepL_singleton.2
  iexact Hs

theorem rdSlices_append (γd : DBNames) (rtx : Loc) (ss ss' : List GoSlice) (bs bs' : List GoString) :
    rdSlices (GF := GF) γd rtx ss bs ∗ rdSlices γd rtx ss' bs' ⊢
      rdSlices γd rtx (ss ++ ss') (bs ++ bs') := by
  unfold rdSlices
  iintro ⟨⟨%Hlen, H⟩, ⟨%Hlen', H'⟩⟩
  isplitr
  · ipureintro; simp [Hlen, Hlen']
  rw [List.zip_append Hlen]
  iapply BigSepL.bigSepL_append.2
  iframe

theorem slicesAre_len (ss : List GoSlice) (bs : List GoString) :
    slicesAre (GF := GF) ss bs ⊢ ⌜ss.length = bs.length⌝ := by
  unfold slicesAre; iintro ⟨%H, _⟩; ipureintro; exact H

/-- The buffers' read-only slices are read slices. -/
theorem rdSlices_of_slicesAre (γd : DBNames) (rtx : Loc) (ss : List GoSlice) (bs : List GoString) :
    slicesAre (GF := GF) ss bs ⊢ rdSlices γd rtx ss bs := by
  unfold slicesAre rdSlices
  iintro ⟨%Hlen, H⟩
  isplitr
  · ipureintro; exact Hlen
  iapply BigSepL.bigSepL_mono _ $$ H
  intro _ _ _
  iintro H
  unfold rdB
  ileft; iexact H

theorem kvsOutRd_of_kvsOut (γd : DBNames) (rtx : Loc) (keys vals : GoSlice) (res : List Ent) :
    kvsOut (GF := GF) keys vals res ⊢ kvsOutRd γd rtx keys vals res := by
  unfold kvsOut kvsOutRd
  iintro ⟨%ks, %vs, Hk, Hkc, Hv, Hvc, Hka, Hva⟩
  iexists ks, vs
  iframe Hk Hkc Hv Hvc
  isplitl [Hka]
  · iapply rdSlices_of_slicesAre $$ Hka
  · iapply rdSlices_of_slicesAre $$ Hva

/-! ## Fractions of a read buffer agree on its layout -/

theorem bbAt_agree (bb : Loc) (dq1 dq2 : DFrac) (p1 p2 : BBPhys) (es : List Ent) :
    bbAt (GF := GF) bb dq1 p1 es ∗ bbAt bb dq2 p2 es ⊢ ⌜p1 = p2⌝ := by
  unfold bbAt
  iintro ⟨⟨H1, Hs1, -⟩, ⟨H2, Hs2, -⟩⟩
  icombine H1 H2 gives %h
  have hb : p1.buf = p2.buf := by simpa using congrArg bucketBuffer.buf' h
  rw [hb]
  ihave %hk := ownSlice_agree _ _ _ _ _ $$ Hs1 Hs2
  ipureintro
  cases p1; cases p2
  simp only at hb hk
  subst hb hk; rfl

theorem bksAt_agree (m : GoMap) (dq1 dq2 : DFrac) (P1 P2 : BksPhys) (B : GMap w64 (List Ent)) :
    bksAt (GF := GF) m dq1 P1 B ∗ bksAt m dq2 P2 B ⊢ ⌜P1 = P2⌝ := by
  unfold bksAt
  iintro ⟨⟨Hm1, Hb1⟩, ⟨Hm2, Hb2⟩⟩
  ihave %Hf := ownMap_agree (K := w64) (V := Loc) m dq1 dq2 (P1.fmap Prod.fst) (P2.fmap Prod.fst)
    $$ [Hm1 Hm2]
  · iframe
  iapply (show iprop(∀ id, ⌜P1 !! id = P2 !! id⌝) ⊢ iprop(⌜P1 = P2⌝) from
    (pure_forall (PROP := IProp GF)).2.trans (pure_mono (fun h => GMap.ext_iff'.2 h)))
  iintro %id
  have hid : (P1 !! id).map Prod.fst = (P2 !! id).map Prod.fst := by
    have := congrArg (fun M => M !! id) Hf
    simpa using this
  cases h1 : P1 !! id with
  | none =>
    cases h2 : P2 !! id with
    | none => ipureintro; rfl
    | some x2 => rw [h1, h2] at hid; cases hid
  | some x1 =>
    cases h2 : P2 !! id with
    | none => rw [h1, h2] at hid; cases hid
    | some x2 =>
      rw [h1, h2] at hid
      simp only [Option.map_some, Option.some.injEq] at hid
      icases bbs_lookup_acc P1 B dq1 id x1 h1 $$ Hb1 with ⟨%es1, %he1, Hx1, -⟩
      icases bbs_lookup_acc P2 B dq2 id x2 h2 $$ Hb2 with ⟨%es2, %he2, Hx2, -⟩
      rw [he1] at he2
      cases he2
      rw [hid]
      ihave %Hp := bbAt_agree x2.1 dq1 dq2 x1.2 x2.2 es1 $$ [Hx1 Hx2]
      · iframe
      ipureintro
      cases x1; cases x2
      simp only at hid Hp
      subst hid Hp; rfl

theorem rbAt_agree (txr : Loc) (dq1 dq2 : DFrac) (m1 m2 : GoMap) (P1 P2 : BksPhys) (R : RBuf) :
    rbAt (GF := GF) txr dq1 m1 P1 R ∗ rbAt txr dq2 m2 P2 R ⊢ ⌜m1 = m2 ∧ P1 = P2⌝ := by
  unfold rbAt
  iintro ⟨⟨Ht1, -, Hb1⟩, ⟨Ht2, -, Hb2⟩⟩
  icombine Ht1 Ht2 gives %h
  have hm : m1 = m2 := by simpa using congrArg txBuffer.buckets' h
  subst hm
  ihave %HP := bksAt_agree m1 dq1 dq2 P1 P2 R.bks $$ [Hb1 Hb2]
  · iframe
  ipureintro; exact ⟨rfl, HP⟩

theorem rbAt_ownRB (txr : Loc) (m : GoMap) (Pb : BksPhys) (R : RBuf) (h : bksOk Pb R.bks) :
    rbAt (GF := GF) txr (DFrac.own 1) m Pb R ⊢ ownRB txr R := by
  unfold rbAt ownRB ownBks
  iintro ⟨Ht, Hv, Hb⟩
  iexists m
  iframe
  ipureintro; exact h

theorem ownRB_rbAt (txr : Loc) (R : RBuf) :
    ownRB (GF := GF) txr R ⊢ ∃ (m : GoMap) (Pb : BksPhys),
      rbAt txr (DFrac.own 1) m Pb R ∗ ⌜bksOk Pb R.bks⌝ := by
  unfold rbAt ownRB ownBks
  iintro ⟨%m, Ht, Hv, %Pb, Hb, %h⟩
  iexists m, Pb
  iframe
  ipureintro; exact h

/-! ## A copy of the read buffer made read-only for good -/

theorem bbAt_persist (bb : Loc) (p : BBPhys) (es : List Ent) :
    bbAt (GF := GF) bb (DFrac.own 1) p es ⊢ |==> bbAt bb DFrac.discard p es := by
  unfold bbAt
  iintro ⟨Hb, Hs, Hc, #Hro, #Hin⟩
  ipersist Hb
  ipersist Hs
  ipersist Hc
  imodintro
  iframe #

theorem bbs_persist (n : Nat) (P : BksPhys) (B : GMap w64 (List Ent)) (hn : GMap.size P = n) :
    ([∗map] _id ↦ x;es ∈ P;B, bbAt (GF := GF) x.1 (DFrac.own 1) x.2 es) ⊢
      |==> [∗map] _id ↦ x;es ∈ P;B, bbAt (GF := GF) x.1 DFrac.discard x.2 es := by
  induction n generalizing P B with
  | zero =>
    have hP : P = ∅ := GMap.map_size_empty_inv P hn
    subst hP
    iintro H
    ihave %Hd := BigSepM2.bigSepM2_lookup_iff $$ H
    have hB : B = ∅ := by
      apply (GMap.mapEmpty B).2
      intro k
      have := Hd k
      cases h : B !! k with
      | none => rfl
      | some v =>
        exfalso
        have h2 : (Iris.Std.PartialMap.get? B k).isSome := by
          show (B !! k).isSome; rw [h]; rfl
        have := this.2 h2
        simp [Iris.Std.PartialMap.get?] at this
    subst hB
    imodintro
    iapply bbs_empty
  | succ n ih =>
    obtain ⟨id, x, hx⟩ := (GMap.map_size_ne_0_lookup P).1 (by omega)
    iintro H
    ihave %Hes := bbs_lookup_some P B _ id x hx $$ H
    obtain ⟨es, hes⟩ := Hes
    icases (BigSepM2.bigSepM2_delete (Φ := fun _ (x : Loc × BBPhys) es =>
        bbAt (GF := GF) x.1 (DFrac.own 1) x.2 es)
      (m1 := P) (m2 := B) (i := id) (x1 := x) (x2 := es) hx hes).1 $$ H with ⟨Hb, Hrest⟩
    imod bbAt_persist _ _ _ $$ Hb with Hb
    imod ih (GMap.delete id P) (GMap.delete id B)
      (by rw [GMap.map_size_delete_Some P id x hx]; omega) $$ Hrest with Hrest
    imodintro
    iapply (BigSepM2.bigSepM2_delete (Φ := fun _ (x : Loc × BBPhys) es =>
        bbAt (GF := GF) x.1 DFrac.discard x.2 es)
      (m1 := P) (m2 := B) (i := id) (x1 := x) (x2 := es) hx hes).2
    iframe

theorem bksAt_persist (m : GoMap) (P : BksPhys) (B : GMap w64 (List Ent)) :
    bksAt (GF := GF) m (DFrac.own 1) P B ⊢ |==> bksAt m DFrac.discard P B := by
  unfold bksAt
  iintro ⟨Hm, Hb⟩
  imod ownMap_persist _ _ _ $$ Hm with Hm
  imod bbs_persist _ P B rfl $$ Hb with Hb
  imodintro
  iframe

/-! ## A reader joins the interval -/

theorem wg_wgi_mask : (↑(bN.@"wg") : CoPset) ⊆ ⊤ \ ↑(bN.@"wgi") :=
  sync.wg_mask_ndot_ne bN "wg" "wgi" (by decide)

theorem wgOpen_excl (γw : GName) (q : Qp) :
    wgOpen (GF := GF) γw q ∗ wgOpen γw 1 ⊢ False := by
  unfold wgOpen
  iintro ⟨H1, H2⟩
  ihave %Hv := ghostVar_valid_2 γw () q () 1 $$ H1 H2
  exfalso; have := Hv.1; have := q.2
  simp only [Qp.le_iff, Qp.val_add, Qp.val_one] at *; grind

/-- A reader's `txWg.Add(1)` (holding `readTx.mu` while the interval is open): its budget token
deposited, a share of the bbolt transaction and its receipt. -/
theorem wp_rdAdd (γ : BNames) (rtx : Loc) {nm : DBNames} (D : Data) (wg : Loc) (γw γo γt : GName) (q : Qp) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ □ wgInv γ rtx nm D wg γw γo γt ∗ wgOpen γw q ∗
        ownToks γ.rdt 1 }}
      (App (Val (wg @!! go.GoType.PointerType sync.WaitGroup.ty @!! go!"Add")) (Val #(W64 1)))
    {{ RET #(); ∃ (k : Nat) (q' : Qp), wgOpen γw q ∗ rdShare γ rtx nm D γo k q' }} := by
  iintro %Φ ⟨#Hsync, #Hwgi, Hwo, Htok⟩ HΦ
  unfold wgInv
  icases Hwgi with ⟨%γwg, %db, #Hisw, #Hi, #Hauth, #Hdb⟩
  iapply sync.WaitGroup.wp_Add wg (W64 1) γwg (bN.@"wg") $$ [] [Hwo Htok HΦ]
  · iframe #
  iinv Hi with Hb Hclose
  ihave Hb := wgBody_later db γ rtx D γwg γw γo γt $$ Hdb Hb
  imod Hb
  iapply fupd_mask_intro wg_wgi_mask
  iintro Hmask
  inext
  iunfold wgBody at Hb
  icases Hb with (⟨%n, %outs, %pool, Hwgo, Hoa, Hpool, Htoks, Hrr, %Hn, Hw⟩ | ⟨Hoa, Hwo', Htk⟩)
  rotate_left
  · iexfalso; iapply wgOpen_excl γw q $$ [$Hwo $Hwo']
  icases Hw with (Hw0 | Hwo')
  rotate_left
  · iexfalso; iapply wgOpen_excl γw q $$ [$Hwo $Hwo']
  ihave Htoks := ownToks_add_2 1 (sint.nat n) γ.rdt $$ [Htoks Htok]
  · iframe
  icombine Hauth Htoks gives %Hle
  have hn0 : 0 ≤ sint.Z n := by have := Hn.1; omega
  have h1 : sint.Z (W32 (sint.Z (W64 1))) = 1 := by decide
  have hnn : (sint.nat n : Int) = sint.Z n := Int.toNat_of_nonneg hn0
  have hlt : sint.Z n + 1 < 2 ^ 31 := by unfold rdMax at Hle; omega
  have hz : sint.Z (n + W32 (sint.Z (W64 1))) = sint.Z n + 1 := by
    rw [show W32 (sint.Z (W64 1)) = W32 1 from rfl]; word
  have hz' : sint.nat (n + W32 (sint.Z (W64 1))) = sint.nat n + 1 := by
    rw [show W32 (sint.Z (W64 1)) = W32 1 from rfl]; word
  obtain ⟨k, hk⟩ := gmap_fresh_nat outs
  iexists n
  iframe Hwgo
  isplitr
  · ipureintro; rw [h1]; omega
  iright
  iframe Hw0
  iintro Hw0 Hwgo
  imod Hmask with -
  imod ghost_map_insert k pool.half hk $$ Hoa with ⟨Hoa, Hrc⟩
  ihave Hpool2 : txLive rtx nm (pool.half + pool.half) (bbolt.TxView.ro D) $$ [Hpool]
  · rw [Qp.half_add_half]; iexact Hpool
  icases ((txLive_fractional rtx nm (bbolt.TxView.ro D)).fractional pool.half pool.half).1 $$ Hpool2
    with ⟨Hp1, Hp2⟩
  imod Hclose $$ [Hwgo Hoa Hp1 Htoks Hrr Hw0] with -
  · inext
    unfold wgBody
    ileft
    iexists n + W32 (sint.Z (W64 1)), outs.insert k pool.half, pool.half
    rw [hz', show sint.nat n + 1 = 1 + sint.nat n by omega]
    iframe
    isplitr
    · ipureintro; rw [hz, GMap.map_size_insert_None outs k pool.half hk]; push_cast; omega
    ipureintro
    rw [qsum_insert outs k pool.half hk]
    have := Hn.2
    show pool.val / 2 + (qsum outs + pool.val / 2) = 1 / 4
    grind
  imodintro
  iapply HΦ
  iexists k, pool.half
  unfold rdShare
  iframe

/-! ## The cache's marks -/

/-- A client (its share of the view) marks the current state as copied into the cache: no
window is open. -/
theorem cache_mark (γ : BNames) (r q : Qp) (ver : w64) (idx : Nat) (win : Bool) (vd : VData) :
    cacheInv (GF := GF) γ ∗ ghostVar γ.cur r ((ver, idx), win) ∗ bView γ q vd ⊢
      |={⊤}=> (cachedAt γ ver idx ∗ ghostVar γ.cur r ((ver, idx), win) ∗ bView γ q vd ∗
        ⌜win = false⌝) := by
  iintro ⟨#Hci, Hcur, Hbv⟩
  unfold cacheInv
  iinv Hci with ⟨%Cs, %k, %w0, >Hca, >#Hels, >Hcurinv, >Hcvw, >%Hcs, >Hwin⟩ Hclose
  icombine Hcur Hcurinv gives %Hck
  have Hk := Hck.2
  simp only [Prod.mk.injEq] at Hk
  obtain ⟨rfl, rfl⟩ := Hk
  icases Hwin with (%Hw | ⟨%vd', Hbv'⟩)
  rotate_left
  · unfold bView bViewC
    icases Hbv with ⟨%c1, -, Hc1, -⟩
    icases Hbv' with ⟨%c2, -, Hc2, -⟩
    icombine Hc2 Hcvw as Hc3
    ihave %Hv := ghostVar_valid_2 γ.cvw () q.half () _ $$ Hc1 Hc3
    exfalso; have := Hv.1; have := q.half.2
    simp only [Qp.le_iff, Qp.val_add] at *
    have h1 : (Subtype.val (1 : Qp)) = 1 := rfl
    grind
  subst Hw
  have hne := Hcs.2 rfl
  cases hl : Cs.lookup (ver, idx) with
  | none =>
    imod ghost_map_insert_persist (ver, idx) true hl $$ Hca with ⟨Hca, #Hm⟩
    ihave #Hels' : [∗map] k' ↦ b ∈ Cs.insert (ver, idx) true,
        ghostMapElem γ.cached k' DFrac.discard b $$ []
    · iapply (BigSepM.bigSepM_insert_elim (M := GMap (w64 × Nat)) (m := Cs)
        (Φ := fun k b => ghostMapElem (GF := GF) γ.cached k DFrac.discard b)
        (i := (ver, idx)) (x := true)) $$ Hm Hels
    imod Hclose $$ [Hca Hcurinv Hcvw] with -
    · inext
      iexists Cs.insert (ver, idx) true, (ver, idx), false
      iframe; iframe #
      isplitr
      · ipureintro
        constructor
        · intro k' b h
          by_cases hk : (ver, idx) = k'
          · subst hk; exact keyLe_refl _
          · rw [GMap.lookup_insert_ne _ _ hk] at h; exact Hcs.1 k' b h
        · intro _; rw [GMap.lookup_insert]; simp
      ileft; ipureintro; rfl
    imodintro
    unfold cachedAt
    iframe; iframe #
    ipureintro; rfl
  | some b =>
    cases b
    · exact absurd hl hne
    ihave #Hm := BigSepM.bigSepM_lookup (show Iris.Std.PartialMap.get? Cs (ver, idx) = some true
      from hl) $$ Hels
    imod Hclose $$ [Hca Hcurinv Hcvw] with -
    · inext
      iexists Cs, (ver, idx), false
      iframe; iframe #
      isplitr
      · ipureintro; exact Hcs
      ileft; ipureintro; rfl
    imodintro
    unfold cachedAt
    iframe; iframe #
    ipureintro; rfl

/-- A mark at the current version is of a state up to the current one. -/
theorem cache_lookup (γ : BNames) (r : Qp) (ver : w64) (idx i : Nat) (win : Bool) :
    cacheInv (GF := GF) γ ∗ ghostVar γ.cur r ((ver, idx), win) ∗ cachedAt γ ver i ⊢
      |={⊤}=> (ghostVar γ.cur r ((ver, idx), win) ∗ ⌜i ≤ idx⌝) := by
  iintro ⟨#Hci, Hcur, #Hm⟩
  unfold cacheInv
  iinv Hci with ⟨%Cs, %k, %w0, >Hca, >#Hels, >Hcurinv, >Hcvw, >%Hcs, >Hwin⟩ Hclose
  icombine Hcur Hcurinv gives %Hck
  have Hk := Hck.2
  simp only [Prod.mk.injEq] at Hk
  obtain ⟨rfl, rfl⟩ := Hk
  unfold cachedAt
  icombine Hca Hm gives %Hl
  imod Hclose $$ [Hca Hcurinv Hcvw Hwin] with -
  · inext
    iexists Cs, (ver, idx), win
    iframe; iframe #
    ipureintro; exact Hcs
  imodintro
  iframe
  ipureintro
  rcases Hcs.1 _ _ Hl with h | ⟨_, h⟩
  · simp at h
  · exact h

/-- A client's share of the backend being open excludes its stop. -/
theorem bOpen_stopped (γ : BNames) (q : Qp) : bOpen (GF := GF) γ q ∗ bStopped γ ⊢ False := by
  unfold bOpen bStopped
  iintro ⟨⟨H1, -⟩, H2⟩
  ihave %H := dghostVar_agree γ.opn false _ true _ $$ H1 H2
  cases H

/-! ## The buckets cache's facts and the transaction's statistics -/

/-- What the cache holds for the bucket `bi` (of the table). -/
def bktFact (γ : BNames) (rtx : Loc) (nm : DBNames) (D : Data) (n : GoString) (bk : Loc) : IProp GF :=
  iprop(⌜D.lookup n = none ∧ bk = Loc.null⌝ ∨
    ∃ m : BktData, ⌜D.lookup n = some m ∧ bk ≠ Loc.null⌝ ∗ wBkt rtx nm bk n 0)

instance bktFact_persistent (γ : BNames) (rtx : Loc) {nm : DBNames} (D : Data) (n : GoString) (bk : Loc) :
    Persistent (bktFact (GF := GF) γ rtx nm D n bk) := by
  unfold bktFact; infer_instance

theorem cmFacts_lookup (γ : BNames) (P : BParams) (rtx : Loc) {nm : DBNames} (D : Data) (M : GMap w64 Loc) (bi : BucketInfo)
    (bk : Loc) (hP : P.Wf) (hb : P.has bi) (hl : M.lookup bi.id = some bk) :
    cmFacts (GF := GF) γ P rtx nm D M ⊢ bktFact γ rtx nm D bi.name bk := by
  unfold cmFacts
  iintro H
  ihave H := BigSepM.bigSepM_lookup (show Iris.Std.PartialMap.get? M bi.id = some bk from hl) $$ H
  icases H with ⟨%n, %hn, H⟩
  have : n = bi.name := hP.1 n bi.name bi.id hn hb
  subst this
  unfold bktFact
  iexact H

theorem cmFacts_insert (γ : BNames) (P : BParams) (rtx : Loc) {nm : DBNames} (D : Data) (M : GMap w64 Loc) (bi : BucketInfo)
    (bk : Loc) (hb : P.has bi) :
    cmFacts (GF := GF) γ P rtx nm D M ∗ bktFact γ rtx nm D bi.name bk ⊢
      cmFacts γ P rtx nm D (GMap.insert bi.id bk M) := by
  unfold cmFacts bktFact
  iintro ⟨H, Hf⟩
  iapply (BigSepM.bigSepM_insert_elim (M := GMap w64) (m := M) (i := bi.id) (x := bk)) $$ [Hf] H
  iexists bi.name
  iframe
  ipureintro; exact hb

theorem cmFacts_empty (γ : BNames) (P : BParams) (rtx : Loc) {nm : DBNames} (D : Data) :
    ⊢ cmFacts (GF := GF) γ P rtx nm D (∅ : GMap w64 Loc) := by
  unfold cmFacts
  iintro
  iapply BigSepM.bigSepM_empty.2
  iempintro

/-! ## The clients' lemmas on a held read transaction -/

/-- The held shared read transaction reads the clients' view. -/
theorem rtHeldN_view (γ : BNames) (P : BParams) (b rtx : Loc) {nm : DBNames} (rv : RView) (q : Qp) (vd : VData) :
    rtHeldN (GF := GF) γ P b rtx nm rv ∗ bView γ q vd ⊢
      rtHeldN γ P b rtx nm rv ∗ bView γ q vd ∗ thinV γ (vData P rv) vd := by
  unfold rtHeldN rtResAt rtRest bView bViewC viewQ
  iintro ⟨⟨%rt, %rd, %H, %L, #Hrt, Hrl, ⟨%m, %Pb, %cm, Hrb, %Hok, Hcm, ⟨Hview, #Hth⟩, Hcore⟩, %Hrtx,
    Hcr⟩, %c, Hbv, Hcw, Hcl⟩
  icombine Hview Hbv gives %Hvw
  have hL : L = vd := Hvw.2
  subst hL
  isplitl [Hrt Hrl Hrb Hcm Hview Hcore Hcr]
  · iexists rt, rd, H, L
    iframe Hrt Hrl Hcr
    isplitl
    · iexists m, Pb, cm
      iframe; iframe #
      ipureintro; exact Hok
    ipureintro; exact Hrtx
  isplitl
  · iexists c; iframe
  iexact Hth

/-- A held shared read transaction and a share of the clients' view with the read buffer known
clean: the read buffer is clean off the hook's buckets (the restore plan's R5a). -/
theorem rtHeldN_clean (γ : BNames) (P : BParams) (b rtx : Loc) {nm : DBNames} (rv : RView) (q : Qp) (vd : VData) :
    rtHeldN (GF := GF) γ P b rtx nm rv ∗ bViewC γ q vd true ⊢
      rtHeldN γ P b rtx nm rv ∗ bViewC γ q vd true ∗ ⌜rbClean P rv.2⌝ ∗ thinV γ (vData P rv) vd := by
  unfold rtHeldN rtResAt rtRest rtCore clnPart bViewC viewQ
  iintro ⟨⟨%rt, %rd, %H, %L, #Hrt, Hrl, ⟨%m, %Pb, %cm, Hrb, %Hok, Hcm, ⟨Hview, #Hth⟩, Hrd, Hrvs,
    Hcur, ⟨Hcln, %Hcl, Hrbr, Hhkc⟩, Hhist, Hrtxf, Hwgf, %Hf, #Hha, #Hcv, Hpo, #Hauth, Hiv, #Hfk⟩, %Hrtx,
    Hcr⟩, Hv, Hcw, Hc⟩
  icombine Hcln Hc gives %Hag
  have hc : rd.cln = true := Hag.2
  icombine Hview Hv gives %Hvw
  have hL : L = vd := Hvw.2
  subst hL
  iframe Hv Hcw
  isplitl [Hrt Hrl Hrb Hcm Hview Hrd Hrvs Hcur Hcln Hrbr Hhkc Hhist Hrtxf Hwgf Hpo Hiv Hcr]
  · iexists rt, rd, H, L
    iframe Hrt Hrl Hcr
    isplitl
    · iexists m, Pb, cm
      iframe; iframe #
      ipureintro; exact ⟨Hok, Hcl, Hf⟩
    ipureintro; exact Hrtx
  isplitl
  · iexact Hc
  isplitr
  · ipureintro; exact Hcl hc
  iexact Hth

/-- (I-B; D67 step 1b, ledger f03f6432e96) **A held shared read transaction sees the client's committed hook keys**:
the client's half `hkcOwn γ d` agrees with the reader's share of `γ.hkc`, at its committed data's hook keys. -/
theorem rtHeldN_hkc (γ : BNames) (P : BParams) (b rtx : Loc) {nm : DBNames} (rv : RView)
    (d : GMap (GoString × GoString) GoString) :
    rtHeldN (GF := GF) γ P b rtx nm rv ∗ hkcOwn γ d ⊢
      rtHeldN γ P b rtx nm rv ∗ hkcOwn γ d ∗ ⌜d = hkData P rv.1⌝ := by
  unfold rtHeldN rtResAt rtRest rtCore clnPart hkcOwn
  iintro ⟨⟨%rt, %rd, %H, %L, #Hrt, Hrl, ⟨%m, %Pb, %cm, Hrb, %Hok, Hcm, Hview, Hrd, Hrvs,
    Hcur, ⟨Hcln, %Hcl, Hrbr, Hhkc⟩, Hhist, Hrtxf, Hwgf, %Hf, #Hha, #Hcv, Hpo, #Hauth, Hiv, #Hfk⟩, %Hrtx,
    Hcr⟩, Hk⟩
  icombine Hk Hhkc gives %Hag
  isplitl [Hrt Hrl Hrb Hcm Hview Hrd Hrvs Hcur Hcln Hrbr Hhkc Hhist Hrtxf Hwgf Hpo Hiv Hcr]
  · iexists rt, rd, H, L
    iframe Hrt Hrl Hcr
    isplitl
    · iexists m, Pb, cm
      iframe; iframe #
      ipureintro; exact ⟨Hok, Hcl, Hf⟩
    ipureintro; exact Hrtx
  iframe Hk
  ipureintro; exact Hag.2

/-- I-B, D67 step 3a. The batch lock's quarter identifies the same committed hook keys as
the client's half. For the keys in `hkRdV`, the read buffer agrees with the committed lookup. -/
theorem rtHeldBLN_hkc (γ : BNames) (P : BParams) (b rtx : Loc) {nm : DBNames} (rv : RView)
    (d : GMap (GoString × GoString) GoString) :
    rtHeldBLN (GF := GF) γ P b rtx nm rv ∗ hkcOwn γ d ⊢
      rtHeldBLN γ P b rtx nm rv ∗ hkcOwn γ d ∗ ⌜d = hkData P rv.1 ∧ hkRdV P rv⌝ := by
  unfold rtHeldBLN rtPhB hkcOwn
  iintro ⟨⟨%rt, %tm, #Hrt, ⟨%m, %Pb, %cm, Hrb, Hcm, Htx, Hl, #Hi, Hhkc, %Hf⟩, #Htm, Hmu, Hinm⟩, Hk⟩
  icombine Hk Hhkc gives %Hag
  iframe Hk
  isplitl
  · iexists rt, tm
    iframe Hrt Htm Hmu Hinm
    iexists m, Pb, cm
    iframe Hrb Hcm Htx Hl Hi Hhkc
    ipureintro; exact Hf
  ipureintro; exact ⟨Hag.2, Hf.2.2.2⟩

/-- A held shared read transaction's state keeps the safe-range discipline (`safeRv`: in a
safe-range bucket, bbolt's keys below the read buffer's). -/
theorem rtHeldN_safe (γ : BNames) (P : BParams) (b rtx : Loc) {nm : DBNames} (rv : RView) :
    rtHeldN (GF := GF) γ P b rtx nm rv ⊢ rtHeldN γ P b rtx nm rv ∗ ⌜safeRv P rv⌝ := by
  unfold rtHeldN rtResAt rtRest rtCore
  iintro ⟨%rt, %rd, %H, %L, #Hrt, Hrl, ⟨%m, %Pb, %cm, Hrb, %Hok, Hcm, Hview, Hrd, Hrvs,
    Hcur, Hcln, Hhist, Hrtxf, Hwgf, %Hf, #Hha, #Hcv, Hpo, #Hauth, Hiv, #Hfk⟩, %Hrtx, Hcr⟩
  isplitl
  · iexists rt, rd, H, L
    iframe Hrt Hrl Hcr
    isplitl
    · iexists m, Pb, cm
      iframe; iframe #
      ipureintro; exact ⟨Hok, Hf⟩
    ipureintro; exact Hrtx
  ipureintro; exact Hf.2.2.2.2.2

/-- A live interval's bbolt snapshot holds fewer than `2 ^ 61` entries in each bucket (premise
fixes 5; S1: bbolt's `boltTx_size`, through `txLive_size`). -/
theorem rtIntv_size (γ : BNames) (P : BParams) (q : Qp) (rd : RdSt) (cm : GoMap) (D : Data)
    (p : Qp) (hn : rd.rtx ≠ Loc.null) :
    rtIntv (GF := GF) γ P q rd cm D p ⊢ rtIntv γ P q rd cm D p ∗
      ⌜∀ (n : GoString) (m : BktData), D.lookup n = some m → m.size < 2 ^ 61⌝ := by
  unfold rtIntv
  split
  · iintro ⟨Hl, Hr⟩
    icases persistent_entails_right (txLive_size rd.rtx rd.nm p D) $$ Hl
      with ⟨%Hs, Hl⟩
    iframe
    ipureintro; exact Hs
  · iintro ⟨%h, -⟩
    exact absurd h hn

/-- A read buffer's buckets each hold fewer than `2 ^ 61` entries (`bbOk`; premise fixes 5). -/
theorem rbAt_bkOf_lt (txr : Loc) (dq : DFrac) (m : GoMap) (Pb : BksPhys) (R : RBuf)
    (h : bksOk Pb R.bks) (id : w64) :
    rbAt (GF := GF) txr dq m Pb R ⊢ rbAt txr dq m Pb R ∗ ⌜(bkOf R.bks id).length < 2 ^ 61⌝ := by
  unfold rbAt bksAt
  iintro ⟨Ht, Hv, Hm, Hb⟩
  ihave %Hiff := bbs_lookup_iff Pb R.bks dq $$ Hb
  iframe
  ipureintro
  unfold bkOf
  cases hb : R.bks.lookup id with
  | none => simp
  | some es =>
    have hs : (Pb !! id).isSome := (Hiff id).2 (by simp [hb] <;> rfl)
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hs
    have := h id x es hx hb
    unfold bbOk at this
    simp only [Option.getD_some]
    omega

/-- **A held shared read transaction's states are below bbolt's and the read buffer's bounds**
(premise fixes 5): every bucket of its bbolt snapshot holds fewer than `2 ^ 61` entries (bbolt's
`boltTx_size`), and so does every bucket of its read buffer (`bbOk`). -/
theorem rtHeldN_sizes (γ : BNames) (P : BParams) (b rtx : Loc) {nm : DBNames} (rv : RView) (n : GoString)
    (id : w64) :
    rtHeldN (GF := GF) γ P b rtx nm rv ⊢ rtHeldN γ P b rtx nm rv ∗
      ⌜(bktOf rv.1 n).size < 2 ^ 61 ∧ (bkOf rv.2.bks id).length < 2 ^ 61⌝ := by
  unfold rtHeldN rtResAt rtRest rtCore
  iintro ⟨%rt, %rd, %H, %L, #Hrt, Hrl, ⟨%m, %Pb, %cm, Hrb, %Hok, Hcm, Hview, Hrd, Hrvs,
    Hcur, Hcln, Hhist, Hrtxf, Hwgf, %Hf, #Hha, #Hcv, Hpo, #Hauth, Hiv, #Hfk⟩, %Hrtx, Hcr⟩
  have hn : rd.rtx ≠ Loc.null := by rw [Hrtx.1]; exact Hrtx.2.1
  ihave ⟨Hiv, %Hsz⟩ := rtIntv_size γ P sync.rfrac rd cm rv.1 _ hn $$ Hiv
  ihave ⟨Hrb, %Hbk⟩ := rbAt_bkOf_lt _ _ m Pb rv.2 Hok id $$ Hrb
  isplitl
  · iexists rt, rd, H, L
    iframe Hrt Hrl Hcr
    isplitl
    · iexists m, Pb, cm
      iframe; iframe #
      ipureintro; exact ⟨Hok, Hf⟩
    ipureintro; exact Hrtx
  ipureintro
  refine ⟨?_, Hbk⟩
  unfold bktOf
  cases hd : rv.1.lookup n with
  | none => simp only [Option.getD_none]; rw [GMap.map_size_empty]; decide
  | some bm => simpa [hd] using Hsz n bm hd

/-- **A held shared read transaction's witness of the compaction keys' flag** (the
backend-compaction stage, 2026-10-29): the reader's lower bound for its state (persistent). -/
theorem rtHeldFN_fkRd (γ : BNames) (P : BParams) (b rtx : Loc) {nm : DBNames} (rv : RView) (p : Qp) :
    rtHeldFN (GF := GF) γ P b rtx nm rv p ⊢ rtHeldFN γ P b rtx nm rv p ∗ fkRd γ P rv := by
  unfold rtHeldFN rtResAt rtRest rtCore
  iintro ⟨%rt, %rd, %H, %L, #Hrt, Hrl, ⟨%m, %Pb, %cm, Hrb, %Hok, Hcm, Hview, Hrd, Hrvs,
    Hcur, Hcln, Hhist, Hrtxf, Hwgf, %Hf, #Hha, #Hcv, Hpo, #Hauth, Hiv, #Hfk⟩, %Hrtx, Hcr⟩
  iframe Hfk
  iexists rt, rd, H, L
  iframe Hrt Hrl Hcr
  isplitl
  · iexists m, Pb, cm
    iframe; iframe #
    isplitr
    · ipureintro; exact Hok
    ipureintro; exact Hf
  ipureintro; exact Hrtx

/-- `readTx.mu`'s share of a tracked bucket's readers' contents agrees with any other share of it. -/
theorem rbrHalves_agree (γ : BNames) (P : BParams) (q : Qp) (rv : RView) (n : GoString) (q' : Qp)
    (v : BktData) (hn : γ.rbD.lookup n ≠ none) :
    rbrHalves (GF := GF) γ P q rv ∗ ghostMapElem γ.rbr n (DFrac.own q') v ⊢
      rbrHalves γ P q rv ∗ ghostMapElem γ.rbr n (DFrac.own q') v ∗ ⌜rvBkt P rv n = v⌝ := by
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.mp hn
  unfold rbrHalves
  iintro ⟨Hs, Hc⟩
  icases (BigSepM.bigSepM_lookup_acc
    (Φ := fun k (_ : Unit) => ghostMapElem (GF := GF) γ.rbr k (DFrac.own q.half) (rvBkt P rv k))
    (m := γ.rbD) (i := n) (x := u) hu).1 $$ Hs with ⟨He, Hs⟩
  icombine He Hc gives %Hag
  ihave Hs := Hs $$ He
  iframe Hs Hc
  ipureintro; exact Hag.2

/-- **The readers' law** (A1 of `auth-schema-srv`, D4, 2026-11-17): a reader holding `readTx`'s read
lock at the readers' state `rv` and a share of a claimed bucket's readers' contents `v`: the reader sees
`v` there (`rvBkt`: every key's value, absent keys absent). (Not for `ConcurrentReadTx`'s copy, which a
commit can leave stale: `nonissues/etcd-backend-read-buffer-cache-stale-after-commit.md`.) -/
theorem rtHeldFN_rbRd (γ : BNames) (P : BParams) (b rtx : Loc) {nm : DBNames} (rv : RView) (p : Qp) (n : GoString)
    (q : Qp) (v : BktData) :
    rtHeldFN (GF := GF) γ P b rtx nm rv p ∗ rbRd γ n q v ⊢
      rtHeldFN γ P b rtx nm rv p ∗ rbRd γ n q v ∗ ⌜rvBkt P rv n = v⌝ := by
  unfold rtHeldFN rtResAt rtRest rtCore clnPart rbRd
  iintro ⟨⟨%rt, %rd, %H, %L, #Hrt, Hrl, ⟨%m, %Pb, %cm, Hrb, %Hok, Hcm, Hview, Hrd, Hrvs,
    Hcur, ⟨Hcln, %Hcl, Hrbr, Hhkc⟩, Hhist, Hrtxf, Hwgf, %Hf, #Hha, #Hcv, Hpo, #Hauth, Hiv, #Hfk⟩, %Hrtx, Hcr⟩,
    %Hn, Hc⟩
  icases rbrHalves_agree γ P sync.rfrac rv n q.half v Hn $$ [$Hrbr $Hc] with ⟨Hrbr, Hc, %Heq⟩
  isplitl [Hrt Hrl Hrb Hcm Hview Hrd Hrvs Hcur Hcln Hrbr Hhkc Hhist Hrtxf Hwgf Hpo Hiv Hcr]
  · iexists rt, rd, H, L
    iframe Hrt Hrl Hcr
    isplitl
    · iexists m, Pb, cm
      iframe; iframe #
      ipureintro; exact ⟨Hok, Hcl, Hf⟩
    ipureintro; exact Hrtx
  iframe Hc
  isplitr
  · ipureintro; exact Hn
  ipureintro; exact Heq

/-- **A share of a claimed bucket's readers' contents splits.** -/
theorem rbRd_frac (γ : BNames) (n : GoString) (q1 q2 : Qp) (v : BktData) :
    rbRd (GF := GF) γ n (q1 + q2) v ⊣⊢ iprop(rbRd γ n q1 v ∗ rbRd γ n q2 v) := by
  unfold rbRd
  rw [Qp_half_add]
  constructor
  · iintro ⟨%Hn, H⟩
    icases ((ghostMapElem_fractional n γ.rbr v).fractional q1.half q2.half).1 $$ H with ⟨H1, H2⟩
    isplitl [H1]
    · iframe H1; ipureintro; exact Hn
    · iframe H2; ipureintro; exact Hn
  · iintro ⟨⟨%Hn, H1⟩, ⟨-, H2⟩⟩
    iframe
    isplitr
    · ipureintro; exact Hn
    iapply ((ghostMapElem_fractional n γ.rbr v).fractional q1.half q2.half).2
    iframe

/-- Two shares of a claimed bucket's readers' contents agree. -/
theorem rbRd_agree (γ : BNames) (n : GoString) (q1 q2 : Qp) (v1 v2 : BktData) :
    rbRd (GF := GF) γ n q1 v1 ∗ rbRd γ n q2 v2 ⊢ ⌜v1 = v2⌝ := by
  unfold rbRd
  iintro ⟨⟨-, H1⟩, ⟨-, H2⟩⟩
  icombine H1 H2 gives %Hag
  ipureintro; exact Hag.2

/-- The same of `rtHeldN`. -/
theorem rtHeldN_fkRd (γ : BNames) (P : BParams) (b rtx : Loc) {nm : DBNames} (rv : RView) :
    rtHeldN (GF := GF) γ P b rtx nm rv ⊢ rtHeldN γ P b rtx nm rv ∗ fkRd γ P rv :=
  rtHeldFN_fkRd γ P b rtx rv _

/-- **The read law of the compaction keys' flag**: with the client's half at `0`, a reader's
state with a lower bound has no compaction key. -/
theorem fkRd_abs (γ : BNames) (P : BParams) (rv : RView) :
    fkOwn (GF := GF) γ 0 ∗ fkRd γ P rv ⊢ fkOwn γ 0 ∗ ⌜fkAbsRv P rv⌝ := by
  unfold fkRd fkRdF fkOwn
  iintro ⟨⟨Ho, Hd⟩, ⟨%f, %w, #Hlb, -, %Hf0⟩, -⟩
  ihave %Hv := monoNatLbOwn_valid γ.fk _ 0 f $$ Ho Hlb
  have hf : f = 0 := by have := Hv.2; omega
  iframe Ho Hd
  ipureintro; exact Hf0.1.1 hf

/-- **The read law of the compaction keys' values at the open** (the M2 storage plan's items
27/29, 2026-10-30): with the client's half of the flag still at its value `n` at the open (over
data whose compaction keys held `v`, `fkOpen`), a reader's state holds `v` there. -/
theorem fkRd_open (γ : BNames) (P : BParams) (rv : RView) (n : Nat) (v : FkVals) :
    fkOwn (GF := GF) γ n ∗ fkOpen γ n v ∗ fkRd γ P rv ⊢ fkOwn γ n ∗ ⌜fkValRv P v rv⌝ := by
  unfold fkRd fkRdF fkOwn fkOpen fkVR
  iintro ⟨⟨Ho, Hd⟩, ⟨%w, #Hv⟩, ⟨%f, %g, #Hlb, #Hg, %Hf⟩, -⟩
  ihave %Hle := monoNatLbOwn_valid γ.fk _ n f $$ Ho Hlb
  ihave %Hag := dghostVar_agree γ.fkv ((w, n, v) : FkG) DFrac.discard g DFrac.discard $$ Hv Hg
  subst Hag
  iframe Ho Hd
  ipureintro; exact Hf.2 Hle.2

/-- **The read law of the open-value keys' values at the open** (claim tie step 4, G1(a), ledger
2026-12-08; `fkRd_open`'s): with the client's half of their flag still at its value `n` at the open
(over data whose open-value keys held `d`, `okOpen`), a reader's state holds `d` there. -/
theorem okRd_open (γ : BNames) (P : BParams) (rv : RView) (n : Nat) (d : OkVals) :
    okOwn (GF := GF) γ n ∗ okOpen γ n d ∗ okRd γ P rv ⊢ okOwn γ n ∗ ⌜okValRv P d rv⌝ := by
  unfold okRd okOwn okOpen
  iintro ⟨Ho, #Hv, %f, %g, #Hlb, #Hg, %Hf⟩
  ihave %Hle := monoNatLbOwn_valid γ.okf _ n f $$ Ho Hlb
  ihave %Hag := dghostVar_agree γ.okv ((n, d) : Nat × OkVals) DFrac.discard (g.1, g.2) DFrac.discard $$ Hv Hg
  obtain ⟨g1, g2⟩ := g
  simp only [Prod.mk.injEq] at Hag
  obtain ⟨rfl, rfl⟩ := Hag
  iframe Ho
  ipureintro; exact Hf Hle.2

/-- A held shared read transaction's reader bound of the open-value keys (`rtHeldN_fkRd`'s). -/
theorem rtHeldN_okRd (γ : BNames) (P : BParams) (b rtx : Loc) {nm : DBNames} (rv : RView) :
    rtHeldN (GF := GF) γ P b rtx nm rv ⊢ rtHeldN γ P b rtx nm rv ∗ okRd γ P rv := by
  iintro Hh
  icases rtHeldN_fkRd γ P b rtx rv $$ Hh with ⟨Hh, #Hr⟩
  ihave #Hok := fkRd_okRd γ P rv $$ Hr
  iframe Hh Hok

/-- **The read law of the compaction keys' bit** (question 4, 2026-10-29): with the bit `true`, a
reader's state holds only well-formed values at the compaction keys. -/
theorem fkRd_wf (γ : BNames) (P : BParams) (rv : RView) :
    fkV (GF := GF) γ true ∗ fkRd γ P rv ⊢ ⌜fkWfRv P rv⌝ := by
  unfold fkRd fkRdF fkV fkVR
  iintro ⟨⟨%h, %n, %v, #Ht⟩, ⟨%f, %g, -, #Hw, %Hf⟩, -⟩
  ihave %Hag := dghostVar_agree γ.fkv (((true, h), n, v) : FkG) DFrac.discard g DFrac.discard $$ Ht Hw
  subst Hag
  ipureintro; exact Hf.1.2.1 rfl

/-- **The read law of the hook values' bit** (the backend-model predicate stage, 2026-12-05): with
the bit `true`, a reader's state holds only well-formed values at the hook's own keys. -/
theorem hvRd_wf (γ : BNames) (P : BParams) (rv : RView) :
    hvV (GF := GF) γ true ∗ fkRd γ P rv ⊢ ⌜hvWfRv P rv⌝ := by
  unfold fkRd fkRdF hvV fkVR
  iintro ⟨⟨%w, %n, %v, #Ht⟩, ⟨%f, %g, -, #Hw, %Hf⟩, -⟩
  ihave %Hag := dghostVar_agree γ.fkv (((w, true), n, v) : FkG) DFrac.discard g DFrac.discard $$ Ht Hw
  subst Hag
  ipureintro; exact Hf.1.2.2 rfl

/-- `fkRd_abs` with the flag alone (`fkFlag`, mvcc's M3). -/
theorem fkRd_absF (γ : BNames) (P : BParams) (rv : RView) :
    fkFlag (GF := GF) γ 0 ∗ fkRd γ P rv ⊢ fkFlag γ 0 ∗ ⌜fkAbsRv P rv⌝ := by
  unfold fkRd fkRdF fkFlag
  iintro ⟨Ho, ⟨%f, %w, #Hlb, -, %Hf0⟩, -⟩
  ihave %Hv := monoNatLbOwn_valid γ.fk _ 0 f $$ Ho Hlb
  have hf : f = 0 := by have := Hv.2; omega
  iframe Ho
  ipureintro; exact Hf0.1.1 hf

/-- `fkRd_open` with the flag alone (`fkFlag`, mvcc's M3). -/
theorem fkRd_openF (γ : BNames) (P : BParams) (rv : RView) (n : Nat) (v : FkVals) :
    fkFlag (GF := GF) γ n ∗ fkOpen γ n v ∗ fkRd γ P rv ⊢ fkFlag γ n ∗ ⌜fkValRv P v rv⌝ := by
  unfold fkRd fkRdF fkFlag fkOpen fkVR
  iintro ⟨Ho, ⟨%w, #Hv⟩, ⟨%f, %g, #Hlb, #Hg, %Hf⟩, -⟩
  ihave %Hle := monoNatLbOwn_valid γ.fk _ n f $$ Ho Hlb
  ihave %Hag := dghostVar_agree γ.fkv ((w, n, v) : FkG) DFrac.discard g DFrac.discard $$ Hv Hg
  subst Hag
  iframe Ho
  ipureintro; exact Hf.2 Hle.2

/-- The two together: with the client's half at `0`, a held shared read transaction's state has
no compaction key. -/
theorem rtHeldFN_fk (γ : BNames) (P : BParams) (b rtx : Loc) {nm : DBNames} (rv : RView) (p : Qp) :
    fkOwn (GF := GF) γ 0 ∗ rtHeldFN γ P b rtx nm rv p ⊢
      fkOwn γ 0 ∗ rtHeldFN γ P b rtx nm rv p ∗ ⌜fkAbsRv P rv⌝ := by
  iintro ⟨Ho, Hh⟩
  icases rtHeldFN_fkRd γ P b rtx rv p $$ Hh with ⟨Hh, #Hr⟩
  icases fkRd_abs γ P rv $$ [$Ho $Hr] with ⟨Ho, %Ha⟩
  iframe Ho Hh
  ipureintro; exact Ha

/-- **A held shared read transaction lends a share `p2` of bbolt's transaction, with no open
share** (its interval is live: `rtHeldFN`'s `rtx ≠ Loc.null`; the backend-auth-split stage's decision
1): another reader of the same snapshot reads its bytes with it (`txBytes_acc`; the restore plan's
R5b). -/
theorem rtHeldFN_lend' (γ : BNames) (P : BParams) (b rtx : Loc) {nm : DBNames} (rv : RView) (p1 p2 : Qp) :
    rtHeldFN (GF := GF) γ P b rtx nm rv (p1 + p2) ⊢
      rtHeldFN γ P b rtx nm rv p1 ∗ txLive rtx nm p2 (bbolt.TxView.ro rv.1) := by
  iintro Hh
  unfold rtHeldFN rtResAt rtRest rtCore rtIntv
  icases Hh with ⟨%rt, %rd, %H, %L, #Hrt, Hrl, ⟨%m, %Pb, %cm, Hrb, %Hok, Hcm, Hview, Hrd, Hrvs,
    Hcur, Hcln, Hhist, Hrtxf, Hwgf, %Hf, #Hha, #Hcv, Hpo, #Hauth, Hiv, #Hfk⟩, %Hrtx, Hcr⟩
  obtain ⟨Hrtx, Hnn, Hnm⟩ := Hrtx
  subst Hnm
  cases hl : rd.live
  · simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hiv with ⟨%Hnull, -⟩
    exact absurd (Hrtx ▸ Hnull) Hnn
  simp only [↓reduceIte]
  icases Hiv with ⟨Hlive, #Hintv, #Hwgi, Hwo, Htk⟩
  icases ((txLive_fractional rd.rtx rd.nm (bbolt.TxView.ro rv.1)).fractional p1 p2).1 $$ Hlive
    with ⟨Hl1, Hl2⟩
  subst Hrtx
  iframe Hl2
  iexists rt, rd, H, L
  iframe Hrt Hrl Hcr
  isplitl
  · iexists m, Pb, cm
    iframe; iframe #
    rw [hl]
    simp only [↓reduceIte]
    iframe; iframe #
    isplitr
    · ipureintro; exact Hok
    ipureintro; exact Hf
  ipureintro; exact ⟨rfl, Hnn, rfl⟩

/-- A held shared read transaction lends a share `p2` of bbolt's transaction (`rtHeldFN_lend'`, the
open share framed). -/
theorem rtHeldFN_lend (γ : BNames) (P : BParams) (b rtx : Loc) {nm : DBNames} (rv : RView) (qo p1 p2 : Qp) :
    rtHeldFN (GF := GF) γ P b rtx nm rv (p1 + p2) ∗ bOpen γ qo ⊢
      rtHeldFN γ P b rtx nm rv p1 ∗ bOpen γ qo ∗ txLive rtx nm p2 (bbolt.TxView.ro rv.1) := by
  iintro ⟨Hh, Ho⟩
  icases rtHeldFN_lend' γ P b rtx rv p1 p2 $$ Hh with ⟨Hh, Hl⟩
  iframe Hh Ho Hl

/-- The lent share back. -/
theorem rtHeldFN_return (γ : BNames) (P : BParams) (b rtx : Loc) {nm : DBNames} (rv : RView) (p1 p2 : Qp) :
    rtHeldFN (GF := GF) γ P b rtx nm rv p1 ∗ txLive rtx nm p2 (bbolt.TxView.ro rv.1) ⊢
      rtHeldFN γ P b rtx nm rv (p1 + p2) := by
  iintro ⟨Hh, Hl2⟩
  unfold rtHeldFN rtResAt rtRest rtCore rtIntv
  icases Hh with ⟨%rt, %rd, %H, %L, #Hrt, Hrl, ⟨%m, %Pb, %cm, Hrb, %Hok, Hcm, Hview, Hrd, Hrvs,
    Hcur, Hcln, Hhist, Hrtxf, Hwgf, %Hf, #Hha, #Hcv, Hpo, #Hauth, Hiv, #Hfk⟩, %Hrtx, Hcr⟩
  obtain ⟨Hrtx, Hnn, Hnm⟩ := Hrtx
  subst Hnm
  subst Hrtx
  iexists rt, rd, H, L
  iframe Hrt Hrl Hcr
  isplitl
  · iexists m, Pb, cm
    iframe; iframe #
    isplitr
    · ipureintro; exact Hok
    isplitr
    · ipureintro; exact Hf
    cases hl : rd.live
    · simp only [hl, Bool.false_eq_true, ↓reduceIte] at *
      iexact Hiv
    · simp only [hl, ↓reduceIte] at *
      icases Hiv with ⟨Hl1, #Hintv, #Hwgi, Hwo, Htk⟩
      ihave Hl := ((txLive_fractional rd.rtx rd.nm (bbolt.TxView.ro rv.1)).fractional p1 p2).2 $$ [Hl1 Hl2]
      · iframe
      iframe; iframe #
  ipureintro; exact ⟨rfl, Hnn, rfl⟩

/-- **A slice a held shared read transaction returned, read, with any share of bbolt's
transaction and no open share** (the interval live, `rtHeldFN_lend'`; the restore plan's R5b, the
backend-auth-split stage's decision 1). -/
theorem rtHeldFN_read' (γ : BNames) (P : BParams) (b rtx : Loc) {nm : DBNames} (rv : RView) (p : Qp)
    (s : GoSlice) (v : GoString) :
    rtHeldFN (GF := GF) γ P b rtx nm rv p ∗ rdB nm rtx s v ⊢
      ∃ dq : DFrac, s ↦*{dq} v ∗ (s ↦*{dq} v -∗ rtHeldFN γ P b rtx nm rv p) := by
  iintro ⟨Hh, #Hs⟩
  have hp : p = p.half + p.half := (Qp.half_add_half p).symm
  rw [hp]
  icases rtHeldFN_lend' γ P b rtx rv p.half p.half $$ Hh with ⟨Hh, Hl⟩
  unfold rdB
  icases Hs with (#Hs | #Hs)
  · iexists DFrac.discard
    iframe #
    iintro _
    iapply rtHeldFN_return γ P b rtx rv p.half p.half $$ [$Hh $Hl]
  icases txBytes_acc rtx nm s v p.half (bbolt.TxView.ro rv.1) $$ [$Hs $Hl] with ⟨%dq, Hsl, Hback⟩
  iexists dq
  iframe Hsl
  iintro Hsl
  ihave Hl := Hback $$ Hsl
  iapply rtHeldFN_return γ P b rtx rv p.half p.half $$ [$Hh $Hl]

/-- A slice a held shared read transaction returned, read, with any share of bbolt's transaction
(`rtHeldFN_read'`, the open share framed). -/
theorem rtHeldFN_read (γ : BNames) (P : BParams) (b rtx : Loc) {nm : DBNames} (rv : RView) (p qo : Qp)
    (s : GoSlice) (v : GoString) :
    rtHeldFN (GF := GF) γ P b rtx nm rv p ∗ bOpen γ qo ∗ rdB nm rtx s v ⊢
      ∃ dq : DFrac, s ↦*{dq} v ∗ (s ↦*{dq} v -∗ rtHeldFN γ P b rtx nm rv p ∗ bOpen γ qo) := by
  iintro ⟨Hh, Ho, Hs⟩
  icases rtHeldFN_read' γ P b rtx rv p s v $$ [$Hh $Hs] with ⟨%dq, Hsl, Hback⟩
  iexists dq
  iframe Hsl
  iintro Hsl
  iframe Ho
  iapply Hback $$ Hsl

/-- A slice a held shared read transaction returned, read (`rtHeldFN_read`). -/
theorem rtHeldN_read (γ : BNames) (P : BParams) (b rtx : Loc) {nm : DBNames} (rv : RView) (qo : Qp)
    (s : GoSlice) (v : GoString) :
    rtHeldN (GF := GF) γ P b rtx nm rv ∗ bOpen γ qo ∗ rdB nm rtx s v ⊢
      ∃ dq : DFrac, s ↦*{dq} v ∗ (s ↦*{dq} v -∗ rtHeldN γ P b rtx nm rv ∗ bOpen γ qo) := by
  rw [rtHeldN_eq]
  exact rtHeldFN_read γ P b rtx rv sync.rfrac.half qo s v

/-- **The held shared read transaction's state is well formed** (a law: mvcc's bridge used to
unfold `rtHeldN`). -/
theorem rtHeldN_wf (γ : BNames) (P : BParams) (b rtx : Loc) {nm : DBNames} (rv : RView) :
    rtHeldN (GF := GF) γ P b rtx nm rv ⊢ rtHeldN γ P b rtx nm rv ∗ ⌜rv.2.Wf⌝ := by
  unfold rtHeldN rtResAt rtRest rtCore
  iintro ⟨%rt, %rd, %H, %L, #Hrt, Hrl, ⟨%m, %Pb, %cm, Hrb, %Hok, Hcm, Hview, Hrd, Hrvs,
    Hcur, Hcln, Hhist, Hrtxf, Hwgf, %Hf, #Hha, #Hcv, Hpo, #Hauth, Hiv, #Hfk⟩, %Hrtx, Hcr⟩
  isplitl
  · iexists rt, rd, H, L
    iframe; iframe #
    ipureintro; exact ⟨⟨Hok, Hf⟩, Hrtx⟩
  · ipureintro; exact Hf.1

/-- An interval with an open share is live: its transaction is not nil (a stopped one's is, and
the backend stopped, `bOpen_stopped`). -/
theorem rtIntv_live (γ : BNames) (P : BParams) (q : Qp) (rd : RdSt) (cm : GoMap) (D : Data)
    (p qo : Qp) :
    rtIntv (GF := GF) γ P q rd cm D p ∗ bOpen γ qo ⊢
      rtIntv γ P q rd cm D p ∗ bOpen γ qo ∗ ⌜rd.rtx ≠ Loc.null⌝ := by
  iintro ⟨Hiv, Ho⟩
  unfold rtIntv
  cases hl : rd.live
  · simp only [Bool.false_eq_true, ↓reduceIte]
    icases Hiv with ⟨-, #Hst⟩
    iexfalso; iapply bOpen_stopped γ qo $$ [$Ho $Hst]
  · simp only [↓reduceIte]
    icases Hiv with ⟨Hlive, Hrest⟩
    ihave %Hn := txLive_nonnull rd.rtx rd.nm p (bbolt.TxView.ro D) $$ Hlive
    iframe Ho Hlive Hrest
    ipureintro; exact Hn

/-- **What `RLock`'s proof adds** (the backend-auth-split stage's decision 1): `readTx.mu`'s read
side, with an open share, has a live interval. -/
theorem rtResAt_live (γ : BNames) (P : BParams) (rt : Loc) (rd : RdSt) (rv : RView)
    (H : GMap (w64 × Nat) RView) (L : VData) (qo : Qp) :
    rtResAt (GF := GF) γ P rt sync.rfrac rd rv H (L := L) ∗ bOpen γ qo ⊢
      rtResAt γ P rt sync.rfrac rd rv H (L := L) ∗ bOpen γ qo ∗ ⌜rd.rtx ≠ Loc.null⌝ := by
  iintro ⟨HR, Ho⟩
  unfold rtResAt rtRest rtCore
  icases HR with ⟨%m, %Pb, %cm, Hrb, %Hok, Hcm, Hview, Hrd, Hrvs, Hcur, Hcln, Hhist, Hrtxf, Hwgf,
    %Hf, #Hha, #Hcv, Hpo, #Hauth, Hiv, #Hfk⟩
  icases rtIntv_live γ P sync.rfrac rd cm rv.1 sync.rfrac.half qo $$ [$Hiv $Ho] with ⟨Hiv, Ho, %Hn⟩
  iframe Ho
  isplitl
  · iexists m, Pb, cm
    iframe; iframe #
    ipureintro; exact ⟨Hok, Hf⟩
  ipureintro; exact Hn

/-- A slice a concurrent read transaction returned, read. -/
theorem crtSnap_read (γ : BNames) (P : BParams) (b crt rtx : Loc) {nm : DBNames} (rv : RView) (s : GoSlice)
    (v : GoString) :
    crtSnap (GF := GF) γ P b crt rtx nm rv ∗ rdB nm rtx s v ⊢
      ∃ dq : DFrac, s ↦*{dq} v ∗ (s ↦*{dq} v -∗ crtSnap γ P b crt rtx nm rv) := by
  iintro ⟨Hc, #Hs⟩
  unfold rdB
  icases Hs with (#Hs | #Hs)
  · iexists DFrac.discard
    iframe #
    iintro _
    iframe
  unfold crtSnap rdShare
  icases Hc with ⟨%m, %Pb, %cm, %tm, %wg, %γw, %γo, %γt, %k, %q, %rt, #Hrt, #Htm, Hrb, #Hrtx,
    #Hcm, #Htm', #Hwg, Hown, #Hg, ⟨Hlive, Hrc⟩, #Hintv, #Hwgi, %Hwf⟩
  icases txBytes_acc rtx nm s v q (bbolt.TxView.ro rv.1) $$ [$Hs $Hlive] with ⟨%dq, Hsl, Hback⟩
  iexists dq
  iframe Hsl
  iintro Hsl
  ihave Hlive := Hback $$ Hsl
  iexists m, Pb, cm, tm, wg, γw, γo, γt, k, q, rt
  iframe; iframe #
  ipureintro; exact Hwf

/-! ## A single key's range -/

theorem bktEnts_sorted (m : BktData) : entsSorted (bktEnts m) := by
  unfold bktEnts
  have hn : ((m.toList.mergeSort entLe).map Prod.fst).Nodup :=
    (((List.mergeSort_perm m.toList entLe).map Prod.fst).nodup_iff).2 (GMap.toList_keys_nodup m)
  have hle := mergeSort_pairwise m.toList
  rw [List.Nodup, List.pairwise_map] at hn
  unfold entsSorted
  refine (hle.and hn).imp (fun ⟨h1, h2⟩ => ?_)
  rcases strLt_total h1 with e | e
  · exact absurd e.symm h2
  · exact e

theorem lastVal_bktEnts (m : BktData) (k : GoString) : lastVal (bktEnts m) k = m.lookup k := by
  unfold bktEnts
  rw [lastVal_mergeSort, lastVal_eq_filter]
  have hle := filter_key_length_le (GMap.toList_keys_nodup m) k
  cases h : m.lookup k with
  | none =>
    have : m.toList.filter (keyIs k) = [] := by
      apply List.filter_eq_nil_iff.2
      intro e he
      have := (GMap.mem_toList m e.1 e.2).1 he
      simp only [keyIs, decide_eq_true_eq]
      intro hk; rw [← hk] at h
      rw [show m !! e.1 = m.lookup e.1 from rfl, h] at this; cases this
    rw [this]; rfl
  | some v =>
    have hmem : (k, v) ∈ m.toList.filter (keyIs k) := by
      apply List.mem_filter.2
      refine ⟨(GMap.mem_toList m k v).2 h, by simp [keyIs]⟩
    generalize hf : m.toList.filter (keyIs k) = f at hle hmem
    match f, hle, hmem with
    | [x], _, hm =>
      simp only [List.mem_singleton] at hm
      subst hm; rfl

/-- A single key's lookup in sorted entries, as `Range` and the cursor loop find it. -/
theorem single_sorted (es : List Ent) (kb : GoString) (h : entsSorted es) :
    (match es.dropWhile (fun e => decide (strLt e.1 kb)) with
      | [] => []
      | e :: _ => if e.1 = kb then [e] else []) =
    (match lastVal es kb with
      | some v => [(kb, v)]
      | none => []) := by
  induction es with
  | nil => rfl
  | cons a t ih =>
    have ht : entsSorted t := (List.pairwise_cons.1 h).2
    have hall : ∀ y ∈ t, strLt a.1 y.1 := (List.pairwise_cons.1 h).1
    rw [lastVal_cons]
    by_cases hlt : strLt a.1 kb
    · rw [List.dropWhile_cons, _root_.decide_eq_true hlt]
      simp only [ite_true]
      rw [ih ht]
      have : ¬ a.1 = kb := fun he => go.goStringLt_irrefl _ (he ▸ hlt)
      simp only [this, ite_false, Option.or_none]
    · rw [List.dropWhile_cons, _root_.decide_eq_false hlt]
      simp only [Bool.false_eq_true, ite_false]
      have hnone : lastVal t kb = none := by
        apply lastVal_eq_none
        intro e he hek
        have := hall e he
        rw [hek] at this
        rcases strLt_total hlt with h1 | h1
        · rw [h1] at this; exact go.goStringLt_irrefl _ this
        · exact go.goStringLt_asymm h1 this
      rw [hnone, Option.none_or]
      by_cases hk : a.1 = kb
      · simp only [hk, ite_true]
        cases a; simp only at hk; subst hk; rfl
      · simp only [hk, ite_false]

theorem bbRange_single (es : List Ent) (kb : GoString) (lim : w64) (h : entsSorted es) :
    bbRange es kb [] lim = (match lastVal es kb with | some v => [(kb, v)] | none => []) := by
  rw [← single_sorted es kb h]
  unfold bbRange
  split <;> simp_all

theorem cursorRange_single (es : List Ent) (kb : GoString) (lim : w64) (h : entsSorted es) :
    cursorRange es kb [] lim = (match lastVal es kb with | some v => [(kb, v)] | none => []) := by
  rw [← single_sorted es kb h]
  unfold cursorRange seekIdx
  simp only [ite_true]
  have hd : ∀ l : List Ent, l.drop (l.takeWhile (fun e => decide (strLt e.1 kb))).length =
      l.dropWhile (fun e => decide (strLt e.1 kb)) := by
    intro l
    induction l with
    | nil => rfl
    | cons a t ih =>
      simp only [List.takeWhile_cons, List.dropWhile_cons]
      split <;> simp [ih]
  rw [hd es]
  cases es.dropWhile (fun e => decide (strLt e.1 kb)) with
  | nil => rfl
  | cons e rest =>
    rw [List.takeWhile_cons]
    by_cases he : e.1 = kb
    · simp [he]
    · simp [he]

/-- A single key's range (no end key) of a read transaction's state: the key's entry in the
readers' view, if any (the bucket of the table, the read buffer canonical). -/
theorem rtRange_single (P : BParams) (rv : RView) (bi : BucketInfo) (kb : GoString) (limit : w64)
    (hb : P.has bi) (hR : rv.2.Wf) :
    rtRange rv bi kb [] limit =
      (match vOf P rv bi.name kb with | some v => [(kb, v)] | none => []) := by
  have hs : entsSorted (bkOf rv.2.bks bi.id) := by
    unfold bkOf
    cases h : rv.2.bks.lookup bi.id with
    | none => exact entsSorted_nil
    | some es => exact hR bi.id es h
  have hvOf : vOf P rv bi.name kb =
      (lastVal (bkOf rv.2.bks bi.id) kb).or (dget rv.1 bi.name kb) := by
    unfold vOf ovB
    unfold BParams.has at hb
    rw [hb]; rfl
  unfold rtRange
  simp only [show rangeLimit [] limit = W64 1 from rfl]
  rw [bbRange_single _ _ _ hs, hvOf]
  cases hl : lastVal (bkOf rv.2.bks bi.id) kb with
  | some v => rfl
  | none =>
    simp only [List.length_nil, Option.none_or]
    rw [if_neg (by decide), cursorRange_single _ _ _ (bktEnts_sorted _), lastVal_bktEnts,
      List.append_nil]
    unfold bktOf dget
    cases rv.1.lookup bi.name <;> rfl

/-! ## The clients' lemmas at the interval's names, whatever they are (#92 landing 1)

A client holds `rtHeld`/`rtHeldF`/`rtHeldBL`, the names existential (`readTx.mu`'s layout `γ.rd`, or the batch
lock's half of `γ.inm`, pins them); the lemmas above are at the names (`rtHeldN`, ...). A read of the bytes of a
slice the held transaction returned is at its names: a client opens the existential (`rtHeldFN_read`). -/

/-- A held read at its names is one at some names. -/
theorem rtHeld_intro (γ : BNames) (P : BParams) (b rtx : Loc) {nm : DBNames} (rv : RView) :
    rtHeldN (GF := GF) γ P b rtx nm rv ⊢ rtHeld γ P b rtx rv := by
  unfold rtHeld
  iintro H
  iexists nm
  iexact H

theorem rtHeldF_intro (γ : BNames) (P : BParams) (b rtx : Loc) {nm : DBNames} (rv : RView) (p : Qp) :
    rtHeldFN (GF := GF) γ P b rtx nm rv p ⊢ rtHeldF γ P b rtx rv p := by
  unfold rtHeldF
  iintro H
  iexists nm
  iexact H

theorem rtHeldBL_intro (γ : BNames) (P : BParams) (b rtx : Loc) {nm : DBNames} (rv : RView) :
    rtHeldBLN (GF := GF) γ P b rtx nm rv ⊢ rtHeldBL γ P b rtx rv := by
  unfold rtHeldBL
  iintro H
  iexists nm
  iexact H

theorem rtHeld_lift (γ : BNames) (P : BParams) (b rtx : Loc) (rv : RView) {X Y : IProp GF}
    (h : ∀ nm, rtHeldN (GF := GF) γ P b rtx nm rv ∗ X ⊢ rtHeldN γ P b rtx nm rv ∗ Y) :
    rtHeld (GF := GF) γ P b rtx rv ∗ X ⊢ rtHeld γ P b rtx rv ∗ Y := by
  unfold rtHeld
  iintro ⟨⟨%nm, H⟩, HX⟩
  icases h nm $$ [$H $HX] with ⟨H, HY⟩
  iframe HY
  iexists nm
  iexact H

theorem rtHeldF_lift (γ : BNames) (P : BParams) (b rtx : Loc) (rv : RView) (p : Qp) {X Y : IProp GF}
    (h : ∀ nm, rtHeldFN (GF := GF) γ P b rtx nm rv p ∗ X ⊢ rtHeldFN γ P b rtx nm rv p ∗ Y) :
    rtHeldF (GF := GF) γ P b rtx rv p ∗ X ⊢ rtHeldF γ P b rtx rv p ∗ Y := by
  unfold rtHeldF
  iintro ⟨⟨%nm, H⟩, HX⟩
  icases h nm $$ [$H $HX] with ⟨H, HY⟩
  iframe HY
  iexists nm
  iexact H

theorem rtHeld_lift0 (γ : BNames) (P : BParams) (b rtx : Loc) (rv : RView) {Y : IProp GF}
    (h : ∀ nm, rtHeldN (GF := GF) γ P b rtx nm rv ⊢ rtHeldN γ P b rtx nm rv ∗ Y) :
    rtHeld (GF := GF) γ P b rtx rv ⊢ rtHeld γ P b rtx rv ∗ Y := by
  unfold rtHeld
  iintro ⟨%nm, H⟩
  icases h nm $$ H with ⟨H, HY⟩
  iframe HY
  iexists nm
  iexact H

theorem rtHeldF_lift0 (γ : BNames) (P : BParams) (b rtx : Loc) (rv : RView) (p : Qp) {Y : IProp GF}
    (h : ∀ nm, rtHeldFN (GF := GF) γ P b rtx nm rv p ⊢ rtHeldFN γ P b rtx nm rv p ∗ Y) :
    rtHeldF (GF := GF) γ P b rtx rv p ⊢ rtHeldF γ P b rtx rv p ∗ Y := by
  unfold rtHeldF
  iintro ⟨%nm, H⟩
  icases h nm $$ H with ⟨H, HY⟩
  iframe HY
  iexists nm
  iexact H

theorem rtHeld_view (γ : BNames) (P : BParams) (b rtx : Loc) (rv : RView) (q : Qp) (vd : VData) :
    rtHeld (GF := GF) γ P b rtx rv ∗ bView γ q vd ⊢
      rtHeld γ P b rtx rv ∗ bView γ q vd ∗ thinV γ (vData P rv) vd :=
  rtHeld_lift γ P b rtx rv (fun _ => rtHeldN_view γ P b rtx rv q vd)

theorem rtHeld_clean (γ : BNames) (P : BParams) (b rtx : Loc) (rv : RView) (q : Qp) (vd : VData) :
    rtHeld (GF := GF) γ P b rtx rv ∗ bViewC γ q vd true ⊢
      rtHeld γ P b rtx rv ∗ bViewC γ q vd true ∗ ⌜rbClean P rv.2⌝ ∗ thinV γ (vData P rv) vd :=
  rtHeld_lift γ P b rtx rv (fun _ => rtHeldN_clean γ P b rtx rv q vd)

theorem rtHeld_hkc (γ : BNames) (P : BParams) (b rtx : Loc) (rv : RView)
    (d : GMap (GoString × GoString) GoString) :
    rtHeld (GF := GF) γ P b rtx rv ∗ hkcOwn γ d ⊢
      rtHeld γ P b rtx rv ∗ hkcOwn γ d ∗ ⌜d = hkData P rv.1⌝ :=
  rtHeld_lift γ P b rtx rv (fun _ => rtHeldN_hkc γ P b rtx rv d)

theorem rtHeldBL_hkc (γ : BNames) (P : BParams) (b rtx : Loc) (rv : RView)
    (d : GMap (GoString × GoString) GoString) :
    rtHeldBL (GF := GF) γ P b rtx rv ∗ hkcOwn γ d ⊢
      rtHeldBL γ P b rtx rv ∗ hkcOwn γ d ∗ ⌜d = hkData P rv.1 ∧ hkRdV P rv⌝ := by
  unfold rtHeldBL
  iintro ⟨⟨%nm, H⟩, HX⟩
  icases rtHeldBLN_hkc γ P b rtx rv d (nm := nm) $$ [$H $HX] with ⟨H, HY⟩
  iframe HY
  iexists nm
  iexact H

theorem rtHeld_safe (γ : BNames) (P : BParams) (b rtx : Loc) (rv : RView) :
    rtHeld (GF := GF) γ P b rtx rv ⊢ rtHeld γ P b rtx rv ∗ ⌜safeRv P rv⌝ :=
  rtHeld_lift0 γ P b rtx rv (fun _ => rtHeldN_safe γ P b rtx rv)

theorem rtHeld_sizes (γ : BNames) (P : BParams) (b rtx : Loc) (rv : RView) (n : GoString) (id : w64) :
    rtHeld (GF := GF) γ P b rtx rv ⊢ rtHeld γ P b rtx rv ∗
      ⌜(bktOf rv.1 n).size < 2 ^ 61 ∧ (bkOf rv.2.bks id).length < 2 ^ 61⌝ :=
  rtHeld_lift0 γ P b rtx rv (fun _ => rtHeldN_sizes γ P b rtx rv n id)

theorem rtHeldF_fkRd (γ : BNames) (P : BParams) (b rtx : Loc) (rv : RView) (p : Qp) :
    rtHeldF (GF := GF) γ P b rtx rv p ⊢ rtHeldF γ P b rtx rv p ∗ fkRd γ P rv :=
  rtHeldF_lift0 γ P b rtx rv p (fun _ => rtHeldFN_fkRd γ P b rtx rv p)

theorem rtHeldF_rbRd (γ : BNames) (P : BParams) (b rtx : Loc) (rv : RView) (p : Qp) (n : GoString)
    (q : Qp) (v : BktData) :
    rtHeldF (GF := GF) γ P b rtx rv p ∗ rbRd γ n q v ⊢
      rtHeldF γ P b rtx rv p ∗ rbRd γ n q v ∗ ⌜rvBkt P rv n = v⌝ :=
  rtHeldF_lift γ P b rtx rv p (fun _ => rtHeldFN_rbRd γ P b rtx rv p n q v)

theorem rtHeld_fkRd (γ : BNames) (P : BParams) (b rtx : Loc) (rv : RView) :
    rtHeld (GF := GF) γ P b rtx rv ⊢ rtHeld γ P b rtx rv ∗ fkRd γ P rv :=
  rtHeld_lift0 γ P b rtx rv (fun _ => rtHeldN_fkRd γ P b rtx rv)

theorem rtHeld_okRd (γ : BNames) (P : BParams) (b rtx : Loc) (rv : RView) :
    rtHeld (GF := GF) γ P b rtx rv ⊢ rtHeld γ P b rtx rv ∗ okRd γ P rv :=
  rtHeld_lift0 γ P b rtx rv (fun _ => rtHeldN_okRd γ P b rtx rv)

theorem rtHeldF_fk (γ : BNames) (P : BParams) (b rtx : Loc) (rv : RView) (p : Qp) :
    fkOwn (GF := GF) γ 0 ∗ rtHeldF γ P b rtx rv p ⊢
      fkOwn γ 0 ∗ rtHeldF γ P b rtx rv p ∗ ⌜fkAbsRv P rv⌝ := by
  unfold rtHeldF
  iintro ⟨HX, %nm, H⟩
  icases rtHeldFN_fk γ P b rtx rv p (nm := nm) $$ [$HX $H] with ⟨HX, H, HY⟩
  iframe HX HY
  iexists nm
  iexact H

theorem rtHeld_wf (γ : BNames) (P : BParams) (b rtx : Loc) (rv : RView) :
    rtHeld (GF := GF) γ P b rtx rv ⊢ rtHeld γ P b rtx rv ∗ ⌜rv.2.Wf⌝ :=
  rtHeld_lift0 γ P b rtx rv (fun _ => rtHeldN_wf γ P b rtx rv)

end lemmas

end backend
end EtcdGrove
end Perennial
