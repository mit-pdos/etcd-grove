/-
Lean-first (no Rocq counterpart).

`gprot` — **a persistent lower bound of a protocol state's history** (#68 H2b, helper gl).

`psLb γ σ`: the persistent elements of every history map of `σ` (`GMapOf`'s `□ ∀ k v, ⌜f k = some v⌝ →
k ↪□ v`, `GLb`), a lower bound of its committed log, every server's term and durable prefix as lower
bounds (`termLb`, `durLb`), and `σ`'s fixed parameters. It is what a client keeps of a state it read
(`psLb_now`), and it bounds every later state from below on the history: opening the invariant at a later
state `σ'` gives `GrowsH σ σ'` (`proto/GrowsH.lean`; `Grows` without the receipts' bounds and the
early-vote clause, which no persistent fact witnesses).

It says nothing of a server's log, vote or an upper bound of its term (not monotone, or monotone the
other way): the antithesis refinement's link for those is per server (`notes/hraft-antithesis-h2-refinement.md`
§4, "The σ link").
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.gprot.Laws
public import Dsverify.Proof.github_com.hashicorp.raft.proto.GrowsH

@[expose] public section

set_option linter.unusedVariables false
set_option linter.deprecated false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std

namespace github_com.hashicorp.raft
namespace gprot

open proto

/-! ## Pure: a log whose entries are another's is its prefix -/

theorem prefix_of_ent {A B : RLog} (h : ∀ k e, ent A k = some e → ent B k = some e) : A <+: B := by
  have hget : ∀ i (hi : i < A.length), B[i]? = some A[i] := by
    intro i hi
    have := h (i + 1) A[i] (by unfold ent; simp [hi])
    unfold ent at this
    simpa using this
  have hlen : A.length ≤ B.length := by
    rcases Nat.eq_zero_or_pos A.length with h0 | hpos
    · omega
    · have := hget (A.length - 1) (by omega)
      have := (List.getElem?_eq_some_iff.mp this).1
      omega
  refine List.prefix_iff_eq_take.mpr ?_
  apply List.ext_getElem?
  intro i
  by_cases hi : i < A.length
  · rw [List.getElem?_take_of_lt hi, hget i hi, List.getElem?_eq_getElem hi]
  · rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none (by simp; omega)]

section lb
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-! ## A history map's persistent elements -/

section glb
variable {K V : Type} [DecidableEq K] [Pos.Countable K] [Pos.Countable V]

/-- **Every entry of `f` is an element of the map `γn`** (persistent): `GMapOf γn f`'s persistent part. -/
def GLb (γn : GName) (f : K → Option V) : IProp GF := iprop(□ (∀ k v, ⌜f k = some v⌝ → k ↪[γn]□ v))

instance GLb_persistent (γn : GName) (f : K → Option V) : Persistent (GLb (GF := GF) γn f) := by
  unfold GLb; infer_instance

theorem GMapOf_glb (γn : GName) (f : K → Option V) :
    GMapOf (GF := GF) γn f ⊢ GMapOf γn f ∗ GLb γn f := by
  unfold GMapOf GLb
  iintro ⟨%m, %hm, Ha, #Hf⟩
  isplitl [Ha]
  · iexists m; isplitr; · ipureintro; exact hm
    iframe; iexact Hf
  · iexact Hf

/-- The authority at `g` extends every entry `GLb` holds of `f`. -/
theorem GMapOf_glb_le (γn : GName) (f g : K → Option V) :
    GMapOf (GF := GF) γn g ∗ GLb γn f ⊢ GMapOf γn g ∗ ⌜∀ k v, f k = some v → g k = some v⌝ := by
  unfold GMapOf GLb
  iintro ⟨⟨%m, %hm, Ha, #Hg⟩, #Hf⟩
  by_cases hall : ∀ k v, f k = some v → g k = some v
  · isplitl [Ha]
    · iexists m; isplitr; · ipureintro; exact hm
      iframe Ha; iexact Hg
    · ipureintro; exact hall
  · obtain ⟨k, hk⟩ := Classical.not_forall.mp hall
    obtain ⟨v, hv⟩ := Classical.not_forall.mp hk
    have h1 : f k = some v := Classical.byContradiction fun h => hv (fun h' => absurd h' h)
    have h2 : g k ≠ some v := fun h => hv (fun _ => h)
    ihave #Hk := Hf $$ %k %v %h1
    icombine Ha Hk gives %h
    exfalso
    apply h2
    rw [← hm]; exact h

end glb

/-! ## The servers' lower bounds -/

/-- Every server's term and durable prefix, as lower bounds (persistent). -/
def srvLbs (γ : GNames) (f : SID → SState) : IProp GF :=
  iprop([∗list] j ∈ γ.srvs, termLb γ j (f j).term ∗ durLb γ j (f j).dur.1)

instance srvLbs_persistent (γ : GNames) (f : SID → SState) : Persistent (srvLbs (GF := GF) γ f) := by
  unfold srvLbs; infer_instance

theorem srvG_lbs (γ : GNames) (j : SID) (s : SState) :
    srvG (GF := GF) γ j s ⊢ srvG γ j s ∗ (termLb γ j s.term ∗ durLb γ j s.dur.1) := by
  unfold srvG termLb durLb
  iintro ⟨Ht, Hd, Hr⟩
  ihave #H1 := monoNatLbOwn_get _ _ _ $$ Ht
  ihave #H2 := monoNatLbOwn_get _ _ _ $$ Hd
  iframe Ht Hd Hr H1 H2

theorem srvG_lbs_le (γ : GNames) (j : SID) (s : SState) (t d : Nat) :
    srvG (GF := GF) γ j s ∗ (termLb γ j t ∗ durLb γ j d) ⊢ srvG γ j s ∗ ⌜t ≤ s.term ∧ d ≤ s.dur.1⌝ := by
  unfold srvG termLb durLb
  iintro ⟨⟨Ht, Hd, Hr⟩, #H1, #H2⟩
  ihave %h1 := monoNatLbOwn_valid _ _ _ _ $$ Ht H1
  ihave %h2 := monoNatLbOwn_valid _ _ _ _ $$ Hd H2
  iframe Ht Hd Hr
  ipureintro; exact ⟨h1.2, h2.2⟩

theorem srvGs_lbs (γ : GNames) (f : SID → SState) :
    ∀ l : List SID, ([∗list] j ∈ l, srvG (GF := GF) γ j (f j)) ⊢
      ([∗list] j ∈ l, srvG γ j (f j)) ∗ [∗list] j ∈ l, termLb γ j (f j).term ∗ durLb γ j (f j).dur.1
  | [] => by
    iintro H
    isplitl [H]
    · iexact H
    · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2; iempintro
  | j :: l => by
    iintro H
    ihave ⟨Hj, Hl⟩ := BigSepL.bigSepL_cons.1 $$ H
    ihave ⟨Hj, #Hb⟩ := srvG_lbs γ j (f j) $$ Hj
    ihave ⟨Hl, #Hbs⟩ := srvGs_lbs γ f l $$ Hl
    isplitl [Hj Hl]
    · iapply BigSepL.bigSepL_cons.2; iframe Hj Hl
    · iapply BigSepL.bigSepL_cons.2; iframe Hb Hbs

theorem srvGs_lbs_le (γ : GNames) (f g : SID → SState) :
    ∀ l : List SID, ([∗list] j ∈ l, srvG (GF := GF) γ j (g j)) ∗
      ([∗list] j ∈ l, termLb γ j (f j).term ∗ durLb γ j (f j).dur.1) ⊢
      ([∗list] j ∈ l, srvG γ j (g j)) ∗ ⌜∀ j ∈ l, (f j).term ≤ (g j).term ∧ (f j).dur.1 ≤ (g j).dur.1⌝
  | [] => by
    iintro ⟨H, -⟩
    iframe H
    ipureintro; intro j hj; simp at hj
  | j :: l => by
    iintro ⟨H, Hb⟩
    ihave ⟨Hj, Hl⟩ := BigSepL.bigSepL_cons.1 $$ H
    ihave ⟨Hbj, Hbl⟩ := BigSepL.bigSepL_cons.1 $$ Hb
    ihave ⟨Hj, %h1⟩ := srvG_lbs_le γ j (g j) (f j).term (f j).dur.1 $$ [Hj Hbj]
    · iframe Hj Hbj
    ihave ⟨Hl, %h2⟩ := srvGs_lbs_le γ f g l $$ [Hl Hbl]
    · iframe Hl Hbl
    isplitl [Hj Hl]
    · iapply BigSepL.bigSepL_cons.2; iframe Hj Hl
    · ipureintro
      intro x hx
      rcases List.mem_cons.mp hx with h | h
      · subst h; exact h1
      · exact h2 x h

/-! ## The lower bound of a state -/

/-- **A persistent lower bound of the protocol state `σ`**: the persistent elements of each history map
at `σ`, a lower bound of its committed log, its servers' terms and durable prefixes as lower bounds, and
its fixed parameters. -/
def psLb (γ : GNames) (σ : PState) : IProp GF :=
  iprop(GLb γ.leader σ.leader ∗ GLb γ.llog (llogF σ) ∗ GLb γ.len0 (len0F σ) ∗ GLb γ.cand (candF σ) ∗
    GLb γ.votes (votesF σ) ∗ GLb γ.acks (acksF σ) ∗ GLb γ.commits (commitsF σ) ∗ GLb γ.pubs (pubsF σ) ∗
    monoListLbOwn γ.C σ.C ∗ srvLbs γ σ.srv ∗ ⌜σ.srvs = γ.srvs ∧ σ.g = γ.g ∧ σ.cv = γ.cv⌝)

instance psLb_persistent (γ : GNames) (σ : PState) : Persistent (psLb (GF := GF) γ σ) := by
  unfold psLb; infer_instance

/-- The opened invariant's state has its lower bound. -/
theorem InvBody_psLb (γ : GNames) (σ : PState) :
    InvBody (GF := GF) γ σ ⊢ InvBody γ σ ∗ psLb γ σ := by
  unfold InvBody HistG psLb
  iintro ⟨%hg, ⟨Hl, Hll, Hl0, Hc, Hv, Ha, Hcm, Hss, Ho, HC, Hp, Hpm, Hsn⟩, Hs, Hr, Hcc⟩
  ihave ⟨Hl, #B1⟩ := GMapOf_glb γ.leader σ.leader $$ Hl
  ihave ⟨Hll, #B2⟩ := GMapOf_glb γ.llog (llogF σ) $$ Hll
  ihave ⟨Hl0, #B3⟩ := GMapOf_glb γ.len0 (len0F σ) $$ Hl0
  ihave ⟨Hc, #B4⟩ := GMapOf_glb γ.cand (candF σ) $$ Hc
  ihave ⟨Hv, #B5⟩ := GMapOf_glb γ.votes (votesF σ) $$ Hv
  ihave ⟨Ha, #B6⟩ := GMapOf_glb γ.acks (acksF σ) $$ Ha
  ihave ⟨Hcm, #B7⟩ := GMapOf_glb γ.commits (commitsF σ) $$ Hcm
  ihave ⟨Hp, #B8⟩ := GMapOf_glb γ.pubs (pubsF σ) $$ Hp
  ihave #B9 := monoListLbOwn_get _ _ _ $$ HC
  ihave ⟨Hs, #B10⟩ := srvGs_lbs γ σ.srv γ.srvs $$ Hs
  isplitl [Hl Hll Hl0 Hc Hv Ha Hcm Hss Ho HC Hp Hpm Hsn Hs Hr Hcc]
  · iframe; ipureintro; exact hg
  · iframe B1 B2 B3 B4 B5 B6 B7 B8 B9
    unfold srvLbs
    iframe B10
    ipureintro; exact ⟨hg.2.1, hg.2.2.1, hg.2.2.2.1⟩

/-- `ite` into `some`: its condition, and the value. -/
theorem ite_some {p : Prop} [Decidable p] {α : Type} {a b : α} (h : (if p then some a else none) = some b) :
    p ∧ a = b := by
  by_cases hp : p
  · simp only [hp, ↓reduceIte, Option.some.injEq] at h; exact ⟨hp, h⟩
  · simp only [hp, ↓reduceIte, reduceCtorEq] at h

/-- **The opened invariant's state is later than every state of a lower bound** (`GrowsH`). -/
theorem InvBody_psLb_le (γ : GNames) (σ0 σ : PState) :
    InvBody (GF := GF) γ σ ∗ psLb γ σ0 ⊢ InvBody γ σ ∗ ⌜GrowsH σ0 σ⌝ := by
  unfold InvBody HistG psLb
  iintro ⟨⟨%hg, ⟨Hl, Hll, Hl0, Hc, Hv, Ha, Hcm, Hss, Ho, HC, Hp, Hpm, Hsn⟩, Hs, Hr, Hcc⟩,
    #B1, #B2, #B3, #B4, #B5, #B6, #B7, #B8, #B9, #B10, %h0⟩
  ihave ⟨Hl, %e1⟩ := GMapOf_glb_le γ.leader σ0.leader σ.leader $$ [Hl B1]
  · iframe Hl B1
  ihave ⟨Hll, %e2⟩ := GMapOf_glb_le γ.llog (llogF σ0) (llogF σ) $$ [Hll B2]
  · iframe Hll B2
  ihave ⟨Hl0, %e3⟩ := GMapOf_glb_le γ.len0 (len0F σ0) (len0F σ) $$ [Hl0 B3]
  · iframe Hl0 B3
  ihave ⟨Hc, %e4⟩ := GMapOf_glb_le γ.cand (candF σ0) (candF σ) $$ [Hc B4]
  · iframe Hc B4
  ihave ⟨Hv, %e5⟩ := GMapOf_glb_le γ.votes (votesF σ0) (votesF σ) $$ [Hv B5]
  · iframe Hv B5
  ihave ⟨Ha, %e6⟩ := GMapOf_glb_le γ.acks (acksF σ0) (acksF σ) $$ [Ha B6]
  · iframe Ha B6
  ihave ⟨Hcm, %e7⟩ := GMapOf_glb_le γ.commits (commitsF σ0) (commitsF σ) $$ [Hcm B7]
  · iframe Hcm B7
  ihave ⟨Hp, %e8⟩ := GMapOf_glb_le γ.pubs (pubsF σ0) (pubsF σ) $$ [Hp B8]
  · iframe Hp B8
  ihave %e9 := mono_list_auth_lb_valid _ _ _ _ $$ HC B9
  ihave ⟨Hs, %e10⟩ := srvGs_lbs_le γ σ0.srv σ.srv γ.srvs $$ [Hs B10]
  · unfold srvLbs; iframe Hs B10
  iframe
  isplitr
  · ipureintro; exact hg
  ipureintro
  obtain ⟨hs0, hg0, hc0⟩ := h0
  obtain ⟨-, hs, hgg, hcv, -⟩ := hg
  refine ⟨by rw [hs, hs0], ⟨by rw [hgg, hg0], by rw [hcv, hc0]⟩, e1, fun T => ⟨?_, ?_⟩,
    fun c T x h => e4 (c, T) x h, fun j T x h => e5 (j, T) x h, fun j T m h => ?_,
    fun T k p h => ?_, e9.2, fun i hi => ?_, fun i hi => ?_, fun T k h => ?_⟩
  · exact prefix_of_ent (fun k e h => e2 (T, k) e h)
  · intro hT
    have := e3 T (σ0.len0 T) (by unfold len0F; rw [if_pos hT])
    unfold len0F at this
    exact (ite_some this).2
  · have := e6 (j, T, m) () (by unfold acksF; split <;> trivial)
    unfold acksF at this
    split at this
    · assumption
    · cases this
  · have := e7 (T, k, p) () (by unfold commitsF; split <;> trivial)
    unfold commitsF at this
    split at this
    · assumption
    · cases this
  · rw [hs0] at hi
    exact (e10 i hi).1
  · rw [hs0] at hi
    exact (e10 i hi).2
  · have := e8 (T, k) () (by unfold pubsF; split <;> trivial)
    unfold pubsF at this
    split at this
    · assumption
    · cases this

/-! ## The laws -/

/-- **A lower bound of now** (anywhere the invariant's mask is available). -/
theorem psLb_get (E : CoPset) (hE : ↑gprotN ⊆ E) (γ : GNames) :
    Inv (GF := GF) γ ⊢ |={E}=> ∃ σ, ⌜GInv γ σ⌝ ∗ psLb γ σ := by
  have h := Inv_read γ E hE (emp : IProp GF) iprop(∃ σ, ⌜GInv γ σ⌝ ∗ psLb γ σ) (fun σ => by
    iintro ⟨Hb, -⟩
    ihave ⟨Hb, #Hlb⟩ := InvBody_psLb γ σ $$ Hb
    unfold InvBody
    icases Hb with ⟨%hg, Hb⟩
    isplitl [Hb]
    · iframe Hb; ipureintro; exact hg
    · iexists σ; iframe Hlb; ipureintro; exact hg)
  refine Entails.trans ?_ h
  iintro #Hinv
  iframe Hinv

/-- **Now, from a lower bound**: the current state `σ` (its `GInv`, so `PInv σ`) is later than `σ0`
(`GrowsH`), with its own lower bound. A snapshot: the state moves on once the invariant is closed. -/
theorem psLb_now (E : CoPset) (hE : ↑gprotN ⊆ E) (γ : GNames) (σ0 : PState) :
    Inv (GF := GF) γ ∗ psLb γ σ0 ⊢ |={E}=> ∃ σ, ⌜GInv γ σ ∧ GrowsH σ0 σ⌝ ∗ psLb γ σ := by
  apply Inv_read γ E hE (psLb γ σ0) iprop(∃ σ, ⌜GInv γ σ ∧ GrowsH σ0 σ⌝ ∗ psLb γ σ)
  intro σ
  iintro ⟨Hb, #H0⟩
  ihave ⟨Hb, %hgr⟩ := InvBody_psLb_le γ σ0 σ $$ [Hb H0]
  · iframe Hb H0
  ihave ⟨Hb, #Hlb⟩ := InvBody_psLb γ σ $$ Hb
  unfold InvBody
  icases Hb with ⟨%hg, Hb⟩
  isplitl [Hb]
  · iframe Hb; ipureintro; exact hg
  · iexists σ; iframe Hlb; ipureintro; exact ⟨hg, hgr⟩

/-! ## (#68 H2b, hook R9) Reading the servers' images -/

theorem ImgG_peeks (γ : GNames) (σ : PState) (hnd : γ.srvs.Nodup) (M : SID → Img) :
    ∀ (L : List SID), (∀ j ∈ L, j ∈ γ.srvs) →
      ImgG (GF := GF) γ σ ∗ ([∗list] j ∈ L, imgQ γ j (M j)) ⊢
        ImgG γ σ ∗ ([∗list] j ∈ L, imgQ γ j (M j)) ∗ ⌜∀ j ∈ L, ImgOk σ j (M j)⌝
  | [], _ => by
    iintro ⟨H, Hl⟩; iframe; ipureintro; intro j hj; cases hj
  | a :: L, hL => by
    iintro ⟨H, Hl⟩
    ihave ⟨Ha, Hl⟩ := BigSepL.bigSepL_cons.1 $$ Hl
    ihave ⟨H, Ha, %ha⟩ := ImgG_peek γ σ hnd a (hL a List.mem_cons_self) (M a) $$ [H Ha]
    · iframe
    ihave ⟨H, Hl, %hl⟩ := ImgG_peeks γ σ hnd M L (fun j hj => hL j (List.mem_cons_of_mem a hj)) $$ [H Hl]
    · iframe
    isplitl [H]; · iexact H
    isplitl [Ha Hl]
    · iapply BigSepL.bigSepL_cons.2; iframe
    ipureintro
    intro j hj
    rcases List.mem_cons.1 hj with rfl | hj
    · exact ha
    · exact hl j hj

/-- **Now, from two lower bounds, with the images of the servers `L`**: the current state is later than
`σ0` and `σ1`, and each quarter `imgQ j (M j)` is `j`'s image there (`ImgOk`). -/
theorem psLb_img (E : CoPset) (hE : ↑gprotN ⊆ E) (γ : GNames) (σ0 σ1 : PState) (L : List SID)
    (hL : ∀ j ∈ L, j ∈ γ.srvs) (M : SID → Img) :
    Inv (GF := GF) γ ∗ psLb γ σ0 ∗ psLb γ σ1 ∗ ([∗list] j ∈ L, imgQ γ j (M j)) ⊢ |={E}=>
      ∃ σ, ⌜GInv γ σ ∧ GrowsH σ0 σ ∧ GrowsH σ1 σ ∧ ∀ j ∈ L, ImgOk σ j (M j)⌝ ∗ psLb γ σ ∗
        [∗list] j ∈ L, imgQ γ j (M j) := by
  iintro ⟨#Hinv, #H0, #H1, Hl⟩
  iapply Inv_read γ E hE iprop(psLb γ σ0 ∗ psLb γ σ1 ∗ [∗list] j ∈ L, imgQ γ j (M j))
    iprop(∃ σ, ⌜GInv γ σ ∧ GrowsH σ0 σ ∧ GrowsH σ1 σ ∧ ∀ j ∈ L, ImgOk σ j (M j)⌝ ∗ psLb γ σ ∗
      [∗list] j ∈ L, imgQ γ j (M j))
  · intro σ
    iintro ⟨Hb, #H0, #H1, Hl⟩
    ihave ⟨Hb, %hgr⟩ := InvBody_psLb_le γ σ0 σ $$ [Hb H0]
    · iframe Hb H0
    ihave ⟨Hb, %hgr1⟩ := InvBody_psLb_le γ σ1 σ $$ [Hb H1]
    · iframe Hb H1
    ihave ⟨Hb, #Hlb⟩ := InvBody_psLb γ σ $$ Hb
    unfold InvBody CcfgG
    icases Hb with ⟨%hg, Hh, Hs, Hr, Hm, Him⟩
    ihave ⟨Him, Hl, %himg⟩ := ImgG_peeks γ σ (GInv_nodup γ hg) M L hL $$ [Him Hl]
    · iframe
    isplitl [Hh Hs Hr Hm Him]
    · iframe; ipureintro; exact hg
    · iexists σ
      isplitr; · ipureintro; exact ⟨hg, hgr, hgr1, himg⟩
      isplitr; · iexact Hlb
      iexact Hl
  iframe; iframe #

/-! ## (#68 H2b, helper mg) The bootstrapped state's lower bound -/

/-- A server's ghost state before the invariant gives the lower bounds of its term and (empty) durable
prefix. -/
theorem fullG_lbs (γ : GNames) (i : SID) (s : SState) (hd : s.dur.1 = 0) :
    fullG (GF := GF) s (γ.term i, γ.dur i, γ.srv i, γ.slog i, γ.cidx i) ⊢
      fullG s (γ.term i, γ.dur i, γ.srv i, γ.slog i, γ.cidx i) ∗ (termLb γ i s.term ∗ durLb γ i s.dur.1) := by
  unfold fullG termLb durLb
  iintro ⟨Ht, Hd, Hr⟩
  ihave #H1 := monoNatLbOwn_get _ _ _ $$ Ht
  ihave #H2 := monoNatLbOwn_get _ _ _ $$ Hd
  rw [hd]
  iframe Ht Hd Hr H1 H2

/-- **The bootstrapped state's lower bound** (`psLb` of `init`), from the protocol's state before its
invariant (`alloc_names`'s `allocPre`): what a client that allocates the protocol keeps of its first
state (the traced deployment's start, `examples/antithesis/Start.lean`). -/
theorem allocPre_psLb (γ : GNames) :
    allocPre (GF := GF) γ ⊢ allocPre γ ∗ psLb γ (init γ.srvs γ.g γ.cv) := by
  unfold allocPre HistG psLb
  iintro ⟨⟨Hl, Hll, Hl0, Hc, Hv, Ha, Hcm, Hss, Ho, HC, Hp, Hpm, Hsn⟩, HN, Hcc, HI⟩
  ihave ⟨Hl, #B1⟩ := GMapOf_glb γ.leader _ $$ Hl
  ihave ⟨Hll, #B2⟩ := GMapOf_glb γ.llog _ $$ Hll
  ihave ⟨Hl0, #B3⟩ := GMapOf_glb γ.len0 _ $$ Hl0
  ihave ⟨Hc, #B4⟩ := GMapOf_glb γ.cand _ $$ Hc
  ihave ⟨Hv, #B5⟩ := GMapOf_glb γ.votes _ $$ Hv
  ihave ⟨Ha, #B6⟩ := GMapOf_glb γ.acks _ $$ Ha
  ihave ⟨Hcm, #B7⟩ := GMapOf_glb γ.commits _ $$ Hcm
  ihave ⟨Hp, #B8⟩ := GMapOf_glb γ.pubs _ $$ Hp
  ihave #B9 := monoListLbOwn_get _ _ _ $$ HC
  ihave HN := BigSepL.bigSepL_mono (fun {_ i} _ => fullG_lbs (GF := GF) γ i (initSrv γ.cv γ.g i)
    (by unfold initSrv; split <;> rfl)) $$ HN
  ihave ⟨HN, #B10⟩ := BigSepL.bigSepL_sep_eqv.1 $$ HN
  isplitl [Hl Hll Hl0 Hc Hv Ha Hcm Hss Ho HC Hp Hpm Hsn HN Hcc HI]
  · iframe
  · iframe B1 B2 B3 B4 B5 B6 B7 B8 B9
    rw [show (init γ.srvs γ.g γ.cv).srv = initSrv γ.cv γ.g from rfl]
    unfold srvLbs
    isplit
    · iexact B10
    · ipureintro; exact ⟨rfl, rfl, rfl⟩

end lb

end gprot
end github_com.hashicorp.raft

end Perennial
