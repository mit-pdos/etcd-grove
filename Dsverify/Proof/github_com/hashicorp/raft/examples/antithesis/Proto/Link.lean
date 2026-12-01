/-
Lean-first (no Rocq counterpart).

# #68 H2b: the σ link, per server (`notes/hraft-antithesis-h2-refinement.md` §4, "The σ link")

The invariant's copy `σ` is tied to `gprot`'s state server by server through each server's **image**
(`gprot.Img`, hook R9): the invariant holds the client's quarter of every server's image (`lkC`), each
its image at the copy (`ImgOk`) and its stores' contents as the views hold them (`ImgD`). Raft moves a
server's image only through the client's image law (`iface/Img.lean`'s `imgLaw`), which opens the
invariant: so between two of the invariant's steps no image moves, and any later state of `gprot` keeps
every server (`linkSync`: `LinkSync`).

**The image law** (`ant_imgLaw`): at a store write's commit, the store wrapper has **armed** the write
(`armSlot`: the tracer's view, idle, deposited with its announced write `w`; the store hands raft the
armed token, `antAr`, which raft passes to the law): the law makes the write (`sim_madeH.law`: the copy
moves to `gprot`'s state after raft's step, `i`'s view to its stores after `w`) inside the same atomic
step, and gives raft the made token (`antCl`), which raft hands back to the store; the wrapper then takes
its view back (`ant_disarm`). At `i`'s election the law syncs the copy (`sim_sync.law`). A write under a
snapshot cannot happen (the snapshot store is empty: `hss`).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.antithesis.Proto.Defs
public import Dsverify.Proof.github_com.hashicorp.raft.iface.Img

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace HraftAnt

open Iris Iris.BI HraftCheck HraftSim HraftCollect
open github_com.hashicorp.raft github_com.hashicorp.raft.proto github_com.hashicorp.raft.gprot

/-! ## Pure: images against stores and states -/

section pure
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]

/-- **Server `j`'s image against its stores' contents `d`**: its log, stored term, vote term and stored
candidate. -/
def ImgD (m : Img) (d : Dur) : Prop :=
  m.log = d.log ∧ m.ub = d.term ∧ m.vterm = d.vterm ∧ m.sc = d.vcand

/-- **An announced write, as raft's store call** (`WOp`). -/
def wop : Write → WOp
  | .term t => .setU (go!"CurrentTerm" : List w8) t
  | .vterm t => .setU (go!"LastVoteTerm" : List w8) t
  | .vcand c => .set (go!"LastVoteCand" : List w8) c
  | .store f es => .store f es
  | .del mn mx => .del mn mx

theorem leader_le_term {σ : PState} (hP : PInv σ) {T : Nat} {j : SID} (h : σ.leader T = some j) :
    T ≤ σ.term j := by
  have hc := ((PInv.leaders hP).1 T j h).2.2.2.2.2.2.2.1
  exact ((PInv.votes hP).2.2 j T _ hc).2.2.1

theorem mem_vsetOf {σ : PState} {j : SID} {n T : Nat} {c : SID} :
    (T, c) ∈ vsetOf σ j n ↔ T ≤ n ∧ ∃ L b, σ.votes j T = some (c, L, b) := by
  unfold vsetOf
  simp only [List.mem_filterMap, List.mem_range]
  constructor
  · rintro ⟨T', hT', h⟩
    cases hv : σ.votes j T' with
    | none => rw [hv] at h; cases h
    | some x =>
      rw [hv] at h
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨c', L, b⟩ := x
      exact ⟨by omega, L, b, hv⟩
  · rintro ⟨hT, L, b, hv⟩
    exact ⟨T, by omega, by rw [hv]; rfl⟩

/-- **Two states with the same image of `j` keep `j`** (`NodeKeeps`), its stores' contents `d` the image's. -/
theorem nodeKeeps_of_img {σ σ' : PState} {j : SID} {m : Img} {d : Dur} (hP' : PInv σ') (hg : GrowsH σ σ')
    (h : ImgOk σ j m) (h' : ImgOk σ' j m) (hd : ImgD m d) : NodeKeeps j d σ σ' := by
  obtain ⟨a1, a2, _, a4, _⟩ := h
  obtain ⟨b1, b2, _, b4, b5⟩ := h'
  refine ⟨by rw [← b1, a1], ?_, by rw [← hd.2.1]; exact b5, by rw [← hd.2.2.1, ← b2]; exact Nat.le_refl _, by rw [← b2, a2]⟩
  intro T hT
  have hT' : σ'.leader T = some j := hg.2.2.1 T j hT
  have hle : T ≤ m.ub := Nat.le_trans (leader_le_term hP' hT') b5
  have hmem : (T, σ.llog T) ∈ m.led := by rw [a4]; exact mem_ledOf.2 ⟨hle, hT, rfl⟩
  rw [b4] at hmem
  exact (mem_ledOf.1 hmem).2.2.symm


/-- `j`'s election moved its image only by led terms: the states keep `j`. -/
theorem nodeKeeps_of_lead {σ σ' : PState} {j : SID} {m m' : Img} {d : Dur} (hP' : PInv σ')
    (hg : GrowsH σ σ') (h : ImgOk σ j m) (h' : ImgOk σ' j m') (hm : m' = { m with led := m'.led })
    (hsub : ∀ x ∈ m.led, x ∈ m'.led) (hd : ImgD m d) : NodeKeeps j d σ σ' := by
  obtain ⟨a1, a2, _, a4, _⟩ := h
  obtain ⟨b1, b2, _, b4, b5⟩ := h'
  have e1 : m'.log = m.log := by rw [hm]
  have e2 : m'.vterm = m.vterm := by rw [hm]
  have e3 : m'.ub = m.ub := by rw [hm]
  refine ⟨by rw [← b1, e1, a1], ?_, by rw [← hd.2.1, ← e3]; exact b5,
    by rw [← hd.2.2.1, ← e2, ← b2]; exact Nat.le_refl _, by rw [← b2, e2, a2]⟩
  intro T hT
  have hT' : σ'.leader T = some j := hg.2.2.1 T j hT
  have hle : T ≤ m.ub := by rw [← e3]; exact Nat.le_trans (leader_le_term hP' hT') b5
  have hmem : (T, σ.llog T) ∈ m.led := by rw [a4]; exact mem_ledOf.2 ⟨hle, hT, rfl⟩
  have hmem' := hsub _ hmem
  rw [b4] at hmem'
  exact (mem_ledOf.1 hmem').2.2.symm

/-- The stores after the write, against the image after raft's step. -/
theorem imgD_step {m m' : Img} {d : Dur} {w : Write} (hd : ImgD m d) (hs : ImgStep (.w (wop w)) m m') :
    ImgD m' (w.apply d) := by
  obtain ⟨d1, d2, d3, d4⟩ := hd
  cases w with
  | term t =>
    simp only [wop, ImgStep, if_true] at hs
    subst hs; exact ⟨d1, rfl, d3, d4⟩
  | vterm t =>
    simp only [wop, ImgStep] at hs
    rw [if_pos trivial] at hs
    obtain ⟨hs, _, _⟩ := hs
    rw [hs]; exact ⟨d1, d2, rfl, d4⟩
  | vcand c =>
    simp only [wop, ImgStep, if_true] at hs
    subst hs; exact ⟨d1, d2, d3, rfl⟩
  | store f es =>
    simp only [wop, ImgStep] at hs
    obtain ⟨hs, _⟩ := hs
    rw [hs]; exact ⟨by simp [Write.apply, d1], d2, d3, d4⟩
  | del mn mx =>
    simp only [wop, ImgStep] at hs
    rw [hs]; exact ⟨by simp [Write.apply, d1], d2, d3, d4⟩

/-- **Raft's step for `i`'s write `w` made `MadeOk`**, the other servers' images unchanged (the copy `σ`
read at the same images, `M`; `M'` after the step). -/
theorem madeOk_of_img {σ σ' : PState} {ids : List SID} {M M' : SID → Img} {i : SID} {w : Write} {d : Dur}
    (hP : PInv σ) (hP' : PInv σ') (hg : GrowsH σ σ') (hsrvs : σ.srvs = ids)
    (hM : ∀ j ∈ ids, ImgOk σ j (M j)) (hM' : ∀ j ∈ ids, ImgOk σ' j (M' j))
    (hoth : ∀ j, j ≠ i → M' j = M j) (hi : i ∈ ids) (hs : ImgStep (.w (wop w)) (M i) (M' i))
    (hd : ImgD (M i) d) : MadeOk σ σ' i w d := by
  have hdi := imgD_step hd hs
  obtain ⟨o1, o2, o3, o4, o5⟩ := hM i hi
  obtain ⟨n1, n2, n3, n4, n5⟩ := hM' i hi
  have hsrvs' : σ'.srvs = ids := by rw [hg.1, hsrvs]
  -- the led lists of `i` before and after
  have hled : (M' i).led = (M i).led ∨ (∃ f es, w = .store f es ∧
      (M' i).led = (M i).led.map (fun x => if x.1 = (M i).ub then (x.1, x.2 ++ es) else x)) := by
    cases w with
    | store f es =>
      simp only [wop, ImgStep] at hs
      rcases hs.2 with h | h
      · exact Or.inl h
      · exact Or.inr ⟨f, es, rfl, h⟩
    | term t =>
      simp only [wop, ImgStep, if_true] at hs; rw [hs]; exact Or.inl rfl
    | vterm t =>
      simp only [wop, ImgStep] at hs
      rw [if_pos trivial] at hs
      rw [hs.1]; exact Or.inl rfl
    | vcand c =>
      simp only [wop, ImgStep, if_true] at hs; rw [hs]; exact Or.inl rfl
    | del mn mx =>
      simp only [wop, ImgStep] at hs; rw [hs]; exact Or.inl rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← n1]; exact hdi.1
  · rw [← hdi.2.1]; exact n5
  · show (σ'.srv i).vterm ≤ (w.apply d).vterm
    rw [← n2, hdi.2.2.1]; exact Nat.le_refl _
  · intro T
    -- the leader of `T` in `σ`
    cases hl : σ.leader T with
    | some j =>
      have hj : j ∈ ids := by rw [← hsrvs]; exact ((PInv.leaders hP).1 T j hl).1
      have hle : T ≤ (M j).ub := Nat.le_trans (leader_le_term hP hl) (hM j hj).2.2.2.2
      have hmem : (T, σ.llog T) ∈ (M j).led := by
        rw [(hM j hj).2.2.2.1]; exact mem_ledOf.2 ⟨hle, hl, rfl⟩
      by_cases hji : j = i
      · subst hji
        rcases hled with h | ⟨f, es, hw, h⟩
        · rw [h.symm, n4] at hmem
          exact Or.inl (mem_ledOf.1 hmem).2.2.symm
        · have hm' := List.mem_map_of_mem (f := fun x => if x.1 = (M j).ub then (x.1, x.2 ++ es) else x) hmem
          rw [← h, n4] at hm'
          by_cases hT : T = (M j).ub
          · simp only [hT, if_true] at hm'
            obtain ⟨-, -, he⟩ := mem_ledOf.1 hm'
            refine Or.inr ⟨rfl, ?_, f, es, hw, ?_⟩
            · rw [hT]; exact hd.2.1
            · rw [hT]; exact he.symm
          · simp only [hT, if_false] at hm'
            exact Or.inl (mem_ledOf.1 hm').2.2.symm
      · have e := (hM' j hj).2.2.2.1
        rw [hoth j hji] at e
        rw [e] at hmem
        exact Or.inl (mem_ledOf.1 hmem).2.2.symm
    | none =>
      left
      by_cases h1 : T = 1
      · subst h1; rw [(PInv.gen hP').2.2.2.2.1, (PInv.gen hP).2.2.2.2.1, hg.2.1.1]
      · rw [(PInv.leaders hP).2 T h1 hl]
        cases hl' : σ'.leader T with
        | none => exact (PInv.leaders hP').2 T h1 hl'
        | some j =>
          exfalso
          have hj : j ∈ ids := by rw [← hsrvs']; exact ((PInv.leaders hP').1 T j hl').1
          have hle : T ≤ (M' j).ub := Nat.le_trans (leader_le_term hP' hl') (hM' j hj).2.2.2.2
          have hmem : (T, σ'.llog T) ∈ (M' j).led := by
            rw [(hM' j hj).2.2.2.1]; exact mem_ledOf.2 ⟨hle, hl', rfl⟩
          by_cases hji : j = i
          · subst hji
            rcases hled with h | ⟨f, es, hw, h⟩
            · rw [h, (hM j hj).2.2.2.1] at hmem
              rw [(mem_ledOf.1 hmem).2.1] at hl; cases hl
            · rw [h] at hmem
              obtain ⟨⟨T0, L0⟩, hx, hxe⟩ := List.mem_map.1 hmem
              have hT0 : T0 = T := by
                by_cases hc : T0 = (M j).ub
                · simp only [hc, if_true, Prod.mk.injEq] at hxe; rw [← hxe.1, hc]
                · simp only [hc, if_false, Prod.mk.injEq] at hxe; exact hxe.1
              subst hT0
              rw [(hM j hj).2.2.2.1] at hx
              rw [(mem_ledOf.1 hx).2.1] at hl; cases hl
          · rw [hoth j hji, (hM j hj).2.2.2.1] at hmem
            rw [(mem_ledOf.1 hmem).2.1] at hl; cases hl
  · intro j T hji hv
    cases hv' : σ'.votes j T with
    | none => rfl
    | some x =>
      exfalso
      obtain ⟨c, L, b⟩ := x
      have hj : j ∈ ids := by rw [← hsrvs']; exact ((PInv.votes hP').1 j T c L b hv').1
      have hT : T ≤ (M' j).vterm := by
        rw [(hM' j hj).2.1]; exact ((PInv.votes hP').1 j T c L b hv').2.2.1
      have hmem : (T, c) ∈ (M' j).vset := by
        rw [(hM' j hj).2.2.1]; exact mem_vsetOf.2 ⟨hT, L, b, hv'⟩
      rw [hoth j hji, (hM j hj).2.2.1] at hmem
      obtain ⟨-, L', b', h⟩ := mem_vsetOf.1 hmem
      rw [hv] at h; cases h
  · intro T hw
    subst hw
    simp only [wop, ImgStep] at hs
    rw [if_pos trivial] at hs
    obtain ⟨-, hmem, -⟩ := hs
    rw [n3] at hmem
    obtain ⟨-, L, b, h⟩ := mem_vsetOf.1 hmem
    exact ⟨L, b, by rw [h, hd.2.2.2]⟩

end pure

/-! ## The per-server link in the invariant -/

section link
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- A list of resources indexed by distinct servers: take `i`'s, put back any `G` agreeing elsewhere. -/
theorem sids_acc (ids : List SID) (hnd : ids.Nodup) (i : SID) (hi : i ∈ ids) (F : SID → IProp GF) :
    ([∗list] j ∈ ids, F j) ⊢ F i ∗ ∀ G : SID → IProp GF, ⌜∀ j, j ≠ i → G j = F j⌝ -∗ G i -∗
      [∗list] j ∈ ids, G j := by
  obtain ⟨l1, l2, rfl⟩ := List.append_of_mem hi
  have h1 : i ∉ l1 := by
    intro h; have := (List.nodup_append.mp hnd).2.2 i h i List.mem_cons_self; exact this rfl
  have h2 : i ∉ l2 := (List.nodup_cons.mp (List.nodup_append.mp hnd).2.1).1
  have e : ∀ H : SID → IProp GF, ([∗list] j ∈ l1 ++ i :: l2, H j) ⊣⊢
      ([∗list] j ∈ l1, H j) ∗ H i ∗ [∗list] j ∈ l2, H j :=
    fun H => BigSepL.bigSepL_append.trans (sep_congr .rfl BigSepL.bigSepL_cons)
  have cg : ∀ (l : List SID) (G : SID → IProp GF), (∀ j ∈ l, G j = F j) →
      ([∗list] j ∈ l, F j) ⊢ [∗list] j ∈ l, G j := by
    intro l G h
    induction l with
    | nil => exact .rfl
    | cons a l ih =>
      refine BigSepL.bigSepL_cons.1.trans (Entails.trans (sep_mono ?_ ?_) BigSepL.bigSepL_cons.2)
      · rw [h a List.mem_cons_self]
      · exact ih (fun j hj => h j (List.mem_cons_of_mem a hj))
  rw [(e F).to_eq]
  iintro ⟨H1, Hi, H2⟩
  isplitl [Hi]; · iexact Hi
  iintro %G %hG HG
  rw [(e G).to_eq]
  isplitl [H1]
  · iapply cg l1 G (fun j hj => hG j (fun h => h1 (h ▸ hj))) $$ H1
  isplitl [HG]; · iexact HG
  iapply cg l2 G (fun j hj => hG j (fun h => h2 (h ▸ hj))) $$ H2

/-- **Node `i`'s arm slot** (its tracer's other half): `none`; an armed write `w` (its tracer idle at
`r` with view `v`, `w` announced, both deposited); or the write made (the view after it). -/
abbrev ArmV : Type := Option (Write × Nat × NodeV × Bool)

def armH (γa : SID → GName) (i : SID) (a : ArmV) : IProp GF := ghostVar (γa i) (1 : Qp).half a

/-- (helper tv) **A quarter of node `i`'s slot, idle at `r`**: the arm slot holds one, the tracer keeps the
other while its write is armed, so that the slot it takes back at the disarm is its own (`r`). -/
def slotQ (γ : AntNames) (i : SID) (r : Nat) : IProp GF := ghostVar (γ.slot i) (1 : Qp).half.half (r, false)

/-- (helper tv) **The armed view's record**: report `r` of node `i` was registered to give the view `v` (its
`regF`, persistent), so that the tracer, holding its own registration's record, learns at the disarm that
the view made is its own. -/
def armRec (γ : AntNames) (i : SID) (r : Nat) (v : NodeV) : IProp GF :=
  iprop(∃ x : RegV, regF γ i r x ∗ ⌜x.2.1 = v⌝)

instance armRec_persistent γ i r v : Persistent (armRec (GF := GF) γ i r v) := by
  unfold armRec; infer_instance

theorem slotH_split (γ : AntNames) (i : SID) (r : Nat) :
    slotH (GF := GF) γ i r false ⊣⊢ slotQ γ i r ∗ slotQ γ i r := by
  unfold slotH slotQ
  exact ghostVar_split_half (γ.slot i) (1 : Qp).half (r, false)

def armDep (γ : AntNames) (i : SID) : ArmV → IProp GF
  | none => iprop(True)
  | some (w, r, v, false) => iprop(slotQ γ i r ∗ viewH γ i v ∗ ⌜v.ann = some w⌝ ∗ armRec γ i r v)
  | some (w, r, v, true) => iprop(slotQ γ i r ∗ viewH γ i (madeOf v) ∗ ⌜v.ann = some w⌝ ∗ armRec γ i r v)

def armSlot (γ : AntNames) (γa : SID → GName) (i : SID) : IProp GF :=
  iprop(∃ a : ArmV, armH γa i a ∗ armDep γ i a)

/-- (#68 H2b, helper fc) **Node `i`'s deposit slot**: the write windows' second quarters of raft's pending-write
record (`iface/Img.lean`'s `pwW`) deposited with the client at the writers' flush, each at a pending step, under
a receipt (`antWb`: an element of the ghost map `γ.dep i`, its key below the counter `kc`). -/
def depSlot (γ : AntNames) (i : SID) : IProp GF :=
  iprop(∃ (Md : GMap Nat GName) (kc : Nat), ghostMapAuth (γ.dep i) 1 Md ∗
    ([∗map] _k ↦ g ∈ Md, ∃ p : Pend, ghostVar g (1 : Qp).half.half (some p)) ∗
    ⌜∀ j g, Md.lookup j = some g → j < kc⌝)

/-- (#68 H2b, helper fc) **The receipt of a write window's deposit** (`hk.img.wb`): the deposit slot of node `i`
holds a quarter of the record `g` under it. -/
def antWb (γ : AntNames) (i : SID) (g : GName) : IProp GF := iprop(∃ k : Nat, k ↪[γ.dep i] g)

/-- **The per-server link** (`AntCtx.lk`'s instance): the client's quarter of each
server's image (`M j`, its image at the copy `σ`, its stores' contents those of the views, `D`), and
each server's arm slot and (helper fc) deposit slot. -/
def lkC (γ : AntNames) (γg : GNames) (ids : List SID) (γa : SID → GName) (σ : PState) (D : SID → Dur) :
    IProp GF :=
  iprop((∃ M : SID → Img, ([∗list] j ∈ ids, imgQ γg j (M j)) ∗ ⌜∀ j ∈ ids, ImgOk σ j (M j) ∧ ImgD (M j) (D j)⌝) ∗
    ([∗list] j ∈ ids, armSlot γ γa j) ∗ [∗list] j ∈ ids, depSlot γ j)

instance armH_timeless γa i a : Timeless (armH (GF := GF) γa i a) := by unfold armH; infer_instance
instance armDep_timeless γ i a : Timeless (armDep (GF := GF) γ i a) := by
  rcases a with _ | ⟨w, r, v, _ | _⟩ <;> (unfold armDep; unfold slotQ viewH armRec regF) <;> infer_instance
instance armSlot_timeless γ γa i : Timeless (armSlot (GF := GF) γ γa i) := by
  unfold armSlot; infer_instance
instance depSlot_timeless γ i : Timeless (depSlot (GF := GF) γ i) := by
  unfold depSlot; infer_instance

instance lkC_timeless γ γg ids γa σ D : Timeless (lkC (GF := GF) γ γg ids γa σ D) := by
  unfold lkC
  have h1 : ∀ M : SID → Img, Timeless ([∗list] j ∈ ids, imgQ (GF := GF) γg j (M j)) :=
    fun M => BigSepL.bigSepL_timeless (fun _ => inferInstance)
  have h2 : Timeless ([∗list] j ∈ ids, armSlot (GF := GF) γ γa j) :=
    BigSepL.bigSepL_timeless (fun _ => inferInstance)
  have h3 : Timeless ([∗list] j ∈ ids, depSlot (GF := GF) γ j) :=
    BigSepL.bigSepL_timeless (fun _ => inferInstance)
  infer_instance

theorem psLb_srvs (γg : GNames) (σ : PState) : gprot.psLb (GF := GF) γg σ ⊢ ⌜σ.srvs = γg.srvs⌝ := by
  unfold gprot.psLb
  iintro ⟨-, -, -, -, -, -, -, -, -, -, %h⟩
  ipureintro; exact h.1

/-- **The link's sync law** for `lkC` (`LinkSync`): every server's image unchanged since the copy, any later
state keeps it. -/
theorem lkC_linkSync (ac : AntCtx GF) (γa : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa)
    (hids : ac.γg.srvs = ac.ids) (hmask : ↑gprotN ⊆ ac.linkMask) : LinkSync ac := by
  intro E σ σ1 D hE
  rw [hlk]
  unfold lkC
  iintro ⟨#Hg, #Hlb, #Hlb1, ⟨%M, Hq, %hM⟩, Harm⟩
  ihave %hs := psLb_srvs ac.γg σ $$ Hlb
  imod gprot.psLb_img E (fun p hp => hE p (hmask p hp)) ac.γg σ σ1 ac.ids (fun j hj => by rw [hids]; exact hj) M
    $$ [Hg Hlb Hlb1 Hq] with ⟨%σ', %h, #Hlb', Hq⟩
  · iframe; iframe #
  obtain ⟨hgi, hg, hg1, hM'⟩ := h
  imodintro
  iexists σ'
  isplitr
  · ipureintro
    refine ⟨hgi, hg, hg1, fun j hj => ?_⟩
    have hj' : j ∈ ac.ids := by rw [← hids, ← hs]; exact hj
    exact nodeKeeps_of_img hgi.1 hg (hM j hj').1 (hM' j hj') (hM j hj').2
  isplitr; · iexact Hlb'
  iframe Harm
  iexists M; iframe Hq
  ipureintro; exact fun j hj => ⟨hM' j hj, (hM j hj).2⟩


/-! ## The image law of the traced deployment -/

/-- **The store's evidence of an announced write** (`hk.img.ar`): the tracer's half of its arm slot, armed
with a write `w` that is the store call `op`. -/
def antAr (γa : SID → GName) (i : SID) (op : WOp) : IProp GF :=
  iprop(∃ (w : Write) (r : Nat) (v : NodeV), ⌜wop w = op⌝ ∗ armH γa i (some (w, r, v, false)))

/-- **The evidence that the write was made** (`hk.img.cl`), which raft hands back to the store. -/
def antCl (γa : SID → GName) (i : SID) (op : WOp) : IProp GF :=
  iprop(∃ (w : Write) (r : Nat) (v : NodeV), ⌜wop w = op⌝ ∗ armH γa i (some (w, r, v, true)))

/-- The invariant at `X`, its per-server link open (`ac.lk = lkC`). -/
theorem antAt_lk (ac : AntCtx GF) (γa : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa) (X : AntSt) :
    antAt (GF := GF) ac X ⊣⊢ ghostVar ac.γ.coll (1 : Qp).half (X.nodes, X.S) ∗ ghostMapAuth ac.γ.tok 1 X.Tm ∗
      ghostMapAuth ac.γ.cp 1 X.Cm ∗ tokAll ac.γ X.Tm ∗ ⌜antPure ac X⌝ ∗ gprot.psLb ac.γg X.σ ∗
      lkC ac.γ ac.γg ac.ids γa X.σ (durs X.V) ∗ ([∗list] k ↦ i ∈ ac.ids, nodeAt ac X k i) := by
  unfold antAt antLk; rw [hlk]
  exact ⟨by iintro ⟨H1, H2, H8, H3, H4, ⟨H5, H6⟩, H7⟩; iframe,
         by iintro ⟨H1, H2, H8, H3, H4, H5, H6, H7⟩; iframe⟩

/-- (helper fc) **A deposit**: a window's quarter of the record `g` (at a pending step) into node `i`'s deposit
slot, under a fresh receipt. -/
theorem depSlot_deposit (γ : AntNames) (i : SID) (g : GName) (p : Pend) (E : CoPset) :
    depSlot (GF := GF) γ i ∗ ghostVar g (1 : Qp).half.half (some p) ⊢ |={E}=> depSlot γ i ∗ antWb γ i g := by
  iintro ⟨Hs, Hq⟩
  unfold depSlot
  icases Hs with ⟨%Md, %kc, HM, Hm, %hM⟩
  have hfresh : Md.lookup kc = none := by
    cases hk : Md.lookup kc with
    | none => rfl
    | some g' => exact absurd (hM kc g' hk) (Nat.lt_irrefl _)
  imod ghost_map_insert kc g hfresh $$ HM with ⟨HM, Htok⟩
  imodintro
  isplitl [HM Hm Hq]
  · iexists Md.insert kc g, kc + 1
    iframe HM
    isplitl [Hm Hq]
    · iapply (BigSepM.bigSepM_insert (Φ := fun (_ : Nat) (g : GName) =>
        iprop(∃ p : Pend, ghostVar (GF := GF) g (1 : Qp).half.half (some p))) ((gmap_get?_eq Md kc).trans hfresh)).2
      iframe Hm
      iexists p; iexact Hq
    ipureintro
    intro j g' hj
    by_cases hkj : kc = j
    · subst hkj; omega
    · rw [GMap.lookup_insert_ne Md g hkj] at hj
      have := hM j g' hj; omega
  unfold antWb
  iexists kc; iexact Htok

/-- (helper fc) **A receipt redeemed** (at the write's step): the deposited quarter back, with raft's half and the
window's first quarter the record whole. -/
theorem depSlot_take (γ : AntNames) (i : SID) (g : GName) (v : Option Pend) (E : CoPset) :
    depSlot (GF := GF) γ i ∗ ghostVar g (1 : Qp).half v ∗ ghostVar g (1 : Qp).half.half v ∗ antWb γ i g ⊢
      |={E}=> depSlot γ i ∗ ghostVar g 1 v := by
  iintro ⟨Hs, Hh, Hq, Hw⟩
  unfold depSlot antWb
  icases Hs with ⟨%Md, %kc, HM, Hm, %hM⟩
  icases Hw with ⟨%k, Htok⟩
  icombine HM Htok gives %hk'
  have hk := (gmap_get?_eq Md k).trans hk'
  ihave ⟨Hk, Hm⟩ := (BigSepM.bigSepM_delete (Φ := fun (_ : Nat) (g : GName) =>
      iprop(∃ p : Pend, ghostVar (GF := GF) g (1 : Qp).half.half (some p))) hk).1 $$ Hm
  icases Hk with ⟨%p, Hk⟩
  ihave %he := ghostVar_agree g _ _ _ _ $$ Hq Hk
  subst he
  imod ghost_map_delete $$ HM Htok with HM
  ihave Hhh := (ghostVar_split_half g (1 : Qp).half (some p)).2 $$ [Hq Hk]
  · isplitl [Hq]
    · iexact Hq
    · iexact Hk
  ihave Hw := (ghostVar_split_half g 1 (some p)).2 $$ [Hh Hhh]
  · isplitl [Hh]
    · iexact Hh
    · iexact Hhh
  imodintro
  iframe Hw
  iexists Md.delete k, kc
  iframe HM Hm
  ipureintro
  intro j g' hj
  by_cases hkj : k = j
  · subst hkj; rw [GMap.lookup_delete] at hj; cases hj
  · rw [GMap.lookup_delete_ne Md hkj] at hj; exact hM j g' hj

/-- (helper fc) What raft lends at a write's step (`pwW_close`'s), closed through the deposit slot: the record
whole. -/
theorem depSlot_close (hk : RaftHooks GF) (γ : AntNames) (i : SID) (hwb : hk.img.wb = antWb γ) (g : GName)
    (v : Option Pend) (E : CoPset) :
    depSlot (GF := GF) γ i ∗ (ghostVar g 1 v ∨
        (ghostVar g (1 : Qp).half v ∗ ghostVar g (1 : Qp).half.half v ∗ hk.img.wb i g)) ⊢
      |={E}=> depSlot γ i ∗ ghostVar g 1 v := by
  rw [hwb]
  iintro ⟨Hs, (H1 | ⟨Hh, Hq, Hw⟩)⟩
  · imodintro; iframe Hs H1
  · iapply depSlot_take γ i g v E
    iframe Hs Hh Hq Hw

/-- (helper fc) **A writer's deposit** (at its flush): its window's second quarter of the record `g` into node
`i`'s deposit slot, the receipt back. -/
theorem ant_deposit (ac : AntCtx GF) (γa : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa) (E : CoPset)
    (hE : ↑antN ⊆ E) (i : SID) (hi : i ∈ ac.ids) (g : GName) (p : Pend) :
    antInv (GF := GF) ac ∗ ghostVar g (1 : Qp).half.half (some p) ⊢ |={E}=> antWb ac.γ i g := by
  iintro ⟨#Hinv, Hq⟩
  unfold antInv
  imod inv_acc_timeless hE $$ Hinv with ⟨HX, Hclose⟩
  unfold antBody
  icases HX with ⟨%X, HX⟩
  ihave ⟨Hcoll, Htok, Hcp, #Hall, %hp, #Hlb, Hl, Hnodes⟩ := (antAt_lk ac γa hlk X).1 $$ HX
  unfold lkC
  icases Hl with ⟨HM, Harm, Hdp⟩
  ihave ⟨Hdi, Hdcl⟩ := sids_acc ac.ids hp.2.2.2.1 i hi (fun j => depSlot (GF := GF) ac.γ j) $$ Hdp
  imod depSlot_deposit ac.γ i g p (E \ ↑antN) $$ [Hdi Hq] with ⟨Hdi, Hw⟩
  · iframe Hdi Hq
  ihave Hdp := Hdcl $$ %(fun j => depSlot (GF := GF) ac.γ j) %(fun _ _ => rfl) Hdi
  imod Hclose $$ [Hcoll Htok Hcp Hall Hlb HM Harm Hdp Hnodes] with -
  · iexists X
    iapply (antAt_lk ac γa hlk X).2
    iframe Hcoll Htok Hcp Hall Hlb Hnodes
    isplitr; · ipureintro; exact hp
    unfold lkC; iframe HM Harm Hdp
  imodintro
  iexact Hw

/-- **The image law of the traced deployment** (`imgLaw`, hook R9's client side): raft's step of node `i`'s
image happens inside the report protocol's invariant. A write's step (the store's armed token) makes the
write (`sim_madeH.law`); `i`'s election syncs the copy (`sim_sync.law`); a write under a snapshot cannot
happen (the snapshot store is empty). -/
theorem ant_imgLaw (ac : AntCtx GF) (γa : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa)
    (hids : ac.γg.srvs = ac.ids) (hm : sim_madeH.law) (hs : sim_sync.law) (hk : RaftHooks GF)
    (hN : hk.img.N = antN) (har : hk.img.ar = antAr γa) (hcl : hk.img.cl = antCl γa)
    (hwb : hk.img.wb = antWb ac.γ) (ownSS : SnapLatest → IProp GF) (hss : ∀ lat, ownSS lat ⊢ ⌜lat = none⌝) (k : Nat) (i : SID)
    (hik : ac.ids[k]? = some i) :
    antInv (GF := GF) ac ∗ gprot.Inv ac.γg ⊢ imgLaw ac.γg hk ownSS i := by
  iintro ⟨#Hinv, #Hg⟩
  unfold imgLaw
  rw [hN]
  iintro !> %E %e %gp %pv %hE Hpre
  obtain ⟨hNE, hGE⟩ := hE
  have hi : i ∈ ac.ids := List.mem_of_getElem? hik
  rcases e with op | ⟨op, lat⟩ | lat | _
  rotate_left
  · -- a write under a snapshot: the snapshot store is empty
    simp only [imgPre]
    icases Hpre with ⟨-, Hss, %hne⟩
    ihave Hss : ▷ ⌜lat = none⌝ $$ [Hss]
    · inext; iapply hss lat $$ Hss
    imod Hss with %hnone
    exact absurd hnone hne
  · -- a step under a snapshot: likewise
    simp only [imgPre]
    icases Hpre with ⟨Hss, %hne⟩
    ihave Hss : ▷ ⌜lat = none⌝ $$ [Hss]
    · inext; iapply hss lat $$ Hss
    imod Hss with %hnone
    exact absurd hnone hne
  · -- `i`'s election: the copy follows
    unfold antInv
    imod inv_acc_timeless hNE $$ Hinv with ⟨HX, Hclose⟩
    unfold antBody
    icases HX with ⟨%X, HX⟩
    ihave ⟨Hcoll, Htok, Hcp, #Hall, %hp, #Hlb, Hl, Hnodes⟩ := (antAt_lk ac γa hlk X).1 $$ HX
    obtain ⟨hsim, hP, hsrvs, hnd, hlen, htm, hcm, hR⟩ := hp
    unfold lkC
    icases Hl with ⟨⟨%M, Hq, %hM⟩, Harm⟩
    ihave ⟨Hqi, Hqcl⟩ := sids_acc ac.ids hnd i hi (fun j => imgQ (GF := GF) ac.γg j (M j)) $$ Hq
    imodintro
    iexists (M i)
    iframe Hqi
    iintro %m' %hst Hq'
    simp only [ImgStep] at hst
    obtain ⟨hst1, hst2⟩ := hst
    let M' : SID → Img := upd M i m'
    ihave Hq := Hqcl $$ %(fun j => imgQ (GF := GF) ac.γg j (M' j)) %(fun j hj => by simp [M', upd_ne M i j m' hj]) [Hq']
    · simp only [M', upd_same]; iexact Hq'
    imod gprot.psLb_img (E \ ↑antN) hGE ac.γg X.σ X.σ ac.ids (fun j hj => by rw [hids]; exact hj) M'
      $$ [Hg Hlb Hq] with ⟨%σ', %h, #Hlb', Hq⟩
    · iframe; iframe #
    obtain ⟨hgi, hg, -, hM'⟩ := h
    have hkp : ∀ j ∈ X.σ.srvs, NodeKeeps j ((X.V j).dur) X.σ σ' := by
      intro j hj
      rw [hsrvs] at hj
      by_cases hji : j = i
      · subst hji
        have := hM' j hj; simp only [M', upd_same] at this
        exact nodeKeeps_of_lead hgi.1 hg (hM j hj).1 this hst1 hst2 (hM j hj).2
      · have := hM' j hj; simp only [M', upd_ne M i j m' hji] at this
        exact nodeKeeps_of_img hgi.1 hg (hM j hj).1 this (hM j hj).2
    have hsim' := hs ac.cfg X.S X.σ σ' X.V hsim hgi.1 hg hkp
    ihave Hn : [∗list] k ↦ j ∈ ac.ids, nodeAt ac ⟨X.nodes, X.S, σ', X.V, X.Tm, X.Cm⟩ k j $$ [Hnodes]
    · iapply BigSepL.bigSepL_mono ?_ $$ Hnodes
      intro k' y hy
      iintro H
      unfold nodeAt
      icases H with ⟨%x, %hx, H⟩
      iexists x
      isplitr
      · ipureintro; exact hx
      · iapply nodeInv_move ac y x (X.V y) X.σ σ' hg
          (hkp y (by rw [hsrvs]; exact List.mem_of_getElem? hy)) $$ H
    imod Hclose $$ [Hcoll Htok Hcp Hall Hlb' Hq Harm Hn] with -
    · iexists ⟨X.nodes, X.S, σ', X.V, X.Tm, X.Cm⟩
      iapply (antAt_lk ac γa hlk _).2
      iframe Hcoll Htok Hcp Hall Hlb' Hn
      isplitr
      · ipureintro; exact ⟨hsim', hgi.1, by rw [hg.1, hsrvs], hnd, hlen, htm, hcm, runInv_of_ginv ac hgi,
          fun k i x hk hx hr => hR.2 k i x hk hx hr⟩
      unfold lkC
      iframe Harm
      iexists M'; iframe Hq
      ipureintro
      intro j hj
      refine ⟨hM' j hj, ?_⟩
      by_cases hji : j = i
      · subst hji; simp only [M', upd_same]
        obtain ⟨d1, d2, d3, d4⟩ := (hM j hj).2
        rw [hst1]; exact ⟨d1, d2, d3, d4⟩
      · simp only [M', upd_ne M i j m' hji]; exact (hM j hj).2
    imodintro
    simp only [imgPost]; itrivial
  · -- a write's commit: made inside the invariant
    simp only [imgPre, imgPost]
    rw [har, hcl]
    unfold antAr
    icases Hpre with ⟨⟨%w, %r, %v, %hop, Ha⟩, -, Hpw⟩
    ihave Hpw := pwW_close hk i gp pv $$ Hpw
    subst hop
    unfold antInv
    imod inv_acc_timeless hNE $$ Hinv with ⟨HX, Hclose⟩
    unfold antBody
    icases HX with ⟨%X, HX⟩
    ihave ⟨Hcoll, Htok, Hcp, #Hall, %hp, #Hlb, Hl, Hnodes⟩ := (antAt_lk ac γa hlk X).1 $$ HX
    obtain ⟨hsim, hP, hsrvs, hnd, hlen, htm, hcm, hR⟩ := hp
    unfold lkC
    icases Hl with ⟨⟨%M, Hq, %hM⟩, Harm, Hdp⟩
    -- (helper fc) the record whole, the window's deposited quarter (if any) taken back
    ihave ⟨Hdi, Hdcl⟩ := sids_acc ac.ids hnd i hi (fun j => depSlot (GF := GF) ac.γ j) $$ Hdp
    imod depSlot_close hk ac.γ i hwb gp pv (E \ ↑antN) $$ [Hdi Hpw] with ⟨Hdi, Hpw⟩
    · iframe Hdi Hpw
    ihave Hdp := Hdcl $$ %(fun j => depSlot (GF := GF) ac.γ j) %(fun _ _ => rfl) Hdi
    ihave ⟨Hqi, Hqcl⟩ := sids_acc ac.ids hnd i hi (fun j => imgQ (GF := GF) ac.γg j (M j)) $$ Hq
    -- the arm slot: armed with `w`, the tracer's view deposited
    ihave ⟨Hai, Hacl⟩ := sids_acc ac.ids hnd i hi (fun j => armSlot (GF := GF) ac.γ γa j) $$ Harm
    unfold armSlot armH
    icases Hai with ⟨%a, Ha', Hdep⟩
    ihave %hae := ghostVar_agree (γa i) a _ _ _ $$ Ha' Ha
    subst hae
    unfold armDep
    icases Hdep with ⟨Hslot', Hview', %hann, #Hrec⟩
    -- node `i`'s part: idle at `r`, view `v`
    ihave ⟨Hk, Hrest⟩ := BigSepL.bigSepL_lookup_acc_impl (Φ := nodeAt (GF := GF) ac X) hik $$ Hnodes
    ihave ⟨%x, %hx, Hk⟩ := nodeAt_open ac X k i $$ Hk
    unfold nodeInv viewH slotH
    icases Hk with ⟨%n, %r0, %w0, %Rm, Hslot, Htk, Hrm, Hview, %hq, Hc⟩
    unfold slotQ
    ihave %hsl := ghostVar_agree _ _ _ _ _ $$ Hslot Hslot'
    ihave %hvw := ghostVar_agree _ _ _ _ _ $$ Hview Hview'
    simp only [Prod.mk.injEq] at hsl
    obtain ⟨h1, h2⟩ := hsl
    subst r0; subst w0
    imodintro
    iexists (M i)
    iframe Hqi
    iintro %m' %hst Hq'
    icases Hc with (%hw | ⟨%hw, -⟩)
    rotate_left
    · simp at hw
    let M' : SID → Img := upd M i m'
    ihave Hq := Hqcl $$ %(fun j => imgQ (GF := GF) ac.γg j (M' j)) %(fun j hj => by simp [M', upd_ne M i j m' hj]) [Hq']
    · simp only [M', upd_same]; iexact Hq'
    imod gprot.psLb_img (E \ ↑antN) hGE ac.γg X.σ X.σ ac.ids (fun j hj => by rw [hids]; exact hj) M'
      $$ [Hg Hlb Hq] with ⟨%σ', %h, #Hlb', Hq⟩
    · iframe; iframe #
    obtain ⟨hgi, hg, -, hM'⟩ := h
    have hmade : MadeOk X.σ σ' i w (X.V i).dur :=
      madeOk_of_img hP hgi.1 hg hsrvs (fun j hj => (hM j hj).1) hM'
        (fun j hj => by simp [M', upd_ne M i j m' hj]) hi (by simp only [M', upd_same]; exact hst)
        (hM i hi).2
    have hkeep : ∀ j ∈ X.σ.srvs, j ≠ i → NodeKeeps j (X.V j).dur X.σ σ' := by
      intro j hj hji
      rw [hsrvs] at hj
      have := hM' j hj; simp only [M', upd_ne M i j m' hji] at this
      exact nodeKeeps_of_img hgi.1 hg (hM j hj).1 this (hM j hj).2
    have hi' : i ∈ X.σ.srvs := by rw [hsrvs]; exact hi
    have hann' : (X.V i).ann = some w := by rw [hvw]; exact hann
    have hsim' : Sim ac.cfg X.S σ' (madeV X.V i) :=
      hm ac.cfg X.S X.σ σ' X.V i w hsim hgi.1 hi' hann' hg hmade hkeep
    imod ghostVar_update_halves (madeOf v) _ _ _ $$ Hview Hview' with ⟨Hview, Hview'⟩
    imod ghostVar_update_halves (some (w, r, v, true) : ArmV) (γa i) _ _ $$ Ha' Ha with ⟨Ha', Ha⟩
    have hmadeV : madeV X.V i = upd X.V i (madeOf v) := by unfold madeV madeOf; rw [hvw]
    have hsrvs' : σ'.srvs = ac.ids := by rw [hg.1, hsrvs]
    let X' : AntSt := ⟨X.nodes, X.S, σ', upd X.V i (madeOf v), X.Tm, X.Cm⟩
    ihave Hk : nodeInv ac i x (madeOf v) σ' $$ [Hslot Htk Hrm Hview]
    · unfold nodeInv viewH slotH
      iexists n, r, false, Rm
      iframe Hslot Htk Hrm Hview
      isplitr
      · ipureintro
        refine ⟨hq.1, hq.2.1, hq.2.2.1, hq.2.2.2.1, fun h0 => ?_⟩
        have hb := hq.2.2.2.2 h0
        rw [hvw] at hb
        rw [hb] at hann
        simp [bootV] at hann
      ileft
      ipureintro; exact hw
    ihave Hk := nodeAt_mk ac X' k i x (madeOf v) σ' hx (by simp [X']) rfl $$ Hk
    have hmv : ∀ j, j ∈ ac.ids → j ≠ i → GrowsH X.σ σ' ∧ NodeKeeps j (X.V j).dur X.σ σ' := by
      intro j hj hji
      exact ⟨hg, hkeep j (by rw [hsrvs]; exact hj) hji⟩
    ihave #Hf := nodes_frame_move (GF := GF) ac X X' k i hik hnd rfl (fun j hj => upd_ne X.V i j _ hj) hmv
    ihave Hn := Hrest $$ %(nodeAt (GF := GF) ac X') Hf Hk
    ihave Harm := Hacl $$ %(fun j => armSlot (GF := GF) ac.γ γa j) %(fun _ _ => rfl) [Ha' Hslot' Hview']
    · unfold armSlot armH
      iexists (some (w, r, v, true))
      iframe Ha'
      simp only [armDep]
      unfold slotQ viewH
      iframe Hslot' Hview' Hrec
      ipureintro; exact hann
    imod Hclose $$ [Hcoll Htok Hcp Hall Hlb' Hq Harm Hdp Hn] with -
    · iexists X'
      iapply (antAt_lk ac γa hlk X').2
      iframe Hcoll Htok Hcp Hall Hlb' Hn
      isplitr
      · ipureintro
        exact ⟨by show Sim ac.cfg X.S σ' (upd X.V i (madeOf v)); rw [← hmadeV]; exact hsim', hgi.1, hsrvs', hnd, hlen, htm, hcm, runInv_of_ginv ac hgi,
          fun k i x hk hx hr => hR.2 k i x hk hx hr⟩
      unfold lkC
      iframe Harm Hdp
      iexists M'; iframe Hq
      ipureintro
      intro j hj
      refine ⟨hM' j hj, ?_⟩
      show ImgD (M' j) (durs (upd X.V i (madeOf v)) j)
      rw [durs_made X.V i v w hvw hann]
      by_cases hji : j = i
      · subst hji
        simp only [M', upd_same]
        exact imgD_step (hM j hj).2 hst
      · simp only [M', upd_ne M i j m' hji, upd_ne (durs X.V) i j _ hji]; exact (hM j hj).2
    imodintro
    iframe Hpw
    unfold antCl armH
    iexists w, r, v
    iframe Ha
    ipureintro; rfl

/-- **Arming a write** (the store wrapper, before calling its store; the tracer idle after its `Begin`
report, its write `w` announced): its view and a quarter of its slot go into the invariant's arm slot, with
the record of the report that announced it (`armRec`); the tracer keeps the slot's other quarter, the
wrapper the armed token (`antAr`'s). (helper tv: was the whole `idleTok`, which left the tracer no way to
tell, at the disarm, that the view made was its own.) -/
theorem ant_arm (ac : AntCtx GF) (γa : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa) (E : CoPset)
    (hE : ↑antN ⊆ E) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (r : Nat) (v : NodeV) (w : Write)
    (hann : v.ann = some w) :
    antInv (GF := GF) ac ∗ slotQ ac.γ i r ∗ viewH ac.γ i v ∗ armRec ac.γ i r v ∗ armH γa i none ⊢
      |={E}=> armH γa i (some (w, r, v, false)) := by
  iintro ⟨#Hinv, Hs, Hv, #Hrec, Ha⟩
  unfold antInv
  imod inv_acc_timeless hE $$ Hinv with ⟨HX, Hclose⟩
  unfold antBody
  icases HX with ⟨%X, HX⟩
  ihave ⟨Hcoll, Htok, Hcp, #Hall, %hp, #Hlb, Hl, Hnodes⟩ := (antAt_lk ac γa hlk X).1 $$ HX
  unfold lkC
  icases Hl with ⟨HM, Harm, Hdp⟩
  ihave ⟨Hai, Hacl⟩ := sids_acc ac.ids hp.2.2.2.1 i (List.mem_of_getElem? hik)
    (fun j => armSlot (GF := GF) ac.γ γa j) $$ Harm
  unfold armSlot armH
  icases Hai with ⟨%a, Ha', Hdep⟩
  ihave %hae := ghostVar_agree (γa i) a _ _ _ $$ Ha' Ha
  subst hae
  imod ghostVar_update_halves (some (w, r, v, false) : ArmV) (γa i) _ _ $$ Ha' Ha with ⟨Ha', Ha⟩
  ihave Harm := Hacl $$ %(fun j => armSlot (GF := GF) ac.γ γa j) %(fun _ _ => rfl) [Ha' Hs Hv]
  · unfold armSlot armH
    iexists (some (w, r, v, false))
    iframe Ha'
    simp only [armDep]
    iframe Hs Hv Hrec
    ipureintro; exact hann
  imod Hclose $$ [Hcoll Htok Hcp Hall Hlb HM Harm Hdp Hnodes] with -
  · iexists X
    iapply (antAt_lk ac γa hlk X).2
    iframe Hcoll Htok Hcp Hall Hlb Hnodes
    isplitr; · ipureintro; exact hp
    unfold lkC; iframe HM Harm Hdp
  imodintro
  iexact Ha

/-- **Disarming** (the store wrapper, after its store returned the made token): its view back, after
the write, with the slot's quarter and the record (`armRec`) that tie it to the tracer's own. -/
theorem ant_disarm (ac : AntCtx GF) (γa : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa) (E : CoPset)
    (hE : ↑antN ⊆ E) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (r : Nat) (v : NodeV) (w : Write) :
    antInv (GF := GF) ac ∗ armH γa i (some (w, r, v, true)) ⊢ |={E}=>
      armH γa i none ∗ slotQ ac.γ i r ∗ viewH ac.γ i (madeOf v) ∗ armRec ac.γ i r v ∗ ⌜v.ann = some w⌝ := by
  iintro ⟨#Hinv, Ha⟩
  unfold antInv
  imod inv_acc_timeless hE $$ Hinv with ⟨HX, Hclose⟩
  unfold antBody
  icases HX with ⟨%X, HX⟩
  ihave ⟨Hcoll, Htok, Hcp, #Hall, %hp, #Hlb, Hl, Hnodes⟩ := (antAt_lk ac γa hlk X).1 $$ HX
  unfold lkC
  icases Hl with ⟨HM, Harm, Hdp⟩
  ihave ⟨Hai, Hacl⟩ := sids_acc ac.ids hp.2.2.2.1 i (List.mem_of_getElem? hik)
    (fun j => armSlot (GF := GF) ac.γ γa j) $$ Harm
  unfold armSlot armH
  icases Hai with ⟨%a, Ha', Hdep⟩
  ihave %hae := ghostVar_agree (γa i) a _ _ _ $$ Ha' Ha
  subst hae
  unfold armDep
  icases Hdep with ⟨Hs, Hv, %hann, #Hrec⟩
  imod ghostVar_update_halves (none : ArmV) (γa i) _ _ $$ Ha' Ha with ⟨Ha', Ha⟩
  ihave Harm := Hacl $$ %(fun j => armSlot (GF := GF) ac.γ γa j) %(fun _ _ => rfl) [Ha']
  · unfold armSlot armH
    iexists (none : ArmV)
    iframe Ha'
    simp only [armDep]; itrivial
  imod Hclose $$ [Hcoll Htok Hcp Hall Hlb HM Harm Hdp Hnodes] with -
  · iexists X
    iapply (antAt_lk ac γa hlk X).2
    iframe Hcoll Htok Hcp Hall Hlb Hnodes
    isplitr; · ipureintro; exact hp
    unfold lkC; iframe HM Harm Hdp
  imodintro
  isplitl [Ha]; · iexact Ha
  iframe Hs Hv Hrec
  ipureintro; exact hann

end link

end HraftAnt
end EtcdGrove
end Perennial
