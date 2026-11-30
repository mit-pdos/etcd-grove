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

end HraftAnt
end EtcdGrove
end Perennial
