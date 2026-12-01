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

/-- (#68 H2b, helper hu: §12.6.2 I3) **The live epoch survives a made write that is no log write** whose term does not
go down (`SimC.curTerm`). -/
theorem epOk_made {o : Option (Nat × Nat × Nat × Nat)} {d : Dur} {w : Write} (h : EpOk o d)
    (ht : d.term ≤ (w.apply d).term) (hs : ∀ f es, w ≠ .store f es) (hd : ∀ mn mx, w ≠ .del mn mx) :
    EpOk o (w.apply d) := by
  intro e T li lt ho
  rcases w with t | t | c | ⟨f, es⟩ | ⟨mn, mx⟩
  · simp only [Write.apply] at ht ⊢
    rcases h e T li lt ho with h1 | ⟨h1, h2, h3⟩
    · left; omega
    · by_cases htd : t = d.term
      · subst htd; right; exact ⟨h1, h2, h3⟩
      · left; omega
  · exact h e T li lt ho
  · exact h e T li lt ho
  · exact absurd rfl (hs f es)
  · exact absurd rfl (hd mn mx)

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


/-! ### (#68 H2b, helper ha) The reply freeze: the flight state (design (d), `notes/hraft-antithesis-h2-refinement.md` §11)

Per server `i`, the σ link holds (`srvSlot`, beside the arm slot and the deposit slot) the client's half of the tracer's
cell (`cellH`: the response channel of the request in flight, `cellR`'s other half), the other half of the idle token
(`frH`: `flightR` is exclusive, row A2), and the **flight map**: each response channel the set step annotated a request
with (`Ent`: its request, its stage, closed or open, its sent answer's producer token out with a flusher or home). The
stage's exclusive fragment (`γ.fl i`) is raft's `chan` while pending, the answer's wand's once answered, the link's once
sent; the answer's record (`γ.fd i`) is persistent (raft's `done`). **The freeze** (`SlotOk.frz`): once the open entry is
answered, the image's fields the reply reads agree with the answer's (`Frz`), and no deposit is in the slot; an unmade arm
has a deposit in the slot or rewrites the stored term (`SlotOk.arm`). -/

end link

section flightTypes

/-- A request's code (the flight map's values are countable). -/
def netMsgCode : NetMsg → Nat × Pos
  | .ae snd T prev pt ents lci => (0, Pos.Countable.encode (snd, T, prev, pt, ents, lci))
  | .rv c T li lt => (1, Pos.Countable.encode (c, T, li, lt))
  | .pv c T li lt e => (2, Pos.Countable.encode (c, T, li, lt, e))
  | .tn c => (3, Pos.Countable.encode c)
  | .is snd T s st => (4, Pos.Countable.encode (snd, T, s, st))

instance netMsg_countable : Pos.Countable NetMsg :=
  Pos.Countable.ofInjective (fun m => Pos.Countable.encode (netMsgCode m))
    (by
      intro a b h
      have h := Pos.encode_inj h
      cases a <;> cases b <;> (try simp only [netMsgCode, Prod.mk.injEq] at h) <;> (try omega) <;>
        (obtain ⟨-, h⟩ := h; have h := Pos.encode_inj h; simp_all))

/-- A response channel's names, as a tuple. -/
def spscCode (x : SpscNames) : (GName × GName × GName × GName × GName × w64) × GName × GName :=
  ((x.chanName.stateName, x.chanName.offerLockName, x.chanName.offerParkedPropName, x.chanName.offerParkedPredName,
    x.chanName.offerContinuationName, x.chanName.chanCap), x.spscSentName, x.spscRecvName)

theorem spscCode_inj : Function.Injective spscCode := by
  rintro ⟨⟨a1, a2, a3, a4, a5, a6⟩, a7, a8⟩ ⟨⟨b1, b2, b3, b4, b5, b6⟩, b7, b8⟩ h
  simp only [spscCode, Prod.mk.injEq] at h
  obtain ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl⟩ := h
  rfl

instance spscNames_countable : Pos.Countable SpscNames :=
  Pos.Countable.ofInjective (fun x => Pos.Countable.encode (spscCode x)) (fun _ _ h => spscCode_inj (Pos.encode_inj h))

instance spscNames_decEq : DecidableEq SpscNames := fun a b =>
  if h : spscCode a = spscCode b then isTrue (spscCode_inj h) else isFalse (fun e => h (e ▸ rfl))

/-- A flight's stage: pending (raft holds `chan`), answered (raft's `respLaw` made `done`, the answer not yet sent), sent. -/
inductive FSt where
  | pend
  | ans
  | sent
  deriving DecidableEq

def FSt.toNat : FSt → Nat
  | .pend => 0
  | .ans => 1
  | .sent => 2

instance fst_countable : Pos.Countable FSt :=
  Pos.Countable.ofInjective (fun s => Pos.Countable.encode s.toNat)
    (by
      intro a b h
      have h := Pos.encode_inj h
      cases a <;> cases b <;> first | rfl | (simp [FSt.toNat] at h))

/-- **A flight map entry** (the link's record of a response channel): the request, the stage, closed (its flight is
over: the channel's consumer token at one answer received is kept, `usedC`), and (sent and open) the answer's producer
token out with a flusher (`out`: the tracer's half of the cell is kept instead, the stage's fragment is the flusher's
wand's, `flushSent`). -/
structure Ent where
  m : NetMsg
  st : FSt
  cl : Bool
  out : Bool

end flightTypes

section link
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- The tie of server `i` (persistent): raft's pending-write record is named `g`. -/
def tieF (γ : AntNames) (i : SID) (g : GName) : IProp GF := dghostVar (γ.tie i) DFrac.discard (some g)

/-- (#68 H2b, helper he: FC2) The commit tie of server `i` (persistent): raft's commit index ghost is named `g`. -/
def tieCF (γ : AntNames) (i : SID) (g : GName) : IProp GF := dghostVar (γ.tci i) DFrac.discard (some g)

/-- The link's half of node `i`'s cell (the tracer's `cellR`). -/
def cellH (γ : AntNames) (i : SID) (o : Option SpscNames) : IProp GF := ghostVar (γ.cell i) (1 : Qp).half o

/-- A half of node `i`'s idle token (the tracer's `flightR`, exclusive). -/
def frH (γ : AntNames) (i : SID) : IProp GF := ghostVar (γ.fr i) (1 : Qp).half true

/-- A used response channel: its consumer's token at one answer received (the tracer's `chanUsed`). -/
def usedC (γc : SpscNames) : IProp GF := iprop(∃ v : RPCResponse, spscConsumer (V := RPCResponse) γc [v])

/-- **A parked half** of raft's pending-write record at `none` (an answer's, `respLaw`), of the tied name. -/
def parked (γ : AntNames) (i : SID) : IProp GF :=
  iprop(∃ g : GName, ghostVar g (1 : Qp).half (none : Option Pend) ∗ tieF γ i g)

/-- **A deposit** (a writer's window quarter of the tied record, at a pending step). -/
def depE (γ : AntNames) (i : SID) (g : GName) : IProp GF :=
  iprop(∃ p : Pend, ghostVar g (1 : Qp).half.half (some p) ∗ tieF γ i g)

def clB (k : SpscNames) : Bool → IProp GF
  | true => usedC k
  | false => iprop(True)

def stB (γ : AntNames) (i : SID) (k : SpscNames) (m : NetMsg) : FSt → Bool → Bool → IProp GF
  | .pend, false, _ => iprop(True)
  -- (helper he: D1/F1) closed at an error answer: the pending fragment given back (no stale `chan`: §11 C2 is R)
  | .pend, true, _ => iprop(k ↪[γ.fl i] (m, FSt.pend))
  | .ans, _, _ => parked γ i
  | .sent, true, _ => iprop(k ↪[γ.fl i] (m, FSt.sent))
  | .sent, false, true => cellH γ i (some k)
  | .sent, false, false => iprop(k ↪[γ.fl i] (m, FSt.sent) ∗
      ∃ r : RPCResponse, spscProducer (V := RPCResponse) k [r])

/-- **What the link holds of a flight map entry.** -/
def entB (γ : AntNames) (i : SID) (k : SpscNames) (e : Ent) : IProp GF :=
  iprop(clB k e.cl ∗ stB γ i k e.m e.st e.cl e.out)

/-- (#68 H2b, helper he: §12.0 D1) **Half of node `i`'s flight token** (raft's `flight i m` is the half at `some m`). -/
def ftH (γ : AntNames) (i : SID) (o : Option NetMsg) : IProp GF := ghostVar (γ.ft i) (1 : Qp).half o

/-- (D1) The σ link's part of the flight token beside its half: the other half too when no token is out. -/
def ftB (γ : AntNames) (i : SID) : Option NetMsg → IProp GF
  | none => ftH γ i none
  | some _ => iprop(True)

/-- (D1) **A flight token out is of the open entry, pending** (raft holds it from the set step to its answer). -/
def FtOk (f : Option NetMsg) (E : GMap SpscNames Ent) (o : Option SpscNames) : Prop :=
  ∀ mm, f = some mm → ∃ k e, o = some k ∧ E.lookup k = some e ∧ e.st = .pend ∧ e.m = mm

/-- (#68 H2b, helper he: §12.0 D3) **A closed entry's report**: the commit index the reply reported and, for an
append's success reply, its term (the `Tok.reci` minted). -/
abbrev RepV := Nat × Option Nat

/-- (D3) The tokens an append's success reply minted (persistent; held by the σ link beside the report's record): the
node's commit token and the follower's record at the reply's term; nothing kept of another reply. -/
def repB (γ : AntNames) (i : SID) (x : RepV) : IProp GF :=
  match x.2 with
  | some T => iprop(tokF γ (.cidx (nameOf i) (x.1 : Int)) ∗ tokF γ (.reci (T : Int) (x.1 : Int)))
  | none => iprop(True)

/-- An append's success record (`(m, ok, rt, im)` of `γ.fd`). -/
def aeOk (x : NetMsg × Bool × Nat × Img) : Prop :=
  x.2.1 = true ∧ ∃ snd T prev pt ents lci, x.1 = .ae snd T prev pt ents lci

/-- (FC2) The commit lower bound an append's success answer carries (`aeRespQ`), `0` for any other record. -/
def aeLow : NetMsg → Nat
  | .ae _ _ prev _ ents lci => Nat.min lci (prev + ents.length)
  | _ => 0

/-- (D3) **The reports' records**: each of a closed, answered entry (an append's success with its term); every
closed answered entry has one (an entry is closed answered only by its reply's report: an error answer gives the
pending token back, F1). -/
def RpOk (RP : GMap SpscNames RepV) (FD : GMap SpscNames (NetMsg × Bool × Nat × Img)) (E : GMap SpscNames Ent) :
    Prop :=
  (∀ k x, RP.lookup k = some x → ∃ e y, E.lookup k = some e ∧ e.cl = true ∧ FD.lookup k = some y ∧
    (aeOk y → x.2 = some y.2.2.1 ∧ aeLow y.1 ≤ x.1)) ∧
  ∀ k e, E.lookup k = some e → e.cl = true → e.st ≠ .pend → RP.lookup k ≠ none

/-- (#68 H2b, helper hj: §12.2 P-1..P-9) **A quarter of node `i`'s flight pin** (`vfH`'s ghost variable): the deliverer
splits its half at an append's `rpc.recv`, one quarter to the open entry (`vfP`), one kept. -/
def vfQ (γ : AntNames) (i : SID) (o : Option Fact) : IProp GF := ghostVar (γ.vf i) (1 : Qp).half.half o

/-- (helper hj) **What the open entry of the request `m` holds**: for an append, a quarter of the view's flight pin at
its fact (the FSM's apply reads the view's `flight` by it), its sender's leadership token and its sender not `i`
(`AeFolH`'s refutation); nothing for another request. -/
def vfP (γ : AntNames) (i : SID) : NetMsg → IProp GF
  | .ae snd T prev pt ents lci => iprop(vfQ γ i (some (aeFact snd i T prev pt ents lci)) ∗
      tokF γ (.leader (nameOf snd) (T : Int)) ∗ ⌜snd ≠ i⌝)
  | _ => iprop(True)

/-- (helper hj) The request of the open entry (the cell's), if any. -/
def openMsg (E : GMap SpscNames Ent) (o : Option SpscNames) : Option NetMsg :=
  o.bind (fun k => (E.lookup k).map Ent.m)

theorem openMsg_none (E : GMap SpscNames Ent) : openMsg E none = none := rfl

/-- (helper hj) `vfP` of the open entry's request, if any. -/
def vfO (γ : AntNames) (i : SID) : Option NetMsg → IProp GF
  | some m => vfP γ i m
  | none => iprop(True)

/-- (#68 H2b, helper hz: §12.8.f; helper ia) **An entry's TimeoutNow stage** (`tnA`): a TimeoutNow answered (`some
(false, k)`) or sent (`some (true, k)`) on the channel `k`; `none` for any other entry or stage. -/
def taOfM (k : SpscNames) (m : NetMsg) (st : FSt) : Option (Bool × SpscNames) :=
  match m, st with
  | .tn _, .ans => some (false, k)
  | .tn _, .sent => some (true, k)
  | _, _ => none

/-- (helper hz) **The open entry's TimeoutNow stage** (`none` at the idle cell). -/
def taOf (E : GMap SpscNames Ent) (o : Option SpscNames) : Option (Bool × SpscNames) :=
  match o with
  | none => none
  | some k => match E.lookup k with
    | some e => taOfM k e.m e.st
    | none => none

/-- (helper hz) **Half of node `i`'s answered TimeoutNow** (`AntNames.ta`). -/
def taH (γ : AntNames) (i : SID) (a : Option (Bool × SpscNames)) : IProp GF := ghostVar (γ.ta i) (1 : Qp).half a

instance taH_timeless γ i a : Timeless (taH (GF := GF) γ i a) := by unfold taH; infer_instance

theorem taOf_none (E : GMap SpscNames Ent) : taOf E none = none := rfl

theorem taOf_open {E : GMap SpscNames Ent} {k : SpscNames} {e : Ent} (he : E.lookup k = some e) :
    taOf E (some k) = taOfM k e.m e.st := by
  simp only [taOf, he]

/-- An entry moved within its stage class (the same message, the same stage), the others kept. -/
theorem taOf_insert_same {E : GMap SpscNames Ent} {k : SpscNames} {e e' : Ent} (o : Option SpscNames)
    (he : E.lookup k = some e) (hm : taOfM k e'.m e'.st = taOfM k e.m e.st) :
    taOf (E.insert k e') o = taOf E o := by
  rcases o with _ | k'
  · rfl
  · by_cases hk : k = k'
    · subst hk; simp only [taOf, GMap.lookup_insert, he]; exact hm
    · simp only [taOf, GMap.lookup_insert_ne _ _ hk]

theorem taOfM_pend (k : SpscNames) (m : NetMsg) : taOfM k m .pend = none := by
  rcases m with _ | _ | _ | _ | _ <;> rfl

theorem taOfM_other (k : SpscNames) (m : NetMsg) (st : FSt) (hm : ∀ c, m ≠ .tn c) : taOfM k m st = none := by
  rcases m with _ | _ | _ | c | _ <;> first | exact absurd rfl (hm c) | (cases st <;> rfl)

/-- (#68 H2b, helper he: D1, D3) **The slot's extras**: the flight token's other half (`ftH`, `ftB`, `FtOk`) and the
closed entries' reports (`γ.rp`, `repB`, `RpOk`); (helper hj) the open entry's `vfP`; (#68 H2b, helper ia: §12.8.f) the slot's half of the answered
TimeoutNow, at the open entry's stage (`taOf`). -/
def slotX (γ : AntNames) (i : SID) (FD : GMap SpscNames (NetMsg × Bool × Nat × Img)) (E : GMap SpscNames Ent)
    (o : Option SpscNames) : IProp GF :=
  iprop(∃ (f : Option NetMsg) (RP : GMap SpscNames RepV), ftH γ i f ∗ ftB γ i f ∗ ghostMapAuth (γ.rp i) 1 RP ∗
    ([∗map] _k ↦ x ∈ RP, repB γ i x) ∗ vfO γ i (openMsg E o) ∗ taH γ i (taOf E o) ∗ ⌜FtOk f E o ∧ RpOk RP FD E⌝)

/-- (#68 H2b, helper he: §12.0 D2, as a pin) **Half of node `i`'s request in flight as its tracer's view has it**: the
report state's half is at the view's `flight` (`antRV`), the other the delivering goroutine's. -/
def vfH (γ : AntNames) (i : SID) (o : Option Fact) : IProp GF := ghostVar (γ.vf i) (1 : Qp).half o

/-- (helper he) The tracer's extra names at the draw: the pin whole (no request in flight), the commit tie unset. -/
def trX (γ : AntNames) (i : SID) : IProp GF :=
  iprop(ghostVar (γ.vf i) 1 (none : Option Fact) ∗ dghostVar (γ.tci i) (DFrac.own 1) (none : Option GName))

/-- (#68 H2b, helper hu: §12.6.2) **The epoch names at the draw, but the node part's quarter**: raft's half of the live
epoch and the role invariant's quarter (at `none`), the closed and seen counters at `0`, no record. -/
def epXR (γ : AntNames) (i : SID) : IProp GF :=
  iprop(ghostVar (γ.pv i) (1 : Qp).half (none : Option (Nat × Nat × Nat × Nat)) ∗
    ghostVar (γ.pv i) (1 : Qp).half.half (none : Option (Nat × Nat × Nat × Nat)) ∗
    monoNatAuthOwn (γ.pcl i) 1 0 ∗ ghostMapAuth (K := Nat) (V := Nat × Nat × Nat) (γ.prd i) 1 ∅ ∗
    monoNatAuthOwn (γ.psn i) 1 0 ∗ ghostVar (γ.xf i) 1 false ∗
    ghostVar (γ.ta i) (1 : Qp).half (none : Option (Bool × SpscNames)) ∗ ghostVar (γ.fls i) 1 (0 : Nat) ∗
    ghostVar (γ.flo i) 1 (0 : Nat) ∗ ghostVar (γ.xo i) 1 (none : Option SpscNames) ∗
    ghostVar (γ.xm i) (1 : Qp).half (false, false) ∗ ghostVar (γ.rd i) 1 (none : Option SpscNames))

/-- (helper ib: §12.8.f XV) The epoch names with the report state's half of the mirror (`xvH`, at the boot view's). -/
def epX (γ : AntNames) (i : SID) : IProp GF :=
  iprop(epXR γ i ∗ ghostVar (γ.xm i) (1 : Qp).half (false, false))

/-- (helper he) The slot's extra names at the draw: the flight token whole at `none`, no report. -/
def slX0 (γ : AntNames) (i : SID) : IProp GF :=
  iprop(ghostVar (γ.ft i) 1 (none : Option NetMsg) ∗ ghostMapAuth (γ.rp i) 1 (∅ : GMap SpscNames RepV))

/-- **The fields of the image a reply reads** agree (`respFreshImg`'s and `ImgD`'s). -/
def Frz (m im : Img) : Prop := m.ub = im.ub ∧ m.log = im.log ∧ m.vterm = im.vterm ∧ m.sc = im.sc

/-- **The slot's pure invariant** at the image `m`: the arm `a`, the deposits `Md` (keys below `kc`), the flight map's
stages `F` and records `FD`, the entries `E`, the cell `o`. -/
structure SlotOk (m : Img) (a : ArmV) (Md : GMap Nat GName) (kc : Nat) (F : GMap SpscNames (NetMsg × FSt))
    (FD : GMap SpscNames (NetMsg × Bool × Nat × Img)) (E : GMap SpscNames Ent) (o : Option SpscNames) : Prop where
  kc : ∀ j g, Md.lookup j = some g → j < kc
  arm : ∀ w r v, a = some (w, r, v, false) → (∃ j g, Md.lookup j = some g) ∨ w = .term v.dur.term
  fl : ∀ k, F.lookup k = (E.lookup k).map (fun e => (e.m, e.st))
  fdm : ∀ k x, FD.lookup k = some x → ∃ e, E.lookup k = some e ∧ e.m = x.1 ∧ e.st ≠ .pend
  fdn : ∀ k e, E.lookup k = some e → e.st ≠ .pend → FD.lookup k ≠ none
  opn : ∀ k e, E.lookup k = some e → (e.cl = false ↔ o = some k)
  cell : ∀ k, o = some k → E.lookup k ≠ none
  out : ∀ k e, E.lookup k = some e → e.out = true → e.st = .sent ∧ e.cl = false
  frz : ∀ k x, o = some k → FD.lookup k = some x → Frz m x.2.2.2 ∧ ∀ j, Md.lookup j = none

/-- **Node `i`'s slot in the σ link** at its image `m`: its arm slot (the tracer's write armed), its deposit slot (helper
fc: the windows' quarters deposited at the writers' flush, under receipts `antWb`), and (helper ha) its flight state. -/
def srvSlot (γ : AntNames) (γa : SID → GName) (i : SID) (m : Img) : IProp GF :=
  iprop(∃ (a : ArmV) (Md : GMap Nat GName) (kc : Nat) (F : GMap SpscNames (NetMsg × FSt))
      (FD : GMap SpscNames (NetMsg × Bool × Nat × Img)) (E : GMap SpscNames Ent) (o : Option SpscNames),
    armH γa i a ∗ armDep γ i a ∗ ghostMapAuth (γ.dep i) 1 Md ∗ ([∗map] _k ↦ g ∈ Md, depE γ i g) ∗
    ghostMapAuth (γ.fl i) 1 F ∗ ghostMapAuth (γ.fd i) 1 FD ∗ cellH γ i o ∗ frH γ i ∗
    ([∗map] k ↦ e ∈ E, entB γ i k e) ∗ slotX γ i FD E o ∗ ⌜SlotOk m a Md kc F FD E o⌝)

/-- (#68 H2b, helper fc) **The receipt of a write window's deposit** (`hk.img.wb`): the deposit slot of node `i`
holds a quarter of the record `g` under it. -/
def antWb (γ : AntNames) (i : SID) (g : GName) : IProp GF := iprop(∃ k : Nat, k ↪[γ.dep i] g)

/-- (helper ha) **What an arm needs** (row K2): its deposit's receipt (read: the deposit is in the slot until the write's
step), or, a write with no deposit (`NewRaft`'s rewrite of the stored term, `stWin`'s third disjunct), the stored term
rewritten (row K7: the step leaves the image unchanged). -/
def armEv (γ : AntNames) (i : SID) (w : Write) (v : NodeV) : Option GName → IProp GF
  | some g => antWb γ i g
  | none => iprop(⌜w = .term v.dur.term⌝)

/-- (helper ha) What a writer carries to its arm: its deposit's receipt (`some g`), or nothing (`none`, a rewrite of the
stored term, whose fact the report gives). -/
def armR (γ : AntNames) (i : SID) : Option GName → IProp GF
  | some g => antWb γ i g
  | none => iprop(True)

/-- **The per-server link** (`AntCtx.lk`'s instance): the client's quarter of each server's image (`M j`, its image at
the copy `σ`, its stores' contents those of the views, `D`), and each server's slot at its image. -/
def lkC (γ : AntNames) (γg : GNames) (ids : List SID) (γa : SID → GName) (σ : PState) (D : SID → Dur) :
    IProp GF :=
  iprop(∃ M : SID → Img, ([∗list] j ∈ ids, imgQ γg j (M j)) ∗ ⌜∀ j ∈ ids, ImgOk σ j (M j) ∧ ImgD (M j) (D j)⌝ ∗
    [∗list] j ∈ ids, srvSlot γ γa j (M j))

instance armH_timeless γa i a : Timeless (armH (GF := GF) γa i a) := by unfold armH; infer_instance
instance armDep_timeless γ i a : Timeless (armDep (GF := GF) γ i a) := by
  rcases a with _ | ⟨w, r, v, _ | _⟩ <;> (unfold armDep; unfold slotQ viewH armRec regF) <;> infer_instance
instance tieF_persistent γ i g : Persistent (tieF (GF := GF) γ i g) := by unfold tieF; infer_instance
instance tieF_timeless γ i g : Timeless (tieF (GF := GF) γ i g) := by unfold tieF; infer_instance
instance tieCF_persistent γ i g : Persistent (tieCF (GF := GF) γ i g) := by unfold tieCF; infer_instance
instance depE_timeless γ i g : Timeless (depE (GF := GF) γ i g) := by unfold depE; infer_instance
instance clB_timeless k b : Timeless (clB (GF := GF) k b) := by
  cases b <;> simp only [clB, usedC, spscConsumer] <;> infer_instance
instance stB_timeless γ i k m st cl ou : Timeless (stB (GF := GF) γ i k m st cl ou) := by
  cases st <;> cases cl <;> cases ou <;> simp only [stB, parked, cellH, tieF, spscProducer] <;> infer_instance
instance entB_timeless γ i k e : Timeless (entB (GF := GF) γ i k e) := by
  unfold entB; infer_instance
instance repB_timeless γ i x : Timeless (repB (GF := GF) γ i x) := by
  rcases x with ⟨c, _ | T⟩ <;> (unfold repB; infer_instance)
instance ftB_timeless γ i o : Timeless (ftB (GF := GF) γ i o) := by
  cases o <;> (unfold ftB; try unfold ftH) <;> infer_instance
instance vfP_timeless γ i m : Timeless (vfP (GF := GF) γ i m) := by
  cases m <;> (unfold vfP; try unfold vfQ) <;> infer_instance
instance vfO_timeless γ i o : Timeless (vfO (GF := GF) γ i o) := by
  cases o <;> (unfold vfO) <;> infer_instance
instance slotX_timeless γ i FD E o : Timeless (slotX (GF := GF) γ i FD E o) := by
  unfold slotX ftH taH; infer_instance
instance srvSlot_timeless γ γa i m : Timeless (srvSlot (GF := GF) γ γa i m) := by
  unfold srvSlot cellH frH; infer_instance

instance lkC_timeless γ γg ids γa σ D : Timeless (lkC (GF := GF) γ γg ids γa σ D) := by
  unfold lkC
  have h1 : ∀ M : SID → Img, Timeless ([∗list] j ∈ ids, imgQ (GF := GF) γg j (M j)) :=
    fun M => BigSepL.bigSepL_timeless (fun _ => inferInstance)
  have h2 : ∀ M : SID → Img, Timeless ([∗list] j ∈ ids, srvSlot (GF := GF) γ γa j (M j)) :=
    fun M => BigSepL.bigSepL_timeless (fun _ => inferInstance)
  infer_instance

/-- The slot at an image whose read fields stay (an election's step). -/
theorem srvSlot_frz (γ : AntNames) (γa : SID → GName) (i : SID) (m m' : Img) (h : ∀ x : Img, Frz m x → Frz m' x) :
    srvSlot (GF := GF) γ γa i m ⊢ srvSlot γ γa i m' := by
  unfold srvSlot
  iintro ⟨%a, %Md, %kc, %F, %FD, %E, %o, H1, H2, H3, H4, H5, H6, H7, H8, H9, Hx, %hok⟩
  iexists a, Md, kc, F, FD, E, o
  iframe H1 H2 H3 H4 H5 H6 H7 H8 H9 Hx
  ipureintro
  exact { hok with frz := fun k x ho hx => ⟨h _ (hok.frz k x ho hx).1, (hok.frz k x ho hx).2⟩ }

/-- The whole record and another half of it cannot both be held. -/
theorem ghostVar_one_half (g : GName) (a b : Option Pend) :
    ghostVar (GF := GF) g 1 a ∗ ghostVar g (1 : Qp).half b ⊢ iprop(False) := by
  iintro ⟨H1, H2⟩
  icombine H1 H2 gives %h
  exfalso
  have h1 := h.1
  simp only [Qp.le_iff, Qp.val_add, Qp.val_one, Qp.val_half] at h1
  grind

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
  iintro ⟨#Hg, #Hlb, #Hlb1, ⟨%M, Hq, %hM, Hsl⟩⟩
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
  iexists M; iframe Hq Hsl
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

/-- (helper ha) **Node `i`'s slot, opened** (an accessor of the invariant): its image's quarter and its slot, closed at
the same image. -/
theorem ant_slotAcc (ac : AntCtx GF) (γa : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa) (E : CoPset)
    (hE : ↑antN ⊆ E) (i : SID) (hi : i ∈ ac.ids) :
    antInv (GF := GF) ac ⊢ |={E, E \ ↑antN}=> ∃ m : Img, imgQ ac.γg i m ∗ srvSlot ac.γ γa i m ∗
      (imgQ ac.γg i m -∗ srvSlot ac.γ γa i m ={E \ ↑antN, E}=∗ True) := by
  iintro #Hinv
  unfold antInv
  imod inv_acc_timeless hE $$ Hinv with ⟨HX, Hclose⟩
  unfold antBody
  icases HX with ⟨%X, HX⟩
  ihave ⟨Hcoll, Htok, Hcp, #Hall, %hp, #Hlb, Hl, Hnodes⟩ := (antAt_lk ac γa hlk X).1 $$ HX
  unfold lkC
  icases Hl with ⟨%M, Hq, %hM, Hs⟩
  ihave ⟨Hqi, Hqcl⟩ := sids_acc ac.ids hp.2.2.2.1 i hi (fun j => imgQ (GF := GF) ac.γg j (M j)) $$ Hq
  ihave ⟨Hsi, Hscl⟩ := sids_acc ac.ids hp.2.2.2.1 i hi (fun j => srvSlot (GF := GF) ac.γ γa j (M j)) $$ Hs
  imodintro
  iexists (M i)
  iframe Hqi Hsi
  iintro Hqi Hsi
  ihave Hq := Hqcl $$ %(fun j => imgQ (GF := GF) ac.γg j (M j)) %(fun _ _ => rfl) Hqi
  ihave Hs := Hscl $$ %(fun j => srvSlot (GF := GF) ac.γ γa j (M j)) %(fun _ _ => rfl) Hsi
  iapply Hclose
  iexists X
  iapply (antAt_lk ac γa hlk X).2
  iframe Hcoll Htok Hcp Hall Hlb Hnodes
  isplitr; · ipureintro; exact hp
  unfold lkC
  iexists M
  iframe Hq Hs
  ipureintro; exact hM

/-- (helper fc, ha) **A deposit**: a window's quarter of the tied record `g` (at a pending step) into node `i`'s deposit
map, under a fresh receipt. -/
theorem depM_deposit (γ : AntNames) (i : SID) (Md : GMap Nat GName) (kc : Nat) (hkc : ∀ j g, Md.lookup j = some g → j < kc)
    (g : GName) (p : Pend) (E : CoPset) :
    ghostMapAuth (GF := GF) (γ.dep i) 1 Md ∗ ([∗map] _k ↦ g' ∈ Md, depE γ i g') ∗
      ghostVar g (1 : Qp).half.half (some p) ∗ tieF γ i g ⊢
      |={E}=> ghostMapAuth (γ.dep i) 1 (Md.insert kc g) ∗ ([∗map] _k ↦ g' ∈ Md.insert kc g, depE γ i g') ∗
        antWb γ i g := by
  iintro ⟨HM, Hm, Hq, #Ht⟩
  have hfresh : Md.lookup kc = none := by
    cases hk : Md.lookup kc with
    | none => rfl
    | some g' => exact absurd (hkc kc g' hk) (Nat.lt_irrefl _)
  imod ghost_map_insert kc g hfresh $$ HM with ⟨HM, Htok⟩
  imodintro
  iframe HM
  isplitl [Hm Hq]
  · iapply (BigSepM.bigSepM_insert (Φ := fun (_ : Nat) (g : GName) => depE (GF := GF) γ i g)
      ((gmap_get?_eq Md kc).trans hfresh)).2
    iframe Hm
    unfold depE
    iexists p; iframe Hq Ht
  unfold antWb
  iexists kc; iexact Htok

theorem depM_kc (Md : GMap Nat GName) (kc : Nat) (g : GName) (hkc : ∀ j g, Md.lookup j = some g → j < kc) :
    ∀ j g', (Md.insert kc g).lookup j = some g' → j < kc + 1 := by
  intro j g' hj
  by_cases hkj : kc = j
  · subst hkj; omega
  · rw [GMap.lookup_insert_ne Md g hkj] at hj
    have := hkc j g' hj; omega

/-- (helper fc) **A receipt redeemed** (at the write's step): the deposited quarter back, with raft's half and the
window's first quarter the record whole. -/
theorem depM_take (γ : AntNames) (i : SID) (Md : GMap Nat GName) (g : GName) (v : Option Pend) (E : CoPset) :
    ghostMapAuth (GF := GF) (γ.dep i) 1 Md ∗ ([∗map] _k ↦ g' ∈ Md, depE γ i g') ∗ ghostVar g (1 : Qp).half v ∗
      ghostVar g (1 : Qp).half.half v ∗ antWb γ i g ⊢
      |={E}=> ∃ k : Nat, ⌜Md.lookup k = some g⌝ ∗ ghostMapAuth (γ.dep i) 1 (Md.delete k) ∗
        ([∗map] _k ↦ g' ∈ Md.delete k, depE γ i g') ∗ ghostVar g 1 v := by
  iintro ⟨HM, Hm, Hh, Hq, Hw⟩
  unfold antWb
  icases Hw with ⟨%k, Htok⟩
  icombine HM Htok gives %hk'
  have hk := (gmap_get?_eq Md k).trans hk'
  ihave ⟨Hk, Hm⟩ := (BigSepM.bigSepM_delete (Φ := fun (_ : Nat) (g : GName) => depE (GF := GF) γ i g) hk).1 $$ Hm
  unfold depE
  icases Hk with ⟨%p, Hk, -⟩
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
  iexists k
  iframe HM Hm Hw
  ipureintro; exact hk'

theorem lookup_delete_sub (Md : GMap Nat GName) (k j : Nat) (g : GName) (h : (Md.delete k).lookup j = some g) :
    Md.lookup j = some g := by
  by_cases hkj : k = j
  · subst hkj; rw [GMap.lookup_delete] at h; cases h
  · rw [GMap.lookup_delete_ne Md hkj] at h; exact h

/-- **The image law of the traced deployment** (`imgLaw`, hook R9's client side): raft's step of node `i`'s
image happens inside the report protocol's invariant. A write's step (the store's armed token) makes the
write (`sim_madeH.law`); `i`'s election syncs the copy (`sim_sync.law`); a write under a snapshot cannot
happen (the snapshot store is empty). (helper ha) The reply freeze (rows K2-K5, K7): while the open flight is answered,
no deposit is in the slot, so the armed write is a rewrite of the stored term (the arm's evidence, `SlotOk.arm`), which
keeps the image's read fields (`Frz`); an election keeps them too. -/
theorem ant_imgLaw (ac : AntCtx GF) (γa : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa)
    (hids : ac.γg.srvs = ac.ids) (hm : sim_madeH.law) (hs : sim_sync.law) (hk : RaftHooks GF)
    (hN : hk.img.N = antN) (har : hk.img.ar = antAr γa) (hcl : hk.img.cl = antCl γa)
    (hwb : hk.img.wb = antWb ac.γ) (hpv : ∀ j o, hk.elect.pvSt j o = pvStA ac.γ j o) (ownSS : SnapLatest → IProp GF)
    (hss : ∀ lat, ownSS lat ⊢ ⌜lat = none⌝) (k : Nat) (i : SID)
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
    icases Hl with ⟨%M, Hq, %hM, Hsl⟩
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
    ihave ⟨Hsi, Hscl⟩ := sids_acc ac.ids hnd i hi (fun j => srvSlot (GF := GF) ac.γ γa j (M j)) $$ Hsl
    ihave Hsi := srvSlot_frz ac.γ γa i (M i) m' (fun x hx => by
      obtain ⟨a1, a2, a3, a4⟩ := hx
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [hst1]; assumption)) $$ Hsi
    ihave Hsl := Hscl $$ %(fun j => srvSlot (GF := GF) ac.γ γa j (M' j)) %(fun j hj => by simp [M', upd_ne M i j m' hj]) [Hsi]
    · simp only [M', upd_same]; iexact Hsi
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
    imod Hclose $$ [Hcoll Htok Hcp Hall Hlb' Hq Hsl Hn] with -
    · iexists ⟨X.nodes, X.S, σ', X.V, X.Tm, X.Cm⟩
      iapply (antAt_lk ac γa hlk _).2
      iframe Hcoll Htok Hcp Hall Hlb' Hn
      isplitr
      · ipureintro; exact ⟨hsim', hgi.1, by rw [hg.1, hsrvs], hnd, hlen, htm, hcm, runInv_of_ginv ac hgi,
          fun k i x hk hx hr => hR.2 k i x hk hx hr⟩
      unfold lkC
      iexists M'; iframe Hq Hsl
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
    icases Hpre with ⟨⟨%w, %r, %v, %hop, Ha⟩, -, Hpw1, Hpw2, Hpvl⟩
    ihave Hpw := pwW_close hk i gp pv $$ [Hpw1 Hpw2]
    · iframe
    subst hop
    unfold antInv
    imod inv_acc_timeless hNE $$ Hinv with ⟨HX, Hclose⟩
    unfold antBody
    icases HX with ⟨%X, HX⟩
    ihave ⟨Hcoll, Htok, Hcp, #Hall, %hp, #Hlb, Hl, Hnodes⟩ := (antAt_lk ac γa hlk X).1 $$ HX
    obtain ⟨hsim, hP, hsrvs, hnd, hlen, htm, hcm, hR⟩ := hp
    unfold lkC
    icases Hl with ⟨%M, Hq, %hM, Hsl⟩
    ihave ⟨Hsi, Hscl⟩ := sids_acc ac.ids hnd i hi (fun j => srvSlot (GF := GF) ac.γ γa j (M j)) $$ Hsl
    iunfold srvSlot at Hsi
    icases Hsi with ⟨%a, %Md, %kc, %F, %FD, %EE, %o, Ha', Hdep, HMd, Hmd, HF, HFD, Hc, Hfr, HE, Hx, %hok⟩
    -- (helper fc) the record whole, the window's deposited quarter (if any) taken back
    rw [hwb]
    ihave Htake : iprop(|={E \ ↑antN}=> ∃ Md' : GMap Nat GName,
        ⌜∀ j g, Md'.lookup j = some g → Md.lookup j = some g⌝ ∗
        ghostMapAuth (ac.γ.dep i) 1 Md' ∗ ([∗map] _k ↦ g' ∈ Md', depE (GF := GF) ac.γ i g') ∗ ghostVar gp 1 pv)
      $$ [HMd Hmd Hpw]
    · icases Hpw with (H1 | ⟨Hh, Hq1, Hw⟩)
      · imodintro; iexists Md; iframe HMd Hmd H1; ipureintro; exact fun _ _ h => h
      · imod depM_take ac.γ i Md gp pv (E \ ↑antN) $$ [HMd Hmd Hh Hq1 Hw] with ⟨%kd, %hkd, HMd, Hmd, H1⟩
        · iframe HMd Hmd Hh Hq1 Hw
        imodintro; iexists Md.delete kd; iframe HMd Hmd H1
        ipureintro; exact fun j g h => lookup_delete_sub Md kd j g h
    imod Htake with ⟨%Md', %hsub, HMd, Hmd, Hpw⟩
    -- the arm slot: armed with `w`, the tracer's view deposited
    unfold armH
    ihave %hae := ghostVar_agree (γa i) a _ _ _ $$ Ha' Ha
    subst hae
    unfold armDep
    icases Hdep with ⟨Hslot', Hview', %hann, #Hrec⟩
    ihave ⟨Hqi, Hqcl⟩ := sids_acc ac.ids hnd i hi (fun j => imgQ (GF := GF) ac.γg j (M j)) $$ Hq
    -- node `i`'s part: idle at `r`, view `v`
    ihave ⟨Hk, Hrest⟩ := BigSepL.bigSepL_lookup_acc_impl (Φ := nodeAt (GF := GF) ac X) hik $$ Hnodes
    ihave ⟨%x, %hx, Hk⟩ := nodeAt_open ac X k i $$ Hk
    unfold nodeInv viewH slotH
    icases Hk with ⟨%n, %r0, %w0, %Rm, Hslot, Htk, Hrm, Hview, Hep, %hq, Hc⟩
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
    -- (helper ha) the freeze kept (rows K4, K7): an answer sent leaves no deposit, so the write is the stored term's
    -- rewrite, which keeps the image
    have hfrz' : ∀ kk y, o = some kk → FD.lookup kk = some y → Frz m' y.2.2.2 ∧ ∀ j, Md'.lookup j = none := by
      intro kk y hko hy
      obtain ⟨e, he, -, -⟩ := hok.fdm kk y hy
      obtain ⟨hf, hmd⟩ := hok.frz kk y hko hy
      refine ⟨?_, fun j => ?_⟩
      · rcases hok.arm w r v rfl with ⟨j, g, hj⟩ | hw'
        · rw [hmd j] at hj; cases hj
        · subst hw'
          have hub : (M i).ub = v.dur.term := by
            rw [(hM i hi).2.2.1]; show (X.V i).dur.term = v.dur.term; rw [hvw]
          simp only [wop, ImgStep, if_true] at hst
          subst hst
          obtain ⟨a1, a2, a3, a4⟩ := hf
          exact ⟨hub.symm.trans a1, a2, a3, a4⟩
      · cases h : Md'.lookup j with
        | none => rfl
        | some g => have := hsub j g h; rw [hmd j] at this; cases this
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
    -- (helper hu: §12.6.2 I3-I5) the live epoch against the stores made: a log write's step has it closed (`pvLend`,
    -- raft's half at `none`, P5-G9), any other keeps it (its term does not go down, `SimC.curTerm`)
    have hmd : (madeOf v).dur = w.apply v.dur := by
      show v.cur = _; unfold NodeV.cur Dur.after; rw [hann]
    ihave ⟨Hep, Hpvl⟩ : epN ac.γ i (madeOf v).dur ∗ pvLend hk i (wop w) $$ [Hep Hpvl]
    · rw [hmd]
      unfold epN
      icases Hep with ⟨%o, Ho, %hok⟩
      by_cases hlog : (∃ f es, w = .store f es) ∨ ∃ mn mx, w = .del mn mx
      · have hpl : pvLend hk i (wop w) = pvStA ac.γ i none := by
          rcases hlog with ⟨f, es, rfl⟩ | ⟨mn, mx, rfl⟩ <;> simp only [wop, pvLend, hpv]
        rw [hpl]
        unfold pvStA
        ihave %he := ghostVar_agree _ _ _ _ _ $$ Ho Hpvl
        subst he
        iframe Hpvl
        iexists none; iframe Ho; ipureintro; exact epOk_none _
      · iframe Hpvl
        iexists o; iframe Ho; ipureintro
        have hct : (X.V i).dur.term ≤ (X.V i).cur.term := hsim.com.curTerm i hi'
        rw [hvw] at hct
        have hct' : v.dur.term ≤ (w.apply v.dur).term := by
          unfold NodeV.cur Dur.after at hct; rw [hann] at hct; exact hct
        exact epOk_made (by rw [← hvw]; exact hok) hct' (fun f es h => hlog (Or.inl ⟨f, es, h⟩)) (fun mn mx h => hlog (Or.inr ⟨mn, mx, h⟩))
    ihave Hk : nodeInv ac i x (madeOf v) σ' $$ [Hslot Htk Hrm Hview Hep]
    · unfold nodeInv viewH slotH
      iexists n, r, false, Rm
      iframe Hslot Htk Hrm Hview Hep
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
    ihave Hsl := Hscl $$ %(fun j => srvSlot (GF := GF) ac.γ γa j (M' j))
      %(fun j hj => by simp [M', upd_ne M i j m' hj]) [Ha' Hslot' Hview' HMd Hmd HF HFD Hc Hfr HE Hx]
    · simp only [M', upd_same]
      unfold srvSlot
      iexists (some (w, r, v, true)), Md', kc, F, FD, EE, o
      unfold armH
      iframe Ha' HMd Hmd HF HFD Hc Hfr HE Hx
      isplitl [Hslot' Hview']
      · simp only [armDep]
        unfold slotQ viewH
        iframe Hslot' Hview' Hrec
        ipureintro; exact hann
      ipureintro
      exact { hok with
        kc := fun j g h => hok.kc j g (hsub j g h)
        arm := fun w' r' v' h => by simp at h
        frz := hfrz' }
    imod Hclose $$ [Hcoll Htok Hcp Hall Hlb' Hq Hsl Hn] with -
    · iexists X'
      iapply (antAt_lk ac γa hlk X').2
      iframe Hcoll Htok Hcp Hall Hlb' Hn
      isplitr
      · ipureintro
        exact ⟨by show Sim ac.cfg X.S σ' (upd X.V i (madeOf v)); rw [← hmadeV]; exact hsim', hgi.1, hsrvs', hnd, hlen, htm, hcm, runInv_of_ginv ac hgi,
          fun k i x hk hx hr => hR.2 k i x hk hx hr⟩
      unfold lkC
      iexists M'; iframe Hq Hsl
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
    iframe Hpw Hpvl
    unfold antCl armH
    iexists w, r, v
    iframe Ha
    ipureintro; rfl

/-- **Arming a write** (the store wrapper, before calling its store; the tracer idle after its `Begin`
report, its write `w` announced): its view and a quarter of its slot go into the invariant's arm slot, with
the record of the report that announced it (`armRec`); the tracer keeps the slot's other quarter, the
wrapper the armed token (`antAr`'s). (helper tv: was the whole `idleTok`, which left the tracer no way to
tell, at the disarm, that the view made was its own.) (helper ha) It reads its evidence (`armEv`, row K2): its deposit's
receipt, or a rewrite of the stored term. -/
theorem ant_arm (ac : AntCtx GF) (γa : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa) (E : CoPset)
    (hE : ↑antN ⊆ E) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (r : Nat) (v : NodeV) (w : Write)
    (hann : v.ann = some w) (dep : Option GName) :
    antInv (GF := GF) ac ∗ slotQ ac.γ i r ∗ viewH ac.γ i v ∗ armRec ac.γ i r v ∗ armH γa i none ∗
      armEv ac.γ i w v dep ⊢
      |={E}=> armH γa i (some (w, r, v, false)) ∗ armEv ac.γ i w v dep := by
  iintro ⟨#Hinv, Hs, Hv, #Hrec, Ha, Hev⟩
  imod ant_slotAcc ac γa hlk E hE i (List.mem_of_getElem? hik) $$ Hinv with ⟨%m, Hq, Hsl, Hcl⟩
  iunfold srvSlot at Hsl
  icases Hsl with ⟨%a, %Md, %kc, %F, %FD, %EE, %o, Ha', Hdep, HMd, Hmd, HF, HFD, Hc, Hfr, HE, Hxs, %hok⟩
  unfold armH
  ihave %hae := ghostVar_agree (γa i) a _ _ _ $$ Ha' Ha
  subst hae
  ihave Hx : iprop(⌜(∃ j g, Md.lookup j = some g) ∨ w = .term v.dur.term⌝ ∗ armEv ac.γ i w v dep ∗
      ghostMapAuth (ac.γ.dep i) 1 Md) $$ [Hev HMd]
  · rcases dep with _ | g
    · simp only [armEv]
      icases Hev with %h
      iframe HMd
      isplitr
      · ipureintro; exact Or.inr h
      ipureintro; exact h
    · simp only [armEv]
      unfold antWb
      icases Hev with ⟨%j, Hj⟩
      icombine HMd Hj gives %hj
      iframe HMd
      isplitr
      · ipureintro; exact Or.inl ⟨j, g, hj⟩
      iexists j; iexact Hj
  icases Hx with ⟨%hev, Hev, HMd⟩
  imod ghostVar_update_halves (some (w, r, v, false) : ArmV) (γa i) _ _ $$ Ha' Ha with ⟨Ha', Ha⟩
  imod Hcl $$ Hq [Ha' Hs Hv HMd Hmd HF HFD Hc Hfr HE Hxs] with -
  · unfold srvSlot
    iexists (some (w, r, v, false)), Md, kc, F, FD, EE, o
    unfold armH
    iframe Ha' HMd Hmd HF HFD Hc Hfr HE Hxs
    isplitl [Hs Hv]
    · simp only [armDep]; iframe Hs Hv Hrec; ipureintro; exact hann
    ipureintro
    have harm : ∀ w' r' v', some (w, r, v, false) = some (w', r', v', false) →
        (∃ j g, Md.lookup j = some g) ∨ w' = .term v'.dur.term := by
      intro w' r' v' h
      simp only [Option.some.injEq, Prod.mk.injEq, and_true] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact hev
    exact { hok with arm := harm }
  imodintro
  iframe Ha Hev

/-- **Disarming** (the store wrapper, after its store returned the made token): its view back, after
the write, with the slot's quarter and the record (`armRec`) that tie it to the tracer's own. -/
theorem ant_disarm (ac : AntCtx GF) (γa : SID → GName) (hlk : ac.lk = lkC ac.γ ac.γg ac.ids γa) (E : CoPset)
    (hE : ↑antN ⊆ E) (k : Nat) (i : SID) (hik : ac.ids[k]? = some i) (r : Nat) (v : NodeV) (w : Write) :
    antInv (GF := GF) ac ∗ armH γa i (some (w, r, v, true)) ⊢ |={E}=>
      armH γa i none ∗ slotQ ac.γ i r ∗ viewH ac.γ i (madeOf v) ∗ armRec ac.γ i r v ∗ ⌜v.ann = some w⌝ := by
  iintro ⟨#Hinv, Ha⟩
  imod ant_slotAcc ac γa hlk E hE i (List.mem_of_getElem? hik) $$ Hinv with ⟨%m, Hq, Hsl, Hcl⟩
  iunfold srvSlot at Hsl
  icases Hsl with ⟨%a, %Md, %kc, %F, %FD, %EE, %o, Ha', Hdep, HMd, Hmd, HF, HFD, Hc, Hfr, HE, Hx, %hok⟩
  unfold armH
  ihave %hae := ghostVar_agree (γa i) a _ _ _ $$ Ha' Ha
  subst hae
  unfold armDep
  icases Hdep with ⟨Hs, Hv, %hann, #Hrec⟩
  imod ghostVar_update_halves (none : ArmV) (γa i) _ _ $$ Ha' Ha with ⟨Ha', Ha⟩
  imod Hcl $$ Hq [Ha' HMd Hmd HF HFD Hc Hfr HE Hx] with -
  · unfold srvSlot
    iexists (none : ArmV), Md, kc, F, FD, EE, o
    unfold armH
    iframe Ha' HMd Hmd HF HFD Hc Hfr HE Hx
    isplitr
    · simp only [armDep]; itrivial
    ipureintro
    exact { hok with arm := fun w' r' v' h => by cases h }
  imodintro
  isplitl [Ha]; · iexact Ha
  iframe Hs Hv Hrec
  ipureintro; exact hann

end link

end HraftAnt
end EtcdGrove
end Perennial
