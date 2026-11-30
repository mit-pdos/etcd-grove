/-
Lean-first (no Rocq counterpart).

# The traced deployment's draw, once, by whichever machine first has two receipts (#68 H2b, helper sv)

Raft's protocol invariant (`gprot.alloc_init`) and so the report protocol's (`antInv`, whose σ link holds
raft's state's lower bound) need two time receipts, which only a program's counted steps issue; the
deployment's start has none (`Start.lean`'s header). So the start allocates **the draw's invariant**
`antDraw Ps Q γt ks` (as the kit's `drawInv`, `hraftnet/ServerShare.lean`), which holds either the draw
itself, a fancy update from a later credit and two receipts to the drawn state (built at the start from what
it allocated, `antPre_start`), or the drawn state `drawnSt Ps Q γt ks`: what every machine learns of the draw
(`□ Ps`) and, per claimant `k` of `ks`, its piece `Q k` or its token `drawTk γt k` (it took the piece). The
first machine to open it with a credit and two receipts draws (`antDraw_take`, `antDraw_pers`), any counted
step gives them (`wp_go_step_receipt'`).

The machines' specs see none of this: each one's share holds a one-shot **claim**, `£ 1 ∗ £ 1 ∗ ⧗ 2 ={⊤}=∗
piece` (`drawClaim`), which the start makes from the invariant and the machine's token (`antDraw_claim`,
`antDraw_claimP`).
-/
module

public import Dsverify.Proof.github_com.hashicorp.raft.examples.hraftnet.OrchDefs

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode

namespace github_com.hashicorp.raft.examples.antithesis

attribute [local instance] GooseGlobalGS.gooseInvGS

theorem list_set_self {α : Type _} (l : List α) (i : Nat) (a : α) (h : l[i]? = some a) : l.set i a = l := by
  apply List.ext_getElem?
  intro j
  rw [List.getElem?_set]
  split
  · rename_i hj; subst hj; rw [if_pos ((List.getElem?_eq_some_iff.1 h).1), h]
  · rfl

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]

/-- The draw invariant's namespace (outside the kit's `drawN` and the report protocol's `antN`). -/
def antDrawN : Namespace := nroot .@ "hraftantdraw"

/-- Claimant `k`'s token: it took its piece of the drawn state (exclusive). -/
def drawTk (γt : GName) (k : Nat) : IProp GF := ghostMapElem (K := Nat) (V := Unit) γt k (DFrac.own 1) ()

/-- **The drawn state**: what every machine learns of the draw (`□ Ps`), and per claimant `k` its piece
`Q k` or its token (it took the piece). -/
def drawnSt (Ps : IProp GF) (Q : Nat → IProp GF) (γt : GName) (ks : List Nat) : IProp GF :=
  iprop(□ Ps ∗ [∗list] k ∈ ks, (Q k ∨ drawTk γt k))

/-- **The draw's invariant**: the draw (a credit and two receipts make the drawn state), or the drawn
state. -/
def antDraw (Ps : IProp GF) (Q : Nat → IProp GF) (γt : GName) (ks : List Nat) : IProp GF :=
  inv antDrawN iprop((£ 1 ∗ ⧗ 2 -∗ |={⊤ \ ↑antDrawN}=> drawnSt Ps Q γt ks) ∨ drawnSt Ps Q γt ks)

instance antDraw_persistent (Ps : IProp GF) (Q : Nat → IProp GF) (γt : GName) (ks : List Nat) :
    Persistent (antDraw Ps Q γt ks) := by
  unfold antDraw; infer_instance

/-- **A machine's claim on the draw** (one-shot): two credits and two receipts give its piece `R`, drawing
first if no machine has. -/
def drawClaim (R : IProp GF) : IProp GF := iprop(£ 1 ∗ £ 1 ∗ ⧗ 2 -∗ |={⊤}=> R)

/-- Opening the draw's invariant with a credit and two receipts: the drawn state (drawing it if no machine
has), and the invariant's closing. -/
theorem antDraw_acc (Ps : IProp GF) (Q : Nat → IProp GF) (γt : GName) (ks : List Nat) :
    £ 1 ∗ £ 1 ∗ ⧗ 2 ∗ antDraw Ps Q γt ks ⊢
      |={⊤, ⊤ \ ↑antDrawN}=> drawnSt Ps Q γt ks ∗ (drawnSt Ps Q γt ks -∗ |={⊤ \ ↑antDrawN, ⊤}=> emp) := by
  iintro ⟨Hlc1, Hlc2, Hr, #Hinv⟩
  unfold antDraw
  iinv Hinv with Hcase Hclose
  imod lc_fupd_elim_later $$ Hlc1 Hcase with Hcase
  ihave Hd : |={⊤ \ ↑antDrawN}=> drawnSt Ps Q γt ks $$ [Hcase Hlc2 Hr]
  · icases Hcase with (Hw | Hd)
    · iapply Hw; iframe Hlc2 Hr
    · imodintro; iexact Hd
  imod Hd
  imodintro
  iframe Hd
  iintro Hd
  iapply Hclose
  inext
  iright
  iexact Hd

/-- **Claimant `k` takes its piece** (with its token; `k` the claimant at `ks[idx]`), and learns the draw. -/
theorem antDraw_take (Ps : IProp GF) (Q : Nat → IProp GF) (γt : GName) (ks : List Nat) (idx k : Nat)
    (hk : ks[idx]? = some k) :
    £ 1 ∗ £ 1 ∗ ⧗ 2 ∗ antDraw Ps Q γt ks ∗ drawTk γt k ⊢ |={⊤}=> □ Ps ∗ Q k := by
  iintro ⟨Hlc1, Hlc2, Hr, #Hinv, Htok⟩
  imod antDraw_acc Ps Q γt ks $$ [Hlc1 Hlc2 Hr] with ⟨Hd, Hclose⟩
  · iframe Hlc1 Hlc2 Hr Hinv
  unfold drawnSt
  icases Hd with ⟨#Hp, Hl⟩
  ihave ⟨Hk, Hrest⟩ := (BigSepL.bigSepL_lookup_acc hk).1 $$ Hl
  icases Hk with (Hq | Ht)
  · imod Hclose $$ [Hrest Htok] with -
    · iframe Hp
      ihave H := Hrest $$ %k [Htok]
      · iright; iexact Htok
      rw [list_set_self ks idx k hk]
      iexact H
    imodintro
    iframe Hp Hq
  · unfold drawTk
    ihave %hv := ghostMapElem_valid_2 _ _ _ _ _ _ $$ Ht Htok
    exfalso
    have := DFrac.valid_op_own hv.1
    simp at this

/-- **A machine with no piece learns the draw.** -/
theorem antDraw_pers (Ps : IProp GF) (Q : Nat → IProp GF) (γt : GName) (ks : List Nat) :
    £ 1 ∗ £ 1 ∗ ⧗ 2 ∗ antDraw Ps Q γt ks ⊢ |={⊤}=> □ Ps := by
  iintro ⟨Hlc1, Hlc2, Hr, #Hinv⟩
  imod antDraw_acc Ps Q γt ks $$ [Hlc1 Hlc2 Hr] with ⟨Hd, Hclose⟩
  · iframe Hlc1 Hlc2 Hr Hinv
  unfold drawnSt
  icases Hd with ⟨#Hp, Hl⟩
  imod Hclose $$ [Hl] with -
  · iframe Hp Hl
  imodintro
  iexact Hp

/-- Claimant `k`'s claim, from the invariant and its token. -/
theorem antDraw_claim (Ps : IProp GF) (Q : Nat → IProp GF) (γt : GName) (ks : List Nat) (idx k : Nat)
    (hk : ks[idx]? = some k) :
    antDraw Ps Q γt ks ∗ drawTk γt k ⊢ drawClaim iprop(□ Ps ∗ Q k) := by
  iintro ⟨#Hinv, Htok⟩
  unfold drawClaim
  iintro ⟨Hlc1, Hlc2, Hr⟩
  iapply antDraw_take Ps Q γt ks idx k hk
  iframe Hlc1 Hlc2 Hr Hinv Htok

/-- A machine's claim to learn the draw (no piece), from the invariant. -/
theorem antDraw_claimP (Ps : IProp GF) (Q : Nat → IProp GF) (γt : GName) (ks : List Nat) :
    antDraw Ps Q γt ks ⊢ drawClaim iprop(□ Ps) := by
  iintro #Hinv
  unfold drawClaim
  iintro ⟨Hlc1, Hlc2, Hr⟩
  iapply antDraw_pers Ps Q γt ks
  iframe Hlc1 Hlc2 Hr Hinv

/-- A claim's piece weakened. -/
theorem drawClaim_mono (R R' : IProp GF) (h : R ⊢ R') : drawClaim R ⊢ drawClaim R' := by
  unfold drawClaim
  iintro Hc ⟨Hlc1, Hlc2, Hr⟩
  imod Hc $$ [Hlc1 Hlc2 Hr] with HR
  · iframe Hlc1 Hlc2 Hr
  imodintro
  iapply h $$ HR

end defs

end github_com.hashicorp.raft.examples.antithesis
end Perennial
