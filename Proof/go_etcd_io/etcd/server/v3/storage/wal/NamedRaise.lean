/- Lean-first (no Rocq counterpart).

# Raising a view's `named` to the real WAL's (hNS H7, G-C1; ledger "hNS H7 G-C1")

A view `walDirIsI dir i o` bounds the real WAL from below (`walOptLe`, `walDurLe`: `named` one way only), and
`Create`'s naming raises only the real WAL (`wp_WalNamedLen`), so a view may say `named = false` of a named WAL.
`walNamed dir i` is a fact of the real WAL (`walNamed_ghost`). These lemmas raise the view's `named` to it: the
program's map set to the real one (`walGhostI_upd` at the same state), the view's other fields unchanged.
-/
module

public import Proof.go_etcd_io.etcd.server.v3.storage.wal.Inv

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace Perennial
namespace EtcdGrove
namespace WalFs

open Iris Iris.BI Iris.ProgramLogic Iris.Std ProofMode Fs WalEnc

section ghostRaise
variable {GF : BundledGFunctors} [W : WalGS GF] {hlc : HasLC} [GooseExts] [GooseInterp]
  [G : GooseGlobalGS hlc GF]

/-- `walDurLe` into a named WAL, raised: `d`'s other fields stay below. -/
theorem walDurLe_raiseNamed {d dr : WalDur} (h : walDurLe d dr) (hn : dr.named = true) :
    walDurLe { d with named := true } dr :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, fun _ => hn⟩

/-- **A view's `named` raised at the ghost** (see the file header): with `walNamed dir i`, the view of `dir` at
incarnation `i` may say `named`. -/
theorem walGhost_raiseNamed (s : AbsDiskState) (dir : GoString) (i : Nat) (d : WalDur) :
    ⊢@{IProp GF} walGhost (W := W) s -∗ walNamed (W := W) dir i -∗ walDirIsI (W := W) dir i (some d) ==∗
      walGhost (W := W) s ∗ walDirIsI (W := W) dir i (some { d with named := true }) := by
  iintro Hg #Hn Hd
  unfold walDirIsI
  icases Hd with ⟨%M, %I', HM, HI, %hMd, %hi⟩
  icases walGhost_inc (W := W) s I' $$ Hg HI with ⟨Hg, HI⟩
  subst hi
  icases walNamed_ghost (W := W) s I' dir $$ Hg Hn with %hr
  obtain ⟨dr, hdr, hnr⟩ := hr
  imod walGhostI_upd (W := W) s s I' M (absLe_refl s) id (fun _ h => h)
    (fun _ d h => ⟨d, h, Nat.le_refl _⟩) $$ Hg HM with ⟨%hle, Hg, HM, -⟩
  imodintro
  isplitl [Hg]
  · unfold walGhost; iexists I'; iexact Hg
  iexists s.wal, I'
  iframe HM HI
  ipureintro
  refine ⟨?_, rfl⟩
  have hl := hle dir
  rw [hdr] at hl ⊢
  revert hMd hl
  cases M !! dir with
  | none => intro h; cases h
  | some dm =>
    intro h1 h2
    exact walDurLe_raiseNamed (walDurLe_trans h1 h2) hnr

end ghostRaise

section invRaise
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]
  [GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [G : GooseGlobalGS hlc GF] [L : GooseLocalGS GF]
  [W : WalGS GF]

/-- **A view's `named` raised** (hNS H7, G-C1): opening the WAL invariant while the generation runs. -/
theorem walDirIsI_raiseNamed (C : WalCodec) (Mr : WalMarshal) (R : Roots) (jr : Ino) (r : GoString)
    (E : CoPset) (hE : ↑walN ⊆ E) (dir : GoString) (i : Nat) (d : WalDur) :
    ⊢ walInv (L := L) (W := W) C Mr R jr r -∗ notCrashed (hC := L.goose_crashGS) -∗
      walNamed (W := W) dir i -∗ walDirIsI (W := W) dir i (some d) ={E}=∗
      notCrashed (hC := L.goose_crashGS) ∗ walDirIsI (W := W) dir i (some { d with named := true }) := by
  iintro #Hinv Hnc #Hn Hd
  imod walInv_open C Mr R jr r E hE $$ Hinv Hnc with ⟨⟨%s, Hb⟩, Hnc, Hclose⟩
  unfold walInvBody
  icases Hb with ⟨%Ls, %cl, %n, %F, Hg, Hrest⟩
  imod walGhost_raiseNamed s dir i d $$ Hg Hn Hd with ⟨Hg, Hd⟩
  imod Hclose $$ [Hg Hrest] with -
  · iexists s, Ls, cl, n, F
    iframe Hg Hrest
  imodintro
  iframe Hnc Hd

end invRaise

end WalFs
end EtcdGrove
end Perennial

end
