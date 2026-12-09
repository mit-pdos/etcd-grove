/- Lean-first (no Rocq counterpart).

**PROTOTYPE (issue #92, MR11 item 5; branch `robust-scaffold-restcrash/2026-12-09`, not for landing alone).** The
removal counter's and the lent mark's ghost steps for the data store's snapshot take ("taking j", ruled by the coordinator
via the H7 lead, 2026-12-09), over generic names so that they do not depend on `dataRmG`'s redefinition (which lands
with the take, in one unit):

* `lentFree γT` / `lentMark γT j`: a generation's one-shot, whole before its take, discarded at `some j` by the take
  (`lentMark_mint`); the mark is persistent and per generation (its name is the generation's), so a crash leaves the
  next generation's one-shot whole (`lentFree_mark`).
* `retake_refute`: the next boot's refutation of a removal fact at `j` (the counter's lower bound past `j`, or the
  generation's lent mark at `j`) from the counter's authority at most `j` and the generation's free one-shot: a crash
  that lost the rename leaves the counter unraised, and the old generation's mark is not the new one's.
* `dataFloorA_raise`: the floor and the counter raised together (the counter past `j` needs the floor at `j`), giving
  the removal fact's lower bound (`dataRmAdvance`'s ghost step).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.robust.DataRep

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace Robust

open Iris Iris.BI Iris.ProofMode

section lentghost
variable {GF : BundledGFunctors} [AllG GF]

/-- **A generation's take one-shot, before its take** (exclusive). -/
def lentFree (γT : GName) : IProp GF := dghostVar γT (DFrac.own 1) (none : Option w64)

/-- **The generation's take of the image `j`** (persistent): the one-shot discarded at `j`. -/
def lentMark (γT : GName) (j : w64) : IProp GF := dghostVar γT DFrac.discard (some j : Option w64)

instance lentMark_persistent (γT : GName) (j : w64) : Persistent (lentMark (GF := GF) γT j) := by
  unfold lentMark; infer_instance

instance lentMark_timeless (γT : GName) (j : w64) : Timeless (lentMark (GF := GF) γT j) := by
  unfold lentMark; infer_instance

theorem lentFree_alloc : ⊢ |==> ∃ γT : GName, lentFree (GF := GF) γT := by
  unfold lentFree
  iapply dghostVar_alloc (GF := GF) (none : Option w64)

/-- The take mints the mark. -/
theorem lentMark_mint (γT : GName) (j : w64) : ⊢ lentFree (GF := GF) γT ==∗ lentMark γT j := by
  unfold lentFree lentMark
  iintro H
  imod dghostVar_update (GF := GF) (some j : Option w64) γT (none : Option w64) $$ H with H
  iapply dghostVar_persist (GF := GF) γT 1 (some j : Option w64) $$ H

/-- A free one-shot refutes a mark at its name. -/
theorem lentFree_mark (γT : GName) (j : w64) : ⊢ lentFree (GF := GF) γT -∗ lentMark γT j -∗ False := by
  unfold lentFree lentMark
  iintro H1 H2
  ihave %h := dghostVar_agree (GF := GF) γT (none : Option w64) _ (some j : Option w64) _ $$ H1 H2
  iexfalso; ipureintro; cases h

/-- **The retake's refutation** (case (3a), the H7 lead's condition 4): at the new generation, the counter's authority
at most `j` (unraised: the rename was lost) and the new generation's free one-shot refute either removal fact at `j`
(the counter's lower bound past `j`, or the new generation's mark). The old generation's mark is at the old one-shot's
name and is no removal fact of the new generation (the crash converts only the counter's facts). -/
theorem retake_refute (γrm γT : GName) (n : Nat) (j : w64) (hn : n ≤ uint.nat j) :
    ⊢ monoNatAuthOwn (GF := GF) γrm 1 n -∗ lentFree γT -∗
      (monoNatLbOwn γrm (uint.nat j + 1) ∨ lentMark γT j) -∗ False := by
  iintro Ha Hf H
  icases H with (Hlb | Hm)
  · ihave %h := monoNatLbOwn_valid (GF := GF) γrm 1 n (uint.nat j + 1) $$ Ha Hlb
    iexfalso; ipureintro; omega
  · iapply lentFree_mark γT j $$ Hf Hm

end lentghost

section floor
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [ExtSemantics fsExt] [FsSemOk] [HasExt fsExt]

/-- **The floor and the removal counter raised together** (`dataRmAdvance`'s ghost step): the floor to `x'` and the
counter past `j` (at most `x' + 1`, since `j ≤ x'`), with the counter's lower bound past `j` (the removal fact). -/
theorem dataFloorA_raise (c : DataN) (x x' : Nat) (j : w64) (hx : x ≤ x') (hj : uint.nat j ≤ x') :
    ⊢ dataFloorA c x ==∗ dataFloorA c x' ∗ monoNatLbOwn c.γrm (uint.nat j + 1) := by
  unfold dataFloorA
  iintro ⟨Hix, %n, Hn, %hn⟩
  imod mono_nat_own_update (GF := GF) x' hx $$ Hix with ⟨Hix, -⟩
  imod mono_nat_own_update (GF := GF) (max n (uint.nat j + 1)) (Nat.le_max_left _ _) $$ Hn with ⟨Hn, Hlb⟩
  ihave Hlb := monoNatLbOwn_le (GF := GF) (uint.nat j + 1) (Nat.le_max_right _ _) $$ Hlb
  imodintro
  iframe Hix Hlb
  iexists (max n (uint.nat j + 1))
  iframe Hn
  ipureintro; omega

end floor

end Robust
end EtcdGrove
end Perennial
