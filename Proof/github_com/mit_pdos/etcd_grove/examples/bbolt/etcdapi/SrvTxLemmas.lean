/-
Lean-first (no Rocq counterpart).

A defs module: the lemmas the proofs of `server.go`'s transactions share (`view`, `shared`, `oneShot`,
`serveSession`; W3c/W3d of `notes/bbolt-etcdapi-proof.md`).

* `srv_aupd_frame`: a resource framed into an atomic update's commit (Rocq Iris's
  `atomic_update_wand`, absent from the Lean port: `notes/perennial-changes.md`); `readAUOf_frame`, the
  read update with what the transaction's callback must get back on `View`'s error arm too.
* `readAUOf_self`: a read update returned by a failed `Begin(false)`/`View` committed by its holder
  (its commit gives back what it took: the cell, with a harmless read event).
* `threadTokFrom_lend12`: the levels from 1 are levels 1 and 2 and the levels from 3, given
  `3 ≤ threadBound GF` (the texts' premise, #88 7454063464).
* `ResRel`: `runOp`'s results, one per operation, each the model's (`applyA`) or a snapshot's
  `codeErr`; without `codeErr` they are the model's `runOpsA`.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.SrvLemmas
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.SrvLaws
public import Proof.github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.ModelLemmas

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace bbolt_etcdapi

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open bbolt (Data BktData BoltEnt bktEnts)

/-! ## The results of `runOp`s -/

section pure
variable [GooseExts]

/-- **`runOp`'s results** `rs` of the operations `ops` run from `D` (writable iff `w`): each the
model's (`applyA` on the data so far) or, for a snapshot, `codeErr`. -/
def ResRel (w : Bool) : Data → List EOp → List ResA → Prop
  | _, [], [] => True
  | D, op :: ops, r :: rs =>
    (r = (applyA D w op).2 ∨ (op.Kind' = kSnapshot ∧ r.code = cErr)) ∧ ResRel w (applyA D w op).1 ops rs
  | _, _, _ => False

theorem ResRel_nil (w : Bool) (D : Data) : ResRel w D [] [] := trivial

theorem ResRel_snoc (w : Bool) (op : EOp) (r : ResA) :
    ∀ (D : Data) (ops : List EOp) (rs : List ResA), ResRel w D ops rs →
      (r = (applyA (runOpsA D w ops).1 w op).2 ∨ (op.Kind' = kSnapshot ∧ r.code = cErr)) →
      ResRel w D (ops ++ [op]) (rs ++ [r])
  | _, [], [], _, hr => ⟨hr, trivial⟩
  | _, _ :: ops, _ :: rs, ⟨hx, h⟩, hr => ⟨hx, ResRel_snoc w op r _ ops rs h hr⟩
  | _, [], _ :: _, h, _ => h.elim
  | _, _ :: _, [], h, _ => h.elim

theorem ResRel_length (w : Bool) :
    ∀ (D : Data) (ops : List EOp) (rs : List ResA), ResRel w D ops rs → rs.length = ops.length
  | _, [], [], _ => rfl
  | D, _ :: ops, _ :: rs, ⟨_, h⟩ => by simp [ResRel_length w _ ops rs h]
  | _, [], _ :: _, h => h.elim
  | _, _ :: _, [], h => h.elim

theorem ResRel_good (w : Bool) :
    ∀ (D : Data) (ops : List EOp) (rs : List ResA), ResRel w D ops rs →
      (∀ r ∈ rs, r.code ≠ cErr) → rs = (runOpsA D w ops).2
  | _, [], [], _, _ => rfl
  | D, op :: ops, r :: rs, ⟨hr, h⟩, hg => by
    simp only [runOpsA]
    have hr' : r = (applyA D w op).2 := by
      rcases hr with hr | ⟨-, hc⟩
      · exact hr
      · exact absurd hc (hg r (List.mem_cons_self ..))
    rw [hr', ResRel_good w _ ops rs h (fun x hx => hg x (List.mem_cons_of_mem _ hx))]
  | _, [], _ :: _, h, _ => h.elim
  | _, _ :: _, [], h, _ => h.elim

/-- A read-only transaction's operations leave its data as it was. -/
theorem runOpsA_ro_fst (D : Data) (ops : List EOp) (hok : ∀ o ∈ ops, opOk false o) :
    (runOpsA D false ops).1 = D := by
  induction ops generalizing D with
  | nil => rfl
  | cons op ops ih =>
    simp only [runOpsA]
    have h1 : (applyA D false op).1 = D := by
      have hw := (hok op (List.mem_cons_self ..)).2.1 rfl
      unfold writesA at hw
      unfold applyA
      repeat' split
      all_goals first | rfl | simp_all
    rw [h1]
    exact ih D (fun o ho => hok o (List.mem_cons_of_mem _ ho))

end pure

/-! ## Atomic updates -/

section au
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.bbolt.etcdapi.Assumptions]
variable [eg : EtcdapiGS]

/-- **A resource framed into an atomic update's commit** (kept across its aborts). -/
theorem srv_aupd_frame {TA TB : Std.Tele} {Eo Ei : CoPset} {α : TA.Arg → IProp GF}
    {β Φ Φ' : TA.Arg → TB.Arg → IProp GF} (X : IProp GF) (h : ∀ x y, Φ x y ∗ X ⊢ Φ' x y) :
    atomic_update Eo Ei α β Φ ∗ X ⊢ atomic_update Eo Ei α β Φ' := by
  change _ ⊢ bi_greatest_fixpoint (atomic_update_pre Eo Ei α β Φ') ()
  iintro ⟨HAU, HX⟩
  iapply greatest_fixpoint_coiter (atomic_update_pre Eo Ei α β Φ')
    (fun _ => iprop(atomic_update Eo Ei α β Φ ∗ X)) $$ [] [HAU HX]
  · iintro !> %_ ⟨H, HX⟩
    unfold atomic_update_pre
    ihave Hacc := aupd_aacc $$ H
    unfold atomic_acc
    imod Hacc with ⟨%x, Hα, Hclose⟩
    imodintro
    iexists x
    iframe Hα
    isplit
    · icases Hclose with ⟨Hc, -⟩
      iintro Hα
      imod Hc $$ Hα with Hc
      imodintro
      ihave Hp : iprop(atomic_update Eo Ei α β Φ ∗ X) $$ [Hc HX]
      · iframe Hc HX
      iexact Hp
    · iintro %y Hβ
      icases Hclose with ⟨-, Hc⟩
      imod Hc $$ Hβ with Hc
      imodintro
      iapply h x y
      iframe Hc HX
  · iframe HAU HX

/-- **The read update with a resource framed into its commit**. -/
theorem readAUOf_frame (γ : bbolt.BoltName) (Q : Data × Nat → IProp GF) (X : IProp GF) :
    readAUOf γ Q ∗ X ⊢ readAUOf γ (fun Dν => iprop(Q Dν ∗ X)) := by
  unfold readAUOf
  dsimp only [bbolt.ncAUd]
  iintro ⟨H, HX⟩ Hnc
  ihave H := H $$ Hnc
  iapply srv_aupd_frame X (fun x y => ?_) $$ [$H $HX]
  rcases x with ⟨q, D, ν, ⟨⟩⟩
  rcases y with ⟨⟩
  simp only [Std.Tele.app]
  iintro ⟨⟨Hnc, HQ⟩, HX⟩
  iframe

/-- **A read update committed by its holder**: the update reads a version and gives it back
unchanged, so its holder can commit it (`View`'s or `Begin(false)`'s error arm). -/
theorem readAUOf_self (γ : bbolt.BoltName) (Q : Data × Nat → IProp GF) :
    readAUOf γ Q ⊢ |NC={⊤}=> ∃ Dν, Q Dν := by
  unfold readAUOf ncfupd
  dsimp only [bbolt.ncAUd]
  iintro H Hnc
  ihave H := H $$ Hnc
  ihave Hacc := aupd_aacc $$ H
  ihave Hacc := atomic_acc_mask_weaken (Eo2 := ⊤) CoPset.subseteq_top $$ Hacc
  irevert Hacc
  unfold atomic_acc
  isimp only [texist_cons, texist_nil, tforall_cons, tforall_nil, Std.Tele.app, ULift.down]
  iintro Hacc
  imod Hacc with ⟨%q, %D, %ν, Hs, Hcl⟩
  icases Hcl with ⟨-, Hcl⟩
  imod Hcl $$ Hs with ⟨Hnc, HQ⟩
  imodintro
  iframe Hnc
  iexists (D, ν)
  iexact HQ

/-- **The data a durable prefix ends at has no empty value** (`srvVals.law` for a durable prefix: the
writer's reset gives `evDur`, not `evLbG`): the durable list is a prefix of the live generation's
log (`logInv`'s `durPre evs δ`, `durPre_prefix`), so `LogWf.vals` covers its end state. -/
theorem srvValsDur (g : Nat) (sn : SrvNames) (es : List Ev) :
    srvCtx (GF := GF) g sn ∗ logCtx ∗ evDur es ⊢ |NC={⊤}=> ⌜valsNE (stEnd es)⌝ := by
  unfold srvCtx srvInv ncfupd
  iintro ⟨#Hsrv, #Hlog, #Hlb⟩ Hnc
  ihave Hacc := inv_nc_acc (P := srvLive g sn) (Q := srvDead sn) srvN_sub_top $$ Hsrv
  imod Hacc $$ Hnc with ⟨Hnc, Hl, Hclose⟩
  unfold srvLive
  imod later_exists_except0 $$ Hl with ⟨%evs, Hl⟩
  imod later_exists_except0 $$ Hl with ⟨%δ, Hl⟩
  imod later_exists_except0 $$ Hl with ⟨%cc, Hl⟩
  icases Hl with ⟨>Hg, Hc, Hp⟩
  unfold logCtx
  imod inv_acc logN_sub_srv $$ Hlog with ⟨>Hli, Hlclose⟩
  unfold logInv
  icases Hli with ⟨%g', %gs, %γE, %evs', %δ', Hgs, %hgs, Hev, Hdur, Hg', %hwf, Hoks, Hsp⟩
  icombine Hg Hg' gives %hgg
  obtain ⟨-, hgg⟩ := hgg
  simp only [Prod.mk.injEq] at hgg
  obtain ⟨rfl, rfl, rfl⟩ := hgg
  unfold evDur
  icases mono_list_auth_lb_valid eg.dur 1 (durPre evs δ) es $$ Hdur Hlb with %hpre
  have hpre' : es <+: evs := hpre.2.trans (durPre_prefix evs δ)
  have hv : valsNE (stEnd es) := by
    rw [stEnd_prefix hpre']; exact hwf.vals _ (nCommits_le_of_prefix hpre')
  imod Hlclose $$ [Hgs Hev Hdur Hg' Hoks Hsp] with -
  · inext
    iexists g, gs, γE, evs, δ
    iframe Hgs Hev Hdur Hg' Hoks Hsp
    ipureintro; exact ⟨hgs, hwf⟩
  imod Hclose $$ [Hg Hc Hp] with -
  · inext
    iexists evs, δ, cc
    iframe Hg Hc Hp
  imodintro
  iframe Hnc
  ipureintro; exact hv

end au

/-! ## Thread tokens -/

section toks
variable {GF : BundledGFunctors} [AllG GF] [hT : ThreadGS GF]

/-- **Levels 1 and 2**, lent from the levels from 1, given `3 ≤ threadBound GF`. -/
theorem threadTokFrom_lend12 (h : 3 ≤ threadBound GF) :
    threadTokFrom (GF := GF) 1 ⊣⊢ levelTok 1 ∗ levelTok 2 ∗ threadTokFrom 3 :=
  (threadTokFrom_succ 1 (by omega)).trans (sep_congr .rfl (threadTokFrom_succ 2 (by omega)))

end toks

end bbolt_etcdapi
end EtcdGrove
end Perennial
