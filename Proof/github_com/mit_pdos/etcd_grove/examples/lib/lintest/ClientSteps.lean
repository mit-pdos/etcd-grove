/-
Lean-first (no Rocq counterpart).

# lintest: a client's calls of the clock and of the library, under `Run`'s invariant
(2026-10-14)

The two closures a client calls, specified against the ghost log (`linInv`, `Defs.lean`), from
their logically atomic specs (`clockSpec`, `applySpec`): each opens the invariant at its
linearization point (with a later credit, since `libState` and `clockVal` need not be
timeless) and takes the step of `InvLemmas.lean`.

- `wp_clock_read`: a reading `t'` is recorded as the client's last reading, and it is at
  least every `τ` of the client's records and its previous reading.
- `wp_apply_commit`: the operation is linearized when the clock reads `t`, appended to the log
  and to the client's records with `τ = t`, and `t` is at least the client's last reading; the
  client's thread token is lent to the library and given back. When the library returns an
  output `o'` other than the committed one, the invariant is opened again (a second later
  credit) and the record and its log entry take `o'` (`InvOk.swap`).
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.lintest.InvLemmas

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace lintest

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory

section steps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable {σ α : Type} [Pos.Countable α]

/-- A clock reading under the invariant (see the file header). -/
theorem wp_clock_read (M : SeqModel σ α) (libState : σ → IProp GF)
    (clockVal : w64 → IProp GF) (Eclk : CoPset) (n : Nat) (γ : GName) (clock : GoFunc)
    (c : Nat) (v : ClientV α) (HE : (↑lintestN : CoPset) ⊆ ⊤ \ Eclk) :
    {{ clockSpec clockVal Eclk clock ∗ inv lintestN (linInv M libState clockVal n γ) ∗ £ 1 ∗
        clientTok γ c v }}
      (App (Val #clock) (Val #()))
    {{ (t' : w64), RET #t'; clientTok γ c (v.1, t') ∗
        ⌜(∀ p ∈ v.1, sint.Z p.2 ≤ sint.Z t') ∧ sint.Z v.2 ≤ sint.Z t'⌝ }} := by
  iintro %Φ ⟨#Hclk, #Hinv, Hlc, Htok⟩ HΦ
  iunfold clockSpec at Hclk
  iapply Hclk
  inext
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later $$ Hlc Hi with Hi
  icases Hi with ⟨%s, %t, %L, %Ls, Hlib, Hcv, Hauth, %Hok⟩
  icombine Hauth Htok gives %Hlook
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists t
  iframe Hcv
  iintro %t' ⟨Hcv, %Hle⟩
  imod Hmask with -
  imod ghost_map_update (v.1, t') $$ Hauth Htok with ⟨Hauth, Htok⟩
  imod Hclose $$ [Hlib Hcv Hauth] with -
  · inext
    iexists s, t', L, _
    iframe
    ipureintro
    exact Hok.read Hlook Hle
  imodintro
  iintro -
  iapply HΦ
  iframe
  ipureintro
  exact ⟨fun p hp => Int.le_trans (Hok.recs_le Hlook hp) Hle, Int.le_trans (Hok.lr_le' Hlook) Hle⟩

/-- A library operation under the invariant (see the file header). -/
theorem wp_apply_commit (F : LinFam GF σ) (inOk : GoInterface → IProp GF)
    (libState : σ → IProp GF)
    (clockVal : w64 → IProp GF) (Eapp : CoPset) (n : Nat) (γ : GName) (apply : GoFunc)
    (c : Nat) (v : ClientV (OpV × F.D)) (i : GoInterface) (HE : (↑lintestN : CoPset) ⊆ ⊤ \ Eapp) :
    {{ decApplySpec F inOk libState Eapp apply ∗ inOk i ∗ threadTok ∗
        inv lintestN (linInv (liftM F.M) libState clockVal n γ) ∗ £ 1 ∗ £ 1 ∗ clientTok γ c v }}
      (App (Val #apply) (Val #i))
    {{ (o : GoInterface) (d : F.D) (t : w64), RET #o;
        clientTok γ c (v.1 ++ [(((i, o), d), t)], v.2) ∗
        ⌜sint.Z v.2 ≤ sint.Z t⌝ ∗ F.dOk i o d ∗ threadTok }} := by
  iintro %Φ ⟨#Happ, Hin, Htt, #Hinv, Hlc, Hlc', Htok⟩ HΦ
  iunfold decApplySpec at Happ
  iapply wp_fupd
  iapply Happ $$ %i [Hin Htt]
  · iframe
  inext
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later $$ Hlc Hi with Hi
  icases Hi with ⟨%s, %t, %L, %Ls, Hlib, Hcv, Hauth, %Hok⟩
  icombine Hauth Htok gives %Hlook
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists s
  iframe Hlib
  iintro %s' %d ⟨Hlib, %Hstep⟩
  imod Hmask with -
  -- the operation is logged with its decoding; its output is not known yet (`i` holds its place)
  imod ghost_map_update (v.1 ++ [(((i, i), d), t)], v.2) $$ Hauth Htok with ⟨Hauth, Htok⟩
  imod Hclose $$ [Hlib Hcv Hauth] with -
  · inext
    iexists s', t, L ++ [⟨c, v.1.length, ((i, i), d), sint.Z t⟩], _
    iframe
    ipureintro
    exact Hok.commit (M := liftM F.M) (io := ((i, i), d)) Hlook Hstep
  imodintro
  iintro %o ⟨Hdo, Htt⟩
  -- the record takes the returned output
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later $$ Hlc' Hi with Hi
  icases Hi with ⟨%s2, %t2, %L2, %Ls2, Hlib, Hcv, Hauth, %Hok2⟩
  icombine Hauth Htok gives %Hlook2
  imod ghost_map_update (v.1 ++ [(((i, o), d), t)], v.2) $$ Hauth Htok with ⟨Hauth, Htok⟩
  imod Hclose $$ [Hlib Hcv Hauth] with -
  · inext
    iexists s2, t2, L2.map (swapRec c v.1.length ((i, o), d)), _
    iframe
    ipureintro
    exact Hok2.swap (io := ((i, i), d)) Hlook2 (fun _ => rfl)
  imodintro
  iapply HΦ
  iframe
  ipureintro
  exact Hok.lr_le' Hlook

end steps

end lintest
end EtcdGrove
end Perennial
