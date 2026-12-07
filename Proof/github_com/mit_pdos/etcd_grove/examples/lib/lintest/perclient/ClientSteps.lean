/-
Lean-first (no Rocq counterpart).

# lintest/perclient: a client's call of the library, under `Run`'s invariant (2026-11-22)

lintest's `wp_apply_commit` (`lintest/ClientSteps.lean`) for a library told its client's index
(`decApplySpecId`): client `id`'s call `apply(id, i)`, for `0 ≤ id < clients`, is linearized when the
clock reads `t`, appended to the log and to the client's records with its decoding and `τ = t`; when
the library returns its output `o`, the record and its log entry take it. The
clock's reading is lintest's `wp_clock_read`, used as is.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.lintest.perclient.Defs
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.lintest.InvLemmas

@[expose] public section

set_option linter.iris.style.nameCheck false
set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace perclient

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory
open lintest

section steps
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable {σ : Type}

/-- Client `id`'s library operation under the invariant (see the file header). -/
theorem wp_apply_commit_id (F : LinFam GF σ) (inOk : w64 → GoInterface → IProp GF)
    (Q : w64 → GoInterface → GoInterface → IProp GF)
    (libState : σ → IProp GF) (P : Nat → IProp GF)
    (clockVal : w64 → IProp GF) (Eapp : CoPset) (n : Nat) (γ : GName) (apply : GoFunc)
    (clients id : w64) (c : Nat) (v : ClientV (OpV × F.D)) (i : GoInterface)
    (HE : (↑lintestN : CoPset) ⊆ ⊤ \ Eapp) (Hid : 0 ≤ sint.Z id ∧ sint.Z id < sint.Z clients) :
    {{ decApplySpecId F inOk Q libState Eapp clients P apply ∗ inOk id i ∗ applyTok ∗ P (sint.nat id) ∗
        inv lintestN (linInv (liftM F.M) libState clockVal n γ) ∗ £ 1 ∗ £ 1 ∗ clientTok γ c v }}
      (App (App (Val #apply) (Val #id)) (Val #i))
    {{ (o : GoInterface) (d : F.D) (t : w64), RET #o;
        clientTok γ c (v.1 ++ [(((i, o), d), t)], v.2) ∗
        ⌜sint.Z v.2 ≤ sint.Z t⌝ ∗ F.dOk i o d ∗ Q id i o ∗ applyTok }} := by
  iintro %Φ ⟨#Happ, Hin, Htt, HP, #Hinv, Hlc, Hlc', Htok⟩ HΦ
  iunfold decApplySpecId at Happ
  iapply wp_fupd
  iapply Happ $$ %id %i [Hin Htt HP]
  · iframe
    ipureintro; exact Hid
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
  iintro %o ⟨Hdo, HQ, Htt⟩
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

end perclient
end EtcdGrove
end Perennial
