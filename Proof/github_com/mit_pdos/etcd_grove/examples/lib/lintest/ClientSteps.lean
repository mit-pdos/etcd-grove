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
  client's thread token is lent to the library and given back. The library commits only its new
  state `s'` (`decApplySpec`): the record is pending (`liftP`'s `.inr k`). When the library
  returns its output `o` and decoding `d`, the invariant is opened again (a second later credit) and
  the record and its log entry take them (`InvOk.swapLe`: `d` steps the model from `s` to a state at
  least `s'`, so the log runs to a state at least the one before). The states `(s, s')` are kept in
  the invariant (`linInvP`'s `P`, under a fresh key), with a saved predicate of the decodings valid
  for them, which the client checks its decoding against at return (`savedPred_valid_agree`).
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

/-! ### `runClient`'s invariant (`linInvP`) -/

/-- `wp_clock_read` under `runClient`'s invariant. -/
theorem wp_clock_readP (F : LinFam GF σ) (libState : σ → IProp GF)
    (clockVal : w64 → IProp GF) (Eclk : CoPset) (n : Nat) (γ : GName) (clock : GoFunc)
    (c : Nat) (v : ClientV (OpV × (F.D ⊕ Nat))) (HE : (↑lintestN : CoPset) ⊆ ⊤ \ Eclk) :
    {{ clockSpec clockVal Eclk clock ∗ inv lintestN (linInvP F libState clockVal n γ) ∗ £ 1 ∗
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
  iunfold linInvP at Hi
  icases Hi with ⟨%P, %s, %u, %t, %L, %Ls, Hlib, Hcv, Hauth, %Hok, #Hpend⟩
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
    iunfold linInvP
    iexists P, s, u, t', L, _
    iframe
    isplitr
    · ipureintro
      exact ⟨Hok.1, Hok.2.read Hlook Hle⟩
    iexact Hpend
  imodintro
  iintro -
  iapply HΦ
  iframe
  ipureintro
  exact ⟨fun p hp => Int.le_trans (Hok.2.recs_le Hlook hp) Hle,
    Int.le_trans (Hok.2.lr_le' Hlook) Hle⟩

theorem pendRec_update (F : LinFam GF σ) (P : Nat → σ × σ) {L : List (LinRec (OpV × (F.D ⊕ Nat)))}
    {e : LinRec (OpV × (F.D ⊕ Nat))} (he : e ∈ L) {k : Nat} (hk : k ∉ pendKeys F L) (x : σ × σ) :
    pendRec F (updP P k x) e = pendRec F P e := by
  unfold pendRec
  rcases hio : e.io.2 with d | k'
  · rfl
  · have hne : k' ≠ k := fun h => hk (h ▸ mem_pendKeys F he hio)
    simp only [updP_ne hne]

/-- The commit's pending record joins the log, its key `k` fresh, with its saved predicate. -/
theorem pendRecs_commit (F : LinFam GF σ) (P : Nat → σ × σ) (L : List (LinRec (OpV × (F.D ⊕ Nat))))
    {k : Nat} (hk : k ∉ pendKeys F L) (x : σ × σ) (c j : Nat) (io : OpV) (τ : Int) :
    ([∗list] e ∈ L, pendRec F P e) ⊢
      savedPredOwn k DFrac.discard (fun d : F.D => iprop(⌜validFor F x d⌝)) -∗
      [∗list] e ∈ L ++ [⟨c, j, (io, .inr k), τ⟩], pendRec F (updP P k x) e := by
  iintro HL Hk
  iapply BigSepL.bigSepL_snoc.2
  isplitl [HL]
  · iapply (BigSepL.bigSepL_mono (fun {_ e} he => by
      rw [pendRec_update F P (List.mem_of_getElem? he) hk x])) $$ HL
  · unfold pendRec
    simp only [updP_self]
    iexact Hk

/-- The returned record takes its decoding: it is no longer pending. -/
theorem pendRecs_swap (F : LinFam GF σ) (P : Nat → σ × σ) (L : List (LinRec (OpV × (F.D ⊕ Nat))))
    (c j : Nat) (io : OpV) (d : F.D) :
    ([∗list] e ∈ L, pendRec F P e) ⊢ [∗list] e ∈ L.map (swapRec c j (io, .inl d)), pendRec F P e := by
  rw [BigSepL.bigSepL_map]
  exact BigSepL.bigSepL_mono fun {_ e} _ => by
    unfold swapRec
    split
    · simp only [pendRec]
      exact true_intro
    · exact .rfl

/-- **The saved predicates of a pending record agree**: a decoding valid for the client's commit `p`
is valid for the invariant's `q`. -/
theorem savedPred_valid_agree (F : LinFam GF σ) (k : Nat) (p q : σ × σ) (d : F.D)
    (h : validFor F p d) :
    savedPredOwn k DFrac.discard (fun d' : F.D => iprop(⌜validFor F p d'⌝)) ⊢
      savedPredOwn k DFrac.discard (fun d' : F.D => iprop(⌜validFor F q d'⌝)) -∗
      ▷ ⌜validFor F q d⌝ := by
  iintro H1 H2
  ihave Heq := saved_pred_agree k _ _ _ _ d $$ H1 H2
  iapply (later_mono ((internalEq_iff _ _).trans (and_elim_l.trans
    ((and_intro .rfl (pure_intro h)).trans (imp_elim .rfl)))))
  iexact Heq

/-- A library operation under the invariant (see the file header). -/
theorem wp_apply_commit (F : LinFam GF σ) (inOk : GoInterface → IProp GF)
    (libState : σ → IProp GF)
    (clockVal : w64 → IProp GF) (Eapp : CoPset) (n : Nat) (γ : GName) (apply : GoFunc)
    (c : Nat) (v : ClientV (OpV × (F.D ⊕ Nat))) (i : GoInterface)
    (HE : (↑lintestN : CoPset) ⊆ ⊤ \ Eapp) :
    {{ decApplySpec F inOk libState Eapp apply ∗ inOk i ∗ threadTok ∗
        inv lintestN (linInvP F libState clockVal n γ) ∗ £ 1 ∗ £ 1 ∗ clientTok γ c v }}
      (App (Val #apply) (Val #i))
    {{ (o : GoInterface) (d : F.D) (t : w64), RET #o;
        clientTok γ c (v.1 ++ [(((i, o), .inl d), t)], v.2) ∗
        ⌜sint.Z v.2 ≤ sint.Z t⌝ ∗ F.dOk i o d ∗ threadTok }} := by
  iintro %Φ ⟨#Happ, Hin, Htt, #Hinv, Hlc, Hlc', Htok⟩ HΦ
  iunfold decApplySpec at Happ
  iapply wp_fupd
  iapply Happ $$ %i [Hin Htt]
  · iframe
  inext
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later $$ Hlc Hi with Hi
  iunfold linInvP at Hi
  icases Hi with ⟨%P, %s, %u, %t, %L, %Ls, Hlib, Hcv, Hauth, %Hok, #Hpend⟩
  obtain ⟨Hsu, Hok⟩ := Hok
  icombine Hauth Htok gives %Hlook
  iapply fupd_mask_intro Std.LawfulSet.empty_subset
  iintro Hmask
  iexists s
  iframe Hlib
  iintro %s' Hlib
  imod Hmask with -
  -- the commit's states, under a fresh key `k`, with the decodings valid for them saved at `k`
  imod (saved_pred_alloc_cofinite (fun d : F.D => iprop(⌜validFor F (s, s') d⌝)) (pendKeys F L)
    DFrac.discard DFrac.valid_discard) with ⟨%k, %Hk, #Hsp⟩
  have Hok' := Hok.model (M' := liftP F (updP P k (s, s'))) rfl
    (liftP_update_step F P Hk (s, s'))
  have Hstep : (liftP F (updP P k (s, s'))).step u ((i, i), .inr k) = some s' := by
    have h := liftP_inr F (updP P k (s, s')) (k := k) (a := u) (io := (i, i))
      (by rw [updP_self]; exact Hsu)
    rw [h, updP_self]
  -- the operation is logged as pending; its output and decoding are not known yet (`i` holds the
  -- output's place)
  imod ghost_map_update (v.1 ++ [(((i, i), .inr k), t)], v.2) $$ Hauth Htok with ⟨Hauth, Htok⟩
  imod Hclose $$ [Hlib Hcv Hauth] with -
  · inext
    iunfold linInvP
    iexists updP P k (s, s'), s', s', t,
      L ++ [⟨c, v.1.length, ((i, i), .inr k), sint.Z t⟩], _
    iframe
    isplitr
    · ipureintro
      exact ⟨F.le_refl s', Hok'.commit (io := ((i, i), .inr k)) Hlook Hstep⟩
    imodintro
    iapply (pendRecs_commit F P L Hk (s, s') c v.1.length (i, i) (sint.Z t)) $$ Hpend Hsp
  imodintro
  iintro %o %d ⟨Hdo, %Hd, Htt⟩
  have Hv : validFor F (s, s') d := Hd
  -- the record takes the returned output and its decoding
  iinv Hinv with Hi Hclose
  imod lc_fupd_elim_later $$ Hlc' Hi with Hi
  iunfold linInvP at Hi
  icases Hi with ⟨%P2, %s2, %u2, %t2, %L2, %Ls2, Hlib, Hcv, Hauth, %Hok2, #Hpend2⟩
  obtain ⟨Hsu2, Hok2⟩ := Hok2
  icombine Hauth Htok gives %Hlook2
  have Hmem := Hok2.last_mem Hlook2
  ihave He := BigSepL.bigSepL_mem Hmem $$ Hpend2
  have hpe : pendRec F P2 (⟨c, v.1.length, ((i, i), .inr k), sint.Z t⟩ : LinRec _) =
      savedPredOwn k DFrac.discard (fun d' : F.D => iprop(⌜validFor F (P2 k) d'⌝)) := rfl
  ihave He : savedPredOwn k DFrac.discard (fun d' : F.D => iprop(⌜validFor F (P2 k) d'⌝)) $$ [He]
  · rw [← hpe]
    iexact He
  ihave Hv2 := savedPred_valid_agree F k (s, s') (P2 k) d Hv $$ Hsp He
  imod Hv2 with %Hv2
  obtain ⟨u2', hle2, Hok2'⟩ := Hok2.swapLe F.le F.le_refl (liftP_mono F P2) (io' := ((i, o), .inl d))
    Hlook2 (liftP_refine F P2 Hv2 (i, i) (i, o))
  imod ghost_map_update (v.1 ++ [(((i, o), .inl d), t)], v.2) $$ Hauth Htok with ⟨Hauth, Htok⟩
  imod Hclose $$ [Hlib Hcv Hauth] with -
  · inext
    iunfold linInvP
    iexists P2, s2, u2', t2, L2.map (swapRec c v.1.length ((i, o), .inl d)), _
    iframe
    isplitr
    · ipureintro
      exact ⟨F.le_trans _ _ _ Hsu2 hle2, Hok2'⟩
    imodintro
    iapply (pendRecs_swap F P2 L2 c v.1.length (i, o) d) $$ Hpend2
  imodintro
  iapply HΦ
  iframe
  ipureintro
  exact Hok.lr_le' Hlook

end steps

end lintest
end EtcdGrove
end Perennial
