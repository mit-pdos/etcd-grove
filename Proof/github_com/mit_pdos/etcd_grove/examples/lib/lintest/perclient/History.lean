/-
Lean-first (no Rocq counterpart).

The proof of perclient's `History`: lintest's `RunLin2` proof (`lintest/RunLin2Chk.lean`) with one
group of clients, each running `ops` operations (`ClientsOk`'s per-client count `fun _ => ops`), and
without the linearization: the clients, under lintest's invariant (`linInv`), then the facts of their
concatenated traces (`final_linearizable`, `final_histOk`, `final_length`). Client `id` is given
`id < clients` for `runClient`'s `applySpecId`, and hands back (`clientDoneId`, lintest's `clientDone`
with the client's index) the generator's facts `inOk id` on its operations' inputs and its calls'
resources `Q id i o`, all of client `id`
(`ClientOk.clientId`), with `runClient`'s time receipts, one per operation: the trace's length is below
`receiptBound GF` (`receipt_lt`), which gives porcupine's `2^60` when the premise's product does not.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.lintest.perclient.History
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.lintest.perclient.runClient
public import Perennial.Spec.sync.WaitGroup__Add
public import Perennial.Spec.sync.WaitGroup__Done
public import Perennial.Spec.sync.WaitGroup__Wait
public import Perennial.Proof.sync.WaitGroupJoin
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.lintest.RunLemmas
public import Perennial.Proof.sync.Link
public import Proof.github_com.mit_pdos.etcd_grove.examples.lib.lintest.perclient.TokJoinLS

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace perclient

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory lintest

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.lintest.perclient.Assumptions]

/-- Client `id`'s operations are all of client `id`. -/
theorem ClientOk.clientId {id : w64} {hc : List Operation} {Lc : List (OpV × w64)}
    (h : ClientOk id hc Lc) {k : Nat} {o : Operation} (hk : hc[k]? = some o) : o.ClientId' = id := by
  have hl : k < Lc.length := by rw [← h.1]; exact (List.getElem?_eq_some_iff.1 hk).1
  exact (h.2 k o _ hk (List.getElem?_eq_getElem hl)).1

theorem ClientOk.clientId_mem {id : w64} {hc : List Operation} {Lc : List (OpV × w64)}
    (h : ClientOk id hc Lc) {o : Operation} (ho : o ∈ hc) : o.ClientId' = id := by
  obtain ⟨k, hk⟩ := List.getElem?_of_mem ho
  exact ClientOk.clientId h hk

/-- What client `c` hands back to `History` (through the wait group): lintest's `clientDone`, with
its index `cid < clients`, the generator's facts on its inputs, and a time receipt per operation. -/
def clientDoneId {σ : Type} (F : LinFam GF σ) (inOk : w64 → GoInterface → IProp GF)
    (Q : w64 → GoInterface → GoInterface → IProp GF) (γ : GName)
    (hsl : GoSlice) (clients : w64) (m : Nat) (c : Nat) : IProp GF :=
  iprop(∃ (sl : GoSlice) (hc : List Operation) (Lc : List ((OpV × F.D) × w64)) (lr cid : w64),
    typedPointsto (sliceIndexRef GoSlice ((c : Nat) : Int) hsl) sl (DFrac.own 1) ∗ sl ↦* hc ∗
    clientTok γ c (Lc, lr) ∗
    ⌜ClientOk cid hc (Lc.map prjRec) ∧ Lc.length = m ∧ 0 ≤ sint.Z cid ∧ sint.Z cid < sint.Z clients⌝ ∗
    decsOk F (Lc.map Prod.fst) ∗ ([∗list] o ∈ hc, □ inOk cid o.Input') ∗ ([∗list] o ∈ hc, Q cid o.Input' o.Output') ∗
    ⧗ hc.length)

/-! ## `History`'s two wait-group joins (`addBudget`)

`thr = false`: Perennial's `WaitGroupJoin` (the `Add`s counted, below `2^31`). `thr = true`: the
token join `TokJoinLS.lean` at pending level `0` (the adder's) and slot level `2`: a client goroutine
runs with its fresh token's levels `0`, `1` (`applyTok`, lent to `apply`) and `3..` (`restTok`), and
gets its level `2` back at `Done` (`doneTok`). -/

/-- The adder's right, in the join `thr` selects. -/
def adderG (thr : Bool) (wg : Loc) (k : Nat) (P : IProp GF) : IProp GF :=
  if thr then sync.tokJoinLS.ownAdder sync.join.wgjN 0 2 wg k P
  else sync.join.ownAdder wg (W32 (k : Int)) P

/-- A goroutine added and not started. -/
def pendingG (thr : Bool) (wg : Loc) (P : IProp GF) : IProp GF :=
  if thr then sync.tokJoinLS.ownPending sync.join.wgjN 0 2 wg P else sync.join.ownDone wg P

/-- A started goroutine's right to call `Done`. -/
def doneG (thr : Bool) (wg : Loc) (P : IProp GF) : IProp GF :=
  if thr then sync.tokJoinLS.ownDone sync.join.wgjN 0 2 wg P else sync.join.ownDone wg P

/-- A client goroutine's levels besides `applyTok`, while it runs. -/
def restTok (thr : Bool) : IProp GF :=
  if thr then iprop(threadTokFrom 3 ∗ ⌜2 < threadBound GF⌝) else threadTokFrom 2

/-- What `Done` gives back: the slot's level-`2` token, with the token join. -/
def doneTok (thr : Bool) : IProp GF := if thr then levelTok 2 else iprop(True)

theorem addBudget_split (thr : Bool) (clients : w64) :
    addBudget (GF := GF) thr clients ⊢ addBudgetBack thr ∗
      ⌜(thr = true → 2 * threadBound GF ≤ 2 ^ 31) ∧ (thr = false → sint.Z clients < 2 ^ 31)⌝ := by
  cases thr
  · simp only [addBudget, addBudgetBack, Bool.false_eq_true, ↓reduceIte]
    iintro %h
    isplitl
    · itrivial
    ipureintro; exact ⟨fun h' => absurd h' (by decide), fun _ => h⟩
  · simp only [addBudget, addBudgetBack, ↓reduceIte]
    iintro ⟨Ht, %h⟩
    iframe Ht
    ipureintro; exact ⟨fun _ => h, fun h' => absurd h' (by decide)⟩

theorem adderG_init (thr : Bool) (wg : Loc) (γwg : sync.WaitGroupNames)
    (Hb : thr = true → 2 * threadBound GF ≤ 2 ^ 31) :
    sync.isWaitGroup (GF := GF) wg γwg (sync.join.wgjN.@"wg") ∗ sync.ownWaitGroup γwg (W32 0) ∗
      sync.ownWaitGroupWaiters γwg 0 ⊢ |={⊤}=> adderG thr wg 0 iprop(True) := by
  cases thr
  · simp only [adderG, Bool.false_eq_true, ↓reduceIte]
    exact sync.join.init wg γwg
  · simp only [adderG, ↓reduceIte]
    exact sync.tokJoinLS.init _ 0 2 wg γwg ⊤ (Hb rfl)

theorem adderG_wand (thr : Bool) (P' : IProp GF) (wg : Loc) (k : Nat) (P : IProp GF) :
    ⊢ (P -∗ P') -∗ adderG thr wg k P -∗ adderG thr wg k P' := by
  cases thr
  · simp only [adderG, Bool.false_eq_true, ↓reduceIte]
    exact sync.join.ownAdder_wand P' wg _ P
  · simp only [adderG, ↓reduceIte]
    exact sync.tokJoinLS.ownAdder_wand P' _ 0 2 wg k P

theorem wp_adderG_Add (thr : Bool) (P' : IProp GF) (wg : Loc) (k : Nat) (P : IProp GF)
    (hk : thr = false → k + 1 < 2 ^ 31) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ adderG thr wg k P ∗ addBudgetBack thr }}
      (App (Val (wg @!! go.GoType.PointerType sync.WaitGroup.ty @!! go!"Add")) (Val #(W64 1)))
    {{ RET #(); adderG thr wg (k + 1) iprop(P ∗ P') ∗ pendingG thr wg P' }} := by
  cases thr
  · simp only [adderG, pendingG, addBudgetBack, Bool.false_eq_true, ↓reduceIte]
    have hk' := hk rfl
    wp_start_folded as ⟨Ha, -⟩
    wp_apply (sync.join.WaitGroup.wp_Add_of sync.WaitGroup.wp_Add P' wg P (W32 ((k : Nat) : Int)))
      $$ [Ha] as ⟨Ha, Hd⟩
    · iframe; ipureintro; word
    have h2 : W32 ((k : Nat) : Int) + W32 1 = W32 (((k + 1 : Nat)) : Int) := by word
    iapply HΦ
    rw [← h2]
    iframe
  · simp only [adderG, pendingG, addBudgetBack, ↓reduceIte]
    exact sync.tokJoinLS.WaitGroup.wp_Add_of sync.WaitGroup.wp_Add P' _ 0 2 wg k P

/-- The `go` statement of a client goroutine: it runs with the right to call `Done`, `applyTok` and
`restTok`, and must exit with a whole thread token; the adder gets its token back. -/
theorem wp_adderG_fork (thr : Bool) (wg : Loc) (P : IProp GF) (s : Stuckness) (E : CoPset)
    (HE : ↑(sync.join.wgjN.@"inv") ⊆ E) (e : Expr) (Φ : val → IProp GF) :
    ⊢ pendingG thr wg P -∗
      ▷ (doneG thr wg P -∗ applyTok -∗ restTok thr -∗
          WP e @ s; ⊤ {{ v, ⌜v.isPanic = false⌝ ∗ threadTok }}) -∗
      ▷ (addBudgetBack thr -∗ Φ #()) -∗
      WP (Fork e) @ s; E {{ Φ }} := by
  cases thr
  · simp only [pendingG, doneG, restTok, addBudgetBack, Bool.false_eq_true, ↓reduceIte]
    iintro Hd He HΦ
    iapply wp_fork_tok_upd
    inext
    iintro Htok _
    icases (threadTok_level0 (GF := GF)).1 $$ Htok with ⟨H0, H1⟩
    icases (threadTokFrom_succ (GF := GF) 1 (threadBound_gt (GF := GF))).1 $$ H1 with ⟨H1, H2⟩
    imodintro
    isplitl [He Hd H0 H1 H2]
    · iapply He $$ Hd [H0 H1] H2
      unfold applyTok
      iframe
    · iapply HΦ
      itrivial
  · simp only [pendingG, doneG, restTok, addBudgetBack, ↓reduceIte]
    iintro Hd He HΦ
    iapply wp_fork_tok_upd
    inext
    iintro Htok _
    icases (threadTok_level0 (GF := GF)).1 $$ Htok with ⟨H0, H1⟩
    imod sync.tokJoinLS.pending_two _ 0 2 wg P E HE $$ [Hd H0] with ⟨Hd, H0, %H2⟩
    · iframe
    icases (threadTokFrom_succ (GF := GF) 1 (threadBound_gt (GF := GF))).1 $$ H1 with ⟨H1, Hf2⟩
    icases (threadTokFrom_succ (GF := GF) 2 H2).1 $$ Hf2 with ⟨Hl2, Hf3⟩
    imod sync.tokJoinLS.start _ 0 2 wg P E HE $$ [Hd Hl2] with ⟨Hd, Hp⟩
    · iframe
    imodintro
    isplitl [He Hd H0 H1 Hf3]
    · iapply He $$ Hd [H0 H1] [Hf3]
      · unfold applyTok
        iframe
      · iframe
        ipureintro; exact H2
    · iapply HΦ $$ Hp

theorem wp_doneG_Done (thr : Bool) (wg : Loc) (P : IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ doneG thr wg P ∗ P }}
      (App (Val (wg @!! go.GoType.PointerType sync.WaitGroup.ty @!! go!"Done")) (Val #()))
    {{ RET #(); doneTok thr }} := by
  cases thr
  · simp only [doneG, doneTok, Bool.false_eq_true, ↓reduceIte]
    exact sync.join.WaitGroup.wp_Done_of sync.WaitGroup.wp_Done P wg
  · simp only [doneG, doneTok, ↓reduceIte]
    exact sync.tokJoinLS.WaitGroup.wp_Done_of sync.WaitGroup.wp_Done _ 0 2 wg P

/-- A client goroutine's token, whole again after its `Done`. -/
theorem threadTok_of_parts (thr : Bool) :
    applyTok (GF := GF) ∗ restTok thr ∗ doneTok thr ⊢ threadTok := by
  cases thr
  · simp only [restTok, doneTok, Bool.false_eq_true, ↓reduceIte]
    unfold applyTok
    iintro ⟨⟨H0, H1⟩, H2, -⟩
    iapply (threadTok_level0 (GF := GF)).2
    iframe H0
    iapply (threadTokFrom_succ (GF := GF) 1 (threadBound_gt (GF := GF))).2
    iframe
  · simp only [restTok, doneTok, ↓reduceIte]
    unfold applyTok
    iintro ⟨⟨H0, H1⟩, ⟨H3, %H2⟩, Hl2⟩
    iapply (threadTok_level0 (GF := GF)).2
    iframe H0
    iapply (threadTokFrom_succ (GF := GF) 1 (threadBound_gt (GF := GF))).2
    iframe H1
    iapply (threadTokFrom_succ (GF := GF) 2 H2).2
    iframe

theorem wp_adderG_Wait (thr : Bool) (wg : Loc) (k : Nat) (P : IProp GF) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.sync ∗ adderG thr wg k P }}
      (App (Val (wg @!! go.GoType.PointerType sync.WaitGroup.ty @!! go!"Wait")) (Val #()))
    {{ RET #(); ▷ P }} := by
  cases thr
  · simp only [adderG, Bool.false_eq_true, ↓reduceIte]
    wp_start_folded as Ha
    wp_apply (sync.join.WaitGroup.wp_Wait_of sync.WaitGroup.wp_Wait P _ wg) $$ [Ha] as ⟨HP, -⟩
    · iframe
    iapply HΦ
    iexact HP
  · simp only [adderG, ↓reduceIte]
    wp_start_folded as Ha
    wp_apply (sync.tokJoinLS.WaitGroup.wp_Wait_of sync.WaitGroup.wp_Wait _ 0 2 wg k P) $$ [Ha]
      as ⟨HP, -⟩
    · iframe
    iapply HΦ
    iexact HP

theorem History.wp_proof
    (wp_runClient : runClient.spec (GF := GF) (hG := hG)) :
    History.spec (GF := GF) (hG := hG) :=
    fun σ F apply gen clock inOk Q libState P clockVal t0 Eapp Eclk clients ops thr => by
  wp_start as ⟨#Happly, #Hgen, #Hclock, Hlib, Hclk, Hcalls, Hbud, %Hpre⟩
  obtain ⟨HEapp, HEclk, Hc0, Hops, Hbound⟩ := Hpre
  icases addBudget_split thr clients $$ Hbud with ⟨Htk, %Hthr⟩
  wp_auto
  wp_apply (wp_slice_make2 (V := GoSlice) clients) as %hsl ⟨Hhs, -⟩
  · ipureintro; exact Hc0
  ihave %Hhl := ownSlice_len _ _ _ $$ Hhs
  ihave Hcells := ownSlice_replicate_elems hsl (sint.nat clients) (zero_val GoSlice) (DFrac.own 1)
    $$ Hhs
  imod initMap_alloc (GF := GF) (α := OpV × F.D) (sint.nat clients) ([], t0) with ⟨%γ, Hauth, Htoks⟩
  imod inv_alloc lintestN ⊤ (linInv (liftM F.M) libState clockVal (sint.nat clients) γ)
    $$ [Hlib Hclk Hauth] with #Hinv
  · inext
    iexists F.M.init, t0, [], _
    iframe
    ipureintro
    exact InvOk.init (liftM F.M) (sint.nat clients) t0
  imod sync.init_WaitGroup (sync.join.wgjN.@"wg") wg_ptr $$ wg with ⟨%γwg, Hwg⟩
  imod adderG_init thr wg_ptr γwg Hthr.1 $$ Hwg with Hwg
  ihave Hwg : adderG thr wg_ptr (sint.nat (W64 0))
      iprop([∗list] c ∈ List.range (sint.nat (W64 0)), clientDoneId F inOk Q γ hsl clients ((fun _ : Nat => sint.nat ops) c) c)
      $$ [Hwg]
  · rw [show sint.nat (W64 0) = 0 from rfl, List.range_zero]
    iapply adderG_wand $$ [] Hwg
    iintro _
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2
    iempintro
  ipersist histories
  ipersist ops
  ipersist gen
  ipersist apply
  ipersist clock
  have H00 : sint.nat (W64 0) = 0 := rfl
  ihave Hcells : ([∗list] c ∈ List.range' (sint.nat (W64 0)) (sint.nat clients - sint.nat (W64 0)),
      typedPointsto (sliceIndexRef GoSlice ((c : Nat) : Int) hsl) (zero_val GoSlice)
        (DFrac.own 1) : IProp GF) $$ [Hcells]
  · rw [H00, Nat.sub_zero, ← List.range_eq_range']; iexact Hcells
  ihave Htoks : ([∗list] c ∈ List.range' (sint.nat (W64 0)) (sint.nat clients - sint.nat (W64 0)),
      clientTok (α := OpV × F.D) γ c ([], t0) : IProp GF) $$ [Htoks]
  · rw [H00, Nat.sub_zero, ← List.range_eq_range']; iexact Htoks
  ihave Hcalls : ([∗list] c ∈ List.range' (sint.nat (W64 0)) (sint.nat clients - sint.nat (W64 0)),
      calls (P c) (sint.nat ops) : IProp GF) $$ [Hcalls]
  · rw [H00, Nat.sub_zero, ← List.range_eq_range']; iexact Hcalls
  ihave HI : (∃ (k : w64) (p : Loc),
      "Hiter" ∷ «$iter_id_ptr» ↦ p ∗ "idc" ∷ p ↦ k ∗
      "Hwg" ∷ adderG thr wg_ptr (sint.nat k)
        ([∗list] c ∈ List.range (sint.nat k), clientDoneId F inOk Q γ hsl clients ((fun _ : Nat => sint.nat ops) c) c) ∗
      "Htk" ∷ addBudgetBack thr ∗
      "Hcells" ∷ ([∗list] c ∈ List.range' (sint.nat k) (sint.nat clients - sint.nat k),
        typedPointsto (sliceIndexRef GoSlice ((c : Nat) : Int) hsl) (zero_val GoSlice)
          (DFrac.own 1)) ∗
      "Htoks" ∷ ([∗list] c ∈ List.range' (sint.nat k) (sint.nat clients - sint.nat k),
        clientTok (α := OpV × F.D) γ c ([], t0)) ∗
      "Hcalls" ∷ ([∗list] c ∈ List.range' (sint.nat k) (sint.nat clients - sint.nat k),
        calls (P c) (sint.nat ops)) ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z clients⌝ : IProp GF)
    $$ [«$iter_id» id Hwg Hcells Htoks Hcalls Htk]
  · iexists W64 0, id_ptr
    iframe
    ipureintro
    exact ⟨by decide, by word⟩
  wp_for HI
  wp_if_destruct
  · have Hlt : sint.Z k < sint.Z clients := by simpa using Hif
    have hkn : sint.nat k < sint.nat clients := by word
    wp_apply (wp_adderG_Add thr
      (clientDoneId F inOk Q γ hsl clients ((fun _ : Nat => sint.nat ops) (sint.nat k)) (sint.nat k)) wg_ptr
      (sint.nat k) _ (fun h => by have := Hthr.2 h; word)) $$ [Hwg Htk] as ⟨Hwg, Hdone⟩
    · iframe
    rw [show sint.nat clients - sint.nat k = (sint.nat clients - (sint.nat k + 1)) + 1 by omega,
      List.range'_succ]
    icases BigSepL.bigSepL_cons.1 $$ Hcells with ⟨Hcell, Hcells⟩
    icases BigSepL.bigSepL_cons.1 $$ Htoks with ⟨Htok, Htoks⟩
    icases BigSepL.bigSepL_cons.1 $$ Hcalls with ⟨Hcall, Hcalls⟩
    ipersist idc
    wp_apply (wp_adderG_fork thr wg_ptr _ _ _ (fun _ _ => CoPset.mem_full)) $$ [Hdone] [Hcell Htok Hcall]
    · iexact Hdone
    · iintro Hdone Htt Hrest
      wp_auto
      wp_apply wp_runClient σ F inOk Q libState P clockVal Eapp Eclk (sint.nat clients) γ apply gen
        clock k ops t0 clients HEapp HEclk Hk.1 Hlt $$ [Htok Htt Hcall] as %sl ⟨%hc, %Lc, %lr', Hsl, Htok, %Hok, #Hio, #Hins, HQ, Htt, Hrc⟩
      · iframe #
        iframe
      have Hb : 0 ≤ sint.Z k ∧ sint.Z k < sint.Z hsl.len := by
        have := Hhl.1
        simp only [List.length_replicate] at this
        exact ⟨Hk.1, by word⟩
      rw [ite_eq_left Hb]
      have hkk : ((sint.nat k : Nat) : Int) = sint.Z k := by word
      ihave Hcell : (typedPointsto (sliceIndexRef GoSlice (sint.Z k) hsl) (zero_val GoSlice)
          (DFrac.own 1) : IProp GF) $$ [Hcell]
      · rw [← hkk]; iexact Hcell
      ihave Hrc : (⧗ hc.length : IProp GF) $$ [Hrc]
      · rw [Hok.1.1, List.length_map, Hok.2]; iexact Hrc
      wp_auto
      wp_apply (wp_doneG_Done thr wg_ptr
        (clientDoneId F inOk Q γ hsl clients ((fun _ : Nat => sint.nat ops) (sint.nat k)) (sint.nat k))) $$ [Hdone Hcell Hsl Htok HQ Hrc]
        as Hdt
      · iframe Hdone
        unfold clientDoneId
        iexists sl, hc, Lc, lr', k
        rw [hkk]
        iframe
        isplitr
        · ipureintro; exact ⟨Hok.1, Hok.2, Hk.1, Hlt⟩
        iframe #
      ihave Htt := threadTok_of_parts thr $$ [Htt Hrest Hdt]
      · iframe
      iframe Htt
    iintro Htk
    (try wp_auto)
    wp_for_post
    have hk1 : sint.nat (k + W64 1) = sint.nat k + 1 := by word
    iframe
    iexists (k + W64 1), id_ptr
    rw [hk1]
    iframe
    unfold named
    isplitl [Hwg]
    · iapply adderG_wand $$ [] Hwg
      iintro ⟨H1, H2⟩
      rw [List.range_succ]
      iapply BigSepL.bigSepL_snoc.2
      iframe
    ipureintro
    refine ⟨by word, by word⟩
  · have Hkc : sint.nat k = sint.nat clients := by
      have : ¬ sint.Z k < sint.Z clients := by simpa using Hif
      word
    rw [Hkc]
    iclear Hcells Htoks Hcalls
    wp_apply (lc := 2) (wp_adderG_Wait thr wg_ptr _ _) $$ [$Hwg] as Hres
    imod lc_fupd_elim_later $$ Hlc1 Hres with Hres
    iclear Hiter idc
    ihave Hnil := ownSlice_nil (V := Operation) (GF := GF) (DFrac.own 1)
    ihave Hocap := ownSliceCap_nil (V := Operation) (GF := GF)
    ihave Htoks0 := (BigSepL.bigSepL_nil (PROP := IProp GF) (A := Nat × ClientV (OpV × F.D))
      (Φ := fun _ p => clientTok γ p.1 p.2)).2 $$ []
    · iempintro
    ihave Hres : ([∗list] c ∈ List.range' (sint.nat (W64 0)) (sint.nat clients - sint.nat (W64 0)),
        clientDoneId F inOk Q γ hsl clients ((fun _ : Nat => sint.nat ops) c) c : IProp GF) $$ [Hres]
    · rw [H00, Nat.sub_zero, ← List.range_eq_range']; iexact Hres
    imod receipt_zero (GF := GF) with Hr0
    ihave HJ : (∃ (j : w64) (osl : GoSlice) (hs : List (List Operation))
        (ps : List (Nat × ClientV (OpV × F.D))) (hv : GoSlice),
        "i" ∷ i_ptr ↦ j ∗ "operations" ∷ operations_ptr ↦ osl ∗ "Hops" ∷ osl ↦* hs.flatten ∗
        "Hocap" ∷ ownSliceCap Operation osl (DFrac.own 1) ∗ "h" ∷ h_ptr ↦ hv ∗
        "Hres" ∷ ([∗list] c ∈ List.range' (sint.nat j) (sint.nat clients - sint.nat j),
          clientDoneId F inOk Q γ hsl clients ((fun _ : Nat => sint.nat ops) c) c) ∗
        "Htoks" ∷ ([∗list] p ∈ ps, clientTok γ p.1 p.2) ∗
        "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z clients ∧ hs.length = sint.nat j ∧
          ClientsOk (fun _ : Nat => sint.nat ops) hs (ps.map prjP)⌝ ∗
        "#Hio" ∷ decsOk F (dsOf ps) ∗
        "#Hins" ∷ ([∗list] o ∈ hs.flatten, □ inOk o.ClientId' o.Input') ∗
        "HQ" ∷ ([∗list] o ∈ hs.flatten, Q o.ClientId' o.Input' o.Output') ∗
        "%Hcid" ∷ ⌜∀ o ∈ hs.flatten, 0 ≤ sint.Z o.ClientId' ∧ sint.Z o.ClientId' < sint.Z clients⌝ ∗
        "Hr" ∷ ⧗ hs.flatten.length :
        IProp GF) $$ [i operations Hnil Hocap h Hres Htoks0 Hr0]
    · iexists W64 0, slice.nil, [], [], zero_val GoSlice
      simp only [List.flatten_nil, List.length_nil]
      iframe
      unfold named decsOk
      isplitr
      · iexact Hnil
      isplitr
      · iexact Hocap
      isplitr
      · ipureintro
        exact ⟨by decide, by word, rfl, ClientsOk.nil (fun _ : Nat => sint.nat ops)⟩
      isplitr
      · rw [show dsOf ([] : List (Nat × ClientV (OpV × F.D))) = [] from rfl]
        iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2
        iempintro
      isplitr
      · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2
        iempintro
      isplitr
      · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2
        iempintro
      ipureintro
      intro o ho
      cases ho
    iapply wp_fupd
    wp_for HJ
    wp_if_destruct
    · have Hlt : sint.Z j < sint.Z hsl.len := by simpa [intoVal_eq_iff] using Hif
      have hjn : sint.nat j < sint.nat clients := by
        have := Hhl.1
        simp only [List.length_replicate] at this
        word
      rw [ite_eq_left ⟨Hj.1, Hlt⟩]
      rw [show sint.nat clients - sint.nat j = (sint.nat clients - (sint.nat j + 1)) + 1 by omega,
        List.range'_succ]
      icases BigSepL.bigSepL_cons.1 $$ Hres with ⟨Hc, Hres⟩
      iunfold clientDoneId at Hc
      icases Hc with ⟨%sl, %hc, %Lc, %lr, %cid, Hcell, Hsl, Htok, %Hok, #Hio', #Hins', HQ', Hrc⟩
      ihave #Hins' := (BigSepL.bigSepL_mono (Φ := fun _ o => iprop(□ inOk cid o.Input'))
        (Ψ := fun _ o => iprop(□ inOk o.ClientId' o.Input')) (l := hc)
        (fun hk => by rw [ClientOk.clientId Hok.1 hk])) $$ Hins'
      ihave HQ' := (BigSepL.bigSepL_mono (Φ := fun _ o => Q cid o.Input' o.Output')
        (Ψ := fun _ o => Q o.ClientId' o.Input' o.Output') (l := hc)
        (fun hk => by rw [ClientOk.clientId Hok.1 hk])) $$ HQ'
      have hjj : ((sint.nat j : Nat) : Int) = sint.Z j := by word
      ihave Hcell : (typedPointsto (sliceIndexRef GoSlice (sint.Z j) hsl) sl (DFrac.own 1) :
          IProp GF) $$ [Hcell]
      · rw [← hjj]; iexact Hcell
      wp_auto
      wp_apply wp_slice_append $$ [$Hops $Hocap $Hsl] as %osl' ⟨Hops, Hocap, -⟩
      wp_for_post
      have hj1 : sint.nat (j + W64 1) = sint.nat j + 1 := by word
      have hlen : hs.length = sint.nat j := Hj.2.2.1
      ihave Hr : (⧗ (hs.flatten ++ hc).length : IProp GF) $$ [Hr Hrc]
      · rw [List.length_append]
        iapply (receipt_add (GF := GF) _ _).2
        iframe
      iframe
      iexists (j + W64 1), osl', hs ++ [hc], ps ++ [(hs.length, (Lc, lr))], sl
      rw [hj1, List.flatten_append, List.flatten_singleton]
      iframe
      isplitl [Htok]
      · iapply BigSepL.bigSepL_singleton.2
        rw [hlen]
        iexact Htok
      isplitr
      · ipureintro
        rw [List.map_append, List.map_singleton]
        exact ⟨by word, by word, by simp [hlen], Hj.2.2.2.snoc cid hc (Lc.map prjRec) lr Hok.1
          (by rw [List.length_map, Hok.2.1])⟩
      isplitr
      · unfold decsOk
        rw [dsOf_snoc]
        iapply BigSepL.bigSepL_append.2
        iframe #
      isplitr
      · iapply BigSepL.bigSepL_append.2
        iframe #
      ipureintro
      intro o ho
      rcases List.mem_append.1 ho with ho | ho
      · exact Hcid o ho
      · rw [ClientOk.clientId_mem Hok.1 ho]; exact Hok.2.2
    · have Hge : ¬ sint.Z j < sint.Z hsl.len := by simpa [intoVal_eq_iff] using Hif
      have hjn : sint.nat j = sint.nat clients := by
        have := Hhl.1
        simp only [List.length_replicate] at this
        word
      iinv Hinv with Hi Hclose
      imod lc_fupd_elim_later $$ Hlc2 Hi with Hi
      icases Hi with ⟨%s, %t, %L, %Ls, Hlib, Hcv, Hauth, %Hok⟩
      ihave %Hlook := toks_lookup γ 1 Ls ps $$ Hauth Htoks
      ihave %Hrl := receipt_lt (GF := GF) _ $$ Hr
      imod Hclose $$ [Hlib Hcv Hauth] with -
      · inext
        iexists s, t, L, Ls
        iframe
        ipureintro
        exact Hok
      imodintro
      have Hhn : hs.length = sint.nat clients := by rw [Hj.2.2.1, hjn]
      -- the table: the clients' operations with their decodings
      iunfold decsOk at Hio
      ihave ⟨%LT, %Hst, #HioT⟩ := F.tab (dsOf ps) $$ Hio
      have Hcov := Hj.2.2.2.cover Hhn prjP ps rfl
      have Hmem := Hok.io_mem (ps := ps) (fun c hc => by
        obtain ⟨q, hq, hqc⟩ := Hcov c hc; exact ⟨q, hq, hqc⟩) Hlook
      have HokT := Hok.prj (M' := (F.S LT).M) (F.init LT) (fun e he s => Hst e.io (Hmem e he) s)
      have Hlin := final_linearizable HokT Hj.2.2.2 Hhn (lookup_prjP Hlook)
      ihave #HioS : (opsIoOk (F.S LT) hs.flatten : IProp GF) $$ []
      · iapply opsIoOk_of_ds (F.S LT) (dsOf ps) hs.flatten Hj.2.2.2.op_mem
        iexact HioT
      have Hflen : (hs.flatten.length : Int) = sint.Z clients * sint.Z ops := by
        have hsum : ∀ n m : Nat, ((List.range n).map fun _ : Nat => m).sum = n * m := by
          intro n m
          induction n with
          | zero => simp
          | succ k ih => rw [List.range_succ, List.map_append, List.sum_append, ih]; simp [Nat.succ_mul]
        rw [final_length Hj.2.2.2 Hhn, hsum]
        push_cast
        have h1 : ((sint.nat clients : Nat) : Int) = sint.Z clients := by word
        have h3 : ((sint.nat ops : Nat) : Int) = sint.Z ops := by word
        rw [h1, h3]
      have Hlen60 : (hs.flatten.length : Int) < 2 ^ 60 := by
        rcases Hbound with h | h
        · rw [Hflen]; exact h
        · omega
      have HhistOk := final_histOk Hj.2.2.2 Hlen60
      iapply HΦ
      iexists LT
      iframe
      iframe #
      ipureintro
      exact ⟨HhistOk, Hlin, Hflen, Hcid⟩

end proof

end perclient
end EtcdGrove
end Perennial
