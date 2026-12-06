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
def clientDoneId {σ : Type} (S : ModelSpec GF σ) (inOk : w64 → GoInterface → IProp GF)
    (Q : w64 → GoInterface → GoInterface → IProp GF) (γ : GName)
    (hsl : GoSlice) (clients : w64) (m : Nat) (c : Nat) : IProp GF :=
  iprop(∃ (sl : GoSlice) (hc : List Operation) (Lc : List (OpV × w64)) (lr cid : w64),
    typedPointsto (sliceIndexRef GoSlice ((c : Nat) : Int) hsl) sl (DFrac.own 1) ∗ sl ↦* hc ∗
    clientTok γ c (Lc, lr) ∗
    ⌜ClientOk cid hc Lc ∧ Lc.length = m ∧ 0 ≤ sint.Z cid ∧ sint.Z cid < sint.Z clients⌝ ∗
    opsIoOk S hc ∗ ([∗list] o ∈ hc, □ inOk cid o.Input') ∗ ([∗list] o ∈ hc, Q cid o.Input' o.Output') ∗
    ⧗ hc.length)

theorem History.wp_proof
    (wp_runClient : runClient.spec (GF := GF) (hG := hG)) :
    History.spec (GF := GF) (hG := hG) :=
    fun σ S apply gen clock inOk Q libState P clockVal t0 Eapp Eclk clients ops => by
  wp_start as ⟨#Happly, #Hgen, #Hclock, Hlib, Hclk, Hcalls, %Hpre⟩
  obtain ⟨HEapp, HEclk, Hc0, Hc31, Hops, Hbound⟩ := Hpre
  wp_auto
  wp_apply (wp_slice_make2 (V := GoSlice) clients) as %hsl ⟨Hhs, -⟩
  · ipureintro; exact Hc0
  ihave %Hhl := ownSlice_len _ _ _ $$ Hhs
  ihave Hcells := ownSlice_replicate_elems hsl (sint.nat clients) (zero_val GoSlice) (DFrac.own 1)
    $$ Hhs
  imod initMap_alloc (GF := GF) (sint.nat clients) ([], t0) with ⟨%γ, Hauth, Htoks⟩
  imod inv_alloc lintestN ⊤ (linInv S.M libState clockVal (sint.nat clients) γ)
    $$ [Hlib Hclk Hauth] with #Hinv
  · inext
    iexists S.M.init, t0, [], _
    iframe
    ipureintro
    exact InvOk.init S.M (sint.nat clients) t0
  imod sync.init_WaitGroup (sync.join.wgjN.@"wg") wg_ptr $$ wg with ⟨%γwg, Hwg⟩
  imod sync.join.init wg_ptr γwg $$ Hwg with Hwg
  ihave Hwg := sync.join.ownAdder_wand
    iprop([∗list] c ∈ List.range (sint.nat (W64 0)), clientDoneId S inOk Q γ hsl clients ((fun _ : Nat => sint.nat ops) c) c)
    wg_ptr (W32 0) iprop(True) $$ [] Hwg
  · iintro _
    rw [show sint.nat (W64 0) = 0 from rfl, List.range_zero]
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
      clientTok γ c ([], t0) : IProp GF) $$ [Htoks]
  · rw [H00, Nat.sub_zero, ← List.range_eq_range']; iexact Htoks
  ihave Hcalls : ([∗list] c ∈ List.range' (sint.nat (W64 0)) (sint.nat clients - sint.nat (W64 0)),
      calls (P c) (sint.nat ops) : IProp GF) $$ [Hcalls]
  · rw [H00, Nat.sub_zero, ← List.range_eq_range']; iexact Hcalls
  ihave HI : (∃ (k : w64) (p : Loc) (na : w32),
      "Hiter" ∷ «$iter_id_ptr» ↦ p ∗ "idc" ∷ p ↦ k ∗
      "Hwg" ∷ sync.join.ownAdder wg_ptr na
        ([∗list] c ∈ List.range (sint.nat k), clientDoneId S inOk Q γ hsl clients ((fun _ : Nat => sint.nat ops) c) c) ∗
      "Hcells" ∷ ([∗list] c ∈ List.range' (sint.nat k) (sint.nat clients - sint.nat k),
        typedPointsto (sliceIndexRef GoSlice ((c : Nat) : Int) hsl) (zero_val GoSlice)
          (DFrac.own 1)) ∗
      "Htoks" ∷ ([∗list] c ∈ List.range' (sint.nat k) (sint.nat clients - sint.nat k),
        clientTok γ c ([], t0)) ∗
      "Hcalls" ∷ ([∗list] c ∈ List.range' (sint.nat k) (sint.nat clients - sint.nat k),
        calls (P c) (sint.nat ops)) ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z clients ∧ sint.Z na = sint.Z k⌝ : IProp GF)
    $$ [«$iter_id» id Hwg Hcells Htoks Hcalls]
  · iexists W64 0, id_ptr, W32 0
    iframe
    ipureintro
    exact ⟨by decide, by word, by decide⟩
  wp_for HI
  wp_if_destruct
  · have Hlt : sint.Z k < sint.Z clients := by simpa using Hif
    have hkn : sint.nat k < sint.nat clients := by word
    wp_apply (sync.join.WaitGroup.wp_Add_of sync.WaitGroup.wp_Add
      (clientDoneId S inOk Q γ hsl clients ((fun _ : Nat => sint.nat ops) (sint.nat k)) (sint.nat k)) wg_ptr _ na) $$ [Hwg] as ⟨Hwg, Hdone⟩
    · iframe; ipureintro; word
    rw [show sint.nat clients - sint.nat k = (sint.nat clients - (sint.nat k + 1)) + 1 by omega,
      List.range'_succ]
    icases BigSepL.bigSepL_cons.1 $$ Hcells with ⟨Hcell, Hcells⟩
    icases BigSepL.bigSepL_cons.1 $$ Htoks with ⟨Htok, Htoks⟩
    icases BigSepL.bigSepL_cons.1 $$ Hcalls with ⟨Hcall, Hcalls⟩
    ipersist idc
    wp_apply wp_fork_tok_body $$ [Hdone Hcell Htok Hcall]
    · iintro Htt
      wp_auto
      wp_apply wp_runClient σ S inOk Q libState P clockVal Eapp Eclk (sint.nat clients) γ apply gen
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
      · rw [Hok.1.1, Hok.2]; iexact Hrc
      wp_auto
      wp_apply (sync.join.WaitGroup.wp_Done_of sync.WaitGroup.wp_Done
        (clientDoneId S inOk Q γ hsl clients ((fun _ : Nat => sint.nat ops) (sint.nat k)) (sint.nat k)) wg_ptr) $$ [Hdone Hcell Hsl Htok HQ Hrc]
      · iframe Hdone
        unfold clientDoneId
        iexists sl, hc, Lc, lr', k
        rw [hkk]
        iframe
        isplitr
        · ipureintro; exact ⟨Hok.1, Hok.2, Hk.1, Hlt⟩
        iframe #
      iframe Htt
    wp_for_post
    have hk1 : sint.nat (k + W64 1) = sint.nat k + 1 := by word
    iframe
    iexists (k + W64 1), id_ptr, (na + W32 1)
    rw [hk1]
    iframe
    unfold named
    isplitl [Hwg]
    · iapply sync.join.ownAdder_wand $$ [] Hwg
      iintro ⟨H1, H2⟩
      rw [List.range_succ]
      iapply BigSepL.bigSepL_snoc.2
      iframe
    ipureintro
    refine ⟨by word, by word, by word⟩
  · have Hkc : sint.nat k = sint.nat clients := by
      have : ¬ sint.Z k < sint.Z clients := by simpa using Hif
      word
    rw [Hkc]
    iclear Hcells Htoks Hcalls
    wp_apply (lc := 2) (sync.join.WaitGroup.wp_Wait_of sync.WaitGroup.wp_Wait _ na wg_ptr) $$ [$Hwg]
      as ⟨Hres, -⟩
    imod lc_fupd_elim_later $$ Hlc1 Hres with Hres
    iclear Hiter idc
    ihave Hnil := ownSlice_nil (V := Operation) (GF := GF) (DFrac.own 1)
    ihave Hocap := ownSliceCap_nil (V := Operation) (GF := GF)
    ihave Htoks0 := (BigSepL.bigSepL_nil (PROP := IProp GF) (A := Nat × ClientV)
      (Φ := fun _ p => clientTok γ p.1 p.2)).2 $$ []
    · iempintro
    ihave Hres : ([∗list] c ∈ List.range' (sint.nat (W64 0)) (sint.nat clients - sint.nat (W64 0)),
        clientDoneId S inOk Q γ hsl clients ((fun _ : Nat => sint.nat ops) c) c : IProp GF) $$ [Hres]
    · rw [H00, Nat.sub_zero, ← List.range_eq_range']; iexact Hres
    imod receipt_zero (GF := GF) with Hr0
    ihave HJ : (∃ (j : w64) (osl : GoSlice) (hs : List (List Operation))
        (ps : List (Nat × ClientV)) (hv : GoSlice),
        "i" ∷ i_ptr ↦ j ∗ "operations" ∷ operations_ptr ↦ osl ∗ "Hops" ∷ osl ↦* hs.flatten ∗
        "Hocap" ∷ ownSliceCap Operation osl (DFrac.own 1) ∗ "h" ∷ h_ptr ↦ hv ∗
        "Hres" ∷ ([∗list] c ∈ List.range' (sint.nat j) (sint.nat clients - sint.nat j),
          clientDoneId S inOk Q γ hsl clients ((fun _ : Nat => sint.nat ops) c) c) ∗
        "Htoks" ∷ ([∗list] p ∈ ps, clientTok γ p.1 p.2) ∗
        "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z clients ∧ hs.length = sint.nat j ∧
          ClientsOk (fun _ : Nat => sint.nat ops) hs ps⌝ ∗
        "#Hio" ∷ opsIoOk S hs.flatten ∗
        "#Hins" ∷ ([∗list] o ∈ hs.flatten, □ inOk o.ClientId' o.Input') ∗
        "HQ" ∷ ([∗list] o ∈ hs.flatten, Q o.ClientId' o.Input' o.Output') ∗
        "%Hcid" ∷ ⌜∀ o ∈ hs.flatten, 0 ≤ sint.Z o.ClientId' ∧ sint.Z o.ClientId' < sint.Z clients⌝ ∗
        "Hr" ∷ ⧗ hs.flatten.length :
        IProp GF) $$ [i operations Hnil Hocap h Hres Htoks0 Hr0]
    · iexists W64 0, slice.nil, [], [], zero_val GoSlice
      simp only [List.flatten_nil, List.length_nil]
      iframe
      unfold named opsIoOk
      isplitr
      · iexact Hnil
      isplitr
      · iexact Hocap
      isplitr
      · ipureintro
        exact ⟨by decide, by word, rfl, ClientsOk.nil (fun _ : Nat => sint.nat ops)⟩
      isplitr
      · iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2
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
        exact ⟨by word, by word, by simp [hlen], Hj.2.2.2.snoc cid hc Lc lr Hok.1 Hok.2.1⟩
      isplitr
      · unfold opsIoOk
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
      have Hlin := final_linearizable Hok Hj.2.2.2 Hhn Hlook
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
      iframe
      iframe #
      ipureintro
      exact ⟨HhistOk, Hlin, Hflen, Hcid⟩

end proof

end perclient
end EtcdGrove
end Perennial
