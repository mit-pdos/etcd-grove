/-
Lean-first (no Rocq counterpart).

`RunLin2.wp_proofChk`: **the one proof of `RunLin2`** (`RunLin2.spec` follows from it, `RunLin2.spec_of_specChk`;
until 2026-11-29 a second proof in `RunLin2.lean`). The clients of both groups and porcupine's check, on the checker's
model `Sc`, then the linearization porcupine returned (`linInfoOk`), reordered by `orderByLinearization`
(`isLinearization_order`: porcupine's order linearizes the history for `Sc`); client `c` runs `groupOps clients ops
ops2 c` operations (`ClientsOk`'s per-client count). The clients' `S.ioOk` facts become `Sc`'s, the history's
`S`-linearizability (`Hlin`) becomes `Sc`'s, and on `Ok` the history in porcupine's order is `S`-linearizable by
reindexing `Hlin` (`isLinearization_reindex`: linearizability does not depend on the order the history is listed in).
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.lintest.RunLin2Chk
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.lintest.groupOps
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.lintest.orderByLinearization
public import Spec.github_com.anishathalye.porcupine.LinearizationInfo__PartialLinearizations
public import Spec.github_com.mit_pdos.etcd_grove.examples.lib.lintest.runClient
public import Spec.github_com.anishathalye.porcupine.CheckOperationsVerbose
public import Proof.github_com.anishathalye.porcupine.Soundness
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
namespace lintest

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode
open github_com.anishathalye.porcupine github_com.anishathalye.porcupine.Theory

section pure
variable [GooseExts]

/-- **Linearizability does not depend on the order a history is listed in**: `π` linearizes `h`, and `ρ` lists
`h`'s indices once each; then `h` listed in `ρ`'s order is linearized by `π` reindexed. -/
theorem isLinearization_reindex {σ α : Type} {M : SeqModel σ α} {h : List (Op α)} {π ρ : List Nat}
    (hπ : IsLinearization M h π) (hρn : ρ.Nodup) (hρm : ∀ k, k ∈ ρ ↔ k < h.length) :
    IsLinearization M (ρ.filterMap (h[·]?)) (π.map ρ.idxOf) := by
  obtain ⟨hnd, hmem, hrun, hpw⟩ := hπ
  have hsome : ∀ k ∈ ρ, (h[k]?).isSome := fun k hk => by
    simp [List.getElem?_eq_getElem ((hρm k).1 hk)]
  have hlen := length_filterMap_all (h[·]?) ρ hsome
  have hget := getElem?_filterMap_all (h[·]?) ρ hsome
  have hπρ : ∀ k ∈ π, k ∈ ρ := fun k hk => (hρm k).2 ((hmem k).1 hk).1
  have hidx : ∀ k ∈ ρ, ρ.idxOf k < ρ.length ∧ ρ[ρ.idxOf k]? = some k := fun k hk => by
    have hl : ρ.idxOf k < ρ.length := List.idxOf_lt_length_iff.2 hk
    exact ⟨hl, by rw [List.getElem?_eq_getElem hl, List.getElem_idxOf hl]⟩
  have hkey : ∀ k ∈ π, (ρ.filterMap (h[·]?))[ρ.idxOf k]? = h[k]? := fun k hk => by
    rw [hget, (hidx k (hπρ k hk)).2, Option.bind_some]
  refine ⟨?_, fun k => ?_, ?_, ?_⟩
  · refine List.pairwise_map.2 (hnd.imp_of_mem fun {x y} hx hy hne hxy => hne ?_)
    have h1 := (hidx x (hπρ x hx)).2
    rw [hxy, (hidx y (hπρ y hy)).2] at h1
    exact (Option.some.inj h1).symm
  · rw [hlen, List.mem_map]
    constructor
    · rintro ⟨j, hj, rfl⟩; exact ⟨(hidx j (hπρ j hj)).1, id⟩
    · rintro ⟨hk, -⟩
      have hj : ρ[k] ∈ ρ := List.getElem_mem hk
      refine ⟨ρ[k], (hmem _).2 ⟨(hρm _).1 hj, id⟩, ?_⟩
      have hl : ρ.idxOf ρ[k] < ρ.length := List.idxOf_lt_length_iff.2 hj
      exact (hρn.getElem_inj (hi := hl) (hj := hk)).1 (List.getElem_idxOf hl)
  · have hv : vals (ρ.filterMap (h[·]?)) (π.map ρ.idxOf) = vals h π := by
      unfold vals
      rw [List.filterMap_map]
      have hc : ∀ l : List Nat, (∀ k ∈ l, k ∈ π) →
          l.filterMap ((fun k => ((ρ.filterMap (h[·]?))[k]?).map Op.val) ∘ ρ.idxOf) =
            l.filterMap fun k => (h[k]?).map Op.val := by
        intro l
        induction l with
        | nil => intro _; rfl
        | cons a l ih =>
          intro hl
          simp only [List.filterMap_cons, Function.comp_apply, hkey a (hl a List.mem_cons_self),
            ih fun k hk => hl k (List.mem_cons_of_mem _ hk)]
      exact hc π fun _ hk => hk
    rw [hv]; exact hrun
  · rw [List.pairwise_map]
    refine hpw.imp_of_mem fun {a b} ha hb hn hp => hn ?_
    unfold Prec at hp ⊢
    rwa [hkey a ha, hkey b hb] at hp

/-- `isLinearization_reindex` for a slice of `Operation`s in the order of the ids porcupine returns for another
model `M'`. -/
theorem linearizable_order {σ σ' : Type} {M : SeqModel σ OpV} {M' : SeqModel σ' OpV} {os : List Operation}
    {xs : List w64}
    (hl : IsLinearization M' (histOf os) (xs.map fun x => (sint.Z x).toNat))
    (hlin : Linearizable M (histOf os)) :
    Linearizable M (histOf (xs.filterMap (fun x => os[(sint.Z x).toNat]?))) := by
  have hh : histOf (xs.filterMap (fun x => os[(sint.Z x).toNat]?)) =
      (xs.map fun x => (sint.Z x).toNat).filterMap ((histOf os)[·]?) := by
    unfold histOf
    rw [List.filterMap_map, List.map_filterMap]
    congr 1
    funext x
    simp [List.getElem?_map]
  obtain ⟨π, hπ⟩ := hlin
  rw [hh]
  exact ⟨_, isLinearization_reindex hπ hl.1 fun k => by simpa using hl.2.1 k⟩


end pure

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.lib.lintest.Assumptions]

theorem RunLin2.wp_proofChk
    (wp_runClient : runClient.spec (GF := GF) (hG := hG))
    (wp_CheckOperationsVerbose : porcupine.CheckOperationsVerbose.spec (GF := GF) (hG := hG))
    (wp_PartialLinearizations :
      porcupine.LinearizationInfo.PartialLinearizations.spec (GF := GF) (hG := hG))
    (wp_orderByLinearization : orderByLinearization.spec (GF := GF) (hG := hG))
    (wp_groupOps : groupOps.spec (GF := GF) (hG := hG)) :
    RunLin2.specChk (GF := GF) (hG := hG) :=
    fun σ F σc Sc m apply gen clock inOk libState clockVal t0 Eapp Eclk clients ops clients2 ops2 dur
      HSc Hio_c HEapp HEclk Hc0 Hc20 Hc31 Hops Hops2 Hbound => by
  wp_start as ⟨#Hcc, #Hmodel, #Happly, #Hgen, #Hclock, Hlib, Hclk⟩
  wp_auto
  have HN : sint.Z (clients + clients2) = sint.Z clients + sint.Z clients2 := by word
  have HN0 : 0 ≤ sint.Z (clients + clients2) := by omega
  have HNn : sint.nat (clients + clients2) = sint.nat clients + sint.nat clients2 := by word
  wp_apply (wp_slice_make2 (V := GoSlice) (clients + clients2)) as %hsl ⟨Hhs, -⟩
  · ipureintro; exact HN0
  ihave %Hhl := ownSlice_len _ _ _ $$ Hhs
  ihave Hcells := ownSlice_replicate_elems hsl (sint.nat (clients + clients2)) (zero_val GoSlice) (DFrac.own 1)
    $$ Hhs
  imod initMap_alloc (GF := GF) (α := OpV × (F.D ⊕ Nat)) (sint.nat (clients + clients2)) ([], t0)
    with ⟨%γ, Hauth, Htoks⟩
  imod inv_alloc lintestN ⊤ (linInvP F libState clockVal (sint.nat (clients + clients2)) γ)
    $$ [Hlib Hclk Hauth] with #Hinv
  · inext
    iunfold linInvP
    iexists (fun _ => (F.M.init, F.M.init)), F.M.init, F.M.init, t0, [], _
    iframe
    isplitr
    · ipureintro
      exact ⟨F.le_refl _, InvOk.init (liftP F _) (sint.nat (clients + clients2)) t0⟩
    imodintro
    iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2
    iempintro
  imod sync.init_WaitGroup (sync.join.wgjN.@"wg") wg_ptr $$ wg with ⟨%γwg, Hwg⟩
  imod sync.join.init wg_ptr γwg $$ Hwg with Hwg
  ihave Hwg := sync.join.ownAdder_wand
    iprop([∗list] c ∈ List.range (sint.nat (W64 0)), clientDone F γ hsl ((groupOps (sint.nat clients) (sint.nat ops) (sint.nat ops2)) c) c)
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
  ihave Hcells : ([∗list] c ∈ List.range' (sint.nat (W64 0)) (sint.nat (clients + clients2) - sint.nat (W64 0)),
      typedPointsto (sliceIndexRef GoSlice ((c : Nat) : Int) hsl) (zero_val GoSlice)
        (DFrac.own 1) : IProp GF) $$ [Hcells]
  · rw [H00, Nat.sub_zero, ← List.range_eq_range']; iexact Hcells
  ihave Htoks : ([∗list] c ∈ List.range' (sint.nat (W64 0)) (sint.nat (clients + clients2) - sint.nat (W64 0)),
      clientTok (α := OpV × (F.D ⊕ Nat)) γ c ([], t0) : IProp GF) $$ [Htoks]
  · rw [H00, Nat.sub_zero, ← List.range_eq_range']; iexact Htoks
  ihave HI : (∃ (k : w64) (p : Loc) (na : w32),
      "Hiter" ∷ «$iter_id_ptr» ↦ p ∗ "idc" ∷ p ↦ k ∗
      "Hwg" ∷ sync.join.ownAdder wg_ptr na
        ([∗list] c ∈ List.range (sint.nat k), clientDone F γ hsl ((groupOps (sint.nat clients) (sint.nat ops) (sint.nat ops2)) c) c) ∗
      "Hcells" ∷ ([∗list] c ∈ List.range' (sint.nat k) (sint.nat (clients + clients2) - sint.nat k),
        typedPointsto (sliceIndexRef GoSlice ((c : Nat) : Int) hsl) (zero_val GoSlice)
          (DFrac.own 1)) ∗
      "Htoks" ∷ ([∗list] c ∈ List.range' (sint.nat k) (sint.nat (clients + clients2) - sint.nat k),
        clientTok (α := OpV × (F.D ⊕ Nat)) γ c ([], t0)) ∗
      "%Hk" ∷ ⌜0 ≤ sint.Z k ∧ sint.Z k ≤ sint.Z (clients + clients2) ∧ sint.Z na = sint.Z k⌝ : IProp GF)
    $$ [«$iter_id» id Hwg Hcells Htoks]
  · iexists W64 0, id_ptr, W32 0
    iframe
    ipureintro
    exact ⟨by decide, by word, by decide⟩
  wp_for HI
  wp_if_destruct
  · have Hlt : sint.Z k < sint.Z (clients + clients2) := by simpa using Hif
    have hkn : sint.nat k < sint.nat (clients + clients2) := by word
    wp_apply wp_groupOps
    have hnvm : sint.nat (if sint.Z k < sint.Z clients then ops else ops2) = (groupOps (sint.nat clients) (sint.nat ops) (sint.nat ops2)) (sint.nat k) := by
      unfold groupOps
      by_cases h : sint.Z k < sint.Z clients
      · rw [ite_eq_left h, ite_eq_left (by word)]
      · rw [ite_eq_right h, ite_eq_right (by word)]
    wp_apply (sync.join.WaitGroup.wp_Add_of sync.WaitGroup.wp_Add
      (clientDone F γ hsl ((groupOps (sint.nat clients) (sint.nat ops) (sint.nat ops2)) (sint.nat k)) (sint.nat k)) wg_ptr _ na) $$ [Hwg] as ⟨Hwg, Hdone⟩
    · iframe; ipureintro; word
    rw [show sint.nat (clients + clients2) - sint.nat k = (sint.nat (clients + clients2) - (sint.nat k + 1)) + 1 by omega,
      List.range'_succ]
    icases BigSepL.bigSepL_cons.1 $$ Hcells with ⟨Hcell, Hcells⟩
    icases BigSepL.bigSepL_cons.1 $$ Htoks with ⟨Htok, Htoks⟩
    ipersist idc
    ipersist n
    wp_apply wp_fork_tok_body $$ [Hdone Hcell Htok]
    · iintro Htt
      wp_auto
      ihave #HgenB := genSpecB_mono gen inOk _ ((sint.nat (clients + clients2) : Nat) : Int) (by word) $$ Hgen
      wp_apply wp_runClient σ F inOk libState clockVal Eapp Eclk (sint.nat (clients + clients2)) γ apply gen
        clock k (if sint.Z k < sint.Z clients then ops else ops2) t0 HEapp HEclk Hk.1 (by word) $$ [Htok Htt] as %sl ⟨%hc, %Lc, %lr', Hsl, Htok, %Hok, #Hio, Htt⟩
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
      wp_auto
      wp_apply (sync.join.WaitGroup.wp_Done_of sync.WaitGroup.wp_Done
        (clientDone F γ hsl ((groupOps (sint.nat clients) (sint.nat ops) (sint.nat ops2)) (sint.nat k)) (sint.nat k)) wg_ptr) $$ [Hdone Hcell Hsl Htok]
      · iframe Hdone
        unfold clientDone
        iexists sl, hc, Lc, lr', k
        rw [hkk]
        iframe
        isplitr
        · ipureintro; exact ⟨Hok.1, by rw [Hok.2, hnvm]⟩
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
  · have Hkc : sint.nat k = sint.nat (clients + clients2) := by
      have : ¬ sint.Z k < sint.Z (clients + clients2) := by simpa using Hif
      word
    rw [Hkc]
    iclear Hcells Htoks
    wp_apply (lc := 2) (sync.join.WaitGroup.wp_Wait_of sync.WaitGroup.wp_Wait _ na wg_ptr) $$ [$Hwg]
      as ⟨Hres, -⟩
    imod lc_fupd_elim_later $$ Hlc1 Hres with Hres
    iclear Hiter idc
    ihave Hnil := ownSlice_nil (V := Operation) (GF := GF) (DFrac.own 1)
    ihave Hocap := ownSliceCap_nil (V := Operation) (GF := GF)
    ihave Htoks0 := (BigSepL.bigSepL_nil (PROP := IProp GF)
      (A := Nat × ClientV (OpV × (F.D ⊕ Nat))) (Φ := fun _ p => clientTok γ p.1 p.2)).2 $$ []
    · iempintro
    ihave Hres : ([∗list] c ∈ List.range' (sint.nat (W64 0)) (sint.nat (clients + clients2) - sint.nat (W64 0)),
        clientDone F γ hsl ((groupOps (sint.nat clients) (sint.nat ops) (sint.nat ops2)) c) c : IProp GF) $$ [Hres]
    · rw [H00, Nat.sub_zero, ← List.range_eq_range']; iexact Hres
    ihave HJ : (∃ (j : w64) (osl : GoSlice) (hs : List (List Operation))
        (ps : List (Nat × ClientV (OpV × F.D))) (hv : GoSlice),
        "i" ∷ i_ptr ↦ j ∗ "operations" ∷ operations_ptr ↦ osl ∗ "Hops" ∷ osl ↦* hs.flatten ∗
        "Hocap" ∷ ownSliceCap Operation osl (DFrac.own 1) ∗ "h" ∷ h_ptr ↦ hv ∗
        "Hres" ∷ ([∗list] c ∈ List.range' (sint.nat j) (sint.nat (clients + clients2) - sint.nat j),
          clientDone F γ hsl ((groupOps (sint.nat clients) (sint.nat ops) (sint.nat ops2)) c) c) ∗
        "Htoks" ∷ ([∗list] p ∈ ps.map (inlP F), clientTok γ p.1 p.2) ∗
        "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z (clients + clients2) ∧ hs.length = sint.nat j ∧
          ClientsOk (groupOps (sint.nat clients) (sint.nat ops) (sint.nat ops2)) hs (ps.map prjP)⌝ ∗
        "#Hio" ∷ decsOk F (dsOf ps) : IProp GF) $$ [i operations Hnil Hocap h Hres Htoks0]
    · iexists W64 0, slice.nil, [], [], zero_val GoSlice
      simp only [List.flatten_nil]
      rw [show ([] : List (Nat × ClientV (OpV × F.D))).map (inlP F) = [] from rfl]
      iframe
      unfold named decsOk
      isplitr
      · iexact Hnil
      isplitr
      · iexact Hocap
      isplitr
      · ipureintro
        exact ⟨by decide, by word, rfl, ClientsOk.nil (groupOps (sint.nat clients) (sint.nat ops) (sint.nat ops2))⟩
      rw [show dsOf ([] : List (Nat × ClientV (OpV × F.D))) = [] from rfl]
      iapply (BigSepL.bigSepL_nil (PROP := IProp GF)).2
      iempintro
    wp_for HJ
    wp_if_destruct
    · have Hlt : sint.Z j < sint.Z hsl.len := by simpa [intoVal_eq_iff] using Hif
      have hjn : sint.nat j < sint.nat (clients + clients2) := by
        have := Hhl.1
        simp only [List.length_replicate] at this
        word
      rw [ite_eq_left ⟨Hj.1, Hlt⟩]
      rw [show sint.nat (clients + clients2) - sint.nat j = (sint.nat (clients + clients2) - (sint.nat j + 1)) + 1 by omega,
        List.range'_succ]
      icases BigSepL.bigSepL_cons.1 $$ Hres with ⟨Hc, Hres⟩
      iunfold clientDone at Hc
      icases Hc with ⟨%sl, %hc, %Lc, %lr, %cid, Hcell, Hsl, Htok, %Hok, #Hio'⟩
      have hjj : ((sint.nat j : Nat) : Int) = sint.Z j := by word
      ihave Hcell : (typedPointsto (sliceIndexRef GoSlice (sint.Z j) hsl) sl (DFrac.own 1) :
          IProp GF) $$ [Hcell]
      · rw [← hjj]; iexact Hcell
      wp_auto
      wp_apply wp_slice_append $$ [$Hops $Hocap $Hsl] as %osl' ⟨Hops, Hocap, -⟩
      wp_for_post
      have hj1 : sint.nat (j + W64 1) = sint.nat j + 1 := by word
      have hlen : hs.length = sint.nat j := Hj.2.2.1
      iframe
      iexists (j + W64 1), osl', hs ++ [hc], ps ++ [(hs.length, (Lc, lr))], sl
      rw [hj1, List.flatten_append, List.flatten_singleton]
      rw [show (ps ++ [(hs.length, (Lc, lr))]).map (inlP F) =
          ps.map (inlP F) ++ [inlP F (hs.length, (Lc, lr))] by
        rw [List.map_append, List.map_singleton]]
      iframe
      isplitl [Htok]
      · iapply BigSepL.bigSepL_singleton.2
        rw [show inlP F (hs.length, (Lc, lr)) = (hs.length, (Lc.map inlRec, lr)) from rfl, hlen]
        iexact Htok
      isplitr
      · ipureintro
        rw [List.map_append, List.map_singleton]
        exact ⟨by word, by word, by simp [hlen], Hj.2.2.2.snoc cid hc (Lc.map prjRec) lr Hok.1
          (by rw [List.length_map, Hok.2, hlen])⟩
      unfold decsOk
      rw [dsOf_snoc]
      iapply BigSepL.bigSepL_append.2
      iframe #
    · have Hge : ¬ sint.Z j < sint.Z hsl.len := by simpa [intoVal_eq_iff] using Hif
      have hjn : sint.nat j = sint.nat (clients + clients2) := by
        have := Hhl.1
        simp only [List.length_replicate] at this
        word
      iapply fupd_wp
      iinv Hinv with Hi Hclose
      imod lc_fupd_elim_later $$ Hlc2 Hi with Hi
      iunfold linInvP at Hi
      icases Hi with ⟨%P, %s, %u, %t, %L, %Ls, Hlib, Hcv, Hauth, %Hok, #Hpend⟩
      ihave %Hlook := toks_lookup γ 1 Ls (ps.map (inlP F)) $$ Hauth Htoks
      imod Hclose $$ [Hlib Hcv Hauth] with -
      · inext
        iunfold linInvP
        iexists P, s, u, t, L, Ls
        iframe
        isplitr
        · ipureintro
          exact Hok
        iexact Hpend
      obtain ⟨-, Hok⟩ := Hok
      imodintro
      have Hhn : hs.length = sint.nat (clients + clients2) := by rw [Hj.2.2.1, hjn]
      -- the table: the clients' operations with their decodings
      iunfold decsOk at Hio
      ihave ⟨%LT, %Hst, #HioT⟩ := F.tab (dsOf ps) $$ Hio
      have Hcov := Hj.2.2.2.cover Hhn prjP ps rfl
      have Hmem := Hok.io_mem (ps := ps.map (inlP F)) (fun c hc => by
        obtain ⟨q, hq, hqc⟩ := Hcov c hc; exact ⟨inlP F q, List.mem_map_of_mem hq, hqc⟩) Hlook
      -- every logged record holds its decoding (its operation has returned)
      have HokT := Hok.prjG (M' := (F.S LT).M) (F.init LT) (fun e he s => by
        have hm : e.io ∈ dsOf (ps.map (inlP F)) := Hmem e he
        rw [dsOf_inlP] at hm
        obtain ⟨x, hx, hxe⟩ := List.mem_map.1 hm
        rw [← hxe]
        exact Hst x hx s)
      have Hlin := final_linearizable HokT Hj.2.2.2 Hhn (by
        have h := lookup_prjP Hlook
        rwa [prjP_inlP] at h)
      ihave #HioS : (opsIoOk (F.S LT) hs.flatten : IProp GF) $$ []
      · iapply opsIoOk_of_ds (F.S LT) (dsOf ps) hs.flatten Hj.2.2.2.op_mem
        iexact HioT
      have Hflen : (hs.flatten.length : Int) =
          sint.Z clients * sint.Z ops + sint.Z clients2 * sint.Z ops2 := by
        rw [final_length Hj.2.2.2 Hhn, HNn, sum_groupOps]
        push_cast
        have h1 : ((sint.nat clients : Nat) : Int) = sint.Z clients := by word
        have h2 : ((sint.nat clients2 : Nat) : Int) = sint.Z clients2 := by word
        have h3 : ((sint.nat ops : Nat) : Int) = sint.Z ops := by word
        have h4 : ((sint.nat ops2 : Nat) : Int) = sint.Z ops2 := by word
        rw [h1, h2, h3, h4]
      have HhistOk := final_histOk Hj.2.2.2 (by rw [Hflen]; exact Hbound)
      imod ownSlice_persist osl _ _ $$ Hops with #Hops
      ihave #Hioc : (opsIoOk (Sc LT) hs.flatten : IProp GF) $$ []
      · unfold opsIoOk
        iapply BigSepL.bigSepL_mono (fun {_ o} _ => Hio_c LT (Operation.Input' o) (Operation.Output' o))
        iexact HioS
      ihave #HmT := Hmodel $$ %LT
      wp_apply wp_CheckOperationsVerbose σc (Sc LT) m osl hs.flatten DFrac.discard dur $$ [$Hops]
        as %r %info ⟨%Hr, Hli⟩
      · iframe #; ipureintro; exact HhistOk
      have Hres := checkResult_complete Hr (HSc LT _ Hlin)
      have Hpost : r ≠ go!"Illegal" ∧ (sint.Z dur ≤ 0 → r = go!"Ok") := by
        rcases Hres with rfl | ⟨rfl, Hd⟩
        · exact ⟨by decide, fun _ => rfl⟩
        · exact ⟨by decide, fun h => absurd Hd (by omega)⟩
      wp_if_destruct
      · ihave Hli := Hli $$ %trivial
        iunfold linInfoOk at Hli
        icases Hli with ⟨%psls, #Hpsls, %Hpsl, Hparts⟩
        obtain ⟨psl, rfl⟩ : ∃ psl, psls = [psl] := by
          cases psls with
          | nil => simp at Hpsl
          | cons a t => cases t with
            | nil => exact ⟨a, rfl⟩
            | cons b t => simp at Hpsl
        icases BigSepL.bigSepL_cons.1 $$ Hparts with ⟨Hpart, -⟩
        iunfold partLins at Hpart
        icases Hpart with ⟨%lsls, #Hlsls, %Hne1, #Hlins⟩
        have Hne : _ → lsls ≠ [] := fun h => List.ne_nil_of_length_pos (by rw [Hne1 h]; decide)
        simp only [List.getD_cons_zero] at Hne ⊢
        ihave %Hpl1 := ownSlice_len _ _ _ $$ Hpsls
        ihave %Hll := ownSlice_len _ _ _ $$ Hlsls
        wp_apply wp_PartialLinearizations info_ptr (DFrac.own 1) info $$ [info] as info
        · iframe
        have hl1 : info.partialLinearizations'.len = W64 1 := by
          have := Hpl1.1; simp at this; word
        simp only [hl1, decide_true, Bool.not_true]
        wp_auto
        have hb0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z info.partialLinearizations'.len := by
          rw [hl1]; decide
        simp only [hb0, _root_.and_self, ↓reduceIte]
        wp_apply wp_load_slice_index info.partialLinearizations' (sint.Z (W64 0)) [psl]
          DFrac.discard psl (by decide) $$ [] as -
        · iframe #; ipureintro; rfl
        wp_if_destruct
        · -- no linearization: the history is empty
          have hl0 : lsls = [] := by
            apply List.eq_nil_of_length_eq_zero; rw [Hll.1, Hif]; rfl
          have hh0 : hs.flatten = [] := by
            cases hfl : hs.flatten with
            | nil => rfl
            | cons a t => exact absurd hl0 (Hne (by simp [histOf, hfl]))
          iapply HΦ
          isplitr
          · ipureintro; exact Hpost
          iexists [], LT
          isplitr
          · iapply ownSlice_nil
          isplitr
          · unfold opsIoOk; iapply BigSepL.bigSepL_nil.2; iempintro
          ipureintro
          have he : (([] : List Operation).length : Int) =
              sint.Z clients * sint.Z ops + sint.Z clients2 * sint.Z ops2 := by
            rw [← Hflen, hh0]
          exact ⟨fun _ => ⟨he, isLinearization_nil (Sc LT).M⟩, Int.le_of_eq he,
            ⟨_, isLinearization_nil (F.S LT).M⟩, by simp [HistOk]⟩
        · obtain ⟨lsl0, lrest, rfl⟩ : ∃ a t, lsls = a :: t := by
            cases lsls with
            | nil => exfalso; apply Hif; have := Hll.1; simp at this; word
            | cons a t => exact ⟨a, t, rfl⟩
          icases BigSepL.bigSepL_cons.1 $$ Hlins with ⟨Hlin0, -⟩
          iunfold linSlice at Hlin0
          icases Hlin0 with ⟨%xs, #Hxs, %Hxl⟩
          obtain ⟨hval, hlen, hlinc⟩ := isLinearization_order Hxl.1 Hxl.2
          have hlin := linearizable_order Hxl.2 Hlin
          have hb1 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z psl.len := by
            have := Hll.1; have := Hll.2; simp at this ⊢; word
          simp only [hb0, _root_.and_self, ↓reduceIte]
          wp_apply wp_load_slice_index info.partialLinearizations' (sint.Z (W64 0)) [psl]
            DFrac.discard psl (by decide) $$ [] as -
          · iframe #; ipureintro; rfl
          simp only [hb1, _root_.and_self, ↓reduceIte]
          wp_apply wp_load_slice_index psl (sint.Z (W64 0)) (lsl0 :: lrest)
            DFrac.discard lsl0 (by decide) $$ [] as -
          · iframe #; ipureintro; rfl
          wp_apply wp_orderByLinearization osl lsl0 hs.flatten xs DFrac.discard DFrac.discard hval
            $$ [] as %rsl ⟨Hr, -, -⟩
          · iframe #
          iapply HΦ
          isplitr
          · ipureintro; exact Hpost
          iexists _, LT
          iframe Hr
          isplitr
          · iapply opsIoOk_sub (F.S LT) hs.flatten _ (fun o ho => by
              obtain ⟨x, -, hx⟩ := List.mem_filterMap.1 ho
              exact List.mem_of_getElem? hx)
            iexact HioS
          ipureintro
          refine ⟨fun _ => ⟨?_, hlinc⟩, Int.le_of_eq ?_, hlin, ⟨by rw [hlen]; exact HhistOk.1, fun o ho => HhistOk.2 o (by
            obtain ⟨x, -, hx⟩ := List.mem_filterMap.1 ho
            exact List.mem_of_getElem? hx)⟩⟩
          · rw [hlen, Hflen]
          · rw [hlen, Hflen]
      · iapply HΦ
        isplitr
        · ipureintro; exact Hpost
        -- not `Ok`: `RunLin2` returns `nil` (K8-43)
        iexists [], LT
        isplitr
        · iapply ownSlice_nil
        isplitr
        · unfold opsIoOk; iapply BigSepL.bigSepL_nil.2; iempintro
        ipureintro
        refine ⟨fun Hk => absurd Hk Hif, ?_, ⟨_, isLinearization_nil (F.S LT).M⟩, by simp [HistOk]⟩
        have := Int.add_nonneg (Int.mul_nonneg Hc0 Hops) (Int.mul_nonneg Hc20 Hops2)
        simpa using this

end proof

end lintest
end EtcdGrove
end Perennial
