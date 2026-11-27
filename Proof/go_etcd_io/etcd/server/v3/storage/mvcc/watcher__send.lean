/-
Proof of `Spec/.../mvcc/watcher__send.lean`. Lean-first (no Rocq counterpart).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.storage.mvcc.watcher__send
public import Spec.go_etcd_io.etcd.client.pkg.v3.verify.Verify
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.WatchSendLemmas
public import Proof.go_etcd_io.etcd.server.v3.storage.mvcc.WatchSendApi

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.storage.mvcc

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]


namespace mvcc
/-- The (pointer, event) pairs of the first `m` events the filters keep. -/
def keptPairs (fs : List (EvM → Bool)) (es : List Loc) (evm : List EvM) (m : Nat) : List (Loc × EvM) :=
  ((es.zip evm).take m).filter (fun x => fs.all (fun p => !p x.2))
theorem keptPairs_succ (fs : List (EvM → Bool)) (es : List Loc) (evm : List EvM) (m : Nat)
    (e : Loc) (ev : EvM) (he : es[m]? = some e) (hev : evm[m]? = some ev) :
    keptPairs fs es evm (m + 1) =
      keptPairs fs es evm m ++ (if fs.all (fun p => !p ev) then [(e, ev)] else []) := by
  unfold keptPairs
  have hz : (es.zip evm)[m]? = some (e, ev) := by
    rw [List.getElem?_zip_eq_some]; exact ⟨he, hev⟩
  rw [List.take_add_one, hz]
  simp only [Option.toList_some, List.filter_append, List.filter_cons, List.filter_nil]
  try (split <;> simp_all)

theorem keptPairs_all (fs : List (EvM → Bool)) (es : List Loc) (evm : List EvM) (m : Nat)
    (hl : es.length = evm.length) (hm : es.length ≤ m) :
    keptPairs fs es evm m = (es.zip evm).filter (fun x => fs.all (fun p => !p x.2)) := by
  unfold keptPairs
  rw [List.take_of_length_le (by simp [hl] at *; omega)]

theorem keptPairs_snd (fs : List (EvM → Bool)) (es : List Loc) (evm : List EvM)
    (hl : es.length = evm.length) :
    ((es.zip evm).filter (fun x => fs.all (fun p => !p x.2))).map Prod.snd = filtered fs evm := by
  unfold filtered
  induction es generalizing evm with
  | nil => cases evm <;> simp_all
  | cons e es ih =>
    cases evm with
    | nil => simp at hl
    | cons ev evm =>
      simp only [List.zip_cons_cons, List.filter_cons]
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hl
      split <;> simp_all

/-- Where the second loop of `send` starts (etcd-io/etcd#22698): the first `k` events all kept, the
`k`-th dropped, the kept pairs of the first `k + 1` are the first `k` events. -/
theorem keptPairs_skip (fs : List (EvM → Bool)) (es : List Loc) (evm : List EvM) (k : Nat)
    (hl : es.length = evm.length) (hk : k < evm.length)
    (htk : (evm.take k).all (fun e => fs.all fun p => !p e) = true)
    (e : EvM) (he : evm[k]? = some e) (hke : (fs.all fun p => !p e) = false) :
    (keptPairs fs es evm (k + 1)).map Prod.fst = es.take k := by
  obtain ⟨en, hen⟩ : ∃ en, es[k]? = some en := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  rw [keptPairs_succ fs es evm k en e hen he, hke]
  simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
  try unfold keptPairs
  rw [show (es.zip evm).take k = (es.take k).zip (evm.take k) from List.take_zipWith]
  rw [List.filter_eq_self.2]
  · exact List.map_fst_zip (by simp [List.length_take, hl])
  · intro x hx
    exact List.all_eq_true.1 htk x.2 (List.of_mem_zip hx).2

end mvcc

-- The filtering of etcd-io/etcd#22698 (two loops, a slice made only on a drop) outgrows the default.
set_option maxHeartbeats 800000 in
theorem mvcc.watcher.send.wp_proof (hVerify : verify.Verify.spec (GF := GF) (hG := hG)) :
    mvcc.watcher.send.spec (GF := GF) (hG := hG) := by
  intro γ w γw r fcs ch qc ql evsw d wr es evm dq cs qa nl CS
  wp_start as ⟨#Hmeta, #Hfix, #Hfok, #Hwch, Hch, Hlive, Hevs, Hsl, Hes, #Hcov, Hca, Hnl, #Hra, %Hnle, %Hown,
    Hidp, #Hidc,
    %Hpure⟩
  obtain ⟨Hlen, Hcomp, Hid, Hrevle, Hstart⟩ := Hpure
  icases (mvcc.evOwns_split _ 1).1 $$ Hes with ⟨#Hes, HesP⟩
  ihave #Hfix' := Hfix
  iunfold mvcc.watcherFixed at Hfix'
  icases Hfix' with ⟨%Hwnn, %ks, %ens, #Hkey, #Hks, #Hend, #Hens, #HstartRev, #Hidf, #Hfcs⟩
  ihave #Hfok' := Hfok
  iunfold mvcc.watcherFilters at Hfok'
  icases Hfok' with ⟨%fs, #Hfi, #Hsf⟩
  ihave #Hfi' := Hfi
  iunfold mvcc.filtersImpl at Hfi'
  icases Hfi' with ⟨%fps, #Hfps, %Hfpl, #Hfsp⟩
  ihave %Hfcsl := ownSlice_len $$ Hfps
  ihave %Hesl := ownSlice_len $$ Hsl
  wp_auto
  wp_join iprop(∃ (evs2 : GoSlice) (es2 : List Loc) (dq2 : DFrac),
      "w" ∷ w_ptr ↦ w ∗
      "wr" ∷ wr_ptr ↦ { wr with Events' := evs2 } ∗ "Hsl2" ∷ evs2 ↦*{dq2} es2 ∗
      "#Hes2" ∷ ([∗list] x ∈ es2.zip (mvcc.filtered fs evm), mvcc.evRd x.1 x.2) ∗
      "%Hl2" ∷ ⌜es2.length = (mvcc.filtered fs evm).length⌝ ∗
      "%Hz2" ∷ ⌜es2.zip (mvcc.filtered fs evm) =
        (es.zip evm).filter (fun x => fs.all (fun p => !p x.2))⌝ ∗
      "Hback" ∷ ((evs2 ↦*{dq2} es2 -∗ wr.Events' ↦*{dq} es) ∧
        (evs2 ↦*□ es2 -∗ |==> wr.Events' ↦*□ es))) with [w wr Hsl]
    as ⟨%evs2, %es2, %dq2, w, wr, Hsl2, #Hes2, %Hl2, %Hz2, Hback⟩
  · have hfps : fps = [] := by
      have h0 : fcs.len = W64 0 := by simpa using Hif
      apply List.eq_nil_of_length_eq_zero; rw [Hfcsl.1, h0]; rfl
    have hfs : fs = [] := List.eq_nil_of_length_eq_zero (by rw [← Hfpl, hfps]; rfl)
    have hfe : mvcc.filtered fs evm = evm := by
      subst hfs; unfold mvcc.filtered; simp
    iexists wr.Events', es, dq
    rw [hfe]
    iframe Hsl Hes w
    isplitl [wr]
    · iexact wr
    isplitr
    · ipureintro; exact Hlen
    isplitr
    · ipureintro; subst hfs; exact (List.filter_eq_self.2 (fun _ _ => rfl)).symm
    isplit
    · iintro H; iexact H
    · iintro H; imodintro; iexact H
  · -- etcd-io/etcd#22698: find the first event a filter drops; a new slice only if there is one
    rename_i iu
    irename : (iu ↦ zero_val w64 : IProp GF) => Hiu
    wp_join iprop(∃ (ff : w64), "firstFiltered" ∷ firstFiltered_ptr ↦ ff ∗ "w" ∷ w_ptr ↦ w ∗
        "wr" ∷ wr_ptr ↦ wr ∗ "Hsl" ∷ wr.Events' ↦*{dq} es ∗
        "%Hff" ∷ ⌜(ff = W64 (-1) ∧ evm.all (fun e => fs.all fun p => !p e) = true) ∨
          (0 ≤ sint.Z ff ∧ sint.Z ff < sint.Z wr.Events'.len ∧
            (evm.take (sint.nat ff)).all (fun e => fs.all fun p => !p e) = true ∧
            ∃ e, evm[sint.nat ff]? = some e ∧ (fs.all fun p => !p e) = false)⌝) at next
      with [i Hiu ev firstFiltered w wr Hsl] as ⟨%ff, firstFiltered, w, wr, Hsl, %Hff⟩
    · ihave IH : iprop(∃ (n k : w64) (evv : Loc),
          "i" ∷ i_ptr ↦ n ∗ "Hiu" ∷ iu ↦ k ∗ "ev" ∷ ev_ptr ↦ evv ∗
          "firstFiltered" ∷ firstFiltered_ptr ↦ W64 (-1) ∗
          "w" ∷ w_ptr ↦ w ∗ "wr" ∷ wr_ptr ↦ wr ∗ "Hsl" ∷ wr.Events' ↦*{dq} es ∗
          "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z wr.Events'.len ∧
            (evm.take (sint.nat n)).all (fun e => fs.all fun p => !p e) = true⌝)
          $$ [i Hiu ev firstFiltered w wr Hsl]
      · iexists W64 0, _, _
        simp only [named]
        iframe
        ipureintro; exact ⟨by decide, Hesl.2, by rw [show sint.nat (W64 0) = 0 from rfl]; rfl⟩
      wp_for IH
      wp_if_destruct
      · have Hlt : sint.nat n < es.length := by have := Hesl.1; word
        obtain ⟨en, Hen⟩ : ∃ en, es[sint.nat n]? = some en := ⟨_, List.getElem?_eq_getElem Hlt⟩
        obtain ⟨evn, Hevn⟩ : ∃ evn, evm[sint.nat n]? = some evn :=
          ⟨_, List.getElem?_eq_getElem (by rw [← Hlen]; exact Hlt)⟩
        rw [ite_eq_left (show 0 ≤ sint.Z n ∧ sint.Z n < sint.Z wr.Events'.len by constructor <;> word)]
        wp_apply wp_load_slice_index wr.Events' (sint.Z n) es _ en Hn.1 $$ [Hsl] as Hsl
        · iframe Hsl; ipureintro; exact Hen
        have hzip : (es.zip evm)[sint.nat n]? = some (en, evn) := by
          rw [List.getElem?_zip_eq_some]; exact ⟨Hen, Hevn⟩
        ihave #He : mvcc.evRd en evn $$ []
        · iapply (BigSepL.bigSepL_lookup hzip) $$ Hes
        wp_join iprop(∃ (b : Bool), "firstFiltered" ∷ firstFiltered_ptr ↦ (if b then n else W64 (-1)) ∗
            "ev" ∷ ev_ptr ↦ en ∗ "Hiu" ∷ iu ↦ n ∗
            "%Hb" ∷ ⌜b = !(fs.all (fun p => !p evn))⌝) at next with [firstFiltered filter i ev Hiu]
          as ⟨%b, firstFiltered, ev, Hiu, %Hb⟩
        · ihave IH2 : iprop(∃ (j : w64) (fv : GoFunc), "i" ∷ i_ptr ↦ j ∗ "filter" ∷ filter_ptr ↦ fv ∗
              "firstFiltered" ∷ firstFiltered_ptr ↦ W64 (-1) ∗ "ev" ∷ ev_ptr ↦ en ∗ "Hiu" ∷ iu ↦ n ∗
              "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z fcs.len ∧
                (fs.take (sint.nat j)).all (fun p => !p evn) = true⌝) $$ [firstFiltered filter i ev Hiu]
          · iexists W64 0, _
            simp only [named]
            iframe
            ipureintro; refine ⟨by decide, Hfcsl.2, ?_⟩
            rw [show sint.nat (W64 0) = 0 from rfl]; rfl
          wp_for IH2
          wp_if_destruct
          · have Hjl : sint.nat j < fps.length := by have := Hfcsl.1; word
            obtain ⟨fv, Hfv⟩ : ∃ fv, fps[sint.nat j]? = some fv := ⟨_, List.getElem?_eq_getElem Hjl⟩
            obtain ⟨p, Hp⟩ : ∃ p, fs[sint.nat j]? = some p :=
              ⟨_, List.getElem?_eq_getElem (by rw [← Hfpl]; exact Hjl)⟩
            rw [ite_eq_left (show 0 ≤ sint.Z j ∧ sint.Z j < sint.Z fcs.len by constructor <;> word)]
            wp_apply wp_load_slice_index fcs (sint.Z j) fps DFrac.discard fv Hj.1 $$ [] as -
            · iframe Hfps; ipureintro; exact Hfv
            have hfz : (fps.zip fs)[sint.nat j]? = some (fv, p) := by
              rw [List.getElem?_zip_eq_some]; exact ⟨Hfv, Hp⟩
            ihave #Hf : mvcc.filterSpec fv p $$ []
            · iapply (BigSepL.bigSepL_lookup hfz) $$ Hfsp
            iunfold mvcc.filterSpec at Hf
            wp_apply Hf $$ [] as %bf %Hbf
            · iexact He
            wp_if_destruct
            · have hpe : p evn = false := by simp_all
              try wp_auto
              wp_for_post
              iframe
              iexists j + W64 1, fv
              simp only [named]
              iframe
              ipureintro
              refine ⟨by word, by word, ?_⟩
              rw [show sint.nat (j + W64 1) = sint.nat j + 1 by word, List.take_add_one, Hp]
              simp [Hj.2.2, hpe]
            · have hpe : p evn = true := by simp_all
              try wp_auto
              wp_for_post
              isplitr
              · ipureintro; rfl
              iexists true
              simp only [↓reduceIte]
              iframe
              ipureintro
              have hall : (fs.all fun p => !p evn) = false :=
                List.all_eq_false.2 ⟨p, List.mem_of_getElem? Hp, by simp [hpe]⟩
              rw [hall]; rfl
          · isplitr
            · itrivial
            iexists false
            simp only [Bool.false_eq_true, ↓reduceIte]
            iframe
            ipureintro
            have htk : fs.take (sint.nat j) = fs := List.take_of_length_le (by
              rw [← Hfpl, Hfcsl.1]; word)
            rw [htk] at Hj
            rw [Hj.2.2]; rfl
        have hn1 : n ≠ W64 (-1) := by intro h; subst h; have := Hn.1; simp at this
        subst Hb
        by_cases hk : (fs.all fun p => !p evn) = true
        · rw [hk]
          simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
          try wp_auto
          wp_for_post
          iframe
          iexists n + W64 1, n, en
          simp only [named]
          iframe
          ipureintro
          refine ⟨by word, by word, ?_⟩
          rw [show sint.nat (n + W64 1) = sint.nat n + 1 by word, List.take_add_one, Hevn]
          simp [Hn.2.2, hk]
        · have hk' : (fs.all fun p => !p evn) = false := by simpa using hk
          rw [hk']
          simp only [Bool.not_false, ↓reduceIte]
          rw [decide_eq_false hn1]
          try wp_auto
          wp_for_post
          isplitr
          · ipureintro; rfl
          iexists n
          iframe
          ipureintro
          right
          exact ⟨Hn.1, by word, Hn.2.2, evn, Hevn, hk'⟩
      · isplitr
        · itrivial
        iexists W64 (-1)
        iframe
        ipureintro
        left
        refine ⟨rfl, ?_⟩
        have htk : evm.take (sint.nat n) = evm := List.take_of_length_le (by
          rw [← Hlen, Hesl.1]; word)
        rw [htk] at Hn
        exact Hn.2.2
    rcases Hff with ⟨rfl, hall⟩ | ⟨hff0, hfflt, htk, e0, he0, hke0⟩
    · -- nothing dropped: the response's own slice
      have hall' : ∀ x ∈ evm, (fs.all fun p => !p x) = true := List.all_eq_true.1 hall
      have hfe : mvcc.filtered fs evm = evm := List.filter_eq_self.2 hall'
      rw [decide_eq_true rfl]
      wp_auto
      isplitr
      · ipureintro; rfl
      iexists wr.Events', es, dq
      rw [hfe]
      iframe Hsl Hes w
      isplitl [wr]
      · iexact wr
      isplitr
      · ipureintro; exact Hlen
      isplitr
      · ipureintro
        exact (List.filter_eq_self.2 (fun x hx => hall' x.2 (List.of_mem_zip hx).2)).symm
      isplit
      · iintro H; iexact H
      · iintro H; imodintro; iexact H
    · have hne1 : ff ≠ W64 (-1) := by intro h; subst h; simp at hff0
      have hffl : sint.nat ff < evm.length := by rw [← Hlen, Hesl.1]; word
      rw [decide_eq_false hne1]
      wp_auto
      wp_apply (wp_slice_make3 (V := Loc) (W64 0) (wr.Events'.len - W64 1) (by constructor <;> word))
        as %ne0 ⟨Hne0, Hcap0, -⟩
      ihave %Hwf := ownSlice_wf $$ Hsl
      have hsb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z ff ∧ sint.Z ff ≤ sint.Z wr.Events'.len :=
        ⟨by decide, hff0, by word⟩
      rw [ite_eq_left (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z ff ∧
        sint.Z ff ≤ sint.Z wr.Events'.cap from ⟨by decide, hff0, by word⟩)]
      icases (ownSlice_slice (W64 0) ff wr.Events' dq es hsb).1 $$ Hsl with ⟨Hs1, Hs2, Hs3⟩
      wp_apply wp_slice_append $$ [$Hne0 $Hcap0 $Hs2] as %ne1 ⟨Hne, Hcap, Hs2⟩
      ihave Hsl : wr.Events' ↦*{dq} es $$ [Hs1 Hs2 Hs3]
      · iapply (ownSlice_slice (W64 0) ff wr.Events' dq es hsb).2
        simp only [show sint.nat (W64 0) = 0 from rfl]
        iframe
      have hstart : (mvcc.keptPairs fs es evm (sint.nat (ff + W64 1))).map Prod.fst =
          List.replicate 0 (zero_val Loc) ++ subslice 0 (sint.nat ff) es := by
        rw [show sint.nat (ff + W64 1) = sint.nat ff + 1 by word,
          mvcc.keptPairs_skip fs es evm _ Hlen hffl htk e0 he0 hke0]
        simp [subslice]
      ihave IH : iprop(∃ (n : w64) (nev : GoSlice),
          "i" ∷ i_ptr ↦ n ∗ "ne" ∷ ne_ptr ↦ nev ∗
          "Hne" ∷ nev ↦* ((mvcc.keptPairs fs es evm (sint.nat n)).map Prod.fst) ∗
          "Hcap" ∷ ownSliceCap Loc nev (DFrac.own 1) ∗
          "w" ∷ w_ptr ↦ w ∗ "wr" ∷ wr_ptr ↦ wr ∗ "Hsl" ∷ wr.Events' ↦*{dq} es ∗
          "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z wr.Events'.len⌝) $$ [i ne Hne Hcap w wr Hsl]
      · iexists ff + W64 1, ne1
        simp only [named]
        rw [hstart]
        iframe
        ipureintro; constructor <;> word
      wp_for IH
      wp_if_destruct
      · have Hlt : sint.nat n < es.length := by have := Hesl.1; word
        obtain ⟨en, Hen⟩ : ∃ en, es[sint.nat n]? = some en := ⟨_, List.getElem?_eq_getElem Hlt⟩
        obtain ⟨evn, Hevn⟩ : ∃ evn, evm[sint.nat n]? = some evn :=
          ⟨_, List.getElem?_eq_getElem (by rw [← Hlen]; exact Hlt)⟩
        rw [ite_eq_left (show 0 ≤ sint.Z n ∧ sint.Z n < sint.Z wr.Events'.len by constructor <;> word)]
        wp_apply wp_load_slice_index wr.Events' (sint.Z n) es _ en Hn.1 $$ [Hsl] as Hsl
        · iframe Hsl; ipureintro; exact Hen
        have hzip : (es.zip evm)[sint.nat n]? = some (en, evn) := by
          rw [List.getElem?_zip_eq_some]; exact ⟨Hen, Hevn⟩
        ihave #He : mvcc.evRd en evn $$ []
        · iapply (BigSepL.bigSepL_lookup hzip) $$ Hes
        wp_join iprop(∃ (b : Bool), "filtered" ∷ filtered_ptr ↦ b ∗ "ev" ∷ ev_ptr ↦ en ∗
            "%Hb" ∷ ⌜b = !(fs.all (fun p => !p evn))⌝) at next with [filtered filter i ev]
          as ⟨%b, filtered, ev, %Hb⟩
        · ihave IH2 : iprop(∃ (j : w64) (fv : GoFunc), "i" ∷ i_ptr ↦ j ∗ "filter" ∷ filter_ptr ↦ fv ∗
              "filtered" ∷ filtered_ptr ↦ false ∗ "ev" ∷ ev_ptr ↦ en ∗
              "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z fcs.len ∧
                (fs.take (sint.nat j)).all (fun p => !p evn) = true⌝) $$ [filtered filter i ev]
          · iexists W64 0, _
            simp only [named]
            iframe
            ipureintro; refine ⟨by decide, Hfcsl.2, ?_⟩
            rw [show sint.nat (W64 0) = 0 from rfl]; rfl
          wp_for IH2
          wp_if_destruct
          · have Hjl : sint.nat j < fps.length := by have := Hfcsl.1; word
            obtain ⟨fv, Hfv⟩ : ∃ fv, fps[sint.nat j]? = some fv := ⟨_, List.getElem?_eq_getElem Hjl⟩
            obtain ⟨p, Hp⟩ : ∃ p, fs[sint.nat j]? = some p :=
              ⟨_, List.getElem?_eq_getElem (by rw [← Hfpl]; exact Hjl)⟩
            rw [ite_eq_left (show 0 ≤ sint.Z j ∧ sint.Z j < sint.Z fcs.len by constructor <;> word)]
            wp_apply wp_load_slice_index fcs (sint.Z j) fps DFrac.discard fv Hj.1 $$ [] as -
            · iframe Hfps; ipureintro; exact Hfv
            have hfz : (fps.zip fs)[sint.nat j]? = some (fv, p) := by
              rw [List.getElem?_zip_eq_some]; exact ⟨Hfv, Hp⟩
            ihave #Hf : mvcc.filterSpec fv p $$ []
            · iapply (BigSepL.bigSepL_lookup hfz) $$ Hfsp
            iunfold mvcc.filterSpec at Hf
            wp_apply Hf $$ [] as %bf %Hbf
            · iexact He
            wp_if_destruct
            · have hpe : p evn = false := by simp_all
              try wp_auto
              wp_for_post
              iframe
              iexists j + W64 1, fv
              simp only [named]
              iframe
              ipureintro
              refine ⟨by word, by word, ?_⟩
              rw [show sint.nat (j + W64 1) = sint.nat j + 1 by word, List.take_add_one, Hp]
              simp [Hj.2.2, hpe]
            · have hpe : p evn = true := by simp_all
              try wp_auto
              wp_for_post
              isplitr
              · ipureintro; rfl
              iexists true
              iframe
              ipureintro
              have hall : (fs.all fun p => !p evn) = false :=
                List.all_eq_false.2 ⟨p, List.mem_of_getElem? Hp, by simp [hpe]⟩
              rw [hall]; rfl
          · isplitr
            · itrivial
            iexists false
            iframe
            ipureintro
            have htk : fs.take (sint.nat j) = fs := List.take_of_length_le (by
              rw [← Hfpl, Hfcsl.1]; word)
            rw [htk] at Hj
            rw [Hj.2.2]; rfl
        subst Hb
        by_cases hk : (fs.all fun p => !p evn) = true
        · rw [hk]
          wp_auto
          wp_apply wp_slice_literal (l := [en])
          isplitr
          · ipureintro; rfl
          iintro %lit ⟨Hlit, -⟩
          wp_auto
          wp_apply wp_slice_append $$ [$Hne $Hcap $Hlit] as %s' ⟨Hne, Hcap, -⟩
          try wp_auto
          wp_for_post
          iframe
          iexists n + W64 1, s'
          simp only [named]
          rw [show sint.nat (n + W64 1) = sint.nat n + 1 by word,
            mvcc.keptPairs_succ fs es evm _ en evn Hen Hevn, hk]
          simp only [↓reduceIte, List.map_append, List.map_cons, List.map_nil]
          iframe
          ipureintro; constructor <;> word
        · have hk' : (fs.all fun p => !p evn) = false := by simpa using hk
          rw [hk']
          try wp_auto
          wp_for_post
          iframe
          iexists n + W64 1, nev
          simp only [named]
          rw [show sint.nat (n + W64 1) = sint.nat n + 1 by word,
            mvcc.keptPairs_succ fs es evm _ en evn Hen Hevn, hk']
          simp only [Bool.false_eq_true, ↓reduceIte, List.append_nil]
          iframe
          ipureintro; constructor <;> word
      · have hnl : es.length ≤ sint.nat n := by have := Hesl.1; word
        rw [mvcc.keptPairs_all fs es evm _ Hlen hnl]
        isplitr
        · itrivial
        iexists nev, ((es.zip evm).filter (fun x => fs.all (fun p => !p x.2))).map Prod.fst,
          DFrac.own 1
        simp only [named]
        iframe w wr Hne
        have hz : (((es.zip evm).filter (fun x => fs.all (fun p => !p x.2))).map Prod.fst).zip
            (mvcc.filtered fs evm) = (es.zip evm).filter (fun x => fs.all (fun p => !p x.2)) := by
          rw [← mvcc.keptPairs_snd fs es evm Hlen, ← List.unzip_fst, ← List.unzip_snd, List.zip_unzip]
        rw [hz]
        isplitr
        · iapply mvcc.bigSepL_filter_drop $$ Hes
        isplitr
        · ipureintro
          rw [← mvcc.keptPairs_snd fs es evm Hlen, List.length_map, List.length_map]
        isplitr
        · ipureintro; rfl
        isplit
        · iintro -; iexact Hsl
        · iintro -
          imod ownSlice_persist $$ Hsl with #Hsl
          imodintro
          iexact Hsl
  -- etcd-io/etcd#22698: `verify.Verify` only for a positive start revision
  wp_join iprop(w_ptr ↦ w ∗ wr_ptr ↦ { wr with Events' := evs2 } ∗ evs2 ↦*{dq2} es2)
    with [w wr Hsl2] as ⟨w, wr, Hsl2⟩
  · wp_apply (hVerify _ _ iprop(w_ptr ↦ w ∗ wr_ptr ↦ { wr with Events' := evs2 } ∗
        evs2 ↦*{dq2} es2)) $$ [w wr Hsl2] as ⟨w, wr, Hsl2⟩
    · iframe w wr Hsl2
      ileft
      iintro ⟨w, wr, Hsl2⟩
      ihave %Hsl2l := ownSlice_len $$ Hsl2
      wp_auto
      wp_if_destruct
      · have Hsp : 0 < sint.Z r.startRev := by simpa using Hif
        ihave IH : iprop(∃ (n : w64) (evv : Loc), "i" ∷ i_ptr ↦ n ∗ "ev" ∷ ev_ptr ↦ evv ∗
            "w" ∷ w_ptr ↦ w ∗ "wr" ∷ wr_ptr ↦ { wr with Events' := evs2 } ∗
            "Hsl2" ∷ evs2 ↦*{dq2} es2 ∗
            "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z evs2.len⌝) $$ [i ev w wr Hsl2]
        · iexists W64 0, _
          simp only [named]
          iframe
          ipureintro; exact ⟨by decide, Hsl2l.2⟩
        wp_for IH
        wp_if_destruct
        · have Hlt : sint.nat n < es2.length := by have := Hsl2l.1; word
          obtain ⟨en, Hen⟩ : ∃ en, es2[sint.nat n]? = some en := ⟨_, List.getElem?_eq_getElem Hlt⟩
          obtain ⟨evn, Hevn⟩ : ∃ evn, (mvcc.filtered fs evm)[sint.nat n]? = some evn :=
            ⟨_, List.getElem?_eq_getElem (by rw [← Hl2]; exact Hlt)⟩
          rw [ite_eq_left (show 0 ≤ sint.Z n ∧ sint.Z n < sint.Z evs2.len by constructor <;> word)]
          wp_apply wp_load_slice_index evs2 (sint.Z n) es2 _ en Hn.1 $$ [Hsl2] as Hsl2
          · iframe Hsl2; ipureintro; exact Hen
          have hzip : (es2.zip (mvcc.filtered fs evm))[sint.nat n]? = some (en, evn) := by
            rw [List.getElem?_zip_eq_some]; exact ⟨Hen, Hevn⟩
          ihave #He : mvcc.evRd en evn $$ []
          · iapply (BigSepL.bigSepL_lookup hzip) $$ Hes2
          icases mvcc.evRd_modRev en evn $$ He with ⟨%p, #HK, #HM⟩
          have hge := Hstart Hsp evn (mvcc.mem_filtered (List.mem_of_getElem? Hevn))
          wp_auto
          rw [_root_.decide_eq_false (show ¬ sint.Z evn.kv.modRev < sint.Z r.startRev by omega)]
          wp_auto
          wp_for_post
          iframe
          iexists n + W64 1, en
          simp only [named]
          iframe
          ipureintro; constructor <;> word
        · iexists _
          iframe
          ipureintro; rfl
      · iexists _
        iframe w wr Hsl2
        ipureintro; rfl
    wp_join_done
  ihave %Hsl2l := ownSlice_len $$ Hsl2
  have hev0 : (wr.Events'.len = W64 0) ↔ evm = [] := by
    constructor
    · intro h; apply List.eq_nil_of_length_eq_zero; rw [← Hlen, Hesl.1, h]; rfl
    · intro h; rw [h] at Hlen; have := Hesl.1; rw [Hlen] at this; simp at this; word
  ihave #Hwch' := Hwch
  iunfold mvcc.watcherChan at Hwch'
  icases Hwch' with ⟨#Hisch, #Hinv, #Hregw⟩
  by_cases hA : evm ≠ [] ∧ mvcc.filtered fs evm = []
  · -- every event filtered out: delivered, nothing sent
    have h1 : decide (wr.Events'.len = W64 0) = false := decide_eq_false (fun h => hA.1 (hev0.1 h))
    have h2 : evs2.len = W64 0 := by
      have : es2.length = 0 := by rw [Hl2, hA.2]; rfl
      have h3 := Hsl2l.1; rw [this] at h3; word
    rw [h1]
    iapply wp_fupd
    wp_auto_lc 1
    rw [h2]
    wp_auto
    iinv Hinv with Hi Hclose
    imod lc_fupd_elim_later $$ Hlc1 Hi with Hi
    iunfold mvcc.watchChanInv at Hi
    iNamed Hi
    ihave %Hwl := mvcc.reg_mem _ _ _ $$ Hreg Hregw
    have hds : Deliv.sent (evm, mvcc.filtered fs evm) = false := by
      simp [Deliv.sent, hA.1, hA.2]
    imod mvcc.entries_deliver γ γw.wc (EtcdGrove.chanIsClosed s) sent L w γw r fcs fs evsw d evm
      (mvcc.filtered fs evm) ⟨w, wr.WatchID', mvcc.filtered fs evm, wr.Revision', cs.map mvcc.CovArg.w, L, sent.length, W64 0⟩ Hnd.1 Hwl rfl rfl rfl
      $$ Hmeta Hfix Hfi Hsf Hevs Hws with ⟨Hevs, Hws⟩
    have hsent : sent ++ (if Deliv.sent (evm, mvcc.filtered fs evm) then
        [(⟨w, wr.WatchID', mvcc.filtered fs evm, wr.Revision', cs.map mvcc.CovArg.w, L, sent.length, W64 0⟩ : mvcc.RespM)] else []) = sent := by
      rw [hds]; simp
    irevert Hws; rw [hsent]; iintro Hws
    imod Hclose $$ [Hch Hrecv Hregl Hcl Hreg Hws Hsentl Hapi Hpk] with -
    · inext
      iunfold mvcc.watchChanInv
      iexists s, sent, recv, vs, L
      simp only [named]
      iframe
      iframe #
      ipureintro; exact ⟨Hpre, Hinfl, Hnd⟩
    icases Hback with ⟨-, Hb⟩
    imod ownSlice_persist $$ Hsl2 with #Hsl2
    imod Hb $$ Hsl2 with #Hsl
    imodintro
    iapply HΦ
    simp only [↓reduceIte, hA.1]
    iframe Hch Hlive Hsl Hevs Hca Hnl Hidp
  · -- the send
    have hsend : Deliv.sent (evm, mvcc.filtered fs evm) = true := by
      by_cases he : evm = []
      · simp [Deliv.sent, he]
      · have : mvcc.filtered fs evm ≠ [] := fun h => hA ⟨he, h⟩
        simp [Deliv.sent, List.isEmpty_iff, this]
    by_cases he : evm = []
    rw [decide_eq_true (hev0.2 he)]
    wp_auto
    rotate_left
    rw [decide_eq_false (fun h => he (hev0.1 h))]
    wp_auto
    have hne : mvcc.filtered fs evm ≠ [] := fun h => hA ⟨he, h⟩
    have hz : evs2.len ≠ W64 0 := by
      intro h0; apply hne; apply List.eq_nil_of_length_eq_zero; rw [← Hl2, Hsl2l.1, h0]; rfl
    rw [decide_eq_false hz]
    wp_auto
    all_goals
      wp_bind (App (Val (GoInstruction SelectStmt)) _)
      iapply chan.wp_select_nonblocking
      isplit
      · iapply BigAndL.bigAndL_cons.2
        isplit
        · simp only [chan.nonblockingClausePre]
          iexists WatchResponse, inferInstance, inferInstance, inferInstance, inferInstance, ch,
            γw.wc.ch, { wr with Events' := evs2 }
          isplit
          · ipureintro; exact ⟨rfl, rfl⟩
          isplit
          · iexact Hisch
          unfold nonblockingSendAu
          isplit
          · unfold nonblockingSendAuInner
            iapply ncfupd_of_fupd
            iinv Hinv with Hi Hclose
            all_goals try exact CoPset.subseteq_top
            iapply fupd_mask_intro Std.LawfulSet.empty_subset
            iintro Hmask
            inext
            iunfold mvcc.watchChanInv at Hi
            iNamed Hi
            ihave %Hwl := mvcc.reg_mem _ _ _ $$ Hreg Hregw
            -- what the response covers (K1b): the channel's entries before the send
            icases mvcc.cov_list γ γw.wc (EtcdGrove.chanIsClosed s) sent L wr.Revision' qa cs
              $$ [$Hcov $Hca $Hreg $Hws] with ⟨Hca, Hreg, Hws, #Hcf⟩
            -- the response's id: `w`'s own (not `-1`: the registration), or with the progress fact
            -- and (K1b) the channel's registered watchers, each covered or cancelled for its reason
            ihave %Hrid : ⌜r.id ≠ W64 (-1)⌝ $$ []
            · icases BigSepL.bigSepL_mem_acc Hwl $$ Hrf with ⟨Hrw, -⟩
              iunfold mvcc.chanRegFact at Hrw
              icases Hrw with ⟨%rr, %fcs', #Hf', -, %Hrr⟩
              ihave %Hag := mvcc.watcherFixed_agree w r rr fcs fcs' $$ [$Hfix $Hf']
              ipureintro; rw [Hag.1]; exact Hrr
            icases mvcc.complW_facts γw ql CS L (cs.map mvcc.CovArg.w) wr.WatchID' r.id wr.Revision' evm Hrid
              $$ [$Hidp $Hidc $Hregl $Hlive] with ⟨Hidp, Hregl, Hlive, #Hpnew, #Hcompl⟩
            ihave #Hcx : mvcc.respCompl γw.wc
                (⟨w, wr.WatchID', mvcc.filtered fs evm, wr.Revision', cs.map mvcc.CovArg.w, L, sent.length, W64 0⟩ : mvcc.RespM)
                $$ []
            · iunfold mvcc.respCompl
              icases Hcompl with (%h | ⟨#h, %h1⟩)
              · ileft; ipureintro; exact h
              · iright; iframe h; ipureintro
                exact ⟨h1.1, by show mvcc.filtered fs evm = []; rw [h1.2]; rfl⟩
            -- (K2e-5) an event-less response: at least every earlier event-less one's revision
            icases mvcc.respRev_new γ γw.wc sent L nl
              (⟨w, wr.WatchID', mvcc.filtered fs evm, wr.Revision', cs.map mvcc.CovArg.w, L, sent.length, W64 0⟩ : mvcc.RespM)
              (fun h => Hnle (Classical.byContradiction fun hne => hA ⟨hne, h⟩)) rfl
              $$ [$Hsentl $Hnl $Hra] with ⟨Hsentl, Hnl, #Hrr⟩
            ihave #Hrc := mvcc.respCov_of_list γ γw.wc sent
              (⟨w, wr.WatchID', mvcc.filtered fs evm, wr.Revision', cs.map mvcc.CovArg.w, L, sent.length, W64 0⟩ : mvcc.RespM)
              cs rfl (fun h => Hown (Classical.byContradiction fun hne => hA ⟨hne, h⟩))
              $$ [$Hcf $Hcx $Hrr]
            iexists s
            iframe Hch
            have hpre := Hpre.length_le
            rcases s with (_ | ⟨b0, bs⟩) | _ | _ | _ | _ | _ | (_ | ⟨b0, bs⟩)
            all_goals dsimp only
            all_goals first | itrivial | skip
            case Closed.nil | Closed.cons =>
              irevert Hws; simp only [EtcdGrove.chanIsClosed]; iintro Hws
              ihave Hw := (BigSepL.bigSepL_mem (Φ := fun x => mvcc.chanWatcher γ γw.wc true sent x)
                Hwl) $$ Hws
              iapply mvcc.chanWatcher_closed_live γ γw.wc sent w γw ql $$ Hmeta Hlive Hw
            all_goals
              iintro Hchan
              imod ownSlice_persist $$ Hsl2 with #Hsl2p
              ihave #Hresp : mvcc.respIs { wr with Events' := evs2 }
                  ⟨w, wr.WatchID', mvcc.filtered fs evm, wr.Revision', cs.map mvcc.CovArg.w, L, sent.length, W64 0⟩ $$ []
              · iunfold mvcc.respIs
                isplitr
                · ipureintro; exact ⟨rfl, rfl, Hcomp⟩
                iexists es2
                iframe Hsl2p Hes2
                ipureintro; exact Hl2
              ihave #Hrok : mvcc.respOk (⟨w, wr.WatchID', mvcc.filtered fs evm, wr.Revision', cs.map mvcc.CovArg.w, L, sent.length, W64 0⟩ : mvcc.RespM)
                  $$ []
              · iunfold mvcc.respOk
                isplitr
                · ipureintro; intro ev hev; exact Hrevle ev (mvcc.mem_filtered hev)
                iexists r, fcs
                iframe Hfix
                icases Hidc with (%hid1 | ⟨%hid1, -⟩)
                · ipureintro; exact ⟨fun hne => Hid (fun h => hne (by rw [h]; rfl)), Or.inl hid1,
                    fun h => absurd rfl h⟩
                · ipureintro; exact ⟨fun hne => Hid (fun h => hne (by rw [h]; rfl)), Or.inr hid1,
                    fun h => absurd rfl h⟩
              imod mvcc.entries_deliver γ γw.wc _ sent L w γw r fcs fs evsw d evm
                (mvcc.filtered fs evm) ⟨w, wr.WatchID', mvcc.filtered fs evm, wr.Revision', cs.map mvcc.CovArg.w, L, sent.length, W64 0⟩ Hnd.1 Hwl
                rfl rfl rfl $$ Hmeta Hfix Hfi Hsf Hevs Hws with ⟨Hevs, Hws⟩
              have hs2 : sent ++ (if Deliv.sent (evm, mvcc.filtered fs evm) then
                  [(⟨w, wr.WatchID', mvcc.filtered fs evm, wr.Revision', cs.map mvcc.CovArg.w, L, sent.length, W64 0⟩ : mvcc.RespM)] else []) =
                  sent ++ [⟨w, wr.WatchID', mvcc.filtered fs evm, wr.Revision', cs.map mvcc.CovArg.w, L, sent.length, W64 0⟩] := by
                rw [hsend]; rfl
              irevert Hws; rw [hs2]; iintro Hws
              ihave Hrpk : mvcc.respPk { wr with Events' := evs2 }
                  ⟨w, wr.WatchID', mvcc.filtered fs evm, wr.Revision', cs.map mvcc.CovArg.w, L, sent.length, W64 0⟩ $$ [HesP]
              · iunfold mvcc.respPk
                iexists es2
                iframe Hsl2p
                simp only
                rw [Hz2]
                iapply mvcc.bigSepL_filter_drop $$ HesP
              ihave Hpk' := mvcc.respsPk_snoc vs sent recv.length hpre _ _ $$ [$Hvs $Hpk $Hrpk]
              ihave #Hvs' := mvcc.respsIs_snoc vs sent recv.length hpre _ _ $$ [$Hvs $Hresp]
              icases Hback with ⟨-, Hb⟩
              imod Hb $$ Hsl2p with #Hsl
              imod mvcc.sentAuth_snoc γ γw.wc sent L (⟨w, wr.WatchID', mvcc.filtered fs evm, wr.Revision', cs.map mvcc.CovArg.w, L, sent.length, W64 0⟩ :
                mvcc.RespM) (fun _ w' hw' => hw') rfl $$ Hsentl Hrc
                with Hsentl
              -- the send's premises on the stream's history (`stepOk`, stage 2)
              ihave #Hok' : □ ([∗list] y ∈ sent ++ [(⟨w, wr.WatchID', mvcc.filtered fs evm, wr.Revision', cs.map mvcc.CovArg.w, L, sent.length, W64 0⟩ : mvcc.RespM)],
                  mvcc.respOk y) $$ []
              · iintro !>; iapply BigSepL.bigSepL_snoc.2; iframe Hok Hrok
              ihave %Hidx : ⌜wr.WatchID' = r.id ∨ wr.WatchID' = W64 (-1)⌝ $$ []
              · icases Hidc with (%h | ⟨%h, -⟩)
                · ipureintro; exact Or.inl h
                · ipureintro; exact Or.inr h
              ihave %Hnl0 := mvcc.notifiedLent_ne γ nl $$ Hnl
              have hrev0 : mvcc.filtered fs evm = [] → 0 ≤ sint.Z wr.Revision' := by
                intro hf
                have he0 : evm = [] := Classical.byContradiction fun hne => hA ⟨hne, hf⟩
                obtain ⟨q0, L0, hnl0, hlen0⟩ := Hnle he0
                have := List.length_pos_iff.2 (Hnl0 q0 L0 hnl0)
                omega
              imod mvcc.chanApi_send_resp γ ch γw.wc _ sent recv L ⟨w, wr.WatchID', mvcc.filtered fs evm, wr.Revision', cs.map mvcc.CovArg.w, L, sent.length, W64 0⟩
                cs w wr.Revision' γw r fcs fs rfl rfl Hwl
                (fun y hy => by
                  rcases List.mem_append.1 hy with h | h
                  · exact Hnd.2 y h
                  · rw [List.mem_singleton] at h; subst h; exact Hwl)
                rfl rfl Hidx rfl hrev0 (fun ev hev => Hrevle ev (mvcc.mem_filtered hev))
                $$ [$Hapi $Hws $Hreg $Hok' $Hrf $Hrt $Hmeta $Hfix $Hsf $Hrc $Hcov] with ⟨Hapi, Hws, Hreg⟩
              imod Hmask with -
              imod Hclose $$ [Hchan Hrecv Hregl Hcl Hreg Hws Hsentl Hapi Hpk'] with -
              · inext
                iunfold mvcc.watchChanInv
                iexists _, sent ++ [⟨w, wr.WatchID', mvcc.filtered fs evm, wr.Revision', cs.map mvcc.CovArg.w, L, sent.length, W64 0⟩], recv,
                  vs ++ [{ wr with Events' := evs2 }], L
                simp only [named]
                isplitl [Hchan]
                · iexact Hchan
                isplitl [Hrecv]
                · iexact Hrecv
                isplitr
                · ipureintro; exact Hpre.trans (List.prefix_append _ _)
                isplitr
                · ipureintro; simp_all [EtcdGrove.chanInflight]
                isplitr
                · iexact Hvs'
                isplitl [Hpk']
                · iexact Hpk'
                isplitr
                · iintro !>
                  iapply BigSepL.bigSepL_snoc.2
                  iframe Hok Hrok
                isplitl [Hregl]
                · iexact Hregl
                isplitl [Hcl]
                · iapply mvcc.closedFlag_congr (by simp [EtcdGrove.chanIsClosed]) $$ Hcl
                isplitl [Hreg]
                · iexact Hreg
                isplitr
                · ipureintro
                  refine ⟨Hnd.1, fun x hx => ?_⟩
                  rcases List.mem_append.1 hx with h | h
                  · exact Hnd.2 x h
                  · simp only [List.mem_singleton] at h; subst h; exact Hwl
                isplitr
                · iexact Hrf
                isplitr
                · iexact Hrt
                isplitr
                · iintro !>
                  iapply BigSepL.bigSepL_snoc.2
                  iframe Hpf Hpnew
                isplitl [Hsentl]
                · iexact Hsentl
                isplitl [Hws]
                · iapply mvcc.chanWatchers_congr γ γw.wc (by simp [EtcdGrove.chanIsClosed]) $$ Hws
                iexact Hapi
              imodintro
              wp_auto
              iapply HΦ
              simp only [↓reduceIte]
              iframe Hch Hlive Hsl Hevs Hca Hnl Hidp
          · itrivial
        · iapply BigAndL.bigAndL_nil.2
          itrivial
      · wp_auto
        icases Hback with ⟨Hb, -⟩
        ihave Hsl := Hb $$ Hsl2
        ihave Hevs := mvcc.evs_drop evm _ _ $$ Hevs
        iapply HΦ
        simp only [Bool.false_eq_true, ↓reduceIte]
        iframe Hch Hlive Hsl Hevs Hca Hnl Hidp
        iapply (mvcc.evOwns_split _ 1).2
        iframe Hes HesP

end proof

end EtcdGrove
end Perennial
