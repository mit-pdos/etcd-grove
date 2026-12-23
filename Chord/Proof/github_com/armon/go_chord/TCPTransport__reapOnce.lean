/- Lean-first (no Rocq counterpart).

The proof of `TCPTransport.reapOnce.spec`, over its callees' specs: under `poolLock`, a `range` over
the pool map (`wp_map_for_range_mut`: the body writes back only its own key), each host's slice
scanned with the kept connections at the front (`[∗list] o ∈ cs.take max, pooledConn ok host o`): an
idle one is closed (`net.conn.Close`, its tokens dropped) and the last kept one moved into its place
(`reap_perm`), and `conns[:max]` written back with the slice's capacity.
-/
module

public import Chord.Spec.github_com.armon.go_chord.TCPTransport__reapOnce
public import Chord.Proof.github_com.armon.go_chord.NetErr
public import Perennial.Spec.time.Since
public import Perennial.Spec.sync.Mutex__Lock
public import Perennial.Spec.sync.Mutex__Unlock
public import Net.Spec.net.EmbeddedConn__Close
import all Chord.Proof.github_com.armon.go_chord.Api

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial

open Iris Iris.BI Iris.Std Iris.ProofMode Net

namespace github_com.armon.go_chord

theorem set_snoc_perm {α} (L : List α) (i : Nat) (hi : i < L.length) (y : α) :
    ((L.set i y) ++ [L[i]]).Perm (L ++ [y]) := by
  have h1 : L = L.take i ++ L[i] :: L.drop (i+1) := by
    simp
  have h2 : L.set i y = L.take i ++ y :: L.drop (i+1) := by
    rw [List.set_eq_take_append_cons_drop]; simp [hi]
  rw [h2]
  conv => rhs; rw [h1]
  simp only [List.append_assoc, List.cons_append]
  apply List.Perm.append_left
  exact ((List.Perm.cons _ (List.perm_append_singleton _ _)).trans (List.Perm.swap _ _ _)).trans
    (List.Perm.cons _ (List.perm_append_singleton _ _).symm)

/-- The reaper's step: the `i`-th of the `mx` kept entries dropped, the last kept one moved into
its place, the old last cell set to `z`: the new `mx - 1` kept entries and the dropped one are a
permutation of the old kept ones. -/
theorem reap_perm {α} (cs : List α) (z : α) (i mx : Nat) (hi : i < mx) (hmx : mx ≤ cs.length) :
    ((((cs.set i (cs[mx-1]'(by omega))).set (mx-1) z).take (mx-1)) ++ [cs[i]'(by omega)]).Perm
      (cs.take mx) := by
  have hL : cs.take mx = cs.take (mx-1) ++ [cs[mx-1]'(by omega)] := by
    obtain ⟨k, rfl⟩ : ∃ k, mx = k + 1 := ⟨mx - 1, by omega⟩
    rw [List.take_add_one, List.getElem?_eq_getElem (show k < cs.length by omega)]
    rfl
  have hT : ((cs.set i (cs[mx-1]'(by omega))).set (mx-1) z).take (mx-1)
      = (cs.take (mx-1)).set i (cs[mx-1]'(by omega)) := by
    rw [List.take_set, List.set_eq_of_length_le (by simp; omega), List.take_set]
  rw [hT, hL]
  by_cases h : i < mx - 1
  · have : (cs.take (mx-1))[i]'(by simp; omega) = cs[i] := by simp
    rw [← this]
    exact set_snoc_perm _ _ _ _
  · have : i = mx - 1 := by omega
    subst this
    rw [List.set_eq_of_length_le (by simp; omega)]

theorem reap_perm' {α} (cs : List α) (z o p : α) (i mx : Nat) (hi : i < mx)
    (hmx : mx ≤ cs.length) (ho : cs[i]? = some o) (hp : cs[mx-1]? = some p) :
    ((((cs.set i p).set (mx-1) z).take (mx-1)) ++ [o]).Perm (cs.take mx) := by
  have h1 : cs[i]'(by omega) = o := by
    rw [List.getElem?_eq_getElem (by omega)] at ho; exact Option.some.inj ho
  have h2 : cs[mx-1]'(by omega) = p := by
    rw [List.getElem?_eq_getElem (by omega)] at hp; exact Option.some.inj hp
  have := reap_perm cs z i mx hi hmx
  rw [h1, h2] at this
  exact this

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt] [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.armon.go_chord.Assumptions]
variable [π : NetProtoGS]

/-- A host's entry of the pool (`poolInv`'s body). -/
def poolEntry (ok : VnodeV → Prop) (host : GoString) (sl : GoSlice) : IProp GF :=
  iprop(∃ cs : List Loc, sl ↦* cs ∗ ownSliceCap Loc sl (DFrac.own 1) ∗
    [∗list] o ∈ cs, pooledConn ok host o)

theorem TCPTransport.reapOnce.wp_proof [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (wp_Since : time.Since.spec (GF := GF) (hG := hG))
    (wp_Lock : sync.Mutex.Lock.spec (GF := GF) (hG := hG))
    (wp_Unlock : sync.Mutex.Unlock.spec (GF := GF) (hG := hG))
    (wp_Close : net.conn.Close.spec (GF := GF) (hG := hG)) :
    TCPTransport.reapOnce.spec (GF := GF) (hG := hG) := by
  intro ok t
  wp_start as #Hout
  iunfold isTCPOut at Hout
  icases Hout with ⟨%sock, %tmo, %mi, #Hsock, #Htmo, #Hmi, #Hshut, #Hmu, #Hnet, %Hsmall⟩
  ihave #Htime : isPkgInit (PROP := IProp GF) pkg_id.time $$ []
  · iPkgInit
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  imod machineClockLb_min with #Hclk
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  icases Hmu with ⟨%γHmu, #Hmu⟩
  wp_apply wp_Lock $$ [Hmu] as ⟨Hlk, Hpool⟩
  · iframe Hmu
  iunfold poolInv at Hpool
  icases Hpool with ⟨%pm, %mv, Hpf, Hpm, Hconns⟩
  (try wp_auto)
  wp_func_lits
  wp_bind (App (App (Val (map.forRange _ _)) _) _)
  iapply wp_map_for_range_mut (K := GoString) (V := GoSlice) (fun (_ : Nat) (m' : GMap GoString GoSlice) =>
      iprop(∃ (cv : GoSlice) (hv : GoString),
        "t" ∷ t_ptr ↦ t ∗ "Hpf" ∷ t.[TCPTransport, go!"pool"] ↦ pm ∗ "conns" ∷ conns_ptr ↦ cv ∗ "host" ∷ host_ptr ↦ hv ∗
        "Hconns" ∷ [∗map] h ↦ sl ∈ m', poolEntry ok h sl))
    _ _ _ pm mv $$ Hpm
  iintro %keys ⟨%Hkset, %Hklen, %Hknodup⟩
  isplitl [t Hpf conns host Hconns]
  · iexists _, _
    simp only [named]
    iframe t Hpf conns host
    unfold poolEntry
    iexact Hconns
  isplitr
  · imodintro
    iintro %i %key %v %m' ⟨%Hki, %Hmv, %Hagree⟩ HP Hm
    iNamed HP
    have hm'v : get? m' key = some v := by
      have := Hagree i key (Nat.le_refl _) Hki
      rw [← Hmv]; exact this
    icases (BigSepM.bigSepM_delete hm'v).1 $$ Hconns with ⟨Hent, Hrest⟩
    iunfold poolEntry at Hent
    icases Hent with ⟨%cs0, Hl, Hlc, Hcs0⟩
    ihave %Hlen := ownSlice_len $$ Hl
    (try wp_auto)
    ihave HI : (∃ (iv mv : w64) (cs : List Loc), "i" ∷ i_ptr ↦ iv ∗ "max" ∷ max_ptr ↦ mv ∗
        "Hl" ∷ v ↦* cs ∗
        "%Hb" ∷ ⌜0 ≤ sint.Z iv ∧ sint.Z iv ≤ sint.Z mv ∧ sint.Z mv ≤ sint.Z v.len ∧
          cs.length = sint.nat v.len⌝ ∗
        "Hcs" ∷ [∗list] o ∈ cs.take (sint.nat mv), pooledConn ok key o : IProp GF) $$ [i max Hl Hcs0]
    · iexists _, _, cs0
      iframe i max Hl
      isplitr
      · ipureintro; refine ⟨by decide, by word, by word, Hlen.1⟩
      rw [show sint.nat v.len = cs0.length from Hlen.1.symm, List.take_length]
      iexact Hcs0
    wp_for HI
    split
    · rename_i h0
      have hlt : sint.Z iv < sint.Z mv := by have := of_decide_eq_true h0; word
      have hb : 0 ≤ sint.Z iv ∧ sint.Z iv < sint.Z v.len := ⟨Hb.1, by word⟩
      (try wp_auto)
      simp only [hb, _root_.and_self, ↓reduceIte]
      list_elem cs (sint.nat iv) as o
      list_elem cs (sint.nat mv - 1) as q
      have hperm := reap_perm' cs null o q (sint.nat iv) (sint.nat mv) (by word) (by word)
        Ho_lookup Hq_lookup
      ihave Hcs := (BigSepL.bigSepL_perm (Φ := fun o => pooledConn ok key o) hperm).2 $$ Hcs
      icases BigSepL.bigSepL_snoc.1 $$ Hcs with ⟨Hkeep, Ho⟩
      wp_apply wp_load_slice_index v (sint.Z iv) cs _ o hb.1 $$ [Hl] as Hl
      · iframe Hl; ipureintro; exact Ho_lookup
      iunfold pooledConn at Ho
      icases Ho with ⟨%sk, %used, %cn, %la, %ra, %qs, %rs, Hop, #Hc, Hsend, Hrecv, %Hqr⟩
      (try wp_auto)
      wp_apply (wp_Since _ _) $$ [Hclk] as %d -
      · iframe Hclk
      (try wp_auto)
      wp_if_destruct
      · -- idle: close it, move the last kept one into its place
        simp only [hb, _root_.and_self, ↓reduceIte]
        wp_apply wp_load_slice_index v (sint.Z iv) cs _ o hb.1 $$ [Hl] as Hl
        · iframe Hl; ipureintro; exact Ho_lookup
        (try wp_auto)
        ihave #Hci := sendTok_connIs $$ Hsend
        wp_apply wp_Close sk cn false key la ra (fun _ => iprop(True)) $$ [] as %errc -
        · iframe Hc
          iapply close_true cn false $$ Hci
        have hb2 : 0 ≤ sint.Z (mv - W64 1) ∧ sint.Z (mv - W64 1) < sint.Z v.len := by
          constructor <;> word
        have hq : cs[(sint.Z (mv - W64 1)).toNat]? = some q := by
          rw [show (sint.Z (mv - W64 1)).toNat = sint.nat mv - 1 by word]; exact Hq_lookup
        (try wp_auto)
        simp only [hb, _root_.and_self, ↓reduceIte]
        (try wp_auto)
        simp only [hb2, _root_.and_self, ↓reduceIte]
        (try wp_auto)
        simp only [hb2, _root_.and_self, ↓reduceIte]
        wp_apply wp_load_slice_index v (sint.Z (mv - W64 1)) cs _ q hb2.1 $$ [Hl] as Hl
        · iframe Hl; ipureintro; exact hq
        (try wp_auto)
        wp_apply wp_store_slice_index v (sint.Z iv) cs q $$ [Hl] as Hl
        · iframe Hl; ipureintro; constructor <;> word
        (try wp_auto)
        wp_apply wp_store_slice_index v (sint.Z (mv - W64 1)) _ null $$ [Hl] as Hl
        · iframe Hl; ipureintro; simp only [List.length_set]; constructor <;> word
        (try wp_auto)
        wp_for_post
        iframe Hm t Hpf Hrest Hlc conns host
        iexists iv - W64 1 + W64 1, mv - W64 1, _
        iframe i max Hl
        isplitr
        · ipureintro
          simp only [List.length_set]
          refine ⟨by word, by word, by word, Hb.2.2.2⟩
        have e1 : (sint.Z iv).toNat = sint.nat iv := rfl
        have e2 : (sint.Z (mv - W64 1)).toNat = sint.nat mv - 1 := by word
        have e3 : sint.nat (mv - W64 1) = sint.nat mv - 1 := by word
        rw [e1, e2, e3]
        iexact Hkeep
      · -- kept
        wp_for_post
        iframe Hm t Hpf Hrest Hlc conns host
        iexists iv + W64 1, mv, cs
        iframe max Hl
        isplitl [i]
        · (try wp_auto)
          iexact i
        isplitr
        · ipureintro
          refine ⟨by word, by word, Hb.2.2.1, Hb.2.2.2⟩
        iapply (BigSepL.bigSepL_perm (Φ := fun o => pooledConn ok key o) hperm).1
        iapply BigSepL.bigSepL_snoc.2
        iframe Hkeep
        iunfold pooledConn
        iexists sk, used, cn, la, ra, qs, rs
        iframe Hop Hc Hsend Hrecv
        ipureintro; exact Hqr
    · -- the scan is over: write back `conns[:max]`
      rename_i h0
      have hnlt : ¬ (sint.Z iv < sint.Z mv) := fun h => h0 (decide_eq_true h)
      ihave %Hcw := ownSliceCap_wf $$ Hlc
      (try wp_auto)
      have hsb : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) ≤ sint.Z mv ∧ sint.Z mv ≤ sint.Z v.cap := by
        refine ⟨by decide, by word, by word⟩
      rw [ite_eq_left hsb]
      icases ownSlice_slice_with_cap (W64 0) mv v cs ⟨by decide, by word, by word⟩ $$ [Hl Hlc]
        with ⟨-, Hl, Hlc⟩
      · iframe Hl Hlc
      have hsub : subslice (sint.nat (W64 0)) (sint.nat mv) cs = cs.take (sint.nat mv) := by
        rw [subslice_def, show sint.nat (W64 0) = 0 from rfl, List.drop_zero]
      rw [hsub]
      (try wp_auto)
      wp_apply (wp_mapInsert go.string pm m' key _) $$ Hm as Hm
      (try wp_auto)
      unfold forMapPostcondition
      iright; ileft
      isplitr
      · ipureintro; rfl
      iexists _
      iframe Hm
      isplitl
      · iexists _, _
        simp only [named]
        iframe t Hpf conns host
        iapply (BigSepM.bigSepM_insert_delete).2
        iframe Hrest
        iunfold poolEntry
        iexists _
        iframe Hl Hlc Hcs
      ipureintro
      intro k hk
      exact GMap.lookup_insert_ne _ _ (Ne.symm hk)
  iintro %m' HP Hm
  icases HP with ⟨%cv, %hv, HP⟩
  iNamed HP
  (try wp_auto)
  wp_apply wp_Unlock $$ [Hlk Hpf Hm Hconns]
  · iframe Hmu Hlk
    inext
    iunfold poolInv
    iexists pm, m'
    iframe Hpf Hm
    unfold poolEntry
    iexact Hconns
  (try wp_auto)
  iapply HΦ
  itrivial

end proof

end github_com.armon.go_chord

end Perennial
