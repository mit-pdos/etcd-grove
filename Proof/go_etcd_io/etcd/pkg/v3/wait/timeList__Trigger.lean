/-
Proof of `Spec/go_etcd_io/etcd/pkg/v3/wait/timeList__Trigger.lean`. Lean-first (no Rocq counterpart); the
request path's unit 4b.
-/
module

public import Spec.go_etcd_io.etcd.pkg.v3.wait.timeList__Trigger
public import Spec.go_etcd_io.etcd.pkg.v3.wait.deadlineHeap__pop

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode _root_.Perennial.go_etcd_io.etcd.pkg.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.pkg.v3.wait.Assumptions]

theorem wait.timeList.Trigger.wp_proof
    (hpop : wait.deadlineHeap.pop.spec (GF := GF) (hG := hG)) :
    wait.timeList.Trigger.spec (GF := GF) (hG := hG) := by
  intro tl P d
  wp_start as ⟨#Htl, #HPd⟩
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  iunfold isTimeList at Htl
  icases Htl with ⟨%mref, #Hm, #Hmu, #Hmono, #Hcl, %Hrb⟩
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, HR⟩
  iunfold timeListR at HR
  icases HR with ⟨%last, %M, %sl, %xs, Hlast, HM, #Hlastp, Hh, Hho, Hrc, %Hxs, Hchs⟩
  (try wp_auto)
  -- (etcd-io/etcd#22495) pop the heap while its first deadline is at most `d`, closing each
  -- popped deadline's channel (a key of the map: the invariant's `Hxs`) and deleting it
  ihave HI : (∃ (M : GMap w64 Loc) (sl : GoSlice) (xs : List w64),
      "HM" ∷ ownMap mref (DFrac.own 1) M ∗ "Hh" ∷ tlHeapAddr tl ↦ sl ∗ "Hho" ∷ dheapOwn sl xs ∗
      "Hrc" ∷ ⧗ xs.length ∗ "%Hxs" ∷ ⌜xs.Nodup ∧ ∀ x ∈ xs, (M !! x).isSome⌝ ∗
      "Hchs" ∷ ([∗map] t ↦ c ∈ M, ∃ γ : ChanNames, ownBroadcastChan c γ (P t) .Pending) : IProp GF)
    $$ [HM Hh Hho Hrc Hchs]
  · iexists M, sl, xs; iframe; ipureintro; exact Hxs
  clear Hxs xs sl M
  wp_for HI
  iunfold dheapOwn at Hho
  icases Hho with ⟨Hsl, Hcap⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hsl
  ihave ⟨Hrc, %Hlt⟩ := persistent_entails_left (receipt_lt (GF := GF) xs.length) $$ Hrc
  have hsl : sint.Z sl.len = (xs.length : Int) := by rw [Hlen.1]; have := Hlen.2; word
  wp_if_destruct
  · have hxpos : 0 < xs.length := by
      have h0 : sint.Z (W64 0) = 0 := by word
      omega
    obtain ⟨t0, ht0⟩ : ∃ v, xs[(sint.Z (W64 0)).toNat]? = some v :=
      ⟨_, List.getElem?_eq_getElem (by rw [show (sint.Z (W64 0)).toNat = 0 by word]; omega)⟩
    rw [if_pos (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z sl.len by constructor <;> word)]
    wp_apply wp_load_slice_index sl (sint.Z (W64 0)) xs (DFrac.own 1) t0 (by word) $$ [Hsl] as Hsl
    · iframe; ipureintro; exact ht0
    try wp_auto
    wp_if_destruct
    · have Hle : uint.Z t0 ≤ uint.Z d := by simpa using intoVal_eq_iff.1 Hif
      -- `t := tl.h.pop()`: the first deadline, `t0 ≤ d`
      wp_apply hpop (tlHeapAddr tl) sl xs hxpos (by omega) $$ [Hh Hsl Hcap]
        as %t ⟨%sl', %ys, Hh, Hho, %Hpop⟩
      · iframe; iframe #; iunfold dheapOwn; iframe
      have ht : t = t0 := by
        have h0 : (sint.Z (W64 0)).toNat = 0 := by word
        rw [h0] at ht0
        have := Hpop.1
        rw [List.head?_eq_getElem?, ht0] at this
        exact (Option.some.inj this).symm
      subst ht
      have hmem : t ∈ xs := Hpop.2.mem_iff.2 (List.mem_cons_self ..)
      obtain ⟨ch, hch⟩ : ∃ ch, M !! t = some ch := Option.isSome_iff_exists.1 (Hxs.2 t hmem)
      (try wp_auto)
      -- `close(tl.m[t])`, with `P t` (`t ≤ d`), then `delete(tl.m, t)`
      wp_apply wp_map_lookup1 $$ [$HM] as HM
      rw [hch]
      simp only [Option.getD_some]
      icases (BigSepM.bigSepM_delete (Φ := fun t c =>
          iprop(∃ γ : ChanNames, ownBroadcastChan c γ (P t) Broadcast.Pending)) hch).1 $$ Hchs
        with ⟨⟨%γ, Hb⟩, Hchs⟩
      ihave #HPt : iprop(□ P t) $$ []
      · iunfold waitMono at Hmono
        imodintro
        iapply Hmono $$ %d %t %Hle HPd
      wp_apply wp_broadcast_chan_close ch γ (P t) $$ [$Hb] as -
      · iexact HPt
      (try wp_auto)
      wp_apply wp_mapDelete $$ [$HM] as HM
      (try wp_auto)
      ihave Hrc : (⧗ (ys.length + 1) : IProp GF) $$ [Hrc]
      · rw [← List.length_cons (a := t), ← Hpop.2.length_eq]; iexact Hrc
      icases (receipt_add (GF := GF) _ _).1 $$ Hrc with ⟨Hrc, -⟩
      wp_for_post
      iframe
      iexists _, sl', ys
      iframe
      ipureintro
      have hnd : (t :: ys).Nodup := Hpop.2.nodup_iff.1 Hxs.1
      rcases List.nodup_cons.1 hnd with ⟨htn, hysn⟩
      refine ⟨hysn, fun x hx => ?_⟩
      have hxt : x ≠ t := fun h => htn (h ▸ hx)
      rw [GMap.lookup_delete_ne _ (Ne.symm hxt)]
      exact Hxs.2 x (Hpop.2.mem_iff.2 (List.mem_cons_of_mem _ hx))
    · have Hgt : ¬ uint.Z t0 ≤ uint.Z d := fun h => Hif (by rw [decide_eq_true h])
      rw [decide_eq_false Hgt]
      simp only [Bool.false_eq_true, ↓reduceIte]
      try wp_auto
      wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked Hlast HM Hh Hsl Hcap Hrc Hchs]
      · inext; iunfold timeListR; iexists d, M, sl, xs; iframe Hlast HM Hh Hrc Hchs; iframe #
        isplitl [Hsl Hcap]
        · iunfold dheapOwn; iframe
        ipureintro; exact Hxs
      (try wp_auto)
      iapply HΦ
      itrivial
  · wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked Hlast HM Hh Hsl Hcap Hrc Hchs]
    · inext; iunfold timeListR; iexists d, M, sl, xs; iframe Hlast HM Hh Hrc Hchs; iframe #
      isplitl [Hsl Hcap]
      · iunfold dheapOwn; iframe
      ipureintro; exact Hxs
    (try wp_auto)
    iapply HΦ
    itrivial

end proof

end EtcdGrove
end Perennial
