/-
Proof of `Spec/.../k8s/dist/RunCompactor.lean` (K12 S7 P5). Lean-first (no Rocq counterpart).

`RunCompactor(w, addrs, ready)`: at the share `cO`'s net and remote names, every round's calls are
`remote.Report`s at the compactor service (`compSvc`, `svcAddr_compSvc`; no call budget, so `budUnit`
is `True`; a report has no unknown answer): an answered call returns a `[]comp.Log` whose elements are
`logAt` logs each `LogOk` (`compQ`), so the type assertion succeeds and every `CheckLog` returns. The
writer's call of a round runs in a goroutine of its own (Lifting's token-free `wp_fork`), its answer
dropped; the API servers' calls run under `CallAll`.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.RunCompactor
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.compactorCodec
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.ended
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.dist.itoa
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.AwaitAccept
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.CallAll
public import Spec.github_com.mit_pdos.etcd_grove.examples.k8s.compactor.CheckLog
public import Net.Spec.github_com.mit_pdos.etcd_grove.examples.lib.remote.Report
public import Proof.github_com.mit_pdos.etcd_grove.examples.k8s.dist.CompactorShares
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo
public import Proof.bufio.Base

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace k8s_dist

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode Net k8s client
open github_com.mit_pdos.etcd_grove.examples.lib.remote
open github_com.mit_pdos.etcd_grove.examples.k8s

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [reg : EtcdGrove.k8s.CompactorRegistry]
variable [package_sem : dist.Assumptions]
variable [dc_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [e3_sem : github_com.mit_pdos.etcd_grove.examples.k8s.etcd3.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
variable [rem_sem : github_com.mit_pdos.etcd_grove.examples.lib.remote.Assumptions]

/-- An address's service gives its protocols (`AwaitAccept`'s precondition). -/
theorem svcAddr_list_proto [π : NetProtoGS] [ρ : RemoteGS] {I O : Type} [Pos.Countable I] [Pos.Countable O]
    (S : RSvc GF I O) (l : List GoString) :
    ([∗list] a ∈ l, svcAddr (Gg := hG.goose_globalGS) S a : IProp GF) ⊢
      [∗list] a ∈ l, ∃ P Q, addrProto (Gg := hG.goose_globalGS) a P Q :=
  BigSepL.bigSepL_mono_of_forall fun {_ _} => by
    unfold svcAddr
    iintro H
    iexists _, _
    iexact H

/-- An address without a call budget: a call needs nothing. -/
theorem budUnit_none [ρ : RemoteGS] (a : GoString) (h : ρ.bud a = none) :
    ⊢ budUnit (Gg := hG.goose_globalGS) a := by
  unfold budUnit; rw [h]; itrivial

/-- The orchestrator's call to the machine at `a`, its precondition but the input: `Report`'s at the
compactor service, from `cO`'s facts. -/
theorem reportPre [π : NetProtoGS] [ρ : RemoteGS] (addrsL : List GoString) (a : GoString)
    (ha' : a ∈ addrsL) (hb : ∀ a ∈ addrsL, ρ.bud a = none) (i : Nat) :
    ([∗list] a ∈ addrsL, svcAddr (Gg := hG.goose_globalGS) (compSvcG (GF := GF)) a) ⊢
      svcAddr (Gg := hG.goose_globalGS) (compSvc (hG := hG)) a ∗
      (compSvc (hG := hG)).upd i (fun o => compQ i o) ∗ budUnit (Gg := hG.goose_globalGS) a := by
  obtain ⟨c, ha⟩ := List.getElem?_of_mem ha'
  iintro #Hs
  isplitl []
  · rw [← svcAddr_compSvc]
    ihave H := (BigSepL.bigSepL_lookup ha) $$ Hs
    iexact H
  isplitl []
  · iunfold compSvc; iunfold reportSvc
    isplitl []
    · itrivial
    iintro %o Ho; iexact Ho
  iapply budUnit_none a (hb a (List.mem_of_getElem? ha))

/-- An answer's logs: a `[]comp.Log` whose elements are `logAt` logs each `LogOk`. -/
def ansLogs (v : GoInterface) : IProp GF :=
  iprop(∃ (lo : List k8s_compactor.LogM) (sl : GoSlice)
      (vs : List github_com.mit_pdos.etcd_grove.examples.k8s.compactor.Log),
    ⌜v = interface.mkOk (go.GoType.SliceType github_com.mit_pdos.etcd_grove.examples.k8s.compactor.Log.ty) #sl ∧
      ∀ l ∈ lo, k8s_compactor.LogOk l⌝ ∗
    sl ↦*□ vs ∗ [∗list] x; m ∈ vs; lo, k8s_compactor.logAt (hG := hG) x m)

theorem compQ_eq (i : Nat) (o : List k8s_compactor.LogM) :
    compQ (GF := GF) i o = iprop(⌜∀ l ∈ o, k8s_compactor.LogOk l⌝) := rfl

/-- An API server's call's result, as `CallAll` leaves it: its cells of `outs` and `oks`, and, if
answered, logs each `LogOk`. -/
def resCell (outs oks : GoSlice) (c : Nat) : IProp GF :=
  iprop(∃ (o : GoInterface) (ok : Bool),
    typedPointsto (sliceIndexRef GoInterface ((c : Nat) : Int) outs) o (DFrac.own 1) ∗
    typedPointsto (sliceIndexRef Bool ((c : Nat) : Int) oks) ok (DFrac.own 1) ∗
    (⌜ok = false⌝ ∨ (⌜ok = true⌝ ∗ ansLogs o)))

theorem compSvc_ivAt (x : GoInterface) (i : Nat) :
    (compSvc (hG := hG)).ivAt x i = iprop(⌜x = interface.mkOk go.int #(W64 (i : Int))⌝) := rfl

set_option maxHeartbeats 3200000 in
theorem RunCompactor.wp_proof
    (wp_AwaitAccept : etcd_dist_client.AwaitAccept.spec (GF := GF) (hG := hG))
    (wp_CallAll : etcd_dist_client.CallAll.spec (GF := GF) (hG := hG))
    (wp_Report : ∀ [NetProtoGS] [RemoteGS],
      github_com.mit_pdos.etcd_grove.examples.lib.remote.Report.spec
        (GF := GF) (hG := hG) (I := Nat) (O := List k8s_compactor.LogM))
    (wp_compactorCodec : compactorCodec.spec (GF := GF) (hG := hG))
    (wp_CheckLog : k8s_compactor.CheckLog.spec (GF := GF) (hG := hG))
    (wp_ended : ended.spec (GF := GF) (hG := hG))
    (wp_itoa : itoa.spec (GF := GF) (hG := hG)) :
    RunCompactor.spec (GF := GF) (hG := hG) (cO (hG := hG)) := by
  intro π0 w addrs addrsL ready hw
  wp_start as ⟨Hlt, #Haddrs, #Hready, #HcO⟩
  iunfold cO at HcO
  icases HcO with ⟨⟨%π, %ρ, %Hbud, #Hmap, #Hsvc⟩, %htb⟩
  ihave #Pdc : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client $$ []
  · iPkgInit
  ihave #Prem : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.lib.remote $$ []
  · iPkgInit
  ihave #Pcmp : isPkgInit (PROP := IProp GF) pkg_id.github_com.mit_pdos.etcd_grove.examples.k8s.compactor $$ []
  · iPkgInit
  ihave %Hal := ownSlice_len _ _ _ $$ Haddrs
  ihave %Hawf := ownSlice_wf _ _ _ $$ Haddrs
  wp_auto
  wp_if_destruct
  rotate_left
  · wp_apply wp_ended as %r -
    (try wp_auto)
    iapply HΦ; ipureintro; trivial
  have h5 : addrs.len = W64 5 := Hif
  ihave #Hap := svcAddr_list_proto (hG := hG) (π := π) (ρ := ρ) _ addrsL $$ Hsvc
  wp_apply (@wp_AwaitAccept π addrs addrsL) as %up -
  · iframe #
  (try wp_auto)
  cases up
  · wp_auto
    wp_apply wp_ended as %r -
    (try wp_auto)
    iapply HΦ; ipureintro; trivial
  wp_auto
  wp_apply Hready
  (try wp_auto)
  wp_apply wp_compactorCodec as %cd #Hcd
  (try wp_auto)
  -- the inputs: `ins = [1, 2, 3, 4]`, as `int`s
  ihave Hnil := ownSlice_nil (V := GoInterface) (GF := GF) (DFrac.own 1)
  ihave Hcap := ownSliceCap_nil (V := GoInterface) (GF := GF)
  ihave IH : (∃ (k : w64) (sl : GoSlice) (xs : List GoInterface),
      "c" ∷ c_ptr ↦ k ∗ "ins" ∷ ins_ptr ↦ sl ∗ "Hsl" ∷ sl ↦* xs ∗
      "Hscap" ∷ ownSliceCap GoInterface sl (DFrac.own 1) ∗
      "%Hk" ∷ ⌜xs.length + 1 = sint.nat k ∧ 1 ≤ sint.Z k ∧ sint.Z k ≤ 5 ∧
        ∀ x ∈ xs, ∃ i : w64, x = interface.mkOk go.int #i⌝ : IProp GF)
    $$ [c ins Hnil Hcap]
  · iexists W64 1, slice.nil, []
    iframe
    isplitr
    · iexact Hnil
    isplitr
    · iexact Hcap
    ipureintro; exact ⟨rfl, by word, by word, by simp⟩
  wp_for IH
  wp_if_destruct
  · wp_apply wp_slice_literal (V := GoInterface) (t := go.any) (l := [interface.mkOk go.int #k])
    isplitr
    · ipureintro; rfl
    iintro %l1 ⟨Hl1, -⟩
    wp_auto
    wp_apply (wp_slice_append (V := GoInterface) _ xs _ [interface.mkOk go.int #k] _) $$ [$Hsl $Hscap $Hl1]
      as %ns ⟨Hns, Hncap, -⟩
    wp_for_post
    iframe
    iexists (k + W64 1), ns, (xs ++ [interface.mkOk go.int #k])
    iframe
    ipureintro
    have : sint.Z k < 5 := by have := Hif; word
    refine ⟨by simp; word, by word, by word, ?_⟩
    intro x hx
    rcases List.mem_append.1 hx with hx | hx
    · exact Hk.2.2.2 x hx
    · exact ⟨k, by simpa using hx⟩
  -- the loop's end: four inputs
  have hk5 : sint.Z k = 5 := by have := Hif; word
  have hxl : xs.length = 4 := by have := Hk.1; word
  ipersist ins
  imod ownSlice_persist _ _ _ $$ Hsl with #Hsl
  (try wp_auto)
  ipersist codec
  wp_apply bufio.max.wp_proofInt as %rounds %Hrounds
  (try wp_auto)
  obtain ⟨a0, ha0⟩ : ∃ a, addrsL[0]? = some a :=
    ⟨_, List.getElem?_eq_getElem (by have := Hal.1; rw [h5] at this; rw [this]; decide)⟩
  ihave IH : (∃ (k an lg : w64),
      "k" ∷ k_ptr ↦ k ∗ "answered" ∷ answered_ptr ↦ an ∗ "logs" ∷ logs_ptr ↦ lg ∗
      "Hlt" ∷ levelTok 0 : IProp GF) $$ [k answered logs Hlt]
  · iexists _, _, _; iframe
  wp_for IH
  wp_if_destruct
  · have hb0 : 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z addrs.len := by rw [h5]; decide
    simp only [hb0, _root_.and_self, ↓reduceIte]
    wp_apply (wp_load_slice_index addrs (sint.Z (W64 0)) addrsL DFrac.discard a0 (by decide)) $$ [] as -
    · iframe #; ipureintro; exact ha0
    (try wp_auto)
    simp only [dist.writerAttempt]
    -- the writer's call, not awaited
    wp_apply wp_fork $$ []
    · ihave ⟨#Hsa, Hupd, Hbu⟩ := reportPre (π := π) (ρ := ρ) addrsL a0 (List.mem_of_getElem? ha0) Hbud 0 $$ Hsvc
      wp_apply (@wp_Report π ρ (compSvc (hG := hG)) a0 _ 0 (fun o => compQ 0 o) cd _) $$ [Hupd Hbu]
        as %v %ok -
      · iframe #; iframe
        rw [compSvc_ivAt]; ipureintro; rfl
      ipureintro; rfl
    (try wp_auto)
    -- the API servers' calls
    have hsb : 0 ≤ sint.Z (W64 1) ∧ sint.Z (W64 1) ≤ sint.Z addrs.len ∧ sint.Z addrs.len ≤ sint.Z addrs.cap :=
      ⟨by decide, by rw [h5]; decide, Hawf.2⟩
    simp only [hsb, _root_.and_self, ↓reduceIte]
    ihave Hsub := (ownSlice_slice (W64 1) addrs.len addrs DFrac.discard addrsL
      ⟨by decide, by rw [h5]; decide, Int.le_refl _⟩).1 $$ Haddrs
    icases Hsub with ⟨-, #Hsub, -⟩
    have hal5 : addrsL.length = 5 := by have := Hal.1; rw [h5] at this; exact this
    have hsl : (subslice (sint.nat (W64 1)) (sint.nat addrs.len) addrsL).length = 4 := by
      rw [h5]; simp [subslice, hal5]; rfl
    have hsl' : (subslice 1 (sint.nat addrs.len) addrsL).length = 4 := hsl
    have hmem : ∀ a ∈ subslice (sint.nat (W64 1)) (sint.nat addrs.len) addrsL, a ∈ addrsL :=
      fun a ha => List.mem_of_mem_take (List.mem_of_mem_drop ha)
    simp only [dist.apiserverAttempt]
    (try wp_auto)
    wp_apply (wp_CallAll _ sl _ xs _ (fun _ => iprop(True))
      (fun _ v ok => iprop(⌜ok = false⌝ ∨ (⌜ok = true⌝ ∗ ansLogs v)))
      htb (by rw [hxl, hsl])) $$ [Hlt] as %outs %oks ⟨Hlt, %Hol, Hres⟩
    · iframe Hlt
      iframe #
      isplitl []
      · iapply (BigSepL.bigSepL_pure (PROP := IProp GF)).2; ipureintro; intros; trivial
      iintro !> %c %a %x %Hax %Ψ !> - HΨ
      rw [← recv_eq_func_mk]
      wp_auto
      obtain ⟨i, rfl⟩ := Hk.2.2.2 x (List.mem_of_getElem? Hax.2)
      ihave ⟨#Hsa, Hupd, Hbu⟩ := reportPre (π := π) (ρ := ρ) addrsL a (hmem a (List.mem_of_getElem? Hax.1))
        Hbud (uint.nat i) $$ Hsvc
      wp_apply (@wp_Report π ρ (compSvc (hG := hG)) a _ (uint.nat i) (fun o => compQ (uint.nat i) o) cd _)
        $$ [Hupd Hbu] as %v %ok Hr
      · iframe #; iframe
        rw [compSvc_ivAt]; ipureintro; congr 2; word
      (try wp_auto)
      iapply HΨ
      icases Hr with (%Hf | ⟨%Ht, (⟨%o, #Ho, HQ⟩ | %Hu)⟩)
      · ileft; ipureintro; exact Hf
      · iright; isplitr
        · ipureintro; exact Ht
        rw [compQ_eq]
        icases HQ with %HQ
        icases Ho with ⟨%sl2, %vs, ⟨%Hv2, -⟩, #Hsl2, #Hl2⟩
        iunfold ansLogs
        iexists o, sl2, vs
        iframe #
        ipureintro; exact ⟨Hv2, HQ⟩
      · exact Hu.elim
    (try wp_auto)
    -- the answers: `for i := range outs`
    rename_i iu_ptr
    irename i => Hj
    irename i => Hiu
    rw [hsl] at Hol
    ihave Hres : ([∗list] c ∈ List.range' (sint.nat (W64 0)) (4 - sint.nat (W64 0)),
        resCell outs oks c : IProp GF) $$ [Hres]
    · rw [show sint.nat (W64 0) = 0 from rfl, Nat.sub_zero, ← List.range_eq_range', ← hsl']
      iunfold resCell
      iexact Hres
    ihave IH2 : (∃ (j iv an lg : w64),
        "Hj" ∷ i_ptr ↦ j ∗ "Hiu" ∷ iu_ptr ↦ iv ∗ "answered" ∷ answered_ptr ↦ an ∗
        "logs" ∷ logs_ptr ↦ lg ∗ "Hlt" ∷ levelTok 0 ∗
        "Hres" ∷ ([∗list] c ∈ List.range' (sint.nat j) (4 - sint.nat j), resCell outs oks c) ∗
        "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ 4⌝ : IProp GF) $$ [Hj Hiu answered logs Hlt Hres]
    · iexists W64 0, _, _, _
      iframe
      ipureintro; exact ⟨by decide, by decide⟩
    wp_for IH2
    wp_if_destruct
    · have Hlt4 : sint.Z j < 4 := by have := Hif; rw [Hol.1] at this; word
      have hkN : sint.nat j < 4 := by word
      rw [show 4 - sint.nat j = (4 - (sint.nat j + 1)) + 1 by omega, List.range'_succ]
      icases (BigSepL.bigSepL_cons (PROP := IProp GF)).1 $$ Hres with ⟨Hc, Hres⟩
      iunfold resCell at Hc
      icases Hc with ⟨%v, %ok, Hv, Hok, Hq⟩
      have hkk : ((sint.nat j : Nat) : Int) = sint.Z j := by word
      rw [hkk]
      have hbo : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z oks.len := ⟨Hj.1, by rw [Hol.2]; omega⟩
      have hbu : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z outs.len := ⟨Hj.1, by rw [Hol.1]; omega⟩
      have hj1 : sint.nat (j + W64 1) = sint.nat j + 1 := by word
      (try simp only [hbu, _root_.and_self, ↓reduceIte])
      (try wp_auto)
      (try simp only [hbo, _root_.and_self, ↓reduceIte])
      (try wp_auto)
      icases Hq with (%Hf | ⟨%Ht, Hans⟩)
      · subst Hf
        (try wp_auto)
        wp_for_post
        iframe
        iexists (j + W64 1), j, an, lg
        rw [hj1]
        iframe
        ipureintro; exact ⟨by word, by word⟩
      subst Ht
      iunfold ansLogs at Hans
      icases Hans with ⟨%lo, %sl2, %vs, ⟨%Hv2, %Hlok⟩, #Hsl2, #Hlogs⟩
      subst Hv2
      (try wp_auto)
      (try simp only [hbu, _root_.and_self, ↓reduceIte])
      (try wp_auto)
      -- its logs: `for _, l := range outs[i].([]comp.Log)`, each checked
      ihave %Hvl := ownSlice_len _ _ _ $$ Hsl2
      ihave %Hlol := BigSepL2.bigSepL2_length (PROP := IProp GF) $$ Hlogs
      irename i => Hj2
      ihave IH3 : (∃ (j2 : w64) (lv : github_com.mit_pdos.etcd_grove.examples.k8s.compactor.Log) (lg2 : w64),
          "Hj2" ∷ i_ptr ↦ j2 ∗ "l" ∷ l_ptr ↦ lv ∗ "logs" ∷ logs_ptr ↦ lg2 ∗ "Hlt" ∷ levelTok 0 ∗
          "%Hj2" ∷ ⌜0 ≤ sint.Z j2 ∧ sint.Z j2 ≤ sint.Z sl2.len⌝ : IProp GF) $$ [Hj2 l logs Hlt]
      · iexists W64 0, _, _
        iframe
        ipureintro; exact ⟨by decide, by have := Hvl.2; word⟩
      wp_for IH3
      wp_if_destruct
      · have hlt2 : sint.Z j2 < sint.Z sl2.len := by have := Hif; word
        have hj2N : sint.nat j2 < vs.length := by rw [Hvl.1]; word
        obtain ⟨x, hx⟩ : ∃ x, vs[sint.nat j2]? = some x := ⟨_, List.getElem?_eq_getElem hj2N⟩
        obtain ⟨m, hm⟩ : ∃ m, lo[sint.nat j2]? = some m :=
          ⟨_, List.getElem?_eq_getElem (by rw [← Hlol]; exact hj2N)⟩
        have hb2 : 0 ≤ sint.Z j2 ∧ sint.Z j2 < sint.Z sl2.len := ⟨Hj2.1, hlt2⟩
        (try simp only [hb2, _root_.and_self, ↓reduceIte])
        wp_apply (wp_load_slice_index sl2 (sint.Z j2) vs DFrac.discard x Hj2.1) $$ [] as -
        · iframe #; ipureintro; rw [show (sint.Z j2).toNat = sint.nat j2 by word]; exact hx
        (try wp_auto)
        ihave #Hx := (BigSepL2.bigSepL2_lookup (PROP := IProp GF) hx hm) $$ Hlogs
        wp_apply (wp_CheckLog x m (Hlok m (List.mem_of_getElem? hm))) $$ [Hlt] as ⟨Hlt, -⟩
        · iframe #; iframe
        (try wp_auto)
        wp_for_post
        iframe
        iexists (j2 + W64 1), x, _
        iframe
        ipureintro; exact ⟨by word, by word⟩
      (try wp_auto)
      wp_for_post
      iframe
      iexists (j + W64 1), j, an + W64 1, lg2
      rw [hj1]
      iframe
      ipureintro; exact ⟨by word, by word⟩
    -- the round's end
    (try wp_auto)
    wp_for_post
    iframe
    iexists _, an, lg
    iframe
  -- the result
  wp_if_destruct
  · wp_apply wp_ended as %r -
    (try wp_auto)
    iapply HΦ; ipureintro; trivial
  wp_apply wp_itoa as %s1 -
  (try wp_auto)
  wp_apply wp_itoa as %s2 -
  (try wp_auto)
  wp_apply wp_itoa as %s3 -
  (try wp_auto)
  iapply HΦ; ipureintro; trivial

end proof

end k8s_dist
end EtcdGrove
end Perennial
