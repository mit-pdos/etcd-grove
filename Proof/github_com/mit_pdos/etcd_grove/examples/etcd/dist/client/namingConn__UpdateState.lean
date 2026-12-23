/-
Proof of `namingConn.UpdateState.spec`: the addresses are the endpoints', in order (each endpoint has one).
Lean-first (no Rocq counterpart); #102 item 7.
-/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.namingConn__UpdateState
public import Proof.github_com.mit_pdos.etcd_grove.PkgInitMemo

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode client go_etcd_io.etcd.server.v3.etcdserver naming
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]

set_option maxHeartbeats 1600000 in
theorem namingConn.UpdateState.wp_proof : namingConn.UpdateState.spec (GF := GF) (hG := hG) := by
  intro l sl addrs c c' ups γ target hc ha
  wp_start as ⟨#Hmu, Hc, Heps, #Hsin⟩
  iunfold nmConnMu at Hmu
  icases Hmu with ⟨%γm, #Hmu⟩
  iunfold grpcEpsAt at Heps
  icases Heps with ⟨%asls, Hsl, Has⟩
  ihave %Hal := BigSepL2.bigSepL2_length $$ Has
  ihave %Hsll := ownSlice_len $$ Hsl
  rw [List.length_map] at Hsll
  wp_auto
  ihave HI : (∃ (j : w64) (asl0 : GoSlice) (ep0 : google_golang_org.grpc.resolver.Endpoint), "i" ∷ i_ptr ↦ j ∗
      "ep" ∷ ep_ptr ↦ ep0 ∗ "addrs" ∷ addrs_ptr ↦ asl0 ∗ "Hasl" ∷ asl0 ↦* addrs.take (sint.nat j) ∗
      "Hacap" ∷ ownSliceCap GoString asl0 (DFrac.own 1) ∗
      "%Hj" ∷ ⌜0 ≤ sint.Z j ∧ sint.Z j ≤ sint.Z sl.len⌝ : IProp GF) $$ [i ep addrs]
  · iexists W64 0, slice.nil, _
    iframe
    rw [show addrs.take (sint.nat (W64 0)) = [] from rfl]
    isplitl []
    · iapply ownSlice_nil
    isplitl []
    · iapply ownSliceCap_nil
    ipureintro; exact ⟨by word, Hsll.2⟩
  wp_for HI
  wp_if_destruct
  · have Hj' : 0 ≤ sint.Z j ∧ sint.Z j < sint.Z sl.len := ⟨Hj.1, by assumption⟩
    simp only [Hj', _root_.and_self, ↓reduceIte]
    list_elem asls (sint.nat j) as q
    obtain ⟨a, ha'⟩ : ∃ a, addrs[sint.nat j]? = some a := ⟨_, List.getElem?_eq_getElem (by word)⟩
    wp_apply wp_load_slice_index sl (sint.Z j) (asls.map grpcEpVal) (DFrac.own 1) (grpcEpVal q) Hj.1 $$ [Hsl] as Hsl
    · iframe; ipureintro
      rw [show (sint.Z j).toNat = sint.nat j from rfl, List.getElem?_map, Hq_lookup]; rfl
    irename : (i_ptr ↦ W64 0 : IProp GF) => rp
    icases BigSepL2.bigSepL2_lookup_acc Hq_lookup ha' $$ Has with ⟨Hq, Has⟩
    ihave %Hql := ownSlice_len $$ Hq
    simp only [List.length_cons, List.length_nil] at Hql
    ihave HJ : (∃ (n : w64) (asl1 : GoSlice) (a0 : google_golang_org.grpc.resolver.Address), "rp" ∷ i_ptr ↦ n ∗
        "a" ∷ a_ptr ↦ a0 ∗ "addrs" ∷ addrs_ptr ↦ asl1 ∗
        "Hasl" ∷ asl1 ↦* (addrs.take (sint.nat j) ++ [a].take (sint.nat n)) ∗
        "Hacap" ∷ ownSliceCap GoString asl1 (DFrac.own 1) ∗ "Hq" ∷ q ↦* [grpcAddrVal a] ∗
        "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ sint.Z q.len⌝ : IProp GF) $$ [rp a addrs Hasl Hacap Hq]
    · iexists W64 0, asl0, _
      iframe
      rw [show [a].take (sint.nat (W64 0)) = [] from rfl, List.append_nil]
      iframe
      ipureintro; exact ⟨by word, Hql.2⟩
    wp_for HJ
    wp_if_destruct
    · have Hn' : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z q.len := ⟨Hn.1, by assumption⟩
      have hn0 : sint.nat n = 0 := by word
      simp only [Hn', _root_.and_self, ↓reduceIte]
      wp_apply wp_load_slice_index q (sint.Z n) [grpcAddrVal a] (DFrac.own 1) (grpcAddrVal a) Hn.1 $$ [Hq] as Hq
      · iframe; ipureintro
        rw [show (sint.Z n).toNat = sint.nat n from rfl, hn0]; rfl
      (try wp_auto)
      wp_apply wp_slice_literal (V := GoString)
      isplitr
      · ipureintro; rfl
      iintro %l1 ⟨Hl1, -⟩
      (try wp_auto)
      wp_apply wp_slice_append $$ [$Hasl $Hacap $Hl1] as %asl2 ⟨Hasl, Hacap, -⟩
      (try wp_auto)
      wp_for_post
      iframe
      iexists n + W64 1, asl2, _
      iframe
      rw [hn0, show sint.nat (n + W64 1) = 1 by word]
      simp only [List.take_zero, List.append_nil, List.take_succ_cons]
      iframe
      ipureintro; exact ⟨by word, by word⟩
    · ihave Has := Has $$ Hq
      (try wp_auto)
      wp_for_post
      iframe
      iexists j + W64 1, asl1, _
      iframe
      rw [show sint.nat (j + W64 1) = sint.nat j + 1 by word, List.take_add_one, ha',
        show [a].take (sint.nat n) = [a] from List.take_of_length_le (by simp only [List.length_cons, List.length_nil]; word)]
      iframe
      ipureintro; exact ⟨by word, by word⟩
  · rw [show addrs.take (sint.nat j) = addrs from List.take_of_length_le (by word)]
    imod ownSlice_persist $$ Hasl with #Hasl
    wp_apply sync.Mutex.wp_Lock $$ [$Hmu] as ⟨Hlocked, -⟩
    iunfold nmConn at Hc
    icases Hc with ⟨%reps, Hst, %Hreps⟩
    iunfold nmStates at Hst
    icases Hst with ⟨%ssl, %svs, Hsf, Hssl, Hscap, #Hsvs⟩
    (try wp_auto)
    wp_apply wp_slice_literal (V := GoSlice)
    isplitr
    · ipureintro; rfl
    iintro %l1 ⟨Hl1, -⟩
    (try wp_auto)
    wp_apply wp_slice_append $$ [$Hssl $Hscap $Hl1] as %ssl2 ⟨Hssl, Hscap, -⟩
    (try wp_auto)
    wp_apply sync.Mutex.wp_Unlock $$ [$Hmu $Hlocked]
    · itrivial
    (try wp_auto)
    iapply HΦ
    iunfold nmConn
    iexists reps ++ [⟨c', ups, addrs⟩]
    isplitl
    · iunfold nmStates
      iexists ssl2, svs ++ [asl0]
      iframe Hsf Hssl Hscap
      imodintro
      iapply (BigSepL2.bigSepL2_snoc (Φ := fun _ (v : GoSlice) (r : NmRep) =>
        iprop(v ↦*□ r.addrs ∗ epSince γ target r.c r.ups))).2
      iframe Hsvs Hasl Hsin
    · ipureintro; exact Hreps.snoc hc ha

end proof

end etcd_dist_client
end EtcdGrove
end Perennial
