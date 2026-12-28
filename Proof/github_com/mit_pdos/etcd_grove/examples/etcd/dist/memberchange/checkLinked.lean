/- The membership writer checks IDs independently of reply order. The Go loop's
   found flag says precisely that it has passed the unique matching index. -/
module

public import GeneratedProof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.memberchange
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbMember
public import Proof.google_golang_org.grpc.mem.SliceLoop

@[expose] public section
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist

open Iris Iris.BI Iris.ProofMode EtcdPb
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS .hasLC GF] [go.Semantics]
variable [memberchange.Assumptions]

attribute [-instance] pure_wp_slice_for_range

def memberMatches (ms : List MemberC) (id : w64) (peer : GoString) (learner : Bool) : Prop :=
  ∃ j, j < ms.length ∧ ∀ i m, ms[i]? = some m →
    (m.id = id ↔ i = j) ∧ (i = j → m.isLearner = learner ∧ m.peerURLs = [peer])

set_option maxHeartbeats 1600000 in
theorem check.wp_proof (sl : GoSlice) (ps : List Loc) (ms : List MemberC)
    (id : w64) (peer : GoString) (learner : Bool) (h : memberMatches ms id peer learner) :
    {{ sl ↦*□ ps ∗ [∗list] p;m ∈ ps;ms, memberRoC (GF := GF) p m }}
      (App (App (App (App (Val (@! memberchange.check)) (Val #sl))
        (Val #id)) (Val #peer)) (Val #learner))
    {{ RET #(); True }} := by
  obtain ⟨j, hj, h⟩ := h
  iintro %Φ ⟨#Hs, #Hms⟩ HΦ
  ihave %hlen := BigSepL2.bigSepL2_length $$ Hms
  wp_func_call
  wp_auto
  wp_apply (grpc.mem.wp_slice_range_ro (V := Loc) _ sl ps DFrac.discard _
    (fun i => iprop(∃ a : Loc, m_ptr ↦ a ∗ id_ptr ↦ id ∗ peer_ptr ↦ peer ∗
      learner_ptr ↦ learner ∗ found_ptr ↦ decide (j < i)))) $$ Hs [m id peer learner found]
  · simp only [Nat.not_lt_zero, decide_false]
    iexists _; iframe
  · imodintro
    iintro %i %p %hp ⟨%a, m, id, peer, learner, found⟩ Hps
    have hi := (List.getElem?_eq_some_iff.mp hp).1
    obtain ⟨k, hk⟩ : ∃ k, ms[i]? = some k := ⟨_, List.getElem?_eq_getElem (by omega)⟩
    ihave #Hk := BigSepL2.bigSepL2_lookup (Φ := fun _ p k => memberRoC (GF := GF) p k) hp hk $$ Hms
    iunfold memberRoC at Hk
    icases Hk with ⟨%hne, #Hc, -⟩
    iunfold memberCells at Hc
    icases Hc with ⟨%s, %t, #Hf, #Hurls, -⟩
    iunfold memberFields at Hf
    icases Hf with ⟨#Hid, -, #Hu, -, #Hl⟩
    wp_auto
    rw [decide_eq_false hne]
    wp_auto
    obtain ⟨he, hm⟩ := h i k hk
    by_cases hij : i = j
    · obtain ⟨hl, hu⟩ := hm hij
      rw [he.mpr hij, hl, hu, hij]
      wp_auto
      rw [decide_eq_false (Nat.lt_irrefl j), decide_eq_true (Nat.lt_succ_self j)]
      ihave %hs := ownSlice_len $$ Hurls
      have hs1 : s.len = W64 1 := by simp at hs; word
      wp_auto
      rw [hs1]
      wp_auto
      rw [ite_eq_left (show 0 ≤ sint.Z (W64 0) ∧ sint.Z (W64 0) < sint.Z s.len by word)]
      wp_apply wp_load_slice_index s (sint.Z (W64 0)) [peer] DFrac.discard peer (by word) $$ [] as -
      · iframe #; ipureintro; rfl
      isplitl []
      · itrivial
      isplitl [m id peer learner found]
      · iexists _; iframe
      iexact Hps
    · rw [decide_eq_false (mt he.mp hij)]
      wp_auto
      rw [show decide (j < i + 1) = decide (j < i) by simp; omega]
      isplitl []
      · itrivial
      isplitl [m id peer learner found]
      · iexists _; iframe
      iexact Hps
  · iintro ⟨%a, -, -, -, -, found⟩ -
    rw [decide_eq_true (show j < ps.length by omega)]
    wp_auto
    wp_end

end Perennial.EtcdGrove.etcd_dist
end
