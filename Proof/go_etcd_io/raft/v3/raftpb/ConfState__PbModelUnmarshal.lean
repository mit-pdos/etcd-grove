/-
The proof of `Spec/go_etcd_io/raft/v3/raftpb/ConfState__PbModelUnmarshal.lean`: the message reset to
`ConfState{}` (`csDecSt_zero`), `PbModelDecode` at the recursion limit 10000; on success the decoded
message as `PbModelDecode` leaves it, on failure a fresh `*pbcodec.Error`.
-/
module

public import Spec.go_etcd_io.raft.v3.raftpb.ConfState__PbModelUnmarshal
public import Spec.go_etcd_io.raft.v3.raftpb.ConfState__PbModelDecode

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.Assumptions]

set_option goose.wp.extras true

theorem raftpb.ConfState.PbModelUnmarshal.wp_proof
    (wp_Decode : raftpb.ConfState.PbModelDecode.spec (GF := GF) (hG := hG)) :
    raftpb.ConfState.PbModelUnmarshal.spec (GF := GF) (hG := hG) := by
  intro l v b dq bs
  wp_start as ⟨Hl, Hb⟩
  wp_auto
  ihave Hst := csDecSt_zero l $$ Hl
  ihave %Hbl := ownSlice_len _ _ _ $$ Hb
  ihave %Hbw := ownSlice_wf _ _ _ $$ Hb
  wp_apply (wp_Decode l csEmpty b dq bs (W64 10000) (by
      simp only [csLen, csEmpty, List.length_nil]
      have := Hbl.1
      rw [show sint.nat b.len = (sint.Z b.len).toNat from rfl] at this
      have : sint.Z b.len < 2 ^ 63 := by word
      omega)) $$ [$Hst $Hb] as %ok ⟨Hb, %c', Hst, %Hok⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide : ¬ (W64 10000 = W64 0)))] at Hok
  cases hd : csDecodeInto csEmpty bs with
  | none =>
    rw [hd] at Hok; subst Hok
    wp_auto
    wp_alloc e as He
    wp_auto
    iapply HΦ
    rw [show csDecodeC bs = none from hd]
    simp only
    iframe
    ipureintro
    simp [interface.mkOk]
  | some c'' =>
    rw [hd] at Hok
    obtain ⟨rfl, rfl⟩ := Hok
    wp_auto
    iapply HΦ
    rw [show csDecodeC bs = some c' from hd]
    simp only
    iframe

end proof

end EtcdGrove
end Perennial
