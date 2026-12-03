/-
The proof of `Spec/go_etcd_io/raft/v3/raftpb/ConfChangeSingle__PbModelUnmarshal.lean`: the message reset to
`ConfChangeSingle{}` (`ccsDecSt_zero`), `PbModelDecode` at the recursion limit 10000; on success the decoded
message as `PbModelDecode` leaves it, on failure a fresh `*pbcodec.Error`.
-/
module

public import Spec.go_etcd_io.raft.v3.raftpb.ConfChangeSingle__PbModelUnmarshal
public import Spec.go_etcd_io.raft.v3.raftpb.ConfChangeSingle__PbModelDecode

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

theorem raftpb.ConfChangeSingle.PbModelUnmarshal.wp_proof
    (wp_Decode : raftpb.ConfChangeSingle.PbModelDecode.spec (GF := GF) (hG := hG)) :
    raftpb.ConfChangeSingle.PbModelUnmarshal.spec (GF := GF) (hG := hG) := by
  intro l v b dq bs
  wp_start as ⟨Hl, Hb⟩
  wp_auto
  ihave Hst := ccsDecSt_zero l $$ Hl
  wp_apply (wp_Decode l ccsEmpty b dq bs (W64 10000)) $$ [$Hst $Hb] as %ok ⟨Hb, %c', Hst, %Hok⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide : ¬ (W64 10000 = W64 0)))] at Hok
  cases hd : ccsDecodeInto ccsEmpty bs with
  | none =>
    rw [hd] at Hok; subst Hok
    wp_auto
    wp_alloc e as He
    wp_auto
    iapply HΦ
    rw [show ccsDecodeC bs = none from hd]
    simp only
    iframe
    ipureintro
    simp [interface.mkOk]
  | some c'' =>
    rw [hd] at Hok
    obtain ⟨rfl, rfl⟩ := Hok
    wp_auto
    iapply HΦ
    rw [show ccsDecodeC bs = some c' from hd]
    simp only
    iframe

end proof

end EtcdGrove
end Perennial
