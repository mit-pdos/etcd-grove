/-
The proof of `Spec/go_etcd_io/raft/v3/raftpb/HardState__PbModelUnmarshal.lean`: the hard state reset
to `HardState{}` (`hsDecSt_zero`), `PbModelDecode` at the recursion limit 10000; on success the
decoded hard state frozen into the decoded object (`hsDecSt_freeze`, its unknown fields `ufWire` by
`hsDecodeC_uf`), on failure a fresh `*pbcodec.Error`.
-/
module

public import Spec.go_etcd_io.raft.v3.raftpb.HardState__PbModelUnmarshal
public import Spec.go_etcd_io.raft.v3.raftpb.HardState__PbModelDecode

@[expose] public section

set_option linter.iris.style.nameCheck false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProgramLogic Iris.Std Iris.ProofMode go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.raft.v3.raftpb.Assumptions]

set_option goose.wp.extras true

theorem raftpb.HardState.PbModelUnmarshal.wp_proof
    (wp_Decode : raftpb.HardState.PbModelDecode.spec (GF := GF) (hG := hG)) :
    raftpb.HardState.PbModelUnmarshal.spec (GF := GF) (hG := hG) := by
  intro l v b dq bs
  wp_start as ⟨Hl, Hb⟩
  wp_auto
  ihave Hst := hsDecSt_zero l $$ Hl
  wp_apply (wp_Decode l hsEmpty b dq bs (W64 10000)) $$ [$Hst $Hb] as %ok ⟨Hb, %c', Hst, %Hok⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide : ¬ (W64 10000 = W64 0)))] at Hok
  cases hd : hsDecodeInto hsEmpty bs with
  | none =>
    rw [hd] at Hok; subst Hok
    wp_auto
    wp_alloc e as He
    wp_auto
    iapply HΦ
    rw [show hsDecodeC bs = none from hd]
    simp only
    iframe
    ipureintro
    simp [interface.mkOk]
  | some c'' =>
    rw [hd] at Hok
    obtain ⟨rfl, rfl⟩ := Hok
    have huf : ufWire hsSchema c'.uf := hsDecodeC_uf hd
    imod (hsDecSt_freeze l c' huf) $$ Hst with Hown
    wp_auto
    iapply HΦ
    rw [show hsDecodeC bs = some c' from hd]
    simp only
    iframe

end proof

end EtcdGrove
end Perennial
