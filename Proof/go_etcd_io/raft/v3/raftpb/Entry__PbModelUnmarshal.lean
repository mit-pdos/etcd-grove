/-
The proof of `Spec/go_etcd_io/raft/v3/raftpb/Entry__PbModelUnmarshal.lean`: the entry reset to
`Entry{}` (`entDecSt_zero`), `PbModelDecode` at the recursion limit 10000; on success the decoded
entry frozen into the decoded object (`entDecSt_freeze`, its unknown fields `ufWire` by
`entDecodeC_uf`), on failure a fresh `*pbcodec.Error`.
-/
module

public import Spec.go_etcd_io.raft.v3.raftpb.Entry__PbModelUnmarshal
public import Spec.go_etcd_io.raft.v3.raftpb.Entry__PbModelDecode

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

theorem raftpb.Entry.PbModelUnmarshal.wp_proof
    (wp_Decode : raftpb.Entry.PbModelDecode.spec (GF := GF) (hG := hG)) :
    raftpb.Entry.PbModelUnmarshal.spec (GF := GF) (hG := hG) := by
  intro l v b dq bs
  wp_start as ⟨Hl, Hb⟩
  wp_auto
  ihave Hst := entDecSt_zero l $$ Hl
  wp_apply (wp_Decode l entEmpty b dq bs (W64 10000)) $$ [$Hst $Hb] as %ok ⟨Hb, %c', Hst, %Hok⟩
  rw [ite_eq_right_of_eq_false _ _ (eq_false (by decide : ¬ (W64 10000 = W64 0)))] at Hok
  cases hd : entDecodeInto entEmpty bs with
  | none =>
    rw [hd] at Hok; subst Hok
    wp_auto
    wp_alloc e as He
    wp_auto
    iapply HΦ
    rw [show entDecodeC bs = none from hd]
    simp only
    iframe
    ipureintro
    simp [interface.mkOk]
  | some c'' =>
    rw [hd] at Hok
    obtain ⟨rfl, rfl⟩ := Hok
    have huf : ufWire entrySchema c'.uf := entDecodeC_uf hd
    imod (entDecSt_freeze l c' huf ⊤) $$ Hst with Hown
    wp_auto
    iapply HΦ
    rw [show entDecodeC bs = some c' from hd]
    simp only
    iframe

end proof

end EtcdGrove
end Perennial
