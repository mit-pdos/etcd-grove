/- Lean-first (no Rocq counterpart).
`WellFormed`'s proof (kvsimple.go; its spec's file): `ValidAddrs`, then the directory's length.
-/
module

public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.WellFormed
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.ValidAddrs

@[expose] public section

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace raft_kvsimple

open Iris Iris.BI Iris.ProofMode Net kvraft go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [NetProtoGS]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.Assumptions]
variable [go.IntoValInj GoString]
variable [kvraft_sem : github_com.mit_pdos.etcd_grove.examples.raft.kvraft.Assumptions]
variable [raft_sem : go_etcd_io.raft.v3.Assumptions] [KdStor GF]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt]

attribute [local instance] kdStorageModel

private theorem wand_bool_congr (P : IProp GF) (Φ : val → IProp GF) (b1 b2 : Bool) (h : b1 = b2) :
    (P -∗ Φ #b1) ⊢ P -∗ Φ #b2 := by
  rw [h]

theorem WellFormed.wp_proof (wp_ValidAddrs : kvraft.ValidAddrs.spec (GF := GF) (hG := hG)) :
    WellFormed.spec (GF := GF) (hG := hG) := by
  intro d dq ls
  wp_start as Hsl
  try wp_auto
  wp_apply wp_ValidAddrs _ _ _ _ $$ [$Hsl] as Hsl
  try wp_auto
  cases hv : validAddrs ls (uint.nat d.Voters')
  all_goals try wp_auto
  all_goals try (wp_apply github_com.mit_pdos.perennial.goose.model.strings.wp_string_len as %Hd63)
  all_goals try wp_auto
  all_goals
    irevert HΦ
    unfold wellFormed
    rw [hv]
    iintro HΦ
    iapply (wand_bool_congr (d.Replicas' ↦*{dq} ls) Φ _ _
      (by first
        | (simp only [Bool.false_and]; done)
        | (simp only [Bool.true_and]; apply decide_eq_decide.mpr; constructor <;> intro h <;> word))) $$ HΦ
    iframe

end proof

end raft_kvsimple
end EtcdGrove
end Perennial
