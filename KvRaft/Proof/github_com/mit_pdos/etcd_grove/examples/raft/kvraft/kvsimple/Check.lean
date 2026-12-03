/- Lean-first (no Rocq counterpart).
`Check`'s proof (kvsimple.go; its spec's file). Not yet proved.
-/
module

public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.Check
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.WellFormed
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.reconfigure
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.randomConfiguration
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.put
public import KvRaft.Spec.github_com.mit_pdos.etcd_grove.examples.raft.kvraft.kvsimple.get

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

theorem Check.wp_proof (wp_WellFormed : WellFormed.spec (GF := GF) (hG := hG)) (wp_reconfigure : reconfigure.spec (GF := GF) (hG := hG)) (wp_randomConfiguration : randomConfiguration.spec (GF := GF) (hG := hG)) (wp_put : put.spec (GF := GF) (hG := hG)) (wp_get : get.spec (GF := GF) (hG := hG)) :
    Check.spec (GF := GF) (hG := hG) := by
  intro γ cf d ls Hcf
  wp_start as ⟨#Hsl, #Hg, Hwf⟩
  try wp_auto
  wp_apply wp_WellFormed d DFrac.discard ls $$ [$Hsl] as -
  cases hwf : wellFormed ls d.Voters' d.Dir'
  · try wp_auto
    iapply HΦ
    itrivial
  have Hls : 0 < ls.length ∧ ls.length < 2 ^ 32 := by
    unfold wellFormed validAddrs at hwf
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hwf
    obtain ⟨⟨-, -, h32, h1, hv⟩, -⟩ := hwf
    omega
  ihave Hwf := Hwf $$ []
  · ipureintro; rfl
  icases Hwf with ⟨#Hinv, Hx, Hopn, #Hap⟩
  ihave #Hc : isClient (kvFacts γ cf) d.Replicas' ls $$ []
  · iunfold isClient
    iframe Hsl Hap Hg
    ipureintro; exact Hls
  ipersist d
  try wp_auto
  wp_apply wp_fork $$ []
  · try wp_auto
    wp_for
    try wp_auto
    wp_apply wp_randomConfiguration d ls Hls.1 $$ [$Hpkg $Hsl] as %c Hcfg
    try wp_auto
    wp_apply wp_fork $$ [Hcfg]
    · try wp_auto
      wp_apply wp_reconfigure (kvFacts γ cf) d.Replicas' ls c Hcf $$ [$Hpkg $Hc $Hcfg]
      itrivial
    try wp_auto
    wp_for_post
    itrivial
  try wp_auto
  wp_apply wp_put γ cf d ls go!"x" go!"1" raft_kvreconf.kvEmpty (by decide) (by decide)
    $$ [$Hpkg $Hc $Hinv $Hopn $Hx] as ⟨Hopn, Hx⟩
  try wp_auto
  wp_apply wp_get γ cf d ls go!"x" _ (by decide) $$ [$Hpkg $Hc $Hinv $Hopn $Hx] as %r ⟨%Hr, Hopn, Hx⟩
  have Hr1 : r = go!"1" := by
    rw [Hr]; decide
  subst Hr1
  try wp_auto
  iapply HΦ
  itrivial

end proof

end raft_kvsimple
end EtcdGrove
end Perennial
