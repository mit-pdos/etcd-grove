/- Proof of `Spec/github_com/mit_pdos/etcd_grove/examples/etcd/dist/client/healthRound.lean`. Lean-first. -/
module

public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.healthRound
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.pickInt
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.healthPath
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.freshCheck
public import Spec.github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.localCheck

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxHeartbeats 1600000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist_client

open Iris Iris.BI Iris.ProofMode Net client go_etcd_io.etcd.server.v3.etcdserver
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open etcd_dist

section
variable [GooseExts] [GooseSemantics] [GooseInterp] [HasExt idIssueExt] [HasExt netExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.client.Assumptions]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [srv_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
variable [client_sem : go_etcd_io.etcd.client.v3.Assumptions]

theorem healthRound.wp_proof
    (wp_pick : pickInt.spec (GF := GF) (hG := hG))
    (wp_healthPath : healthPath.spec (GF := GF) (hG := hG))
    (wp_freshCheck : freshCheck.spec (GF := GF) (hG := hG))
    (wp_localCheck : localCheck.spec (GF := GF) (hG := hG)) :
    healthRound.spec (GF := GF) (hG := hG) := by
  intro clis heps stops haddrs sts tr cnt γk
  wp_start as ⟨Hlt, #Hupd, #Hms, #Hhs', #Hsts, #Hloc, #Htr, #Hcnt⟩
  ihave %Hhlen' := ownSlice_len _ _ _ $$ Hhs'
  ihave %Hslen := ownSlice_len _ _ _ $$ Hsts
  ihave %Hleq := BigSepL2.bigSepL2_length $$ Hloc
  iunfold maintMembers at Hms
  icases Hms with ⟨%cs, %hs, #Hcs, #Hhs, %Hne, #Hmem⟩
  ihave %Hlen := ownSlice_len _ _ _ $$ Hcs
  ihave %Hhlen := ownSlice_len _ _ _ $$ Hhs
  ihave %Heq := BigSepL2.bigSepL2_length (Φ := fun _ c h => healthMember γk c h) (l1 := cs) (l2 := hs) $$ Hmem
  have hpos : 0 < cs.length := List.length_pos_iff.2 Hne
  have hcpos : 0 < sint.Z clis.len := by word
  (try wp_auto)
  wp_apply wp_pick clis.len as %i %Hi
  (try wp_auto)
  wp_apply wp_pick (W64 8) as %k %Hk
  have hi0 := Hi.1
  have hi1 := Hi.2.1 hcpos
  have hih : sint.Z i < sint.Z heps.len := by word
  obtain ⟨c, hc⟩ : ∃ c, cs[(sint.Z i).toNat]? = some c :=
    ⟨_, List.getElem?_eq_getElem (show (sint.Z i).toNat < cs.length by word)⟩
  obtain ⟨h, hh⟩ : ∃ h, hs[(sint.Z i).toNat]? = some h :=
    ⟨_, List.getElem?_eq_getElem (show (sint.Z i).toNat < hs.length by word)⟩
  ihave #Hm := BigSepL2.bigSepL2_lookup hc hh $$ Hmem
  (try wp_auto)
  wp_if_destruct
  · (try wp_auto)
    wp_apply wp_pick clis.len as %j %Hj
    have hj0 := Hj.1
    have hj1 := Hj.2.1 hcpos
    obtain ⟨r, hr⟩ : ∃ r, cs[(sint.Z j).toNat]? = some r :=
      ⟨_, List.getElem?_eq_getElem (show (sint.Z j).toNat < cs.length by word)⟩
    obtain ⟨hr', hhr⟩ : ∃ h, hs[(sint.Z j).toNat]? = some h :=
      ⟨_, List.getElem?_eq_getElem (show (sint.Z j).toNat < hs.length by word)⟩
    ihave #Hmr := BigSepL2.bigSepL2_lookup hr hhr $$ Hmem
    iunfold healthMember at Hmr
    icases Hmr with ⟨%gr, #Hrc, -⟩
    (try simp only [hj0, hj1, _root_.and_self, ↓reduceIte])
    (try wp_auto)
    wp_apply wp_load_slice_index clis (sint.Z j) cs DFrac.discard r hj0 $$ [] as -
    · iframe #; ipureintro; exact hr
    (try wp_auto)
    (try simp only [hi0, hi1, _root_.and_self, ↓reduceIte])
    (try wp_auto)
    wp_apply wp_load_slice_index clis (sint.Z i) cs DFrac.discard c hi0 $$ [] as -
    · iframe #; ipureintro; exact hc
    (try wp_auto)
    (try simp only [hi0, hih, _root_.and_self, ↓reduceIte])
    (try wp_auto)
    wp_apply wp_load_slice_index heps (sint.Z i) hs DFrac.discard h hi0 $$ [] as -
    · iframe #; ipureintro; exact hh
    (try wp_auto)
    wp_apply (wp_healthPath k Hk.1) as %p %Hp
    rw [if_pos (by word)] at Hp
    (try wp_auto)
    wp_apply (wp_freshCheck r c h p tr cnt γk (kvFloorSeen gr) Hp) $$ [$Hlt] as Hlt
    · iframe #
    (try wp_auto)
    iapply HΦ; iframe Hlt
  · (try wp_auto)
    obtain ⟨h', hh'⟩ : ∃ h, haddrs[(sint.Z i).toNat]? = some h :=
      ⟨_, List.getElem?_eq_getElem (show (sint.Z i).toNat < haddrs.length by word)⟩
    obtain ⟨st, hst⟩ : ∃ st, sts[(sint.Z i).toNat]? = some st :=
      ⟨_, List.getElem?_eq_getElem (show (sint.Z i).toNat < sts.length by word)⟩
    have his : sint.Z i < sint.Z stops.len := by word
    ihave #Hl := BigSepL2.bigSepL2_lookup hh' hst $$ Hloc
    (try simp only [hi0, hih, _root_.and_self, ↓reduceIte])
    (try wp_auto)
    wp_apply wp_load_slice_index heps (sint.Z i) haddrs DFrac.discard h' hi0 $$ [] as -
    · iframe #; ipureintro; exact hh'
    (try wp_auto)
    wp_apply (wp_healthPath k Hk.1) as %p %Hp
    rw [if_neg (by word)] at Hp
    (try wp_auto)
    (try simp only [hi0, his, _root_.and_self, ↓reduceIte])
    (try wp_auto)
    wp_apply wp_load_slice_index stops (sint.Z i) sts DFrac.discard st hi0 $$ [] as -
    · iframe #; ipureintro; exact hst
    (try wp_auto)
    have hp : p ∈ etcdhttp.healthSerPaths ++ etcdhttp.healthSurePaths := by
      split at Hp
      · exact List.mem_append_left _ Hp
      · exact List.mem_append_right _ Hp
    cases st
    · (try simp only [Bool.false_eq_true, ↓reduceIte])
      (try wp_auto)
      wp_apply (wp_localCheck h' p false false tr cnt hp (fun _ => Or.inl rfl)) $$ []
      · iframe #
      (try wp_auto)
      iapply HΦ; iframe Hlt
    · (try simp only [↓reduceIte])
      (try wp_auto)
      wp_apply (wp_localCheck h' p _ true tr cnt hp (fun h6 => Or.inr (by
        rw [if_neg (by simp only [decide_eq_false_iff_not] at h6; word)] at Hp; exact Hp))) $$ []
      · iframe #
      (try wp_auto)
      iapply HΦ; iframe Hlt

end

end etcd_dist_client
end EtcdGrove
end Perennial
