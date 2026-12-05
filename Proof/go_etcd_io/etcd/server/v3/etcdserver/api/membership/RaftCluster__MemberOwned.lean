/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/membership/RaftCluster__MemberOwned.lean` (#85 imb leg,
2026-12-04): `RaftCluster.Member.wp_proof`'s, with the owned mutex (`OwnedMutex.lean`) in place of the lock
invariant. Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__MemberOwned
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Member__Clone
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.OwnedMutex

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {hlc : HasLC} {GF : BundledGFunctors} [hG : HeapGS hlc GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

theorem membership.RaftCluster.Member.wp_proofOwned
    (hClone : membership.Member.Clone.spec (GF := GF) (hG := hG)) :
    membership.RaftCluster.Member.specOwned (GF := GF) (hG := hG) := by
  intro c q ms mem id
  wp_start as ⟨Hmu, Hmem⟩
  iunfold membership.memAt at Hmem
  icases Hmem with ⟨%mp, Hfl, Hmap, %Hdom, Hmems⟩
  wp_auto
  wp_apply wp_with_defer as %defer defer
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  wp_method_call
  wp_call
  wp_apply sync.Mutex.wp_Lock_owned $$ [$Hmu] as Hmu
  (try wp_auto)
  wp_apply wp_map_lookup1 _ _ mp ms id (DFrac.own q) $$ [$Hmap] as Hmap
  (try wp_auto)
  cases Hlk : ms !! id with
  | none =>
    simp only [Option.getD_none]
    -- `nil.Clone()`: `nil`
    rw [MethodUnfold.method_unfold
      (t := go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.api.membership.Member.ty)
      (m := go!"Clone")]
    wp_auto
    wp_method_call
    wp_call
    wp_apply sync.Mutex.wp_Unlock_owned $$ [$Hmu] as Hmu
    (try wp_auto)
    iapply HΦ
    iframe Hmu
    isplitl [Hfl Hmap Hmems]
    · iunfold membership.memAt
      iexists mp
      iframe
      ipureintro; exact Hdom
    ileft; ipureintro
    refine ⟨rfl, ?_⟩
    have h := Hdom.1 id
    rw [Hlk] at h
    cases hm : mem !! id with
    | none => rfl
    | some _ => rw [hm] at h; cases h
  | some vv =>
    simp only [Option.getD_some]
    obtain ⟨mm, hmm⟩ : ∃ mm, mem !! id = some mm := by
      have hs : (mem !! id).isSome := by rw [← Hdom.1 id, Hlk]; rfl
      exact Option.isSome_iff_exists.1 hs
    icases (BigSepM.bigSepM_lookup_acc (PROP := IProp GF)
      (Φ := fun (k : w64) (m : Loc) => membership.memberAt (GF := GF) m q
        ((mem !! k).getD default)) Hlk).1 $$ Hmems
      with ⟨Hown, Hmclose⟩
    wp_apply hClone vv _ _ $$ [Hown] as %mc ⟨Hown, Hmc, -⟩
    · iframe #; iframe Hown
    ihave Hmems := Hmclose $$ [Hown]
    · iexact Hown
    (try wp_auto)
    wp_method_call
    wp_call
    wp_apply sync.Mutex.wp_Unlock_owned $$ [$Hmu] as Hmu
    (try wp_auto)
    iapply HΦ
    iframe Hmu
    isplitl [Hfl Hmap Hmems]
    · iunfold membership.memAt
      iexists mp
      iframe
      ipureintro; exact Hdom
    iright
    iexists ((mem !! id).getD default)
    isplitr
    · ipureintro; rw [hmm]; rfl
    iexact Hmc

end proof

end EtcdGrove
end Perennial
