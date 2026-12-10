/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/bootClusterRows.lean` (#85 A9, 2026-12-10, coordinator-E #85
7588466241, 7590459570): the new cluster's `Members()`, under its lock at the URLs of its boot members
(`isRaftClusterU c (memUrls memMap)`, whose lock invariant keeps the members exactly those: `memExactStatic`, I5),
answers them sorted by id (`bootGo.ps`) with their peer URLs (`bootGo.dir`), over `RaftCluster.Members.spec`
(`spec_staticU`: `membersExactOk`). Lean-first.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.bootClusterRows
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__Members
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Build

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- A clone of a member, owned at its value, as `srvMembersDir` lists it: its peer URLs the directory's. -/
theorem memberDirIs_of_ownV (dir : w64 → List GoString) (m : Loc) (mm : apply.MemberM)
    (hd : mm.peerURLs = dir mm.id) :
    membership.memberOwnV (GF := GF) m mm ⊢ memberDirIs dir m mm.id := by
  unfold membership.memberOwnV memberDirIs
  iintro ⟨%Hnn, %pu, %cu, Hid, Hpu, Hil, Hnm, Hcu, Hpus, Hcus⟩
  isplitr
  · ipureintro; exact Hnn
  iexists pu, cu, mm.isLearner, mm.name, mm.peerURLs, mm.clientURLs
  iframe
  ipureintro; exact hd

/-- **`Members()` of a static cluster whose members are `mem`**, at its sorted ids `ps` and the directory `dir`
(the lock at `mem`'s URLs). -/
theorem srvMembersDir_of_exact (hM : membership.RaftCluster.Members.spec (GF := GF) (hG := hG))
    (c : Loc) (mem : GMap w64 apply.MemberM) (ps : List w64) (dir : w64 → List GoString)
    (hsort : membership.idsSorted mem ps)
    (hdir : ∀ f ∈ ps, (mem !! f).map apply.MemberM.peerURLs = some (dir f)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
      membership.isRaftClusterU c (membership.memUrls mem) ⊢ srvMembersDir c ps dir := by
  iintro ⟨#Hpkg, #Hrc⟩
  iunfold srvMembersDir
  imodintro
  iintro %Φ HΦ
  iapply (membership.RaftCluster.Members.spec_staticU hM c (membership.memUrls mem)) $$ []
  · iframe Hpkg Hrc
  iintro %sl
  inext
  iintro ⟨%l, Hsl, Hl, %Hex⟩
  obtain ⟨-, hnd, hlt, hurl, hall⟩ := Hex
  have hurlk : ∀ k, k ∈ l.map (·.2.id) ↔ (membership.memUrls mem k).isSome := by
    intro k
    constructor
    · intro hk
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hk
      rw [hurl p hp]; rfl
    · exact hall k
  -- the ids are `ps`
  have hids : l.map (·.2.id) = ps := by
    apply bootGo.eq_of_pairwise_lt
    · exact hlt.imp (fun h => by simp only [uint.Z]; omega)
    · obtain ⟨-, -, hps⟩ := hsort
      exact hps.imp (fun h => by simp only [uint.Z]; omega)
    · intro k
      rw [hurlk k, hsort.2.1 k]
      unfold membership.memUrls
      cases mem !! k <;> rfl
  have hin : ∀ p ∈ l, p.2.id ∈ ps := fun p hp => hids ▸ List.mem_map_of_mem hp
  have hpd : ∀ p ∈ l, p.2.peerURLs = dir p.2.id := by
    intro p hp
    have h1 := hurl p hp
    have h2 := hdir p.2.id (hin p hp)
    unfold membership.memUrls at h1
    rw [h1] at h2
    exact Option.some.inj h2
  have hsnd : (l.map (fun p => (p.1, p.2.id))).map Prod.snd = ps := by
    rw [List.map_map]; exact hids
  have hfst : (l.map (fun p => (p.1, p.2.id))).map Prod.fst = l.map Prod.fst := by
    rw [List.map_map]; rfl
  ihave Hl' : iprop([∗list] p ∈ l.map (fun p => (p.1, p.2.id)), memberDirIs (GF := GF) dir p.1 p.2) $$ [Hl]
  · rw [BigSepL.bigSepL_map]
    iapply (BigSepL.bigSepL_mono (fun {k x} hx => memberDirIs_of_ownV dir x.1 x.2
      (hpd x (List.mem_of_getElem? hx)))) $$ Hl
  ihave Hsl' : iprop(sl ↦* (l.map (fun p => (p.1, p.2.id))).map Prod.fst) $$ [Hsl]
  · rw [hfst]; iexact Hsl
  iapply HΦ $$ %sl %(l.map (fun (p : Loc × apply.MemberM) => (p.1, p.2.id))) %hsnd Hsl' Hl'

theorem bootClusterRows.wp_proof (hM : membership.RaftCluster.Members.spec (GF := GF) (hG := hG)) :
    bootClusterRows.spec (GF := GF) (hG := hG) := by
  intro cfg U c Hok
  have hnd := Hok.2.1
  have hsort : membership.idsSorted (bootGo.memMap U cfg.InitialClusterToken')
      (bootGo.ps U cfg.InitialClusterToken') := by
    refine ⟨hnd, fun k => (bootGo.memMap_isSome U _ k).symm, ?_⟩
    exact (bootGo.ps_lt U _ hnd).imp (fun h => by simp only [uint.Z] at h; omega)
  have hdir : ∀ f ∈ bootGo.ps U cfg.InitialClusterToken',
      (bootGo.memMap U cfg.InitialClusterToken' !! f).map apply.MemberM.peerURLs =
        some (bootGo.dir U cfg.InitialClusterToken' f) := by
    intro f hf
    obtain ⟨mm, hmm⟩ := Option.isSome_iff_exists.1 ((bootGo.memMap_isSome U _ f).2 hf)
    have := bootGo.memUrls_memMap_dir U _ hnd f mm.peerURLs (by simp [membership.memUrls, hmm])
    rw [hmm, ← this]; rfl
  exact srvMembersDir_of_exact hM c _ _ _ hsort hdir

end proof

end EtcdGrove
end Perennial
