/- Lean-first (no Rocq counterpart).
**The members `Members()` answers, with the directory's URLs** (2026-12-11, `notes/specs-only/ledger.md`,
"`bootClusterRows.spec` … the persistent `Members()` contract"): `membersDirOk mem ps dir`, the pure fact of the
members `mem` a `clusterMem` holder keeps (their ids, in ascending order, are `ps`; each member's peer URLs the
directory's), in place of the persistent `srvMembersDir` (until 2026-12-11), which a holder of
`clusterMem` could falsify by changing the members under the lock (`membership.rcLockInv` bounds them from above
only). `members_wp_dir`: `Members()` (`Members.specMem`) of a holder of `clusterMem c mem` with
`membersDirOk mem ps dir` answers the members `ps`, each `memberDirIs dir` (what the server's `AddPeer` loops read).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__MembersMem

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section pure
variable [GooseExts]

/-- **The members `mem` are the directory's peers `ps`, with its URLs** (pure; the developer invariant I-M: the
members a static cluster keeps are its boot members, each with its boot peer URLs). The ids `ps` in ascending
order, unsigned, exactly `mem`'s keys (Go's `Members()`, `server/etcdserver/api/membership/cluster.go`: a clone of
each member of `c.members`, `sort.Sort(MembersByID(ms))`, `MembersByID.Less` comparing `ID`s); every member
stored under its own id, its peer URLs `dir`'s. (2026-12-11, ledger "`membership.peerURLsOk` …": until then also
that those URLs parse, the opaque `membership.peerURLsOk`, false for a host without a port and used by no proof.) -/
def membersDirOk (mem : GMap w64 apply.MemberM) (ps : List w64) (dir : w64 → List GoString) : Prop :=
  ps.Pairwise (fun a b => uint.Z a < uint.Z b) ∧ (∀ k, k ∈ ps ↔ (mem !! k).isSome) ∧
    ∀ k mm, mem !! k = some mm → mm.id = k ∧ mm.peerURLs = dir k

/-- Two strictly ascending lists of the same elements are equal. -/
theorem w64_sorted_eq : ∀ (l1 l2 : List w64), l1.Pairwise (fun a b => uint.Z a < uint.Z b) →
    l2.Pairwise (fun a b => uint.Z a < uint.Z b) → (∀ x, x ∈ l1 ↔ x ∈ l2) → l1 = l2
  | [], [], _, _, _ => rfl
  | [], b :: _, _, _, h => absurd ((h b).2 (List.mem_cons_self ..)) (by simp)
  | a :: _, [], _, _, h => absurd ((h a).1 (List.mem_cons_self ..)) (by simp)
  | a :: t, b :: u, h1, h2, h => by
    rw [List.pairwise_cons] at h1 h2
    have hab : a = b := by
      rcases List.mem_cons.1 ((h a).1 (List.mem_cons_self ..)) with e | ha
      · exact e
      rcases List.mem_cons.1 ((h b).2 (List.mem_cons_self ..)) with e | hb
      · exact e.symm
      have := h1.1 b hb
      have := h2.1 a ha
      omega
    subst hab
    rw [w64_sorted_eq t u h1.2 h2.2 (fun x => ⟨fun hx => ?_, fun hx => ?_⟩)]
    · rcases List.mem_cons.1 ((h x).1 (List.mem_cons_of_mem _ hx)) with e | e
      · subst e; have := h1.1 _ hx; omega
      · exact e
    · rcases List.mem_cons.1 ((h x).2 (List.mem_cons_of_mem _ hx)) with e | e
      · subst e; have := h2.1 _ hx; omega
      · exact e

/-- **The values `Members()` answers, of members the directory's**: their ids are `ps`, and each value's peer
URLs `dir`'s. -/
theorem membersDirOk_vals (mem : GMap w64 apply.MemberM) (ps : List w64) (dir : w64 → List GoString)
    (vs : List apply.MemberM) (h : membersDirOk mem ps dir) (hv : membership.memVals mem vs)
    (hs : vs.Pairwise (fun a b => uint.Z a.id ≤ uint.Z b.id)) :
    vs.map (·.id) = ps ∧
      ∀ v ∈ vs, v.peerURLs = dir v.id := by
  obtain ⟨hps, hkeys, hval⟩ := h
  obtain ⟨keys, hnd, hk, hperm⟩ := hv
  -- each key's value has that id, and the directory's URLs
  have hkv : ∀ k ∈ keys, ((mem !! k).getD default).id = k ∧
      ((mem !! k).getD default).peerURLs = dir k := by
    intro k hk'
    obtain ⟨mm, hmm⟩ := Option.isSome_iff_exists.1 ((hk k).1 hk')
    rw [hmm]
    exact hval k mm hmm
  have hids : (keys.map (fun k => (mem !! k).getD default)).map (·.id) = keys := by
    rw [List.map_map]
    conv => rhs; rw [← List.map_id keys]
    exact List.map_congr_left (fun k hk' => (hkv k hk').1)
  have hpi : (vs.map (·.id)).Perm keys := by
    rw [← hids]; exact hperm.map _
  have hndv : (vs.map (·.id)).Nodup := hpi.nodup_iff.2 hnd
  refine ⟨w64_sorted_eq _ _ ?_ hps (fun x => ?_), fun v hv' => ?_⟩
  · rw [List.pairwise_map]
    have hs' := (List.pairwise_map.1 hndv)
    refine (hs.and hs').imp (fun {a b} hab => ?_)
    obtain ⟨h1, h2⟩ := hab
    have : uint.Z a.id ≠ uint.Z b.id := fun e => h2 (BitVec.eq_of_toNat_eq (by unfold uint.Z at e; omega))
    omega
  · rw [hpi.mem_iff, hk, hkeys]
  · obtain ⟨k, hk', e⟩ := List.mem_map.1 (hperm.mem_iff.1 hv')
    subst e
    rw [(hkv k hk').1]
    exact (hkv k hk').2

/-- (2026-12-12, restartwalk) **Distinct ids, in ascending order**: any list of distinct ids has an ascending
arrangement (`mergeSort`). -/
theorem w64_sorted_of_nodup (l : List w64) (hnd : l.Nodup) :
    ∃ ps : List w64, ps.Pairwise (fun a b => uint.Z a < uint.Z b) ∧ ∀ x, x ∈ ps ↔ x ∈ l := by
  let le := fun a b : w64 => decide (a.toNat ≤ b.toNat)
  refine ⟨l.mergeSort le, ?_, fun x => List.mem_mergeSort⟩
  have hs := List.pairwise_mergeSort (le := le)
    (fun a b c hab hbc => by simp only [le, decide_eq_true_eq] at hab hbc ⊢; omega)
    (fun a b => by
      by_cases hab : a.toNat ≤ b.toNat
      · simp [le, hab]
      · have : b.toNat ≤ a.toNat := by omega
        simp [le, this]) l
  have hnd' : (l.mergeSort le).Nodup := (List.mergeSort_perm l le).nodup_iff.2 hnd
  refine hs.imp₂ (fun a b hab hne => ?_) hnd'
  have hne' : a.toNat ≠ b.toNat := fun e => hne (BitVec.eq_of_toNat_eq e)
  simp only [le, decide_eq_true_eq] at hab
  simp only [uint.Z]
  omega

/-- (2026-12-12, restartwalk) **Some ids list the members `mem`**, each stored under its id at the directory's URLs:
`membersDirOk` of the ascending list of `mem`'s keys. -/
theorem membersDirOk_exists (mem : GMap w64 apply.MemberM) (dir : w64 → List GoString)
    (h : ∀ k mm, mem !! k = some mm → mm.id = k ∧ mm.peerURLs = dir k) :
    ∃ ps, membersDirOk mem ps dir := by
  obtain ⟨ps, hs, hm⟩ := w64_sorted_of_nodup mem.domList (GMap.nodup_dom_list mem)
  exact ⟨ps, hs, fun k => by rw [hm, GMap.mem_dom_list], h⟩

/-- (2026-12-12, restartwalk; ledger `4d3ef33b1ec`) **A fresh member inserted**: `membersDirOk` of the members with
`k` added at the directory's URLs, the ids `ps` and `k`. -/
theorem membersDirOk_insert_fresh (mem : GMap w64 apply.MemberM) (ps : List w64) (dir : w64 → List GoString)
    (h : membersDirOk mem ps dir) (k : w64) (mm : apply.MemberM) (hid : mm.id = k) (hd : mm.peerURLs = dir k) :
    ∃ ps', membersDirOk (mem.insert k mm) ps' dir ∧ ∀ f, f ∈ ps' ↔ f = k ∨ f ∈ ps := by
  obtain ⟨ps', hmd⟩ := membersDirOk_exists (mem.insert k mm) dir (fun f mm' hf => by
    by_cases hkf : k = f
    · subst hkf; rw [GMap.lookup_insert] at hf; cases hf; exact ⟨hid, hd⟩
    · rw [GMap.lookup_insert_ne _ _ hkf] at hf; exact h.2.2 f mm' hf)
  refine ⟨ps', hmd, fun f => ?_⟩
  rw [hmd.2.1, h.2.1]
  by_cases hkf : k = f
  · subst hkf; simp [GMap.lookup_insert]
  · rw [GMap.lookup_insert_ne _ _ hkf]
    constructor
    · exact Or.inr
    · rintro (e | e)
      · exact absurd e.symm hkf
      · exact e

/-- The directory's members are as many as its peers (their ids are distinct, being ascending). -/
theorem membersDirOk_size {mem : GMap w64 apply.MemberM} {ps : List w64} {dir : w64 → List GoString}
    (h : membersDirOk mem ps dir) : GMap.size mem ≤ ps.length := by
  have hnd := GMap.toList_keys_nodup mem
  have hle := List.Nodup.length_le_of_subset hnd (l₂ := ps) (fun k hk => by
    obtain ⟨⟨k', v⟩, hkv, rfl⟩ := List.mem_map.1 hk
    exact (h.2.1 k').2 (by rw [(GMap.mem_toList _ _ _).1 hkv]; rfl))
  rw [List.length_map] at hle
  exact hle

end pure

section defs
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]

/-- **A member returned by `Members()`, its URLs the directory's** (D21 M2, 2026-10-19): owned
(`membership.memberIs`'s fields), with id `id`, its peer URLs `dir id`. (2026-12-11: moved here from
`InvApRes.lean`.) -/
def memberDirIs (dir : w64 → List GoString) (m : Loc) (id : w64) : IProp GF :=
  iprop(⌜m ≠ null⌝ ∗ ∃ (pu cu : GoSlice) (il : Bool) (nm : GoString) (pus cus : List GoString),
    membership.mIDAddr m ↦ id ∗ membership.mPeerURLsAddr m ↦ pu ∗
    membership.mIsLearnerAddr m ↦ il ∗ membership.mNameAddr m ↦ nm ∗
    membership.mClientURLsAddr m ↦ cu ∗ pu ↦* pus ∗ cu ↦* cus ∗
    ⌜pus = dir id⌝)

/-- An owned member record whose peer URLs are the directory's. -/
theorem memberOwnV_dir (dir : w64 → List GoString) (m : Loc) (mm : apply.MemberM)
    (h : mm.peerURLs = dir mm.id) :
    membership.memberOwnV (GF := GF) m mm ⊢ memberDirIs dir m mm.id := by
  unfold membership.memberOwnV memberDirIs
  iintro ⟨%Hnn, %pu, %cu, Hid, Hpu, Hil, Hnm, Hcu, Hpus, Hcus⟩
  isplitr
  · ipureintro; exact Hnn
  iexists pu, cu, mm.isLearner, mm.name, mm.peerURLs, mm.clientURLs
  iframe
  ipureintro
  exact h

/-- **`Members()`' answer, at the directory**: of `Members.specMem`'s post with `membersDirOk mem ps dir`, the
members `ps` in order, each `memberDirIs dir`. -/
theorem membersDir_of_vals (mem : GMap w64 apply.MemberM) (ps : List w64) (dir : w64 → List GoString)
    (sl : GoSlice) (l : List (Loc × apply.MemberM)) (h : membersDirOk mem ps dir)
    (hv : membership.memVals mem (l.map Prod.snd))
    (hs : (l.map Prod.snd).Pairwise (fun a b => uint.Z a.id ≤ uint.Z b.id)) :
    sl ↦* l.map Prod.fst ∗ ([∗list] p ∈ l, membership.memberOwnV (GF := GF) p.1 p.2) ⊢
      ∃ ms : List (Loc × w64), ⌜ms.map Prod.snd = ps⌝ ∗ sl ↦* ms.map Prod.fst ∗
        [∗list] p ∈ ms, memberDirIs dir p.1 p.2 := by
  obtain ⟨hids, hdir⟩ := membersDirOk_vals mem ps dir _ h hv hs
  iintro ⟨Hsl, Hl⟩
  iexists l.map (fun p => (p.1, p.2.id))
  have e1 : (l.map (fun p => (p.1, p.2.id))).map Prod.fst = l.map Prod.fst := by
    rw [List.map_map]; rfl
  have e2 : (l.map (fun p => (p.1, p.2.id))).map Prod.snd = ps := by
    rw [← hids, List.map_map, List.map_map]; rfl
  rw [e1, e2]
  isplitr
  · ipureintro; rfl
  iframe Hsl
  rw [BigSepL.bigSepL_map]
  iapply (BigSepL.bigSepL_mono (PROP := IProp GF)
    (Φ := fun _ (p : Loc × apply.MemberM) => membership.memberOwnV (GF := GF) p.1 p.2)
    (Ψ := fun _ (p : Loc × apply.MemberM) => memberDirIs (GF := GF) dir p.1 p.2.id)
    (fun {_ x} hx => memberOwnV_dir dir x.1 x.2
      (hdir x.2 (List.mem_map.2 ⟨x, List.mem_of_getElem? hx, rfl⟩)))) $$ Hl

/-- **`c.Members()` of a holder of `clusterMem c mem` whose members are the directory's**
(`membersDirOk mem ps dir`): it answers the members `ps` in order, each with the directory's URLs, and gives
`clusterMem` back (what `srvMembersDir` was, until 2026-12-11, at the members the caller holds). -/
theorem members_wp_dir (hM : membership.RaftCluster.Members.specMem (GF := GF) (hG := hG))
    (c : Loc) (mem : GMap w64 apply.MemberM) (ps : List w64) (dir : w64 → List GoString)
    (h : membersDirOk mem ps dir) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
        membership.isRaftCluster c ∗ membership.clusterMem c mem }}
      (App (Val (c @!! go.GoType.PointerType
        go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty @!! go!"Members")) (Val #()))
    {{ (sl : GoSlice), RET #sl; ∃ ms : List (Loc × w64), ⌜ms.map Prod.snd = ps⌝ ∗
        sl ↦* ms.map Prod.fst ∗ ([∗list] p ∈ ms, memberDirIs dir p.1 p.2) ∗
        membership.clusterMem c mem }} := by
  iintro %Φ ⟨#Hpkg, #Hrc, Hcm⟩ HΦ
  wp_apply (hM c mem) $$ [Hcm] as %sl ⟨%l, Hsl, Hl, %Hl, Hcm⟩
  · iframe #; iframe Hcm
  ihave ⟨%ms, %Hms, Hsl, Hms⟩ := membersDir_of_vals mem ps dir sl l h Hl.1 Hl.2 $$ [Hsl Hl]
  · iframe
  iapply HΦ
  iexists ms
  iframe Hsl Hms Hcm
  ipureintro; exact Hms

end defs

end EtcdGrove
end Perennial
