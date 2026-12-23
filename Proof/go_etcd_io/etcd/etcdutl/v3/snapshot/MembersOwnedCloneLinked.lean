/- The single replacement peer has a nonempty URL list. Its clone can be
given back to AddMember with exactly the original logical value, including
the distinction between nil and empty peer URL slices. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.Link
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.BuildLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__MembersOwnedVals

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove.restore
open Iris Iris.BI Iris.ProofMode

private theorem values_one (mm : apply.MemberM) (l : List (Loc × apply.MemberM))
    (hv : membership.memVals (membership.memOfList [mm]) (l.map Prod.snd)) :
    ∃ m, l = [(m, mm)] := by
  obtain ⟨keys, hnd, hk, hv⟩ := hv
  have hp : keys.Perm [mm.id] :=
    (List.perm_ext_iff_of_nodup hnd (by simp)).2
      (fun k => (hk k).trans (membership.memOfList_isSome [mm] (by simp) k))
  have he := hv.trans (hp.map (fun k => (membership.memOfList [mm] !! k).getD default))
  have hlookup := (membership.memOfList_lookup_some [mm] (by simp) mm.id mm).2 ⟨by simp, rfl⟩
  simp only [List.map_cons, List.map_nil, hlookup, Option.getD_some] at he
  have hv' : l.map Prod.snd = [mm] := List.perm_singleton.mp he
  rcases l with _ | ⟨⟨m, v⟩, t⟩
  · contradiction
  simp at hv'
  exact ⟨m, by rw [hv'.1, hv'.2]⟩

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

private theorem peerNonNil (c : Loc) (ms : GMap w64 Loc) (mm : apply.MemberM)
    (hpeers : mm.peerURLs ≠ []) :
    membership.memAt (GF := GF) c 1 ms (membership.memOfList [mm]) ⊢
      ⌜mm.peerNil ≠ true⌝ := by
  iunfold membership.memAt
  iintro ⟨%mp, -, -, %hdom, Hms⟩
  have hl := (membership.memOfList_lookup_some [mm] (by simp) mm.id mm).2 ⟨by simp, rfl⟩
  obtain ⟨m, hm⟩ := Option.isSome_iff_exists.1 (show (ms !! mm.id).isSome by rw [hdom.1, hl]; rfl)
  icases (BigSepM.bigSepM_lookup_acc (PROP := IProp GF) (Φ := fun k m =>
    membership.memberAt (GF := GF) m 1 ((membership.memOfList [mm] !! k).getD default)) hm).1
    $$ Hms with ⟨Hm, -⟩
  isimp only [hl, Option.getD_some] at Hm
  iunfold membership.memberAt at Hm
  icases Hm with ⟨-, %pu, %cu, -, -, -, -, -, Hpus, -, %hnil⟩
  ihave %hlen := ownSlice_len _ _ _ $$ Hpus
  ipureintro
  intro hbad
  apply hpeers
  apply List.eq_nil_of_length_eq_zero
  rw [hlen.1, hnil.1.mp hbad]
  rfl

variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]

/-- The result of Members on a private one-voter cluster, ready for the
singleton restore loop. No member of the original map is consumed. -/
theorem wp_membersOne (c : Loc) (ms : GMap w64 Loc) (mm : apply.MemberM)
    (hpeers : mm.peerURLs ≠ []) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
       membership.rcMutexAddr c ↦ (zero_val _root_.Perennial.sync.Mutex) ∗
       membership.memAt c 1 ms (membership.memOfList [mm]) }}
      (App (Val (c @!! go.GoType.PointerType
        go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty @!!
        go!"Members")) (Val #()))
    {{ (sl : GoSlice), RET #sl; membership.rcMutexAddr c ↦ (zero_val _root_.Perennial.sync.Mutex) ∗
       membership.memAt c 1 ms (membership.memOfList [mm]) ∗
       ∃ m : Loc, sl ↦* [m] ∗ membership.memberAt m 1 mm }} := by
  iintro %Φ ⟨#Hpkg, Hmu, Hmem⟩ HΦ
  ihave %hnil := peerNonNil c ms mm hpeers $$ Hmem
  icases membership.memAt_dom c 1 ms _ $$ Hmem with ⟨%hdom, Hmem⟩
  have hsize : GMap.size ms ≤ 2 ^ 62 := by
    rw [hdom.2]
    exact Nat.le_trans (membership.memOfList_size [mm]) (by simp)
  iapply wp_fupd
  wp_apply (membership.RaftCluster.Members.wp_proofOwnedValsWithAddr
    membership.Member.wp_CloneVals sort.wp_Sort membership.MembersByID.wp_Len
    membership.MembersByID.wp_LessVals membership.MembersByID.wp_Swap c 1 ms _ hsize)
    $$ [$Hpkg $Hmu $Hmem] as %sl ⟨Hmu, Hmem, %l, Hsl, Hcl, %hv, %ha⟩
  obtain ⟨m, rfl⟩ := values_one mm l hv
  have haddr := ha (m, mm) List.mem_cons_self
  ihave Hm := BigSepL.bigSepL_singleton.1 $$ Hcl
  iunfold membership.memberOwnV at Hm
  icases Hm with ⟨%hn, %pu, %cu, Hid, Hpu, Hil, Hnm, Hcu, Hpus, Hcus⟩
  ihave %hlen := ownSlice_len _ _ _ $$ Hpus
  have hpn : mm.peerNil = true ↔ pu = slice.nil := by
    refine ⟨fun h => (hnil h).elim, fun h => (hpeers ?_).elim⟩
    apply List.eq_nil_of_length_eq_zero
    rw [hlen.1, h]; rfl
  imod membership.memberAt_of_owned m 1 mm pu cu hn hpn haddr.1 haddr.2
    $$ [$Hid $Hpu $Hil $Hnm $Hcu $Hpus $Hcus] with Hm
  imodintro
  iapply HΦ
  iframe Hmu Hmem
  iexists m
  isimp only [List.map_cons, List.map_nil] at Hsl
  iframe

/-- Both calls to MemberIDs see the same single ID, including after
AddMember has replaced the object in the cluster map by its clone. -/
theorem wp_memberIDsOne (c : Loc) (ms : GMap w64 Loc) (mm : apply.MemberM) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
       membership.rcMutexAddr c ↦ (zero_val _root_.Perennial.sync.Mutex) ∗
       membership.memAt c 1 ms (membership.memOfList [mm]) }}
      (App (Val (c @!! go.GoType.PointerType
        go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty @!!
        go!"MemberIDs")) (Val #()))
    {{ (sl : GoSlice), RET #sl; membership.rcMutexAddr c ↦ (zero_val _root_.Perennial.sync.Mutex) ∗
       membership.memAt c 1 ms (membership.memOfList [mm]) ∗
       sl ↦* [mm.id] }} := by
  iintro %Φ ⟨#Hpkg, Hmu, Hmem⟩ HΦ
  icases membership.memAt_dom c 1 ms _ $$ Hmem with ⟨%hdom, Hmem⟩
  have hsize : GMap.size ms ≤ 2 ^ 62 := by
    rw [hdom.2]
    exact Nat.le_trans (membership.memOfList_size [mm]) (by simp)
  wp_apply (membership.RaftCluster.wp_MemberIDs c 1 ms (membership.memOfList [mm])
    (membership.memIdsOk_memOfList [mm] (by simp)) hsize)
    $$ [$Hpkg $Hmu $Hmem] as %sl ⟨Hmu, Hmem, %ids, Hids, %hf⟩
  have hp : ids.Perm [mm.id] :=
    (List.perm_ext_iff_of_nodup hf.1.1 (by simp)).2
      (fun k => (hf.1.2.1 k).trans (membership.memOfList_isSome [mm] (by simp) k))
  have he := List.perm_singleton.mp hp
  subst ids
  iapply HΦ
  iframe Hmu Hmem Hids

end Perennial.EtcdGrove.restore
