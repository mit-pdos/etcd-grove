/- The peer context written to the restored WAL comes from a second
lookup and clone. Keep the complete member value through JSON encoding. -/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.Member__Clone
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.BuildLemmas
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__MemberOwned
public import Proof.go_etcd_io.etcd.etcdutl.v3.snapshot.SaveMemberStoreLinked

@[expose] public section
noncomputable section

namespace Perennial.EtcdGrove.restore

open Iris Iris.BI Iris.ProofMode

variable [GooseExts] [GooseSemantics] [GooseInterp] [GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF] [go.Semantics]

private theorem memberHasPeers (m : Loc) (mm : apply.MemberM) (hpeers : mm.peerURLs ≠ []) :
    membership.memberAt (GF := GF) m 1 mm ⊢ ⌜mm.peerNil ≠ true⌝ := by
  iunfold membership.memberAt
  iintro ⟨-, %pu, %cu, -, -, -, -, -, Hpus, -, %hnil⟩
  ihave %hlen := ownSlice_len _ _ _ $$ Hpus
  ipureintro
  intro h
  apply hpeers
  apply List.eq_nil_of_length_eq_zero
  rw [hlen.1, hnil.1.mp h]
  rfl

variable [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- The sole peer's ID indexes its original record. A nonempty URL list
rules out a change in the JSON representation of the cloned peer URLs. -/
theorem wp_memberOne (c : Loc) (ms : GMap w64 Loc) (mm : apply.MemberM)
    (hpeers : mm.peerURLs ≠ []) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
       membership.rcMutexAddr c ↦ (zero_val _root_.Perennial.sync.Mutex) ∗
       membership.memAt c 1 ms (membership.memOfList [mm]) }}
      (App (Val (c @!! go.GoType.PointerType
        go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty @!!
        go!"Member")) (Val #mm.id))
    {{ (m : Loc), RET #m; membership.rcMutexAddr c ↦ (zero_val _root_.Perennial.sync.Mutex) ∗
       membership.memAt c 1 ms (membership.memOfList [mm]) ∗ membership.memberAt m 1 mm }} := by
  wp_start as ⟨Hmu, Hmem⟩
  iunfold membership.memAt at Hmem
  icases Hmem with ⟨%mp, Hfl, Hmap, %Hdom, Hmems⟩
  have hl := (membership.memOfList_lookup_some [mm] (by simp) mm.id mm).2 ⟨by simp, rfl⟩
  obtain ⟨vv, Hlk⟩ := Option.isSome_iff_exists.1 (show (ms !! mm.id).isSome by rw [Hdom.1, hl]; rfl)
  iapply wp_fupd
  wp_auto
  wp_apply wp_with_defer as %defer defer
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  wp_method_call
  wp_call
  wp_apply sync.Mutex.wp_Lock_owned $$ [$Hmu] as Hmu
  try wp_auto
  wp_apply wp_map_lookup1 _ _ mp ms mm.id (DFrac.own 1) $$ [$Hmap] as Hmap
  try wp_auto
  simp only [Hlk, Option.getD_some]
  icases (BigSepM.bigSepM_lookup_acc (PROP := IProp GF)
    (Φ := fun (k : w64) (m : Loc) => membership.memberAt (GF := GF) m 1
      ((membership.memOfList [mm] !! k).getD default)) Hlk).1 $$ Hmems with ⟨Hown, Hclose⟩
  isimp only [hl, Option.getD_some] at Hown Hclose
  ihave %hnil := memberHasPeers vv mm hpeers $$ Hown
  wp_apply membership.Member.Clone.wp_proofVals vv 1 mm $$ [$Hpkg $Hown] as
    %m ⟨Hown, %hn, ⟨%pu, %cu, Hid, Hpu, Hil, Hnm, Hcu, Hpus, Hcus⟩, %haddr⟩
  ihave Hmems := Hclose $$ Hown
  try wp_auto
  wp_method_call
  wp_call
  wp_apply sync.Mutex.wp_Unlock_owned $$ [$Hmu] as Hmu
  try wp_auto
  ihave %hlen := ownSlice_len _ _ _ $$ Hpus
  have hpn : mm.peerNil = true ↔ pu = slice.nil := by
    refine ⟨fun h => (hnil h).elim, fun h => (hpeers ?_).elim⟩
    apply List.eq_nil_of_length_eq_zero
    rw [hlen.1, h]; rfl
  imod membership.memberAt_of_owned m 1 mm pu cu hn hpn haddr.1 haddr.2
    $$ [$Hid $Hpu $Hil $Hnm $Hcu $Hpus $Hcus] with Hm
  imodintro
  iapply HΦ
  iframe Hmu Hm
  iunfold membership.memAt
  iexists mp
  iframe
  ipureintro; exact Hdom

variable [HasExt reflectExt]

/-- The peer context is the same nonempty encoding used by the backend. -/
theorem wp_marshalMember (m : Loc) (mm : apply.MemberM) :
    {{ isPkgInit (PROP := IProp GF) pkg_id.encoding.json ∗ membership.memberAt m 1 mm }}
      (App (Val (@! _root_.Perennial.encoding.json.Marshal))
        (Val #(interface.mkOk (go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.api.membership.Member.ty) #m)))
    {{ (sl : GoSlice), RET (PairV #sl #GoInterface.nil);
       membership.memberAt m 1 mm ∗ sl ↦* apply.memberEnc mm ∗
       ⌜sl ≠ slice.nil ∧ apply.memberEnc mm ≠ []⌝ }} := by
  iintro %Φ ⟨#Hpkg, Hmem⟩ HΦ
  icases membership.memberAt_rec m mm $$ Hmem with ⟨%pu, %cu, Hm, Hpus, #Hcus, %Hjs, Hback⟩
  have hMarshal := encoding.json.MarshalMemberPtr.wp_proof (GF := GF)
    _root_.Perennial.encoding.json.Marshal.wp
    (membership.Member.JSONModelMarshalPtr.wp_proof
      (membership.jenc_Member.wp_proof
        (membership.jenc_S_string.wp_proof _root_.Perennial.models_lab.jsoncodec.AppendString.wp
          _root_.Perennial.models_lab.jsoncodec.AppendRaw.wp)
        _root_.Perennial.models_lab.jsoncodec.AppendString.wp _root_.Perennial.models_lab.jsoncodec.AppendRaw.wp
        _root_.Perennial.models_lab.jsoncodec.AppendUint.wp _root_.Perennial.models_lab.jsoncodec.AppendBool.wp))
  wp_apply (hMarshal m (DFrac.own 1) (membership.memberRec mm pu cu) (DFrac.own 1) DFrac.discard
      mm.peerURLs mm.clientURLs) $$ [Hm Hpus] as %sl ⟨Hm, Hpus, -, Hsl⟩
  · iframe Hm Hpus; iframe #
  ihave Hmem := Hback $$ Hm Hpus
  isimp only [Hjs] at Hsl
  ihave %hlen := ownSlice_len _ _ _ $$ Hsl
  iapply HΦ
  iframe Hmem Hsl
  ipureintro
  have hne : apply.memberEnc mm ≠ [] := by
    unfold apply.memberEnc membership.memberEncB
    simp
  refine ⟨fun h => hne (List.eq_nil_of_length_eq_zero ?_), hne⟩
  rw [hlen.1, h]; rfl

end Perennial.EtcdGrove.restore
