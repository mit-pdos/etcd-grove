/- UpdateRaftAttributes replaces one field under the cluster lock. Its caller keeps
a loan of the exact peer slice for the transport, also across a backend save. -/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__UpdateRaftAttributes
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.membership.MemberUpdate
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.ID__String
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Strings
public import Spec.go_uber_org.zap.Bool
public import Proof.github_com.mit_pdos.etcd_grove.FirstCallee

@[expose] public section

set_option linter.unusedSectionVars false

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

/-- Split the record between the mutex and the apply thread. Lend the second
share of the slice before hiding its physical address again in `memberAt`. -/
private theorem lendPeer (m : Loc) (pu : GoSlice) (mm : apply.MemberM) :
    membership.memberAtPeer (GF := GF) m pu 1 mm ⊢
      membership.memberAt m (1 : Qp).half mm ∗ pu ↦*{DFrac.own (1 : Qp).half} mm.peerURLs ∗
      (pu ↦*{DFrac.own (1 : Qp).half} mm.peerURLs -∗ membership.memberAt m (1 : Qp).half mm) := by
  unfold membership.memberAtPeer membership.memberAt
  have hpt := fun {V : Type} [TypedPointsto (GF := GF) V] (l : Loc) (v : V) =>
    typedPointsto_frac_add (GF := GF) l v (1 : Qp).half (1 : Qp).half
  have hsl := (ownSlice_fractional (GF := GF) pu mm.peerURLs).fractional (1 : Qp).half (1 : Qp).half
  simp only [Qp.half_add_half] at hpt hsl
  iintro ⟨%Hnn, %cu, Hid, Hpu, Hil, Hnm, Hcu, Hpus, #Hcus, %Hpn⟩
  icases (hpt _ _).1 $$ Hid with ⟨Hid1, Hid2⟩
  icases (hpt _ _).1 $$ Hpu with ⟨Hpu1, Hpu2⟩
  icases (hpt _ _).1 $$ Hil with ⟨Hil1, Hil2⟩
  icases (hpt _ _).1 $$ Hnm with ⟨Hnm1, Hnm2⟩
  icases (hpt _ _).1 $$ Hcu with ⟨Hcu1, Hcu2⟩
  icases hsl.1 $$ Hpus with ⟨Hpus1, Hpus2⟩
  isplitl [Hid1 Hpu1 Hil1 Hnm1 Hcu1 Hpus1]
  · isplitr; (ipureintro; exact Hnn)
    iexists pu, cu; iframe; iframe Hcus; try (ipureintro; exact Hpn)
  iframe Hpus2
  iintro Hpus
  isplitr; (ipureintro; exact Hnn)
  iexists pu, cu; iframe; iframe Hcus; try (ipureintro; exact Hpn)

/-- Borrow both halves of the member. The lock half goes back immediately.
The caller's half is restored once the transport has read the new slice. -/
private theorem updateAt (c : Loc) (ms : GMap w64 Loc) (mem : GMap w64 apply.MemberM)
    (id : w64) (m : Loc) (mm : apply.MemberM) (hm : ms !! id = some m) (hid : mem !! id = some mm) :
    membership.memAt (GF := GF) c 1 ms mem ⊢ membership.memberAt m 1 mm ∗
      ∀ (pu : GoSlice) (mm' : apply.MemberM), membership.memberAtPeer m pu 1 mm' -∗
      membership.memAt c (1 : Qp).half ms (GMap.insert id mm' mem) ∗
      pu ↦*{DFrac.own (1 : Qp).half} mm'.peerURLs ∗
      (pu ↦*{DFrac.own (1 : Qp).half} mm'.peerURLs -∗ membership.clusterMem c (GMap.insert id mm' mem)) := by
  iintro H
  icases membership.memAt_halve c ms mem $$ H with ⟨H1, H2⟩
  iunfold membership.memAt at H1
  iunfold membership.memAt at H2
  icases H1 with ⟨%mp, Hf1, Hmap1, %hdom, Hms1⟩
  icases H2 with ⟨%mp', Hf2, Hmap2, -, Hms2⟩
  icases membership.memMembers_acc _ _ _ id m hm $$ Hms1 with ⟨H1, Hback1⟩
  icases membership.memMembers_acc _ _ _ id m hm $$ Hms2 with ⟨H2, Hback2⟩
  rw [hid]
  simp only [Option.getD_some]
  isplitl [H1 H2]
  · have h := (membership.memberAt_split (GF := GF) m (1 : Qp).half (1 : Qp).half mm).2
    rw [Qp.half_add_half] at h
    iapply h; iframe
  iintro %pu %mm' Hm
  have hdom' := membership.memDom_set ms mem id m mm' hdom hm
  icases lendPeer m pu mm' $$ Hm with ⟨H1, Hus, H2⟩
  isplitl [Hf1 Hmap1 H1 Hback1]
  · iunfold membership.memAt
    iexists mp
    iframe Hf1 Hmap1
    isplitr; (ipureintro; exact hdom')
    iapply Hback1 $$ %mm' H1
  iframe Hus
  iintro Hus
  iunfold membership.clusterMem
  iexists ms
  iunfold membership.memAt
  iexists mp'
  iframe Hf2 Hmap2
  isplitr; (ipureintro; exact hdom')
  iapply Hback2 $$ %mm' (H2 $$ Hus)

set_option hygiene false in
/-- A log line for the update: the field strings, the slice literal, `Info`. -/
local macro "log_line" : tactic => `(tactic| (
  repeat' (first_callee
    | "String" => (wp_apply wp_IDStr as %_ -)
    | "zap.String" => (wp_apply wp_String as %_ -)
    | "zap.Strings" => (wp_apply wp_Strings as %_ -)
    | "zap.Bool" => (wp_apply wp_Bool as %_ -)
    | (wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field); isplitr; (ipureintro; rfl);
       iintro %_ ⟨-, -⟩)
    | "Info" => (wp_apply wp_Info $$ []; iexact Hlgnn)
    | wp_auto)))

set_option maxHeartbeats 2200000 in
theorem membership.RaftCluster.UpdateRaftAttributes.wp_proof
    (wp_IDStr : types.ID.String.spec (GF := GF) (hG := hG))
    (wp_Info : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (wp_String : zap.String.spec (GF := GF) (hG := hG))
    (wp_Strings : zap.Strings.spec (GF := GF) (hG := hG))
    (wp_Bool : zap.Bool.spec (GF := GF) (hG := hG)) :
    membership.RaftCluster.UpdateRaftAttributes.spec (GF := GF) (hG := hG) := by
  intro c RM allow mem id attr urls v3 lg cid dqb bi Ps Qs
  dsimp only
  intro hallow HRM
  wp_start as ⟨#Hrc, Hcm, Hus, #Hlg, #Hlgnn, #Hcid, Hbe, Hd⟩
  iunfold membership.isRaftClusterAllowed at Hrc
  icases Hrc with ⟨%γcv, %γHrc, #Hrc⟩
  wp_apply wp_with_defer as %defer defer
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Htypes : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types $$ []
  · iPkgInit
  wp_apply sync.Mutex.wp_Lock $$ [$Hrc] as ⟨Hlocked, Hinv⟩
  iunfold membership.rcLockInvAllowed at Hinv
  icases Hinv with ⟨%ms', %mem', Hmem, %Hsz, %lid, %rp, %rm, #Hlid, Hrf, Hrm, HRMi, Hver, Hdg⟩
  iunfold membership.clusterMem at Hcm
  icases Hcm with ⟨%ms, Hcm⟩
  icases membership.memAt_join c ms ms' mem mem' $$ [Hcm Hmem] with ⟨%Hag, Hmem⟩
  · iframe
  obtain ⟨h1, h2⟩ := Hag
  subst ms' mem'
  icases membership.memAt_dom c 1 ms mem $$ Hmem with ⟨%Hdom, Hmem⟩
  icases membership.memAt_open c 1 ms mem $$ Hmem with ⟨%mp, Hfl, Hmap, Hms, Hback⟩
  (try wp_auto)
  wp_apply wp_map_lookup2 _ _ mp ms id (DFrac.own 1) $$ [$Hmap] as Hmap
  ihave Hmem := Hback $$ Hfl Hmap Hms
  cases hid : mem !! id with
  | none =>
    have hlk : ms !! id = none := by
      have h := Hdom.1 id
      rw [hid] at h
      cases h' : ms !! id <;> simp_all only [Option.isSome_none, Option.isSome_some, Bool.true_eq_false]
    rw [hlk]
    simp only [Option.isSome_none, Bool.false_eq_true, decide_false, Option.getD_none]
    log_line
    icases membership.memAt_halve c ms mem $$ Hmem with ⟨Hmem, Hcm⟩
    wp_apply sync.Mutex.wp_Unlock $$ [$Hrc $Hlocked Hmem Hrf Hrm HRMi Hver Hdg]
    · inext
      iunfold membership.rcLockInvAllowed
      iexists ms, mem
      iframe Hmem
      isplitr; (ipureintro; exact Hsz)
      iexists lid, rp, rm
      iframe Hrf Hrm Hlid Hver Hdg HRMi
    (try wp_auto)
    iapply HΦ
    simp only [membership.updatePeers, hid, Bool.and_false, Bool.false_eq_true, ↓reduceIte]
    have h := (ownSlice_fractional (GF := GF) attr.PeerURLs' urls).fractional (1 : Qp).half (1 : Qp).half
    rw [Qp.half_add_half] at h
    icases h.1 $$ Hus with ⟨Hus, -⟩
    iframe Hbe Hus
    isplitl [Hcm]
    · iintro -
      iunfold membership.clusterMem
      iexists ms
      iexact Hcm
    itrivial
  | some mm =>
    obtain ⟨m, hlk⟩ : ∃ m, ms !! id = some m := by
      apply Option.isSome_iff_exists.1
      rw [Hdom.1 id, hid]; rfl
    rw [hlk]
    simp only [Option.getD_some, Option.isSome_some, decide_true]
    icases updateAt c ms mem id m mm hlk hid $$ Hmem with ⟨Hm, Hclose⟩
    iunfold membership.memberAt at Hm
    icases Hm with ⟨%Hnn, %pu, %cu, Hid, Hpu, Hil, Hnm, Hcu, -, #Hcus, %Hpn⟩
    (try wp_auto)
    let mm' := mm.withPeers attr.PeerURLs' urls
    ihave Hm : membership.memberAtPeer m attr.PeerURLs' 1 mm' $$ [Hid Hpu Hil Hnm Hcu Hus]
    · iunfold membership.memberAtPeer
      isplitr; (ipureintro; exact Hnn)
      iexists cu
      simp only [mm', apply.MemberM.withPeers]
      iframe Hid Hpu Hil Hnm Hcu Hus Hcus
      ipureintro; exact ⟨decide_eq_true_iff, Hpn.2⟩
    have ha := hallow (by rw [hid]; rfl)
    simp only [membership.updatePeers, hid] at HRM
    cases v3
    rotate_left
    focus
      simp only [Bool.and_true, ↓reduceIte]
      icases Hd with ⟨#Hsave, HPs⟩
      ihave #Hs := Hsave $$ %m
      iunfold membership.beSavePeerOk at Hs
      (try wp_auto)
      wp_bind (App (Val #(methods bi.ty go!"MustSaveMemberToBackend" bi.v)) (Val #m))
      iapply Hs $$ [HPs Hm]
      · iframe
      inext
      iintro ⟨HQs, Hm⟩
    all_goals
      log_line
      icases Hclose $$ %attr.PeerURLs' %mm' Hm with ⟨Hmem, Hus, Hcm⟩
      wp_apply sync.Mutex.wp_Unlock $$ [$Hrc $Hlocked Hmem Hrf Hrm HRMi Hver Hdg]
      · inext
        iunfold membership.rcLockInvAllowed
        iexists ms, GMap.insert id mm' mem
        iframe Hmem
        isplitr
        · ipureintro
          refine ⟨Hsz.1, fun k x hk => ?_⟩
          by_cases he : id = k
          · subst he
            rw [GMap.lookup_insert] at hk
            cases hk
            exact ha
          · rw [GMap.lookup_insert_ne _ _ he] at hk
            exact Hsz.2 k x hk
        iexists lid, rp, rm
        iframe Hrf Hrm Hlid Hver Hdg
        iapply HRM $$ HRMi
      (try wp_auto)
      iapply HΦ
      simp only [membership.updatePeers, hid, mm', apply.MemberM.withPeers, Bool.and_true, Bool.false_eq_true, ↓reduceIte]
      iframe Hbe Hus Hcm
    all_goals iexact HQs

end proof

end EtcdGrove
end Perennial
