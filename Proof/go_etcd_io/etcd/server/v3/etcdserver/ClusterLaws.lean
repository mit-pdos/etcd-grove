/-
The cluster's contracts that `bootOk` held as trusted clauses until #34 stage 1 (prove-ps2-bootstage1,
2026-11-23), proved of the cluster's lock (`membership.isRaftCluster`, whose invariant has the version
slot) through `RaftCluster.Version`'s and `RaftCluster.ID`'s specs: `clusterVersionMono` (`Hcvm`),
`lease.clusterOk` (`Hclok`) and `isCluster`'s `Version`/`ID` rows (`Hisc` is now `clusterApplyRest`,
from which `clusterApplyOk` follows). Lean-first (no Rocq counterpart).
-/
module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.InvStart
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.SnapRO
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__Version
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__ID
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__SetVersion
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__UpdateAttributes
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__SetDowngradeInfo
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.membershipBackend__MustSaveClusterVersionToBackend
public import Spec.go_etcd_io.etcd.server.v3.storage.schema.membershipBackend__MustSaveDowngradeToBackend
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.UpdateCapability
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RestMemId

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section lemmas
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- **`Hcvm`**: the cluster's `Version()` contract (`clusterVersionMono`; AR-8: with the apply thread's
share of the version slot, if lent), of the lock. -/
theorem clusterVersionMono_of
    (hV : membership.RaftCluster.Version.spec (GF := GF) (hG := hG)) (c : Loc) (hnn : c ≠ null) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
      membership.isRaftCluster c ⊢ clusterVersionMono c := by
  iintro ⟨#Hpi, #Hrc⟩
  iunfold clusterVersionMono
  isplitr
  · ipureintro; exact hnn
  iintro !> %h %Φ !> Hk HΦ
  wp_apply hV c h $$ [Hk] as %v Hv
  · iframe #; iexact Hk
  iapply HΦ
  icases Hv with ⟨H1, H2, H3, -⟩
  iframe H1 H2 H3

/-- **`Hcvm`** (the name of the monotone contract's existential form, kept): `clusterVersionMono_of`. -/
theorem clusterVersionMono_ex
    (hV : membership.RaftCluster.Version.spec (GF := GF) (hG := hG)) (c : Loc) (hnn : c ≠ null) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
      membership.isRaftCluster c ⊢ clusterVersionMono c :=
  clusterVersionMono_of hV c hnn

/-- **`Hclok`**: the lessor's contract of the cluster's interface. -/
theorem clusterOk_of
    (hV : membership.RaftCluster.Version.spec (GF := GF) (hG := hG)) (c : Loc) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
      membership.isRaftCluster c ⊢
    lease.clusterOk (interface.mkOk (go.GoType.PointerType
      go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster.ty) #c) := by
  iintro ⟨#Hpi, #Hrc⟩
  iunfold lease.clusterOk
  iexists _
  isplitr
  · ipureintro; rfl
  iintro !> %Φ !> - HΦ
  wp_apply hV c none $$ [] as %v Hv
  · iframe #; simp only [membership.rcVerTok]; itrivial
  iapply HΦ
  icases Hv with ⟨(%Hn | ⟨-, ⟨%x, #Hx, -⟩⟩), -, -, -⟩
  · ileft; ipureintro; exact Hn
  · iright; iexists x; iexact Hx

/-- **`isCluster`** from its unproved rows (`isClusterRest`), the lock and the id. -/
theorem isCluster_of
    (hV : membership.RaftCluster.Version.spec (GF := GF) (hG := hG))
    (hID : membership.RaftCluster.ID.spec (GF := GF) (hG := hG))
    (c : Loc) (cid : w64) (hnn : c ≠ null) (Pk : mvcc.KBReal → IProp GF) (f : GoFunc) (BT : mvcc.KBReal → IProp GF)
    (RO : apply.RestM → IProp GF) (RW : IProp GF)
    (Pr : mvcc.KBReal → GMap GoString backend.BktData → IProp GF := fun _ _ => iprop(True)) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
      membership.isRaftCluster c ∗ membership.clusterCid c cid ∗
      apply.isClusterRest c Pk f BT RO RW Pr ⊢ apply.isCluster c Pk f BT RO RW Pr := by
  iintro ⟨#Hpi, #Hrc, #Hcid, #Hrest⟩
  iunfold apply.isClusterRest at Hrest
  icases Hrest with ⟨#HSV, #HUA, #HSD⟩
  iunfold apply.isCluster
  isplitr
  · ipureintro; exact hnn
  isplitr
  · iintro !> %Φ !> - HΦ
    wp_apply hV c none $$ [] as %v Hv
    · iframe #; simp only [membership.rcVerTok]; itrivial
    iapply HΦ
    icases Hv with ⟨(%Hn | ⟨-, ⟨%x, #Hx, -⟩⟩), -, -, -⟩
    · ileft; ipureintro; exact Hn
    · iright; iexists x; iexact Hx
  isplitr
  · iintro !> %Φ !> - HΦ
    wp_apply hID c cid $$ []
    · iframe #
    iapply HΦ
    itrivial
  iframe #

/-- **The cluster is not nil**, of `clusterApplyRest`. -/
theorem clusterApplyRest_nn (c : Loc) : clusterApplyRest (GF := GF) c ⊢ ⌜c ≠ null⌝ := by
  iintro H
  iunfold clusterApplyRest at H
  icases H with ⟨%h, -⟩
  ipureintro; exact h

/-- **`clusterApplyOk`** (`Hisc`'s former statement) from `clusterApplyRest`, the lock and the id. -/
theorem clusterApplyOk_of
    (hV : membership.RaftCluster.Version.spec (GF := GF) (hG := hG))
    (hID : membership.RaftCluster.ID.spec (GF := GF) (hG := hG)) (c : Loc) (cid : w64) (n0 : Loc) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
      membership.isRaftCluster c ∗ membership.clusterCid c cid ∗ clusterApplyRest c ∗
      membership.rcVersionChangedAddr c ↦□ n0 ∗ (⌜n0 = null⌝ ∨ isNotifier n0) ⊢
    clusterApplyOk c := by
  iintro ⟨#Hpi, #Hrc, #Hcid, #Hrest, #Hvc0, #Hn0⟩
  iunfold clusterApplyOk
  iunfold clusterApplyRest at Hrest
  icases Hrest with ⟨%hnn, #Hrest⟩
  iintro !> %secured %M %d %W %Pk %f %RO %RW %U %Pr HB Hf Hfn Hhas ⟨%n, #Hvc⟩ HRO HRW HRWU
  ihave %Heq := typedPointsto_agree_wand _ _ _ _ _ $$ Hvc0 Hvc
  subst Heq
  ihave #Hr := Hrest $$ %secured %M %d %W %Pk %f %RO %RW %U %Pr HB Hf Hfn Hhas [] HRO HRW HRWU
  · iexists n0; iframe #
  iapply isCluster_of hV hID c cid hnn (Pr := fun _ => Pr)
  iframe #

/-- The auth mode's part of the rest buckets leaves out the cluster's. -/
theorem restSet_not_cluster [GooseExts] (M : auth.AuthMode) (n : GoString) (h : restSet M n) :
    ¬ membership.clusterBkts n := by
  cases M <;> simp only [restSet] at h <;> first | exact h | exact h.1

/-- **`srvRestOwn` at new contents `r'`**: the cluster's buckets idle at `r'.bk` (a saver's post), the other
buckets as they were (`r'.bk` agrees with `r.bk` off the cluster's), the members `r'.mem`. -/
theorem srvRestOwn_put (secured : Bool) (M : auth.AuthMode) (γB : backend.BNames) (c : Loc) (r r' : apply.RestM)
    (hbk : ∀ n, ¬ membership.clusterBkts n → r.bk.lookup n = r'.bk.lookup n)
    (hid : memIdOk r'.mem) (hp : restPresent r'.bk) :
    backend.rbOwnIn (GF := GF) γB membership.clusterBkts r'.bk ∗ srvRestPart secured M γB r.bk ∗
      (membership.clusterMem c r'.mem ∗ membership.clusterVerTie c r'.bk) ⊢ srvRestOwnAt secured M γB c r' := by
  iintro ⟨Hown, Hpart, Hmem⟩
  iunfold srvRestOwnAt
  iframe Hown Hmem
  isplitl [Hpart]
  · iapply (srvRestPart_congr (GF := GF) secured M γB r.bk r'.bk
      (fun n hn => hbk n (restSet_not_cluster M n hn))).1 $$ Hpart
  ipureintro; exact ⟨hid, hp⟩

/-- **`clusterApplyRest`, proved** (cluster-writers, 2026-12-08, coordinator-E #84 7525570448: until then
`bootOk`'s trusted `Hisc` and the Link laws `bootClusterRows{,R}`): its three rows of the writers' specs
(`SetVersion`, `UpdateAttributes`, `SetDowngradeInfo`, each over the server's backend's saver), of the
cluster's lock (`isRaftCluster`, the static side condition), its id, its logger (read-only) and the schema's
and `api`'s package initialization. -/
theorem clusterApplyRest_of
    (hSV : membership.RaftCluster.SetVersion.spec (GF := GF) (hG := hG))
    (hUA : membership.RaftCluster.UpdateAttributes.spec (GF := GF) (hG := hG))
    (hSD : membership.RaftCluster.SetDowngradeInfo.spec (GF := GF) (hG := hG))
    (hMSM : schema.membershipBackend.MustSaveMemberToBackend.spec (GF := GF) (hG := hG))
    (hMSCV : schema.membershipBackend.MustSaveClusterVersionToBackend.spec (GF := GF) (hG := hG))
    (hMSD : schema.membershipBackend.MustSaveDowngradeToBackend.spec (GF := GF) (hG := hG))
    (hUC : api.UpdateCapability.spec (GF := GF) (hG := hG))
    (c : Loc) (cid : w64) (lg : Loc) (hnn : c ≠ null) :
    isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.membership ∗
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.storage.schema ∗
      membership.isRaftCluster c ∗ membership.clusterCid c cid ∗
      membership.rcLgAddr c ↦□ lg ∗ zapLoggerOk lg ⊢ clusterApplyRest c := by
  iintro ⟨#Hpi, #Hspi, #Hrc, #Hcid, #Hlg, #Hlgok⟩
  ihave ⟨%Uc, #HrcG⟩ := membership.isRaftCluster_staticG (GF := GF) c $$ Hrc
  iunfold clusterApplyRest
  isplitr
  · ipureintro; exact hnn
  iintro !> %secured %M %kb %W %Pk %f %RO %RW %U %Pr #HB #Hf %Hfn %Hhas ⟨%n, #Hvc, #Hnot⟩ #HRO #HRW #HRWU
  iunfold apply.isClusterRest
  isplitr
  · -- `SetVersion`
    iintro !> %v %x %s %b %B %Pre %Q %Post %r !> %Φ ⟨#Hmpi, #Hapi, Hcs, Hwt, Hrt, HBT, %Hvnn, #Hv, %Hps, %Hat, %Hvin, HROr⟩ HΦ
    iunfold srvBkTie at HBT
    icases HBT with %HBd
    subst B
    iunfold roLensA at HRO
    ihave ⟨⟨Hown, Hcb⟩, Hback⟩ := HRO $$ %r HROr
    iunfold srvRestOwnAt at Hown
    icases Hown with ⟨HrbC, HrbO, ⟨Hmem, Hvt⟩, %Hok⟩
    iunfold membership.clusterVerTie at Hvt
    icases Hvt with ⟨%vpa, Hvf, -⟩
    iunfold clusterBeOnU at Hcb
    icases Hcb with ⟨Hbf, %γcv, %b0, #HcvU, Hgv⟩
    iunfold clusterBeField at Hbf
    icases Hbf with ⟨%mbl, %lg', %Hlg'nn, Hbe, #Hmbe, #Hmlg⟩
    -- (k0, (a′)) the version slot's share at the lock's own `U`, given back there
    ihave Happ : membership.rcVerAppAt (GF := GF) c γcv b0 $$ [Hgv]
    · iunfold membership.rcVerAppAt; iframe Hgv; iexists U; iexact HcvU
    have hnorm : apply.semverNorm s = semver.render x := by simp [apply.semverNorm, Hps]
    ihave #HUC : (□ ({{ True }}
        (App (App (Val #(functions go_etcd_io.etcd.server.v3.etcdserver.api.UpdateCapability [])) (Val #lg))
          (Val #v)) {{ RET #(); True }}) : IProp GF) $$ []
    · iintro !> !> %Φ' - HΦ'
      wp_apply hUC $$ []
      · isplitr
        · iright; iexact Hlgok
        iright; iexists x; iexact Hv
      iapply HΦ'; itrivial
    have hcl : (r.bk.lookup go!"cluster").isSome = true :=
      Hok.2 _ (by simp [restBootBk])
    cases b
    · -- without `shouldApplyV3`: nothing saved
      simp only [apply.cPreC, apply.cPost, Bool.false_eq_true, ↓reduceIte]
      wp_apply (hSV c γcv b0 v x s (functions go_etcd_io.etcd.server.v3.etcdserver.api.UpdateCapability [])
          false lg cid n (DFrac.own 1) ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.schema.membershipBackend.ty, #mbl⟩ iprop(True) iprop(True) vpa Hps Hat Hvnn)
        $$ [Happ Hbe Hvf] as ⟨Happ, Hvf, Hbe, -⟩
      · iframe Happ Hvf Hv Hlg Hlgok Hvc Hnot
        iframe Hbe
        (try (iunfold membership.clusterCid at Hcid; iframe Hcid))
        iframe HUC
        simp only [Bool.false_eq_true, ↓reduceIte]
        try itrivial
      iapply HΦ
      iframe Hcs Hrt
      isplitr
      · iunfold srvBkTie; ipureintro; rfl
      ihave Hback := Hback $$ %(apply.restSetVersion false s r) %(restSetVersion_alarm false s r)
      iapply Hback
      simp only [apply.restSetVersion, Bool.false_eq_true, ↓reduceIte]
      iunfold srvRestOwnAt
      isplitr [Happ Hbe]
      · iframe HrbC HrbO Hmem
        isplitl [Hvf]
        · iunfold membership.clusterVerTie
          iexists v; iframe Hvf; ipureintro; exact fun _ => Hvin rfl
        ipureintro; exact Hok
      iunfold clusterBeOnU
      isplitl [Hbe]
      · iunfold clusterBeField; iexists mbl, lg'; iframe Hbe; iframe #; ipureintro; exact Hlg'nn
      iunfold membership.rcVerAppAt at Happ; icases Happ with ⟨-, Hgv⟩; iexists γcv, true; iframe HcvU Hgv
    · -- with `shouldApplyV3`: the version saved, by the server's saver
      have hbk' : (apply.restSetVersion true s r).bk =
          apply.bkPut r.bk go!"cluster" apply.clusterVersionKey (semver.render x) := by
        simp only [apply.restSetVersion, ↓reduceIte, apply.RestM.putIn_bk, hnorm]
      simp only [apply.cPreC, apply.cPost, ↓reduceIte, hbk']
      icases Hcs with ⟨Hpre, Hrun, Hcl⟩
      ihave HrbP := backend.rbOwnIn_part (GF := GF) kb.γB membership.clusterBkts r.bk $$ HrbC
      wp_apply (hSV c γcv b0 v x s (functions go_etcd_io.etcd.server.v3.etcdserver.api.UpdateCapability [])
          true lg cid n (DFrac.own 1) ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.schema.membershipBackend.ty, #mbl⟩
          iprop(Pre ∗ mvcc.api.hookRun Pk f Pre Q (backend.rtHeldBL kb.γB kb.P kb.be) ∗
            backend.rbCloseS kb.γB Pk Q Post Pr membership.clusterBkts r.bk
              (apply.bkPut r.bk go!"cluster" apply.clusterVersionKey (semver.render x)) ∗
            apply.bkWT kb ∗ apply.bkRT kb ∗ backend.rbPart kb.γB membership.clusterBkts r.bk)
          iprop(Post ∗ apply.bkRT kb ∗ backend.rbOwnIn kb.γB membership.clusterBkts
            (apply.bkPut r.bk go!"cluster" apply.clusterVersionKey (semver.render x)))
          vpa Hps Hat Hvnn)
        $$ [Happ Hbe Hvf Hpre Hrun Hcl Hwt Hrt HrbP] as ⟨Happ, Hvf, Hbe, Hq⟩
      · iframe Happ Hvf Hv Hlg Hlgok Hvc Hnot
        iframe Hbe
        (try (iunfold membership.clusterCid at Hcid; iframe Hcid))
        iframe HUC
        simp only [↓reduceIte]
        iframe Hpre Hrun Hcl Hwt Hrt HrbP
        iunfold membership.beSaveVerOk
        iintro !> %Φ' !> ⟨⟨Hpre', Hrun', Hcl', Hwt', Hrt', HrbP'⟩, -⟩ HΦ'
        -- (I-L; D67 lead 24) the installed writer's close, spent by the saver at the backend contract's `Pr`
        wp_apply (hMSCV.2 mbl kb Pk f Pre Q Post membership.clusterBkts r.bk v DFrac.discard x W Pr
            (Or.inr rfl) hcl Hhas.2) $$ [Hpre' Hrun' Hcl' Hwt' Hrt' HrbP'] as ⟨HPost, Hrt', HrbC', -⟩
        · iframe Hpre' Hrun' Hcl' Hwt' Hrt' HrbP'
          iframe #
          try (ipureintro; exact Hfn)
        iapply HΦ'
        iframe
      try simp only [↓reduceIte]
      icases Hq with ⟨HPost, Hrt, HrbC⟩
      iapply HΦ
      isplitl [HPost]
      · ileft; iexact HPost
      iframe Hrt
      isplitr
      · iunfold srvBkTie; ipureintro; rfl
      ihave Hback := Hback $$ %(apply.restSetVersion true s r) %(restSetVersion_alarm true s r)
      iapply Hback
      iunfold clusterBeOnU
      isplitl [HrbC HrbO Hmem Hvf]
      · ihave Hvt : membership.clusterVerTie (GF := GF) c (apply.restSetVersion true s r).bk $$ [Hvf]
        · iunfold membership.clusterVerTie
          iexists v; iframe Hvf; ipureintro
          exact fun _ => apply.clusterVerIn_restSetVersion s r
        have hbk : ∀ m, ¬ membership.clusterBkts m →
            r.bk.lookup m = (apply.restSetVersion true s r).bk.lookup m := by
          intro m hm
          simp only [apply.restSetVersion, ↓reduceIte, apply.RestM.putIn_bk, apply.bkPut]
          rw [GMap.lookup_insert_ne _ _ (fun h => hm (by subst h; exact Or.inr rfl))]
        have hid : memIdOk (apply.restSetVersion true s r).mem := by
          simp only [apply.restSetVersion, ↓reduceIte, apply.RestM.putIn_mem]; exact Hok.1
        iapply srvRestOwn_put secured M kb.γB c r _ hbk hid (restPresent_restSetVersion true s r Hok.2)
        iframe HrbO Hvt
        simp only [apply.restSetVersion, ↓reduceIte, apply.RestM.putIn_bk, apply.RestM.putIn_mem, hnorm]
        iframe
      isplitl [Hbe]
      · iunfold clusterBeField; iexists mbl, lg'; iframe Hbe; iframe #; ipureintro; exact Hlg'nn
      iunfold membership.rcVerAppAt at Happ; icases Happ with ⟨-, Hgv⟩; iexists γcv, true; iframe HcvU Hgv
  isplitr
  · -- `UpdateAttributes`
    iintro !> %id %attr %cus %b %B %Pre %Q %Post %r !> %Φ ⟨Hcs, Hwt, Hrt, HBT, #Hcus, %Hin, HROr⟩ HΦ
    iunfold srvBkTie at HBT
    icases HBT with %HBd
    subst B
    iunfold roLensA at HRO
    ihave ⟨⟨Hown, Hcb⟩, Hback⟩ := HRO $$ %r HROr
    iunfold srvRestOwnAt at Hown
    icases Hown with ⟨HrbC, HrbO, ⟨Hmem, Hvt⟩, %Hok⟩
    iunfold clusterBeOnU at Hcb
    icases Hcb with ⟨Hbf, Happ⟩
    iunfold clusterBeField at Hbf
    icases Hbf with ⟨%mbl, %lg', %Hlg'nn, Hbe, #Hmbe, #Hmlg⟩
    obtain ⟨mm, hmm⟩ := Option.isSome_iff_exists.1 Hin
    have hmmid : mm.id = id := Hok.1 id mm hmm
    have hmem : r.mem !! id = some mm := hmm
    let a : apply.MemberAttrModel := ⟨id, attr.Name', cus⟩
    have hRM : ∀ lid ms rm, membership.rcStatic (GF := GF) Uc lid ms r.mem rm ⊢
        membership.rcStatic Uc lid ms (GMap.insert id (mm.withAttrs a) r.mem) rm := by
      intro lid ms rm
      unfold membership.rcStatic
      iintro %h
      ipureintro
      exact ⟨h.1, h.2.1, membership.allVoters_insert _ _ _ h.2.2 (h.2.2 id mm hmem)⟩
    have hmb : (r.bk.lookup go!"members").isSome = true :=
      Hok.2 _ (by simp [restBootBk])
    have hra : apply.restUpdateAttrs b a r =
        if b then ({ r with mem := r.mem.insert id (mm.withAttrs a) } : apply.RestM).putIn go!"members"
          (apply.memberKey id) (apply.memberEnc (mm.withAttrs a))
        else { r with mem := r.mem.insert id (mm.withAttrs a) } := by
      unfold apply.restUpdateAttrs
      rw [show r.mem.lookup a.memberID = some mm from hmm]
      try rfl
    have hid' : memIdOk (r.mem.insert id (mm.withAttrs a)) :=
      memIdOk_insert _ _ _ Hok.1 hmmid
    cases b
    · -- without `shouldApplyV3`: the members only
      simp only [apply.cPreC, apply.cPost, Bool.false_eq_true, ↓reduceIte] at hra ⊢
      wp_apply (hUA c (membership.rcStatic Uc) r.mem id mm attr cus false (DFrac.own 1)
          ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.schema.membershipBackend.ty, #mbl⟩
          iprop(True) iprop(True) hmem hRM) $$ [Hmem Hbe] as ⟨Hbe, Hmem, -⟩
      · iframe Hmem Hbe; iframe #
        simp only [Bool.false_eq_true, ↓reduceIte]
        try itrivial
      iapply HΦ
      iframe Hcs Hrt
      isplitr
      · iunfold srvBkTie; ipureintro; rfl
      ihave Hback := Hback $$ %(apply.restUpdateAttrs false ⟨id, attr.Name', cus⟩ r) %(restUpdateAttrs_alarm false ⟨id, attr.Name', cus⟩ r)
      iapply Hback
      rw [hra]
      iunfold clusterBeOnU
      isplitl [HrbC HrbO Hmem Hvt]
      · iunfold srvRestOwnAt
        iframe HrbC HrbO Hmem Hvt
        ipureintro; exact ⟨hid', Hok.2⟩
      iframe Happ
      iunfold clusterBeField; iexists mbl, lg'; iframe Hbe; iframe #; ipureintro; exact Hlg'nn
    · -- with `shouldApplyV3`: the member saved, by the server's saver
      simp only [apply.cPreC, apply.cPost, ↓reduceIte] at hra ⊢
      have hbk' : (apply.restUpdateAttrs true ⟨id, attr.Name', cus⟩ r).bk =
          apply.bkPut r.bk go!"members" (apply.memberKey (mm.withAttrs a).id) (apply.memberEnc (mm.withAttrs a)) := by
        refine (congrArg apply.RestM.bk hra).trans ?_
        simp only [apply.RestM.putIn_bk, apply.MemberM.withAttrs, hmmid]
      rw [hbk']
      icases Hcs with ⟨Hpre, Hrun, Hcl⟩
      ihave HrbP := backend.rbOwnIn_part (GF := GF) kb.γB membership.clusterBkts r.bk $$ HrbC
      wp_apply (hUA c (membership.rcStatic Uc) r.mem id mm attr cus true (DFrac.own 1)
          ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.schema.membershipBackend.ty, #mbl⟩
          iprop(Pre ∗ mvcc.api.hookRun Pk f Pre Q (backend.rtHeldBL kb.γB kb.P kb.be) ∗
            backend.rbCloseS kb.γB Pk Q Post Pr membership.clusterBkts r.bk
              (apply.bkPut r.bk go!"members" (apply.memberKey (mm.withAttrs a).id) (apply.memberEnc (mm.withAttrs a))) ∗
            apply.bkWT kb ∗ apply.bkRT kb ∗ backend.rbPart kb.γB membership.clusterBkts r.bk)
          iprop(Post ∗ apply.bkRT kb ∗ backend.rbOwnIn kb.γB membership.clusterBkts
            (apply.bkPut r.bk go!"members" (apply.memberKey (mm.withAttrs a).id)
              (apply.memberEnc (mm.withAttrs a))))
          hmem hRM) $$ [Hmem Hbe Hpre Hrun Hcl Hwt Hrt HrbP] as ⟨Hbe, Hmem, Hq⟩
      · iframe Hmem Hbe
        iframe #
        simp only [↓reduceIte]
        iframe Hpre Hrun Hcl Hwt Hrt HrbP
        iintro %m
        iunfold membership.beSaveOk
        iintro !> %Φ' !> ⟨⟨Hpre', Hrun', Hcl', Hwt', Hrt', HrbP'⟩, Hm⟩ HΦ'
        -- (I-L; D67 lead 24) the installed writer's close, spent by the saver at the backend contract's `Pr`
        wp_apply (hMSM.2 mbl lg' kb Pk f Pre Q Post membership.clusterBkts r.bk m (mm.withAttrs a) W Pr
            (Or.inl (Or.inl rfl)) hmb Hhas.1) $$ [Hpre' Hrun' Hcl' Hwt' Hrt' HrbP' Hm] as ⟨HPost, Hrt', HrbC', Hm⟩
        · iframe Hpre' Hrun' Hcl' Hwt' Hrt' HrbP' Hm
          iframe #
          ipureintro; exact ⟨Hlg'nn, Hfn⟩
        iapply HΦ'
        iframe
      try simp only [↓reduceIte]
      icases Hq with ⟨HPost, Hrt, HrbC⟩
      iapply HΦ
      isplitl [HPost]
      · ileft; iexact HPost
      iframe Hrt
      isplitr
      · iunfold srvBkTie; ipureintro; rfl
      ihave Hback := Hback $$ %(apply.restUpdateAttrs true ⟨id, attr.Name', cus⟩ r) %(restUpdateAttrs_alarm true ⟨id, attr.Name', cus⟩ r)
      iapply Hback
      rw [hra]
      iunfold clusterBeOnU
      isplitl [HrbC HrbO Hmem Hvt]
      · have hbk : ∀ m, ¬ membership.clusterBkts m →
            r.bk.lookup m = (({ r with mem := r.mem.insert id (mm.withAttrs a) } : apply.RestM).putIn
              go!"members" (apply.memberKey id) (apply.memberEnc (mm.withAttrs a))).bk.lookup m := by
          intro m hm
          simp only [apply.RestM.putIn_bk, apply.bkPut]
          rw [GMap.lookup_insert_ne _ _ (fun h => hm (by subst h; exact Or.inl (Or.inl rfl)))]
        iapply srvRestOwn_put secured M kb.γB c r _ hbk hid' (restPresent_putIn _ _ _ _ Hok.2)
        iframe HrbO
        ihave Hvt := membership.clusterVerTie_mono (GF := GF) c (apply.clusterVerIn_putMembers r.bk
          (apply.memberKey id) (apply.memberEnc (mm.withAttrs a))) $$ Hvt
        simp only [apply.RestM.putIn_bk, apply.RestM.putIn_mem]
        subst hmmid
        iframe
      iframe Happ
      iunfold clusterBeField; iexists mbl, lg'; iframe Hbe; iframe #; ipureintro; exact Hlg'nn
  · -- `SetDowngradeInfo`
    iintro !> %dg %di %b %B %Pre %Q %Post !> %Φ ⟨Hcs, Hwt, Hrt, HBT, Hdg, %Hdt, HRWr⟩ HΦ
    -- (I-L; D67 lead 24) the write right's update of the contract's `Pr`
    icases HRWU $$ HRWr with ⟨HRWr, #HUpd⟩
    iunfold srvBkTie at HBT
    icases HBT with %HBd
    subst B
    iunfold rwLens at HRW
    ihave ⟨⟨Hrw, Hcb⟩, Hback⟩ := HRW $$ HRWr
    iunfold srvClusterRW at Hrw
    icases Hrw with ⟨%rb, Hrb, %Hpres⟩
    iunfold clusterBeOnU at Hcb
    icases Hcb with ⟨Hbf, Happ⟩
    iunfold clusterBeField at Hbf
    icases Hbf with ⟨%mbl, %lg', %Hlg'nn, Hbe, #Hmbe, #Hmlg⟩
    have hcl : (rb.lookup go!"cluster").isSome = true := Hpres _ (Or.inr rfl)
    cases b
    · -- without `shouldApplyV3`: the slot only
      simp only [apply.cPre, apply.cPost, Bool.false_eq_true, ↓reduceIte]
      wp_apply (hSD c (membership.rcStatic Uc) dg di false (DFrac.own 1)
          ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.schema.membershipBackend.ty, #mbl⟩
          iprop(True) iprop(True) Hdt) $$ [Hdg Hbe] as ⟨Hbe, -⟩
      · iframe Hdg Hbe; iframe #
        simp only [Bool.false_eq_true, ↓reduceIte]
        try itrivial
      iapply HΦ
      iframe Hcs Hrt
      isplitr
      · iunfold srvBkTie; ipureintro; rfl
      iapply Hback
      iunfold clusterBeOnU
      iframe Happ
      isplitl [Hrb]
      · iunfold srvClusterRW; iexists rb; iframe Hrb; ipureintro; exact Hpres
      iunfold clusterBeField; iexists mbl, lg'; iframe Hbe; iframe #; ipureintro; exact Hlg'nn
    · -- with `shouldApplyV3`: the record saved, by the server's saver
      simp only [apply.cPre, apply.cPost, ↓reduceIte]
      wp_apply (hSD c (membership.rcStatic Uc) dg di true (DFrac.own 1)
          ⟨go.GoType.PointerType go_etcd_io.etcd.server.v3.storage.schema.membershipBackend.ty, #mbl⟩
          iprop(srvApi.csContractA Pk f Pre Q Post (backend.rtHeldBL kb.γB kb.P kb.be) ∗ apply.bkWT kb ∗ apply.bkRT kb ∗
            backend.rbPart kb.γB membership.clusterBkts rb)
          iprop(Post ∗ apply.bkRT kb ∗ backend.rbOwnIn kb.γB membership.clusterBkts
            (apply.bkPut rb go!"cluster" apply.clusterDowngradeKey (version.downgradeJson di))) Hdt)
        $$ [Hdg Hbe Hcs Hwt Hrt Hrb] as ⟨Hbe, Hq⟩
      · iframe Hdg Hbe
        iframe #
        simp only [↓reduceIte]
        iframe Hcs Hwt Hrt Hrb
        iunfold membership.beSaveDgOk
        iintro !> %Φ' !> ⟨⟨Hcs', Hwt', Hrt', Hrb'⟩, #Hd⟩ HΦ'
        ihave HU0 := HUpd $$ %membership.clusterBkts %rb
          %(apply.bkPut rb go!"cluster" apply.clusterDowngradeKey (version.downgradeJson di))
        wp_apply (hMSD mbl kb Pk f Pre Q Post membership.clusterBkts rb dg DFrac.discard di W Pr
            (Or.inr rfl) hcl Hhas.2) $$ [Hcs' Hwt' Hrt' Hrb' HU0] as ⟨HPost, Hrt', HrbC', -⟩
        · iframe HU0 Hcs' Hwt' Hrt' Hrb'
          iframe #
          try (ipureintro; exact Hfn)
        iapply HΦ'
        iframe
      try simp only [↓reduceIte]
      icases Hq with ⟨HPost, Hrt, HrbC⟩
      iapply HΦ
      isplitl [HPost]
      · ileft; iframe HPost
      iframe Hrt
      isplitr
      · iunfold srvBkTie; ipureintro; rfl
      iapply Hback
      iunfold clusterBeOnU
      iframe Happ
      isplitl [HrbC]
      · iunfold srvClusterRW
        iexists _
        isplitl [HrbC]
        · iapply backend.rbOwnIn_part; iexact HrbC
        ipureintro
        intro m hm
        simp only [apply.bkPut]
        by_cases he : go!"cluster" = m
        · subst he; rw [GMap.lookup_insert]; rfl
        · rw [GMap.lookup_insert_ne _ _ he]; exact Hpres m hm
      iunfold clusterBeField; iexists mbl, lg'; iframe Hbe; iframe #; ipureintro; exact Hlg'nn

end lemmas

end EtcdGrove
end Perennial
