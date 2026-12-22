/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/membership/RaftCluster__Recover.lean`.
Lean-first (no Rocq counterpart); recover-proof, 2026-12-04 (until then an axiom, from D22 receiver epochs S8d,
2026-10-25). The mutex of the apply thread's share of the version slot (`clusterBeOn`'s `rcVerAppAt`), whose
invariant's members half joins the apply thread's (`clusterMem`) into the whole map; `UnsafeLoad` replaces the
four fields by the image's (`mem'` whole, no removed member, the version nil or accepted, no downgrade record);
`buildMembershipMetric`, `MustParse` of the server version, `MustDetectDowngrade` (the version accepted:
`clusterVersion_loaded`), `onSet = UpdateCapability`, the member loop's log lines and the local member's
learner metric, the version's log line and metric; the lock re-closed at the image's members (k0, ledger 2026-12-12: at the lock's own `U`, `clusterBeOnU`; the
URL clause and the size the premises', the local member kept through the old URL clause) with the version slot at whether a version was loaded (both halves of its ghost
variable, the lock's and the apply thread's), the apply thread's half of the members given back.
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__Recover
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__UnsafeLoad
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.RaftCluster__buildMembershipMetric
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.membership.setIsLearnerMetric
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.version.MustDetectDowngrade
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.UpdateCapability
public import Spec.github_com.Masterminds.semver.v3.MustParse
public import Spec.github_com.Masterminds.semver.v3.Version__String
public import Spec.go_etcd_io.etcd.api.v3.version.Cluster
public import Spec.github_com.prometheus.client_golang.prometheus.GaugeVec__With
public import Spec.go_etcd_io.etcd.client.pkg.v3.types.ID__String_ptr
public import Spec.go_uber_org.zap.Logger__Info
public import Spec.go_uber_org.zap.String
public import Spec.go_uber_org.zap.Strings
public import Spec.go_uber_org.zap.Bool
public import Proof.github_com.mit_pdos.etcd_grove.FirstCallee
public import Proof.github_com.Masterminds.semver.v3.Str
public import Proof.unicode.utf8.Valid
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RecoverLoad

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

set_option hygiene false in
/-- The member `vv`'s fields back into `memberAt vv 1 _`. -/
local macro "fold_member" : tactic => `(tactic| (
  ihave Hown : membership.memberAt (GF := GF) vv 1 ((mem' !! key).getD default)
    $$ [Hid Hpu Hil Hnm Hcu Hpus]
  · iunfold membership.memberAt
    isplitr; (ipureintro; exact Hmnn)
    iexists pu, cu; iframe; iframe #; ipureintro; exact Hpn))

set_option hygiene false in
/-- `memberAt vv 1 _` opened into its fields. -/
local macro "open_member" : tactic => `(tactic| (
  iunfold membership.memberAt at Hown
  icases Hown with ⟨-, %pu, %cu, Hid, Hpu, Hil, Hnm, Hcu, Hpus, #Hcus, %Hpn⟩))

set_option hygiene false in
/-- A log line of the member loop: the field strings, the slice literal, `Info`. -/
local macro "log_line" : tactic => `(tactic| (
  repeat' (first_callee
    | "String" => (wp_apply wp_IDStr _ _ _ $$ [Hid] as %_ ⟨Hid, -⟩; iframe #; iexact Hid)
    | "String" => (wp_apply wp_IDStr $$ [] as %_ ⟨-, -⟩; iframe #)
    | "zap.String" => (wp_apply wp_String as %_ -)
    | "zap.Strings" => (wp_apply wp_Strings as %_ -)
    | "zap.Bool" => (wp_apply wp_Bool as %_ -)
    | (wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field); isplitr; (ipureintro; rfl);
       iintro %_ ⟨-, -⟩)
    | "Info" => (wp_apply wp_Info $$ []; iexact Hlgok)
    | wp_auto)))

set_option hygiene false in
/-- `if c.version != nil`'s body: its log line and the version metric. -/
local macro "ver_block" : tactic => `(tactic| (
  (try wp_auto)
  wp_apply hVS _ DFrac.discard x $$ [] as -
  · iframe #
  have Hvs1 := semver.semverStr_render x
  wp_apply hVC as %cvs1 -
  wp_apply wp_String as %_ -
  wp_apply wp_slice_literal (V := go_uber_org.zap.zapcore.Field)
  isplitr; (ipureintro; rfl)
  iintro %_ ⟨-, -⟩
  (try wp_auto)
  wp_apply wp_Info $$ []
  · iexact Hlgok
  wp_apply hVS _ DFrac.discard x $$ [] as -
  · iframe #
  wp_apply hVC as %cvs2 %Hcvs2
  wp_apply wp_map_make1 (K := GoString) (V := GoString) as %lm Hlm
  wp_apply wp_mapInsert go.string lm _ go!"cluster_version" cvs2 $$ [Hlm] as Hlm
  · iexact Hlm
  wp_apply Hcvml.2 lm _ _ $$ [Hlm] as %g ⟨%gi, %Hg, #Hgset, -⟩
  · iframe Hlm; ipureintro
    exact (prometheus.labelMapOk_one _ _ (utf8Valid_of_ascii _ (Hcvs2 Hvs1)))
  subst Hg
  wp_auto
  wp_bind (App (Val #(methods gi.ty go!"Set" gi.v)) (Val #(W64 4607182418800017408)))
  iapply Hgset $$ %(W64 4607182418800017408) []
  · itrivial
  inext
  iintro -))

set_option hygiene false in
/-- The deferred `Unlock` with the lock invariant at the image's members, and the post. -/
local macro "finish" : tactic => `(tactic| (
  (try wp_auto)
  (try wp_method_call)
  (try wp_call)
  (try wp_auto)
  ihave Hmem : membership.memAt (GF := GF) c 1 ms' mem' $$ [Hmf Hmap Hmems]
  · iunfold membership.memAt; iexists mp; iframe; ipureintro; exact Hdom'
  icases membership.memAt_halve c _ _ $$ Hmem with ⟨Hmem, Hcm⟩
  wp_apply sync.Mutex.wp_Unlock $$ [Hlocked Hmem Hrf Hrm' Hvf Hslotw Hdgf]
  · iframe HrcM Hlocked
    inext
    iunfold membership.rcLockInv
    iexists ms', mem'
    iframe Hmem
    isplitr
    · ipureintro
      -- (k0, ledger 2026-12-12) the URL clause and the size from the premises
      refine ⟨?_, Hurl⟩
      rw [Hdom'.2]; exact Hsz'
    isplitr
    · ipureintro; exact Hvoters
    isplitr
    · iunfold membership.rcLocalIn; iexists lid; iframe Hlid; ipureintro
      rcases Hlidin with Hlidin | Hlidin
      · -- a local member of the old map: a member of `U` (the old URL clause), never removed
        right
        refine ⟨?_, by simp⟩
        have hm : (mem !! lid).isSome = true := by rw [← Hdom0.1, ← hsome]; exact Hlidin
        cases hml : mem !! lid with
        | none => rw [hml] at hm; cases hm
        | some mm => rw [Hsz.2 lid mm hml]; simp
      · right; exact Hlidin
    iexists rp'
    iframe Hrf Hrm'
    isplitl [Hvf Hslotw]
    · iapply Hslotw $$ Hvf
    · iunfold membership.rcDgSlot; iexists null; iframe Hdgf; ileft; ipureintro; rfl
  (try wp_auto)
  iapply HΦ
  isplitl [HclBe Happ]
  · iunfold clusterBeOnU; iframe
  iframe Hpool Htt HRB HTok Hvt
  iunfold membership.clusterMem; iexists ms'; iexact Hcm))

set_option maxHeartbeats 4000000 in
theorem membership.RaftCluster.Recover.wp_proof
    (hUL : membership.RaftCluster.UnsafeLoad.spec (GF := GF) (hG := hG))
    (hBMM : membership.RaftCluster.buildMembershipMetric.spec (GF := GF) (hG := hG))
    (hMP : semver.MustParse.spec (GF := GF) (hG := hG))
    (hMDD : version.MustDetectDowngrade.spec (GF := GF) (hG := hG))
    (hUC : api.UpdateCapability.spec (GF := GF) (hG := hG))
    (wp_learner : membership.setIsLearnerMetric.spec (GF := GF) (hG := hG))
    (wp_IDStr : types.ID.String_ptr.spec (GF := GF) (hG := hG))
    (wp_Info : zap.Logger.Info.spec (GF := GF) (hG := hG))
    (wp_String : zap.String.spec (GF := GF) (hG := hG))
    (wp_Strings : zap.Strings.spec (GF := GF) (hG := hG))
    (wp_Bool : zap.Bool.spec (GF := GF) (hG := hG))
    (hVS : semver.Version.String.spec (GF := GF) (hG := hG))
    (hVC : version.Cluster.spec (GF := GF) (hG := hG))
    (hGW : prometheus.GaugeVec.With.spec (GF := GF) (hG := hG)) :
    membership.RaftCluster.Recover.spec (GF := GF) (hG := hG) := by
  intro c d W Pk Pr r mem mem' U Himg Hurl Hsz' Hvoters Hcl Hm1 Hm2
  have hsome : ∀ {α : Type} (o : Option α), o ≠ none ↔ o.isSome = true := by
    intro α o; cases o <;> simp
  -- the callback `onSet`, kept a variable so that its local's allocation is of a `GoFunc`
  generalize hf : functions go_etcd_io.etcd.server.v3.etcdserver.api.UpdateCapability [] = fUC
  wp_start as ⟨#Hrc, HclBe, ⟨%lgc, #Hlgf, #Hlgok⟩, ⟨%cid, #Hcid⟩, #HB, Hpool, Htt, HRB,
    HTok, #Hnc, Hmem, Hvt⟩
  iunfold membership.clusterCid at Hcid
  -- the apply thread's share of the version slot: the lock at its name
  iunfold clusterBeOnU at HclBe
  icases HclBe with ⟨HclBe, %γcv, %b0, #HrcV, Hhalf⟩
  ihave #HrcM := HrcV
  iunfold membership.isRaftClusterV at HrcM
  ihave #Hsync : isPkgInit (PROP := IProp GF) pkg_id.sync $$ []
  · iPkgInit
  ihave #Hzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Htypes : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.client.pkg.v3.types $$ []
  · iPkgInit
  ihave #Hpsem : isPkgInit (PROP := IProp GF) pkg_id.github_com.Masterminds.semver.v3 $$ []
  · iPkgInit
  ihave #Hpver : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.version $$ []
  · iPkgInit
  ihave #Hpsver : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.version $$ []
  · iPkgInit
  ihave #Hppkg : isPkgInitSome (PROP := IProp GF)
      pkg_id.github_com.prometheus.client_golang.prometheus $$ []
  · iPkgInit
  ihave #Hvi : iprop(globalAddr go_etcd_io.etcd.api.v3.version.Version ↦□ go!"3.8.0-alpha.0" ∗
      (∃ o6 : GoString, globalAddr go_etcd_io.etcd.api.v3.version.V3_6 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 6) o6) ∗
      globalAddr go_etcd_io.etcd.api.v3.version.MinClusterVersion ↦□ go!"3.0.0" ∗
      (∃ o7 o8 : GoString,
        globalAddr go_etcd_io.etcd.api.v3.version.V3_7 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 7) o7 ∗ globalAddr go_etcd_io.etcd.api.v3.version.V3_8 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 8) o8) ∗
      (∃ o5 : GoString, globalAddr go_etcd_io.etcd.api.v3.version.V3_5 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 5) o5) ∗
      (∃ av : GoString, globalAddr go_etcd_io.etcd.api.v3.version.APIVersion ↦□ av)) $$ []
  · iapply isPkgInit_access $$ Hpver
  icases Hvi with ⟨#HVer, -⟩
  ihave Hmi : (go_etcd_io.etcd.server.v3.etcdserver.api.membership.membershipInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Hpkg
  icases Hmi with ⟨⟨%cvm, #Hcvmf, %Hcvml⟩, -⟩
  (try wp_auto)
  wp_apply wp_with_defer as %defer defer
  (try wp_auto)
  wp_method_call
  wp_call
  icases HrcM with ⟨%γHrcM, #HrcM⟩
  wp_apply sync.Mutex.wp_Lock $$ [$HrcM] as ⟨Hlocked, Hinv⟩
  iunfold membership.rcLockInv at Hinv
  icases Hinv with ⟨%ms0, %mem0, Hmem0, %Hsz, -, #Hloc, %rp, Hrf, -, Hslot, Hdg⟩
  iunfold membership.rcVerSlot at Hslot
  icases Hslot with ⟨%vp, %b', Hvp, Ha, Hsl⟩
  -- the field whole, and what the apply thread's half says: if the version is set, the image holds one
  ihave %Hvb : (⌜b' = true → vp ≠ null⌝ : IProp GF) $$ [Hsl]
  · icases Hsl with (%h | ⟨-, %x, #Hx, -⟩)
    · ipureintro; intro hb; rw [h.2] at hb; cases hb
    · ihave %hnn := typedPointsto_not_null _ _ _ $$ Hx
      ipureintro; exact fun _ => hnn
  iunfold membership.clusterVerTie at Hvt
  icases Hvt with ⟨%vpa, Hva, %Hkey⟩
  icases membership.rcVersion_join c vp vpa $$ [Hvp Hva] with ⟨%Hvv, Hvp⟩
  · iframe
  subst Hvv
  iunfold membership.rcDgSlot at Hdg
  icases Hdg with ⟨%dp, Hdgf, -⟩
  iunfold membership.rcLocalIn at Hloc
  icases Hloc with ⟨%lid, #Hlid, %Hlidin⟩
  -- the members map whole: the lock's half and the apply thread's
  iunfold membership.clusterMem at Hmem
  icases Hmem with ⟨%ms, Hmem⟩
  icases membership.memAt_join c ms0 ms mem0 mem $$ [Hmem0 Hmem] with ⟨%Hag, Hmem⟩
  · iframe
  obtain ⟨-, Hmeq⟩ := Hag
  subst Hmeq
  iunfold membership.memAt at Hmem
  icases Hmem with ⟨%mp0, Hmf, -, %Hdom0, -⟩
  (try wp_auto)
  -- `c.UnsafeLoad()`
  wp_apply (hUL c d W Pk Pr r mem' mp0 rp vp dp Himg Hcl Hm1 Hm2)
    $$ [HclBe Hpool Htt HRB HTok Hmf Hrf Hvp Hdgf]
    as ⟨HclBe, Hpool, Htt, HRB, HTok, ⟨%ms', Hmem'⟩, ⟨%rp', Hrf, Hrm'⟩, ⟨%v, Hvf, Hv⟩, Hdgf⟩
  · iframe #; iframe
  ihave %Hvk := membership.clusterVersion_loaded_iff r v $$ Hv
  ihave #Hv := membership.clusterVersion_loaded r mem' Himg v $$ Hv
  -- the field's halves: the lock's, and the apply thread's, tied to the image
  icases membership.rcVersion_halve c v $$ Hvf with ⟨Hvf, Hva⟩
  ihave Hvt : membership.clusterVerTie (GF := GF) c r $$ [Hva]
  · iunfold membership.clusterVerTie
    iexists v; iframe Hva; ipureintro; exact Hvk.1
  -- the version slot's ghost variable at whether a version was loaded (both shares), `true` if it was; the slot
  -- and the apply thread's share, ready for the end
  imod membership.rcVerSh_update γcv b' b0 (decide (v ≠ null))
    (fun hb => decide_eq_true (Hvk.2 (Hkey (Hvb hb)))) $$ [Ha Hhalf] with ⟨Ha, Hhalf⟩
  · iframe
  ihave Hslotw : membership.rcVersionAddr c ↦{DFrac.own (1 : Qp).half} v -∗ membership.rcVerSlot (GF := GF) c γcv $$ [Ha]
  · iintro Hvf
    iunfold membership.rcVerSlot
    iexists v, decide (v ≠ null)
    iframe Hvf Ha
    icases Hv with (%h | ⟨%x, #Hx, %hx⟩)
    · ileft; ipureintro; exact ⟨h, by simp [h]⟩
    · iright
      isplitr
      · ipureintro; simp [hx.1]
      · iexists x; iframe Hx; ipureintro; exact hx.2.2
  ihave Happ : iprop(∃ (γcv : GName) (b : Bool), membership.isRaftClusterV (GF := GF) c γcv U ∗
      membership.rcVerSh γcv b) $$ [Hhalf]
  · iexists γcv, decide (v ≠ null)
    iframe Hhalf HrcV
  iunfold membership.memAt at Hmem'
  icases Hmem' with ⟨%mp, Hmf, Hmap, %Hdom', Hmems⟩
  (try wp_auto)
  -- `c.buildMembershipMetric()`
  wp_apply hBMM $$ [$Hlid $Hmf $Hmap $Hrf $Hrm'] as ⟨-, Hmf, Hmap, Hrf, Hrm'⟩
  (try wp_auto)
  -- `sv := semver.MustParse(version.Version)`
  wp_apply hMP as %rr Hr
  icases Hr with (⟨%svp, %xs, %Hrv, #Hxs, %Hxsp⟩ | %Hbad)
  rotate_left
  · exact absurd (show apply.semverValid go!"3.8.0-alpha.0" by decide)
      (apply.not_semverValid_of_parse Hbad.1)
  obtain ⟨rfl, Hsvnn⟩ := Hrv
  (try wp_auto)
  -- `serverversion.MustDetectDowngrade(c.lg, sv, c.version)`
  wp_apply (hMDD lgc svp v xs) $$ []
  · iframe #
    icases Hv with (%h | ⟨%x, #Hx, %hx⟩)
    · ileft; ipureintro; exact h
    · iright; iexists x; iframe Hx; ipureintro; exact hx.2.1 xs Hxsp
  (try wp_auto)
  -- `onSet(c.lg, c.version)`: `api.UpdateCapability`
  subst hf
  wp_apply (hUC lgc v) $$ []
  · iframe #
    icases Hv with (%h | ⟨%x, #Hx, -⟩)
    · ileft; ipureintro; exact h
    · iright; iexists x; iexact Hx
  (try wp_auto)
  -- the member loop: the local member's learner metric and a log line for each member
  wp_func_lits
  wp_bind (App (App (Val (map.forRange _ _)) _) _)
  iapply wp_map_for_range (K := w64) (V := Loc) (fun (_ : List w64) (_ : Int) => iprop(
      (∃ x : Loc, m_ptr ↦ x) ∗ c_ptr ↦ c ∗
      [∗map] k ↦ m ∈ ms', membership.memberAt m 1 ((mem' !! k).getD default))) $$ Hmap
  iintro %keys -
  isplitl [m c Hmems]
  · iframe Hmems c; iexists _; iexact m
  isplitr
  · imodintro
    iintro %i %key %vv ⟨-, %Hvv⟩ ⟨⟨%x, m⟩, c, Hmems⟩
    icases (BigSepM.bigSepM_lookup_acc (PROP := IProp GF)
      (Φ := fun (k : w64) (m : Loc) => membership.memberAt (GF := GF) m 1
        ((mem' !! k).getD default)) Hvv).1 $$ Hmems
      with ⟨Hown, Hmclose⟩
    ihave %Hmnn := (show membership.memberAt (GF := GF) vv 1 ((mem' !! key).getD default) ⊢ ⌜vv ≠ null⌝ by
      unfold membership.memberAt; iintro ⟨%H, -⟩; ipureintro; exact H) $$ Hown
    open_member
    (try wp_auto)
    wp_if_destruct
    focus
      fold_member
      wp_apply wp_learner $$ [Hown] as Hown
      · iframe
      open_member
    all_goals
      (try wp_auto)
      log_line
      fold_member
      unfold forMapPostcondition
      iright; ileft
      isplitr
      · ipureintro; rfl
      iframe m c
      iapply Hmclose $$ Hown
  iintro ⟨-, c, Hmems⟩ Hmap
  (try wp_auto)
  -- `if c.version != nil`: its log line and metric
  wp_if_destruct
  all_goals icases Hv with (%Hvn | ⟨%x, #Hx, %Hxp⟩)
  all_goals (try (first | exact absurd Hvn Hif | exact absurd rfl Hxp.1 | exact absurd Hif Hxp.1))
  · finish
  · ver_block
    finish

end proof

end EtcdGrove
end Perennial
