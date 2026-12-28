/-
Proof of `Spec/go_etcd_io/etcd/server/v3/etcdserver/api/v3rpc/maintenanceServer__Status.lean`
(`maintenance.go:270-305`). Lean-first; #101 items 4 and 10 (d4-status-srv, 2026-12-21).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.maintenanceServer__Status
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.InvLeaseRead
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.ServerKV
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbRespHeaderIntro
public import Proof.go_etcd_io.etcd.api.v3.etcdserverpb.PbStatusResponse
public import Proof.errors.NewVar
public import Proof.go_etcd_io.etcd.api.v3.version.PkgInit
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.header__fill
public import Spec.github_com.Masterminds.semver.v3.Version__String

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode EtcdPb go_etcd_io.etcd.server.v3.etcdserver.api
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.api.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]

set_option maxHeartbeats 3200000 in
theorem v3rpc.maintenanceServer.Status.wp_proof
    (hFill : v3rpc.header.fill.spec (GF := GF) (hG := hG))
    (hVerStr : semver.Version.String.spec (GF := GF) (hG := hG)) :
    v3rpc.maintenanceServer.Status.spec (GF := GF) := by
  intro ms s va A cid mid L ctx r P
  wp_start as ⟨#Hf, #Hhdr, HR, HP, #Hcall⟩
  ihave #Hhdr' := Hhdr
  iunfold v3rpc.hdrIs at Hhdr'
  icases Hhdr' with ⟨%revf, -, -, -, -, -, #Hst⟩
  iunfold v3rpc.raftStatusOk at Hst
  icases Hst with ⟨#HTerm, #HLead⟩
  iunfold v3rpc.maintStatusFields at Hf
  icases Hf with ⟨#Hrg, #Hbg, #Hcs, #Hcg, #Ha, #Hvs, #Hva⟩
  iunfold v3rpc.statusCallee at Hcall
  icases Hcall with ⟨#Hci, #Hai, #Hbe, #Hlrn, #Hcfg, #Hsv, #Hdg, #Hal⟩
  ihave #Pver : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.api.v3.version $$ []
  · iPkgInit
  ihave #Hvi : iprop(globalAddr go_etcd_io.etcd.api.v3.version.Version ↦□ go!"3.8.0-alpha.0" ∗
      (∃ o6 : GoString, globalAddr go_etcd_io.etcd.api.v3.version.V3_6 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 6) o6) ∗
      globalAddr go_etcd_io.etcd.api.v3.version.MinClusterVersion ↦□ go!"3.0.0" ∗
      (∃ o7 o8 : GoString,
        globalAddr go_etcd_io.etcd.api.v3.version.V3_7 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 7) o7 ∗ globalAddr go_etcd_io.etcd.api.v3.version.V3_8 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 8) o8) ∗
      (∃ o5 : GoString, globalAddr go_etcd_io.etcd.api.v3.version.V3_5 ↦□ go_etcd_io.etcd.api.v3.version.verOf (W64 3) (W64 5) o5) ∗
      (∃ av : GoString, globalAddr go_etcd_io.etcd.api.v3.version.APIVersion ↦□ av) ∗
      (∃ gs : GoString, globalAddr go_etcd_io.etcd.api.v3.version.GitSHA ↦□ gs)) $$ []
  · iapply isPkgInit_access $$ Pver
  icases Hvi with ⟨#HVer, -⟩
  ihave #Perr : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
  · iPkgInit
  ihave Hei : (go_etcd_io.etcd.server.v3.etcdserver.errors.errorsInit : IProp GF) $$ []
  · iapply isPkgInit_access $$ Perr
  icases Hei with ⟨-, #HNV, -⟩
  ihave #HvNL := errorsNewVars_mem (X := go_etcd_io.etcd.server.v3.etcdserver.errors.ErrNoLeader)
    (m := go!"etcdserver: no leader")
    (by simp [go_etcd_io.etcd.server.v3.etcdserver.errors.errorsMsgs]) $$ HNV
  iunfold errorsNewVar at HvNL
  icases HvNL with ⟨%xe, #HeNL, #HErrNL⟩
  ihave #Psv : isPkgInit (PROP := IProp GF) pkg_id.github_com.Masterminds.semver.v3 $$ []
  · iPkgInit
  wp_auto
  ihave %Hvn := typedPointsto_not_null _ _ _ $$ «$r0»
  iStructNamed «$r0»
  -- the header's hidden fields frozen now (its unknown fields nil), for its `hdrRoC` after `fill`
  ihave Hnil : (slice.nil ↦* ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  imod pbMsg_alloc etcdserverpb.ResponseHeader «$r0_ptr» _ _ slice.nil [] ⊤ (ufWire_nil _)
    $$ [state sizeCache unknownFields Hnil] with #Hpbh
  · iframe
  ihave Hwh : v3rpc.hdrW «$r0_ptr» $$ [ClusterId MemberId RaftTerm LeaderId]
  · iunfold v3rpc.hdrW
    isplitr
    · ipureintro; exact Hvn
    iexists _, _, _, _
    iframe
  imod (v3rpc.hdrRev_in ⊤ A.revR «$r0_ptr» _) $$ [Revision HR] with ⟨Hin, Hkeep⟩
  · iframe
  wp_apply (hFill _ s A cid mid «$r0_ptr» _) $$ [Hwh Hin] as ⟨Hfl, %r', Hout⟩
  · iframe; iframe #
  ihave ⟨HR, %dqr, Hrev, -⟩ := v3rpc.hdrRev_out A.revR «$r0_ptr» _ r' $$ [Hkeep Hout]
  · iframe
  -- the header frozen: its filled fields read-only (`hdrRoC_of_frozen`)
  iunfold v3rpc.hdrFilled at Hfl
  icases Hfl with ⟨-, %ht, %hl, Hcid, Hmid, Hrft, Hldr⟩
  ipersist Hcid; ipersist Hmid; ipersist Hrft; ipersist Hldr; ipersist Hrev
  ihave #Hhdr2 : EtcdPb.hdrRoC «$r0_ptr» ⟨cid, mid, r', ht, hl, []⟩ $$ []
  · iapply (EtcdPb.hdrRoC_of_frozen «$r0_ptr» _ rfl)
    isplitr
    · ipureintro; exact Hvn
    unfold EtcdPb.hdrFields
    iframe #
  (try wp_auto)
  -- the callees take the header's revision resource with `P`
  ihave HP : iprop(A.revR ∗ P) $$ [HR HP]
  · iframe
  wp_apply HLead $$ [] as %ld -
  (try wp_auto)
  wp_apply Hci $$ HP as %ci HP
  (try wp_auto)
  wp_apply Hai $$ HP as %ai HP
  (try wp_auto)
  wp_apply HTerm $$ [] as %tm -
  (try wp_auto)
  wp_apply Hbe $$ HP as %b1 ⟨HP, %be1, %Hb1, #Hsz1⟩
  subst b1
  iunfold v3rpc.beSizesOk at Hsz1
  icases Hsz1 with ⟨#HSize1, -⟩
  (try wp_auto)
  wp_apply HSize1 $$ [] as %dbs -
  (try wp_auto)
  wp_apply Hbe $$ HP as %b2 ⟨HP, %be2, %Hb2, #Hsz2⟩
  subst b2
  iunfold v3rpc.beSizesOk at Hsz2
  icases Hsz2 with ⟨-, #HSizeU⟩
  (try wp_auto)
  wp_apply HSizeU $$ [] as %dbu -
  (try wp_auto)
  wp_apply Hlrn $$ HP as %lrn ⟨HP, %HL⟩
  (try wp_auto)
  wp_apply Hcfg $$ HP as %cfg HP
  (try wp_auto)
  -- the header's location, shadowed by the response's allocation
  rename_i hp
  generalize hrp : «$r0_ptr» = rp
  generalize hdp : «$v10_ptr» = dp
  -- the literal's `DowngradeInfo{Enabled: false}`, frozen now
  ihave %Hdn := typedPointsto_not_null _ _ _ $$ «$v10»
  iStructNamed «$v10»
  ipersist Enabled; ipersist TargetVersion
  ihave Hnil : (slice.nil ↦* ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  imod pbMsg_alloc etcdserverpb.DowngradeInfo dp _ _ slice.nil [] ⊤ (ufWire_nil _)
    $$ [state sizeCache unknownFields Hnil] with #Hpbd
  · iframe
  ihave #Hd0 : EtcdPb.optDowngradeInfo dp (some ⟨false, [], []⟩) $$ []
  · simp only [EtcdPb.optDowngradeInfo]
    iunfold EtcdPb.downgradeInfoRoC
    isplitr
    · ipureintro; exact Hdn
    isplitr
    · iunfold EtcdPb.downgradeInfoCells, EtcdPb.downgradeInfoFields
      iframe #
    iframe Hpbd
    ipureintro; exact ufWire_nil _
  iclear Enabled TargetVersion Hpbd
  -- the response: its hidden fields and the fields `Status` never writes again, frozen
  ihave %Hrn := typedPointsto_not_null _ _ _ $$ «$r0»
  iStructNamed «$r0»
  ipersist Header; ipersist Version; ipersist DbSize; ipersist Leader; ipersist RaftIndex
  ipersist RaftTerm; ipersist RaftAppliedIndex; ipersist DbSizeInUse; ipersist IsLearner
  ihave Hnil : (slice.nil ↦* ([] : List w8) : IProp GF) $$ []
  · iapply ownSlice_nil
  imod pbMsg_alloc etcdserverpb.StatusResponse rp _ _ slice.nil [] ⊤ (ufWire_nil _)
    $$ [state sizeCache unknownFields Hnil] with #Hpb
  · iframe
  ihave Hes : (slice.nil ↦* ([] : List GoString) : IProp GF) $$ []
  · iapply ownSlice_nil
  ihave Hcap : ownSliceCap GoString slice.nil (DFrac.own 1) $$ []
  · iapply ownSliceCap_nil
  -- `if resp.DbSizeQuota == 0 { resp.DbSizeQuota = storage.DefaultQuotaBytes }`
  wp_if_destruct
  all_goals (try wp_auto)
  -- `ms.vs.GetStorageVersion()`, its `String()` if not nil
  all_goals wp_apply Hsv $$ HP as %sv ⟨HP, Hsvr⟩
  all_goals (try wp_auto)
  all_goals wp_if_destruct
  all_goals icases Hsvr with (%Hsn | ⟨%Hsnn, %x, #Hx⟩)
  all_goals (try (exfalso; exact Hsnn rfl))
  all_goals (try (exfalso; exact Hif Hsn))
  all_goals (try wp_auto)
  all_goals (try (wp_apply hVerStr))
  all_goals (try wp_auto)
  -- `ms.vs.GetDowngradeInfo()`, copied into a fresh `pb.DowngradeInfo` if not nil
  all_goals wp_apply Hdg $$ HP as %d ⟨HP, Hdr⟩
  all_goals (try wp_auto)
  all_goals wp_if_destruct
  all_goals icases Hdr with (%Hdnl | ⟨%tv, %en, Hd, %Hen⟩)
  all_goals (try (exfalso; exact Hif Hdnl))
  all_goals (try (ihave %Hdnn := typedPointsto_not_null _ _ _ $$ Hd; exact (Hdnn rfl).elim))
  all_goals (try iStructNamed Hd)
  all_goals (try wp_auto)
  all_goals (try iclear Enabled TargetVersion)
  -- the copy frozen
  all_goals (try (
    ihave %Hd2n := typedPointsto_not_null _ _ _ $$ «$r0»
    iStructNamed «$r0»
    ipersist Enabled; ipersist TargetVersion
    ihave Hnil : (slice.nil ↦* ([] : List w8) : IProp GF) $$ []
    · iapply ownSlice_nil
    imod pbMsg_alloc etcdserverpb.DowngradeInfo «$r0_ptr» _ _ slice.nil [] ⊤ (ufWire_nil _)
      $$ [state sizeCache unknownFields Hnil] with #Hpbd2
    · iframe
    ihave #Hd1 : EtcdPb.optDowngradeInfo «$r0_ptr» (some ⟨en, tv, []⟩) $$ []
    · simp only [EtcdPb.optDowngradeInfo]
      iunfold EtcdPb.downgradeInfoRoC
      isplitr
      · ipureintro; exact Hd2n
      isplitr
      · iunfold EtcdPb.downgradeInfoCells, EtcdPb.downgradeInfoFields
        iframe #
      iframe Hpbd2
      ipureintro; exact ufWire_nil _
    iclear Enabled TargetVersion Hpbd2 Hd0))
  -- `if resp.Leader == raft.None`: `ErrNoLeader.Error()` appended to `Errors`
  all_goals wp_if_destruct
  all_goals (try wp_auto)
  all_goals (try (
    wp_apply HErrNL
    wp_apply wp_slice_literal (V := GoString) [go!"etcdserver: no leader"]
    isplitr
    · ipureintro; rfl
    iintro %sl1 ⟨Hsl1, -⟩
    wp_apply wp_slice_append $$ [$Hes $Hcap $Hsl1] as %es1 ⟨Hes, Hcap, -⟩
    (try wp_auto)))
  -- `for _, a := range ms.a.Alarms() { resp.Errors = append(resp.Errors, a.String()) }`
  all_goals wp_apply Hal $$ HP as %asl ⟨HP, %ps, %dqa, Hasl, #Hstr⟩
  all_goals (try wp_auto)
  all_goals ihave %Hsll := ownSlice_len $$ Hasl
  all_goals (repeat (irename : ("_" ∷ True : IProp GF) => Htriv; iclear Htriv))
  all_goals (
    ihave IH : iprop(∃ (n : w64) (es : GoSlice) (errs : List GoString) (pa : Loc),
        "i" ∷ i_ptr ↦ n ∗ "Ha" ∷ a_ptr ↦ pa ∗
        "Errors" ∷ rp.[etcdserverpb.StatusResponse, go!"Errors"] ↦ es ∗
        "Hes" ∷ es ↦* errs ∗ "Hcap" ∷ ownSliceCap GoString es (DFrac.own 1) ∗
        "Hasl" ∷ asl ↦*{dqa} ps ∗
        "%Hn" ∷ ⌜0 ≤ sint.Z n ∧ sint.Z n ≤ (ps.length : Int)⌝) $$ [i a Errors Hes Hcap Hasl]
    · iexists W64 0, _, _, _
      simp only [named]
      iframe
      ipureintro
      constructor <;> word)
  -- the answer is frozen at the end (persisting its owned fields needs an update)
  all_goals iapply wp_fupd
  all_goals wp_for IH
  all_goals wp_if_destruct
  -- an alarm: `a.String()` appended
  all_goals (try (
    have Hlt : sint.nat n < ps.length := by word
    obtain ⟨p0, Hp0⟩ : ∃ p0, ps[sint.nat n]? = some p0 := ⟨_, List.getElem?_eq_getElem Hlt⟩
    have Hbnd : 0 ≤ sint.Z n ∧ sint.Z n < sint.Z asl.len := ⟨Hn.1, Hif⟩
    rw [ite_eq_left Hbnd]
    wp_apply wp_load_slice_index asl (sint.Z n) ps dqa p0 Hn.1 $$ [Hasl] as Hasl
    · iframe; ipureintro; exact Hp0
    (try wp_auto)
    ihave #Hs0 := BigSepL.bigSepL_lookup (Φ := fun _ p => v3rpc.alarmStrOk (GF := GF) p) Hp0 $$ Hstr
    iunfold v3rpc.alarmStrOk at Hs0
    wp_apply Hs0 $$ [] as %str -
    wp_apply wp_slice_literal (V := GoString) [str]
    isplitr
    · ipureintro; rfl
    iintro %sl1 ⟨Hsl1, -⟩
    wp_apply wp_slice_append $$ [$Hes $Hcap $Hsl1] as %es' ⟨Hes, Hcap, -⟩
    (try wp_auto)
    wp_for_post
    iframe
    iexists n + W64 1, es', _, p0
    simp only [named]
    iframe
    ipureintro
    constructor <;> word))
  -- the response frozen, in every branch alike
  all_goals (
    ihave ⟨%ld', #Leader⟩ : iprop(∃ l : w64,
        rp.[etcdserverpb.StatusResponse, go!"Leader"] ↦□ l) $$ []
    · iexists _; iexact Leader
    ihave ⟨%sv', StorageVersion⟩ : iprop(∃ v : GoString,
        rp.[etcdserverpb.StatusResponse, go!"StorageVersion"] ↦ v) $$ [StorageVersion]
    · iexists _; iexact StorageVersion
    ihave ⟨%q', DbSizeQuota⟩ : iprop(∃ q : w64,
        rp.[etcdserverpb.StatusResponse, go!"DbSizeQuota"] ↦ q) $$ [DbSizeQuota]
    · iexists _; iexact DbSizeQuota
    ihave ⟨%pd, %dc, DowngradeInfo, #Hdc, %Hdis⟩ : iprop(∃ (pd : Loc) (dc : DowngradeInfoC),
        rp.[etcdserverpb.StatusResponse, go!"DowngradeInfo"] ↦ pd ∗
        EtcdPb.optDowngradeInfo pd (some dc) ∗ ⌜dc.enabled = false⌝) $$ [DowngradeInfo]
    · iexists _, _
      iframe DowngradeInfo
      first
        | (iframe Hd0; ipureintro; rfl)
        | (iframe Hd1; ipureintro; exact Hen)
    imod (typedPointsto_dfractional (GF := GF) _ _).dfractional_persist _ $$ Errors with #Errors
    ipersist StorageVersion
    ipersist DowngradeInfo
    ipersist DbSizeQuota
    imod ownSlice_persist es _ errs $$ Hes with #Hes
    imodintro
    iapply HΦ
    icases HP with ⟨HR, HP⟩
    iframe HR HP
    isplitr
    · ipureintro; rfl
    iexists (⟨some ⟨cid, mid, r', ht, hl, []⟩, go!"3.8.0-alpha.0", dbs, ld', ci, tm, ai, errs, dbu, lrn,
      sv', q', some dc, []⟩ : StatusRespC)
    isplitl
    · iunfold statusRespRoC
      isplitr
      · ipureintro; exact Hrn
      isplitl
      · iunfold statusRespSubs
        iexists hp, pd, es
        iunfold statusRespFields
        simp only [EtcdPb.optHdr]
        iframe #
      iframe Hpb
      ipureintro; exact ufWire_nil _
    ipureintro
    exact ⟨⟨_, rfl, rfl, rfl⟩, HL, fun di h => by cases h; exact Hdis⟩)

end proof
end EtcdGrove
end Perennial
