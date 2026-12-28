module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeasePublish
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__applyEntryNormal
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NormalGrantOps
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.apply.GrantInstallLinked

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.etcd.server.v3.etcdserver
  _root_.Perennial.EtcdGrove.go_etcd_io.etcd.server.v3.storage

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}
variable [apkg_sem : go_etcd_io.etcd.server.v3.etcdserver.apply.Assumptions]

set_option hygiene false in
local macro "repack" : tactic => `(tactic| (
  iunfold srvApplyKVOn
  iexists ua
  isplitl [Hua]
  · iexact Hua
  isplitr
  · iexact Hb
  isplitr
  · iexact Happl
  isplitl [HKV]
  · iexact HKV
  isplitl [Hbo]
  · iexact Hbo
  isplitl [HRA]
  · iexact HRA
  isplitl [HAR]
  · iexact HAR
  isplitr [Hrdat]
  · iexists fv.w, RD
    iframe Hw Hwok' HRD
  iexact Hrdat))

set_option hygiene false in
local macro "trig_on" : tactic => `(tactic| (
  iright; iright
  iunfold waitTrig
  iintro %Ψ HR
  iunfold reqWaitRM at HR
  icases HR with ⟨%d', %rq', %γf', %F', #Hcl', #Hfl', %Hp'⟩
  obtain ⟨hd', hΨ, -⟩ := Hp'
  subst hΨ
  ihave %Hdd := idClaim_agree_entry ρ.ids id d' m.data γf' γf kid0 $$ Hcl' Hcl0
  obtain ⟨Hdd, Hγ, hpx⟩ := Hdd
  replace hpx := hpx.symm
  subst Hdd Hγ
  ihave #HfF := HfFo $$ %hpx
  ihave %HFF := floorAt_agree γf' F' F $$ Hfl' HfF
  subst HFF
  rw [hdec] at hd'
  cases hd'
  rw [resultΨM_true]
  iunfold resultΨOn
  iexists ar, x.log, sa, (kvLeases γr.kv A), (kvAlarms γr.kv.c0 A), (kvClaim γr.kv A)
  isplitr
  · ipureintro; rfl
  isplitl [HTr]
  · iexact HTr
  isplitl
  rotate_left
  · iexact HeW
  iunfold resultIsWOn
  isplitr
  · ipureintro; exact Har0
  iexists x, x', out
  iframe HRes Hcert HMint Hcx' Hrcx' HGA HVA
  isplitr
  · ipureintro
    first
      | exact ⟨Hstep0.1, Hstep0.2, rfl, Hwvf hpx, Htie, HnsT⟩
      | exact ⟨apply.applyStepCl_of (by assumption) Hstep0.1, Hstep0.2, rfl, Hwvf hpx, Htie, HnsT⟩
  isplitr
  · ipureintro; exact HaOn
  isplitr [HAu]; rotate_left
  · isplitr
    · iexact HtA
    isplitr
    · iexact HpR
    isplitr
    · iexact HqA
    iframe HAu
    ipureintro; exact Hwfl
  iunfold appliedWit
  iexists m.index
  rw [Hrd]
  iframe Hcm HLpre Hmono
  iapply boot_lt_index_inv γr.raft A m Htyp hiA
  iframe HrIg HAm))


set_option hygiene false in
local macro "tail_skipG" : tactic => `(tactic| (
  wp_apply_core (wp_ci_getOpt (qo := qo) (Rw := TRow.triv) hC _ γ ci b rt { st with p := m.index } Hp
      (links γr k0 ρ.lw) (nops.move γ γr k0 ρ.lw)) $$ [Hst Hbe Hrtm] [-]
  · iframe Pci Hci Hinv Hst Hbe Hrtm
    ileft; ipureintro; exact stLoaded_self_k0 γ st hld
  iintro ⟨Hst, Hbe, Hrtm⟩
  (try wp_auto)
  wp_apply hGI e m
  · iexact He
  (try wp_auto)
  rw [decide_eq_true hce]
  (try wp_auto)
  wp_apply hGI e m
  · iexact He
  wp_apply hGT e m
  · iexact He
  (try wp_auto)
  obtain ⟨hlp, hle, hlpend⟩ := stLoaded_fields γ { st with p := m.index }
  wp_apply_core (wp_ci_advanceOpt (qo := qo) (Rw := TRow.triv) hS _ γ ci (stLoaded γ { st with p := m.index }) m.index m.term rt
      (by rw [hlpend]; exact Hp) (by rw [hlp]; exact Int.le_refl _)
      (by rw [ciEff_stLoaded]; exact hce) (links γr k0 ρ.lw)
      (nops.advance γ γr k0 ρ.lw _ _)) $$ [Hst Hrtm] [-]
  · iframe Pci Hci Hinv Hst Hrtm
    iright; imodintro; iapply (hCIK.2 _ _ _ _ _ _); iexact HcpT
  iintro Hst Hrtm
  (try wp_auto)
  iapply HΦ
  iframe Hbe Hrtm Hlr Hgr Hmr HFS HKV
  (try simp only [↓reduceIte])
  iframe Happ
  (try iframe Htok)
  iexists st.eff
  have hfin : { stLoaded γ { st with p := m.index } with k := m.index } =
      ({ k := m.index, p := m.index, eff := st.eff, pending := false } : ApplyState) := by
    unfold stLoaded; split <;> simp [Hp]
  rw [hfin] at *
  iexact Hst))


set_option hygiene false in
local macro "tail_doneG" : tactic => `(tactic| (
  wp_apply_core (wp_ci_getOpt (qo := qo) (Rw := TRow.triv) hC _ γ ci b rt ⟨m.index, m.index, m.index, false⟩ rfl
      (links γr k0 ρ.lw) (nops.move γ γr k0 ρ.lw)) $$ [Hst Hbe Hrtm] [-]
  · iframe Pci Hci Hinv Hst Hbe Hrtm
    ileft; ipureintro; intro h; exact absurd h hi0
  iintro ⟨Hst, Hbe, Hrtm⟩
  (try wp_auto)
  wp_apply hGI e m
  · iexact He
  (try wp_auto)
  rw [decide_eq_false (by unfold ciEff; rw [ite_eq_right hi0]; exact Int.lt_irrefl _)]
  (try wp_auto)
  iapply HΦ
  iframe Hbe Hrtm Hlr Hgr Hmr HFS HKV
  (try simp only [↓reduceIte])
  iframe Happ
  (try iframe Htok)
  iexists m.index
  have hfin : stLoaded γ ⟨m.index, m.index, m.index, false⟩ =
      ({ k := m.index, p := m.index, eff := m.index, pending := false } : ApplyState) := by
    unfold stLoaded; rw [ite_eq_right hi0]
  rw [hfin] at *
  iexact Hst))


set_option hygiene false in
local macro "tail_anyG" : tactic => `(tactic| (
  rcases hst1 with rfl | rfl
  · tail_doneG
  · tail_skipG))



theorem Apply_specGrant_win (h : apply.Apply.specGrant (GF := GF) (hG := hG)) :
  ∀ (lg e : Loc) (m : EntryModel) (ua w : GoInterface) (E : apply.AEnv GF) (wn : Option lease.LWin) (Ch : apply.KChan GF)
    (Pre Q Post : IProp GF) (x : apply.ApplyKV) (rq : apply.IRRModel) (g : apply.LeaseGrantModel) (id : w64) (RD : IProp GF)
    (K G : Option GName → w64 → IProp GF) (ot : Option GName) (F : mvcc.Log) (rs : apply.RestM)
    (T U : List w64) (cl : w64),
    apply.dispatchKind rq = .leaseGrant → rq.leaseGrant = some g →
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      apply.grantFor ua { E with win := wn } ∗ waitOk w RD K G ∗ RD ∗ K ot id ∗ zapLoggerOk lg ∗ entryAt e m ∗
      apply.grantToks (apply.grantGoes x.chain rq) E g T rs Pre Q Post ∗ Pre ∗ apply.applyKV { E with win := wn } Ch ua x ∗
      ⌜apply.irrDecodeLe m.data rq ∧ apply.irrId rq = some id ∧ apply.rqOk E.lm x.log rq⌝ ∗
      apply.grantPermRq E rq ∗ apply.ltHalf E T ∗ apply.everOwn E U ∗ apply.grantFresh E rq U ∗
      apply.revokeOwn E rq ∗ apply.applyTok E ∗ E.FS ∗ apply.ciSplit E Pre ∗
      E.RO rs ∗ apply.claimHalf E cl ∗ apply.lrOwn E ∗ apply.grantPayload E x.chain rq cl T }}
    (App (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.apply.Apply))
      (Val #lg)) (Val #e)) (Val #ua)) (Val #w)) (Val #true))
  {{ (ar : Loc) (id' : w64), RET (PairV #ar #id'); apply.claimHalf E (apply.claimNext cl rq true) ∗ apply.lrOwn E ∗ RD ∗ E.FS ∗ apply.applyTok E ∗ apply.bkRTOf E ∗
      apply.resultErrOk ar ∗ apply.resTrace ar ∗
      ⌜id' = id⌝ ∗
      ∃ (x' : apply.ApplyKV) (out : apply.ApplyOut), apply.applyKV { E with win := wn } Ch ua x' ∗
        apply.cPost true Pre Post (apply.dispatchKind rq ≠ .leasePrimary ∧ apply.applyNoEff rq true x x' T rs out) ∗
        apply.ltHalf E (apply.revokeIdsA rq true out (apply.grantIdsA rq true out T)) ∗
        apply.everOwn E (apply.grantIdsA rq true out U) ∗ apply.revokeOwn E rq ∗
        (∃ t : w64, ⌜apply.grantTTLOk rq t ∧
            ∀ o skip, out = .dispatched o skip → apply.grantTTLMt E.mt rq true o t⌝ ∗ E.RO (apply.revokeRestA T rq true out
          (apply.grantRestA t rq true out (apply.restOut rq true out rs)))) ∗
        ⌜apply.grantOutOkA x.chain rq true T out⌝ ∗ apply.grantResA E rq out ar ∗
        apply.opAnsRA E rq T rs out ar ∗
        ⌜apply.applyStepCl cl rq true x x' out ∧ apply.applyFloorOk rq true F x.log out⌝ ∗
        apply.applyResultIs rq true x.log ar out ∗ apply.applyAuthRes E.authMode x.chain rq true out ∗
        (⌜out.waived = false⌝ ∨ G ot id) }} := by
  intro lg e m ua w E wn Ch Pre Q Post x rq g id RD K G ot F rs T U cl
  exact h lg e m ua w { E with win := wn } Ch Pre Q Post x rq g id RD K G ot F rs T U cl

theorem EtcdServer.applyEntryNormal.wp_proofGrant [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt]
    (hGI : raftpb.Entry.GetIndex.spec (GF := GF) (hG := hG))
    (hGT : raftpb.Entry.GetTerm.spec (GF := GF) (hG := hG))
    (hC : consistentIndex.ConsistentIndex.spec (GF := GF) (hG := hG))
    (hS : consistentIndex.SetConsistentIndex.spec (GF := GF) (hG := hG))
    (hsh : mvcc.api.shapes.law (GF := GF) (hG := hG))
    (hAGrant : apply.Apply.specGrant (GF := GF) (hG := hG))
    (hIs : errors.Is.spec (GF := GF) (hG := hG))
    (hAG : v3alarm.AlarmStore.Get.spec (GF := GF) (hG := hG))
    (hLg : EtcdServer.Logger.spec (GF := GF) (hG := hG))
    (hZS : zap.String.spec (GF := GF) (hG := hG))
    (hZI : zap.Int64.spec (GF := GF) (hG := hG))
    (hZE : zap.Error.spec (GF := GF) (hG := hG))
    (hHB : go_humanize.Bytes.spec (GF := GF) (hG := hG))
    (hW : zap.Logger.Warn.spec (GF := GF) (hG := hG))
    (hGA : EtcdServer.GoAttach.spec (GF := GF) (hG := hG))
    (hMID : EtcdServer.MemberID.spec (GF := GF) (hG := hG))
    [mvccSem : go_etcd_io.etcd.server.v3.storage.mvcc.Assumptions]
    (hPers : mvcc.api.persistent.law (GF := GF) (hG := hG))
    (hReach : mvcc.api.mvccState_reachable.law (GF := GF) (hG := hG))
    (links : ReadNames → Nat → GName → TLink GF)
    (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF)
    {qo : Option Qp} {loan : Bool} (nops : NormalLinkOps (GF := GF) links qo loan)
    (gops : NormalGrantOps (GF := GF) links prs qo loan)
    (CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF := srvCIP)
    (Tripc : Cluster → w64 → w64 → w64 → IProp GF := srvCITriple0)
    (HkSp : ApplyNames → Loc → Cluster → (MetaCI → IProp GF) → GName → val → IProp GF := hookSpec)
    (TMsc : Cluster → TMFam GF := @metaTMR _ _ _ _ _)
    {TMsch : Cluster → ApplyNames → TMFam GF}
    [hHkP : ∀ γ ci cl TM lw f, Persistent (HkSp γ ci cl TM lw f)]
    (hCIK : ciKitOk (qo.getD (1 : Qp).half) CIPc Tripc HkSp := by exact ciKitOk_default _)
    (haccess : ∀ γ ci cl TM lw f, HkSp γ ci cl TM lw f ⊢
      ⌜loan = true → ∀ mm, TM mm ⊢ batchWrites lw γ.ph.q γ.ph.m0.1 ∗ (batchWrites lw γ.ph.q γ.ph.m0.1 -∗ TM mm)⌝
      := by intros; iintro -; ipureintro; intro h; cases h) :
    EtcdServer.applyEntryNormal.specGrant (GF := GF) (hG := hG) links prs qo CIPc Tripc HkSp (TMsc := TMsc) (TMsch := TMsch)
      (Chan := fun γ lw => { srvApi.srvChan γ lw with loan := loan }) := by
  intro s γ ci TM E ρ b e m st x γr k0 ot v A γa sa rt hM hrt0 hbt hdata0 rq0 g hdec0 hgr0 hg0
  have hGI := wp_entryAt_GetIndex hGI
  have hGT := wp_entryAt_GetTerm hGT
  wp_start as ⟨Hrtm, #Hsup, #HgrantC, #Hsrv, #Hewo, #Hreg, #He, Hst, Hbe, Hlr, Hgr, Hmr, HKV, Hwt, HFS, Hlc, Hawt, Hao, #HLv,
    #Hcm, Hka, HRS, %Hmc, #HAm, %HkA', %Hvi, %Hpo, Hv3, Htok⟩
  have HkA : uint.Z v = uint.Z γr.raft.ai0 + A.length ∧
      true = decide (uint.Z γr.kv.c0 < uint.Z m.index) :=
    ⟨HkA'.1, (decide_eq_true HkA'.2).symm⟩
  obtain ⟨Hp, Hok, Htyp, Hrb⟩ := Hpo
  iunfold srvRestM at HRS
  icases HRS with ⟨HRS, Hclh, Htag⟩
  ihave Htag := srvTag_mono E γr A (A ++ [m]) (List.prefix_append _ _) $$ Htag
  ihave #HsrvL := Hsrv
  ihave %hemt := isServerM_mt s γ ci TM E ρ γr (links γr k0 ρ.lw) (prs γr k0 γ.ph.ls) (CIP := CIPc γr.raft.raft.cl) (HkS := HkSp) (TMs := TMsc γr.raft.raft.cl) (TMh := TMsch γr.raft.raft.cl) $$ Hsrv
  iunfold srvGrantClose at HgrantC
  icases HgrantC with ⟨%hmt, %liG, #HleG, #HcloseG⟩
  rw [hemt] at hmt
  ihave Hclh : apply.claimHalf E (kvClaim γr.kv A) $$ [Hclh]
  · rw [← srvClaimM_true]; iexact Hclh
  have hAuthOn : E.authOn = true := by rw [apply.AEnv.authOn_eq, hM]; rfl
  wp_apply wp_with_defer as %defer defer
  ihave #HcpM := isServerM_ciPair _ _ _ _ _ _ _ A m (links γr k0 ρ.lw) (prs γr k0 γ.ph.ls) (CIP := CIPc γr.raft.raft.cl) (HkS := HkSp) (TMs := TMsc γr.raft.raft.cl) (TMh := TMsch γr.raft.raft.cl) $$ Hsrv HAm
  ihave #HcpT : □ Tripc γr.raft.raft.cl m.index m.term rt $$ []
  · imodintro; iunfold ciTripAt at Hsup; iapply Hsup; iexact HcpM
  iunfold isServerM at Hsrv
  icases Hsrv with ⟨%Hrd, #Hsci, #Hlp, ⟨%fv, #Hfv⟩, #Hat, #Hgen, -, -, -, #Hsite⟩
  ihave #Hat' := Hat
  iunfold srvAtomicsM at Hat'
  icases Hat' with ⟨#Hainv, -, #Hkvi⟩
  ihave #Hmono := appliedMono_of_invM s E γr $$ Hainv
  ihave #Huon := srvKVInvsM_uberOn _ _ _ $$ Hkvi
  ihave #Hkvi : srvKVInvs E γr $$ []
  · iapply srvKVInvsM_true; iexact Hkvi
  ihave #Hkvi' := Hkvi
  iunfold srvKVInvs at Hkvi'
  icases Hkvi' with ⟨#HkIg, -, #HrIg, #Htie0, #HsI, %Hktie, %HNx, -, #HwTie, %Hgate⟩
  have HwOk := Hktie.1
  have ⟨hNxP, hNxT, hCpP, hCpT⟩ := HwOk
  iunfold srvApplyKVOn at HKV
  icases HKV with ⟨%ua, Hua, #Hb, #Happl, HKV, Hbo, HRA, HAR, ⟨%w', %RD, #Hw', #Hwok', HRD⟩, Hrdat⟩
  imod srvApplyKVW_writer hPers hReach E HwOk ua x $$ HsI HKV with ⟨HKV, #Hcx, -, -, %Hwf⟩
  obtain ⟨_, -, Hlx⟩ := Hwf
  iunfold kvAppliedOn at Hka
  icases Hka with ⟨Hka, %Hxch0⟩
  icases kvAppliedLOn_cert _ _ _ _ $$ Hka with ⟨Hka, -, %Hxl⟩
  ihave Hka : kvAppliedOn γr.raft γr.kv A x sa (kvLeases γr.kv A) $$ [Hka]
  · iunfold kvAppliedOn; iframe Hka; ipureintro; exact Hxch0
  have hrs : ¬ revokeSkipped γr.kv.c0 (kvClaim γr.kv A) m :=
    not_revokeSkipped_of_dec hdec0 (by rw [hgr0.2.1]; decide)
  imod kv_applied_step_on_ns E γr A m x sa _ (kvEntryOn_len _ _ sa x _ m Hok Hlx) hrs
    $$ Hkvi Hka HAm with ⟨%Hpe, Hka⟩
  obtain ⟨Hpe, Hdet, Hxch, Hch0, Hxcr⟩ := Hpe
  ihave #Hkvi' := Hkvi
  iunfold srvKVInvs at Hkvi'
  icases Hkvi' with ⟨#HkI', -, #HrI', -, -, -, -, %Hrows', -⟩
  have hlmE : γr.kv.lm = E.lm := Hrows'.1
  have hpreE : γr.raft.pre = [] := Hrows'.2.1
  have Hpe : plainEntryOn E.lm m := by have h := Hpe; rw [hlmE] at h; exact h
  cap_facts
  have HaOn : x.chain.authOn = E.authOn := by
    rcases Hchd with h | h <;> rw [h] <;> cases E.authOn <;> rfl
  imod (kvInvOn_keysA γr (A ++ [m])) $$ HkI' HrI' HAm with %HkeysA
  icases kvAppliedLOn_nx _ _ _ _ HkeysA $$ Hka with ⟨Hka, #Hkc⟩
  icases kvAppliedLOn_cert _ _ _ _ $$ Hka with ⟨Hka, -, %HkE⟩
  have hKm : kvModel γr.kv (A ++ [m]) = (kvEntryOn γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m).2.1 := by
    unfold kvModel; rw [← HkE]
  have hidE : (kvEntryOn γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m).2.1 = x.log →
      kvModel γr.kv (A ++ [m]) = kvModel γr.kv A := fun h => by
    unfold kvModel; rw [← HkE, ← Hxl]; exact h
  have hiA : uint.Z m.index = uint.Z γr.raft.ai0 + A.length + 1 := by omega
  iunfold srvFieldsAtM at Hfv
  icases Hfv with ⟨#Hlg, #Hlgnn, #Hw, #Hwok, %HE, %HEo, #Hhook, #Hlv, #Hlok, #Hfc, #Has, #Hcl,
    #Hrc, #HquoF, #Hlgmu, #HmidF, #Hlead, #Het, #Htm, #Hnot, #Halm⟩
  ihave ⟨%Hnn, %d, #Hfd, #Hds⟩ := entryAt_fields _ _ $$ He
  ihave %Hdlen := ownSlice_len _ _ _ $$ Hds
  ihave #Pnot : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.pkg.v3.notify $$ []
  · iPkgInit
  ihave #Pcfg : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.config $$ []
  · iPkgInit
  ihave #Papp : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply $$ []
  · iPkgInit
  ihave #Perr : isPkgInit (PROP := IProp GF) pkg_id.errors $$ []
  · iPkgInit
  ihave #Palm : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.api.v3alarm $$ []
  · iPkgInit
  ihave #Pzap : isPkgInit (PROP := IProp GF) pkg_id.go_uber_org.zap $$ []
  · iPkgInit
  ihave #Phum : isPkgInit (PROP := IProp GF) pkg_id.github_com.dustin.go_humanize $$ []
  · iPkgInit
  ihave #Pci : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.cindex $$ []
  · iPkgInit
  ihave #Prpb : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.raft.v3.raftpb $$ []
  · iPkgInit
  ihave #Perrs : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.errors $$ []
  · iPkgInit
  iunfold lessorOk at Hlok
  icases Hlok with ⟨%li, %Hli, #HPromote, -, -⟩
  · -- the entry `i = p + 1`, above `ci`
    icases Hv3 with ⟨Happ, %Hv3, %Hcep⟩
    obtain ⟨hi, hlt, hce, hld⟩ := Hv3
    have hi0 : m.index ≠ W64 0 := by intro h; rw [h] at hlt; simp at hlt
    have hv : uint.Z γr.kv.c0 < uint.Z m.index := of_decide_eq_true HkA.2.symm
    ihave HtokA := srvTokRights_next γr.raft E _ m.index hce $$ Htok
    wp_auto
    wp_if_destruct
    · -- no data: processed with no writes
      icases HtokA with ⟨Htok, -⟩
      have hnil : m.data = [] := by
        apply List.eq_nil_of_length_eq_zero; rw [Hdlen.1, Hif]; rfl
      exact absurd hnil hdata0
    · -- data: the applier, in one critical section after the hook, or without writes
      iunfold isServerCI at Hsci
      icases Hsci with ⟨#Hcif, #Hci, #Hinv, -⟩
      have hpre : st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
          uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st := ⟨Hp, hi, hlt, hce, hld⟩
      have hdata : m.data ≠ [] := by
        intro h; apply Hif
        have h1 := Hdlen.1; rw [h] at h1; simp only [List.length_nil] at h1
        have h2 := Hdlen.2
        have h1' : (sint.Z d.len).toNat = 0 := h1.symm
        have h3 : sint.Z d.len = 0 := by omega
        word
      obtain ⟨rq, hdecL, ⟨id0, hid⟩, hrq, hdk⟩ := Hok.resolve_left hdata
      have hdec := hdecL.1
      icombine Hw Hw' gives %Hweq
      subst Hweq
      imod (srvApplyKVW_push hPers hReach E _ HEo.2.2.1.2.1 HwOk ua x _
          (kvEntryOn_extends γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m)) $$ [HKV]
        with ⟨%wn, %Hwn, HKV⟩
      · iframe HsI HwTie HKV
        iintro %_ !>
        rw [HNx]; iexact Hkc
      obtain ⟨HEP, HEf, HEnn⟩ := HE
      ihave %hRow := haccess γ ci γr.raft.raft.cl TM ρ.lw _ $$ Hhook
      have he : entryWaitOk ρ E m = iprop((∀ (rq : apply.IRRModel) (id : w64),
            ⌜m.data ≠ [] ∧ apply.irrDecode m.data = some rq ∧ apply.irrId rq = some id⌝ -∗
              ∃ (γf : GName) (k : IdKey),
                id ↪[ρ.ids.issued]□ (some (m.data, γf, k) : Option IdClaimV) ∗
                idRegdAt ρ.ids k id) ∗
            ∃ L : List EntryModel, srvRLogLb ρ.raft L ∗ ⌜m ∈ L ∧ attrEntryOk ρ.raft.raft.cfg m⌝) := by
        unfold entryWaitOk; rw [ite_eq_left Htyp]
      ihave #Hewo' : iprop((∀ (rq : apply.IRRModel) (id : w64),
            ⌜m.data ≠ [] ∧ apply.irrDecode m.data = some rq ∧ apply.irrId rq = some id⌝ -∗
              ∃ (γf : GName) (k : IdKey),
                id ↪[ρ.ids.issued]□ (some (m.data, γf, k) : Option IdClaimV) ∗
                idRegdAt ρ.ids k id) ∗
            ∃ L : List EntryModel, srvRLogLb ρ.raft L ∗ ⌜m ∈ L ∧ attrEntryOk ρ.raft.raft.cfg m⌝) $$ []
      · rw [← he]; iexact Hewo
      icases Hewo' with ⟨#Hewc, %Lw, #HLw, %HmLw'⟩
      have HmLw := HmLw'.1
      ihave ⟨%γf, %kid0, #Hcl0, -⟩ := Hewc $$ %rq %id0 %(⟨hdata, hdec, hid⟩)
      ihave #Hgen' := Hgen
      iunfold srvGenAt at Hgen'
      icases Hgen' with ⟨%gidg, -, #Hidg⟩
      ihave Hfl : iprop(|={⊤}=> ∃ F : mvcc.Log, srvApi.kvLogLb E.γs F ∗
          (⌜kid0 = ρ.ids.key⌝ -∗ floorAt γf F)) $$ []
      · by_cases hpx : kid0 = ρ.ids.key
        · ihave #Hcl0o : idClaim ρ.ids id0 m.data γf $$ []
          · iunfold idClaim; rw [← hpx]; iexact Hcl0
          imod idClaim_fact ρ.ids gidg (srvFloorFact E) id0 m.data γf ⊤ (by simp)
            $$ Hidg Hcl0o with Hff
          icases Hff with >#Hff
          iunfold srvFloorFact at Hff
          iunfold srvFloorFacts at Hff
          icases Hff with ⟨%F, #HfF, #HcF⟩
          imodintro
          iexists F
          iunfold srvApi.kvLogLb
          iframe HcF
          iintro -
          iexact HfF
        · ihave HcF : iprop(|==> srvApi.kvLogLb E.γs ([] : mvcc.Log)) $$ []
          · iunfold srvApi.kvLogLb; iapply monoListLbOwn_nil
          imod HcF with #HcF
          imodintro
          iexists []
          iframe HcF
          iintro %hpx'
          exact absurd hpx' hpx
      imod Hfl with ⟨%F, #HcF, #HfFo⟩
      ihave Hai : (go_etcd_io.etcd.server.v3.etcdserver.apply.applyInit : IProp GF) $$ []
      · iapply isPkgInit_access $$ Papp
      icases Hai with ⟨-, -, #Hev⟩
      ihave ⟨%f, %Hfb, HRS, HLt, #HGI, #HRq, HEv⟩ := srvRestMB_open E γr A $$ HRS
      have heq : rq0 = rq := Option.some.inj (hdec0.symm.trans hdec)
      subst rq0
      have hgr := hgr0
      ihave #Hgrant : apply.grantFor ua { E with win := wn } $$ []
      · ihave #Hb' := Hb
        iunfold srvUberBase at Hb'
        icases Hb' with ⟨%au, %le, -, #Hle, #Hbase, -⟩
        icombine Hle HleG gives %hle
        subst le
        iapply apply.grantFor_of_base hsh ua au liG E _ wn $$ [$Papp $Hbase $HcloseG]
      have hg := hgr.2
      have HnaK : apply.dispatchKind rq ≠ .alarm := by rw [hg.1]; decide
      have HchA := HchNA rq hdec HnaK
      have hna : apply.needAdminPermission rq = false := hg.2.1
      have hkv' : apply.isKVKind (apply.dispatchKind rq) = false := by rw [hg.1]; rfl
      have hpG : plainOrCmpG E.lm rq := Or.inr (Or.inl hgr)
      icases HtokA with ⟨Htok, -⟩
      have hrq' : apply.rqOk E.lm x.log rq :=
        hrq.resolve_right (not_or.2 ⟨fun h => adminKindOk_nonGrant rq h hg.1, fun h => (authQueryOk_other rq h).2.2.1 hg.1⟩)
      ihave HFSE : E.FS $$ [HFS]
      · rw [HEo.1]; iexact HFS
      ihave #HSp : apply.ciSplit E iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
          applyBackend γ ci b ∗ lendRead ρ.lw false ∗ ⌜st.pending = false ∧ m.index = st.p + 1 ∧
            uint.Z st.p < uint.Z m.index ∧ uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
          □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw) $$ []
      · iunfold apply.ciSplit
        iintro !> ⟨Hst', Happ', Hrtm', Hbe', Hl', %Hf', #Hct', Hu'⟩
        iexists iprop(applyThreadOpt γ qo st ∗ applyBackend γ ci b ∗ ciRaftTerm γ.ci rt), ciEff γ st.k
        iframe Hst' Hbe' Hrtm'
        isplitr
        · ipureintro; rw [HEo.2.1]; exact ⟨qo.getD (1 : Qp).half, st, b, rt, by rw [applyThreadOpt_eq_Q], Hp, hld, rfl⟩
        iintro ⟨Hst', Hbe', Hrtm'⟩
        iframe Hst' Happ' Hrtm' Hbe' Hct' Hl' Hu'
        ipureintro; exact Hf'
      have hkeepM : kvEntryOn γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m =
          (sa, x.log, kvTable γr.kv.c0 x.chain (kvLeases γr.kv A) m) :=
        kvEntryOn_grant _ _ _ m rq hdec hg
      icases srvBeOwnLent_poolQ s E $$ Hbo with ⟨%dB, %Hd, #Hbro, Hpl, Hrt, HlhB, HubB, Hq, Hbo⟩
      ihave ⟨Hlro, Hlrb⟩ := srvLrOwn_lend s γ ci TM E ρ γr dB Hd (links γr k0 ρ.lw) (prs γr k0 γ.ph.ls) (CIP := CIPc γr.raft.raft.cl) (HkS := HkSp) (TMs := TMsc γr.raft.raft.cl) (TMh := TMsch γr.raft.raft.cl) $$ HsrvL Hgr Hq
      imod nops.nxT γ st γr ρ.lw E k0 A m hiA hpre.2.1 hpre.2.2.1 $$ Hinv Hlp HAm HlhB Hst with ⟨HlhB, Hst, #HnxT⟩
      ihave #HnxE : iprop(□ E.NxT (kvEntryOn γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m).2.1) $$ []
      · rw [srvEnvOk_nxT HEo]; simp only [ReqNames.raft, Hrd]; rw [← hKm]; imodintro; iexact HnxT
      ihave Hwt := srvWT_at E dB Hd $$ Hwt
      ihave #HbhB : srvBeHooked s γ ci γr.raft.raft.cl E (PrW := prs γr k0 γ.ph.ls) (TMs := TMsc γr.raft.raft.cl) (TMh := TMsch γr.raft.raft.cl) $$ []
      · icases Halm with ⟨-, #Hbh, -⟩; iexact Hbh
      ihave %HPrB := srvBeHooked_prB $$ HbhB
      ihave #Hrl : srvRaftLogInv γr.raft $$ []
      · ihave #Hat' := Hat
        iunfold srvAtomicsM at Hat'
        icases Hat' with ⟨-, -, #Hkvi⟩
        ihave #Hkvi' : srvKVInvs E γr $$ []
        · iapply srvKVInvsM_true; iexact Hkvi
        iunfold srvKVInvs at Hkvi'
        icases Hkvi' with ⟨-, -, #H, -⟩; iexact H
      iunfold srvBeHooked at HbhB
      icases HbhB with ⟨%Bh, %bhh, %lghh, %gxh, %Hbhp, -⟩
      obtain ⟨HtieB, -, -, -, -, -, -, -, hbn, hbP, -⟩ := Hbhp
      have hBh : Bh = dB := (srvBkTie_inj dB Bh (Hd.symm.trans HtieB)).symm
      subst Bh
      have hTt0 : appliedTableM γr (A ++ [m]) =
          dispatchTable x.chain rq true (appliedTableM γr A) := by
        rw [appliedTableM_snoc_chain γr A m x.chain (not_revokeSkipped_of_dec hdec (by rw [hg.1]; decide)) HxchP Hch0,
          kvEntryOn_grant _ _ _ m rq hdec hg]
        simp only
        rw [kvTable_dec _ _ _ m rq Htyp hdata hdec, ← HkA.2, appliedTableM_true_eq]
      icases srvTag_split E γr (A ++ [m])
        (apply.grantGoes x.chain rq = true ∧ apply.grantIdsOk (srvIds E (appliedTableM γr A).ids) g.id g.ttl)
        $$ Htag with ⟨Htag, Hskip⟩
      ihave Hhk : apply.grantToks (apply.grantGoes x.chain rq) E g (srvIds E (appliedTableM γr A).ids) (apply.restLeasesWith f (srvIds E (appliedTableM γr A).ids)
          (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A)))
        iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗
          ⌜st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
            uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
                □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw)
        iprop(hookDone γ TM ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
          ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw)
        iprop((applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
          applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw) ∗ srvTag E γr (A ++ [m])) $$ [Hwt Hrt Htag]
      · iunfold apply.grantToks
        rw [Hd]
        iintro %B HT
        iunfold srvBkTie at HT
        icases HT with %hB
        subst B
        iframe Hwt Hrt
        isplitr
        · iunfold srvBkTie; ipureintro; rfl
        isplitr
        · rw [HEP]
          iapply (hookAt_runOpt (Tripc γr.raft.raft.cl) _ qo rfl γ ci γr.raft.raft.cl TM ρ.lw E.f dB st m.index m.term rt b (unbumpWit ρ.lw) (apply.bkRd dB) HEnn
            (fun hr => ⟨hbn, hbP, hbt dB Hd, rfl⟩))
          iapply (hCIK.1 _ _ _ _ _ _); rw [← HEf]; iexact Hhook
        · iunfold apply.grantClV
          iapply srvTag_plan E γr (A ++ [m]) _ _ _ _ _ ?_
          · intro _ hok id
            have hgE : E.lg = true := apply.AEnv.lg_true_of_lm hgr.1
            rw [srvIds_lg E _ hgE] at hok ⊢
            change id ∈ (appliedTableM γr (A ++ [m])).ids ↔ _
            rw [hTt0]
            unfold dispatchTable
            rw [ite_eq_right (by rw [hg.1]; decide), chainTable_grant x.chain rq g _ hg.1 hg0,
              ite_eq_left ⟨hok.1, (leaseGrantOk_iff _ _ _).2 hok.2⟩]
            simp [LeaseTable.ids]
          iframe Htag HAm
          simp only [HPrB, HEP]
          iintro %hok
          -- a grant let through: no `NOSPACE` alarm, the entry seen as it is
          have hnsF : nsAt γr.kv A = false := by
            cases h : nsAt γr.kv A with
            | false => rfl
            | true =>
              have h1 := hok.1
              rw [HxchC, h] at h1
              simp [apply.alarmChain, apply.grantGoes] at h1
          ihave Hc := (gops.close γ TM γr ρ.lw E k0 A m st ci b rt hiA hpre rq Htyp hdata hdec hgr hv
            (by rw [Hch0]; rfl) (by rw [hpreE, List.nil_append]; exact capEntry_noAlarm _ _ m hnsF) hmt hemt dB (apply.restLeasesWith f (srvIds E (appliedTableM γr A).ids)
              (restModelAt γr.kv.c0 γr.raft.raft.boot k0 (γr.raft.pre ++ A))) hRow) $$ [ ]
          · iframe Hinv Hlp Hrl HAm
          iapply Hc $$ %g %hg0 %(hok.2)
      ihave Htt : apply.applyTok (GF := GF) E $$ [Hmr]
      · iunfold apply.applyTok; iexact Hmr
      (try wp_auto)
      ihave Hrv : apply.revokeOwn E rq $$ []
      · rw [apply.revokeOwn_nonRevoke E rq (by rw [hg.1]; decide)]; itrivial
      imod kv_entry_grantFresh_on γr.raft γr.kv A m $$ HkI' HrI' HAm with %Hgf
      ihave ⟨%U, HEv, #HGf, %HUok⟩ := srvEver_applyPre E γr.kv A m rq Htyp hdata hdec hpG hlmE Hgf
        $$ [$HGI $HEv]
      ihave #Hgpq := srvGrantIf_permPG E rq hpG $$ HGI
      have hfixG : E.GrantEv = srvGrantEv γr.kv ∧ E.GrantTtlEv = srvGrantTtlEv γr.kv := by
        have HEo2 := HEo
        obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hfix⟩ := HEo2
        exact ⟨by rw [hfix.gev, ← Hrd], by rw [hfix.gtev, ← Hrd]⟩
      imod kv_grantEvs_on γr.raft γr.kv A m rq hdec hg.1 Htyp hdata $$ HkI' HrI' HAm with Hgev
      ihave Hge : apply.grantPayload E x.chain rq (kvClaim γr.kv A) (srvIds E (appliedTableM γr A).ids) $$ [Hgev]
      · unfold apply.grantPayload
        iintro %g %hgq %hok
        rw [hfixG.1, hfixG.2]
        iapply Hgev $$ %g %hgq
        ipureintro
        intro hrev
        have hlg : E.lg = true := apply.AEnv.lg_true_of_lm (by rw [← hlmE, hrev]; decide)
        rw [srvIds_lg E _ hlg, appliedTableM_true, hpreE, List.nil_append] at hok
        have e1 := hTt0
        rw [appliedTableM_true, appliedTableM_true, hpreE, List.nil_append, List.nil_append] at e1
        rw [e1]
        unfold dispatchTable
        rw [ite_eq_right (by rw [hg.1]; decide), chainTable_grant x.chain rq g _ hg.1 hgq,
          ite_eq_left ⟨hok.1, (leaseGrantOk_iff _ _ _).2 hok.2⟩]
        exact List.mem_append_right _ (List.mem_singleton_self _)
      wp_apply Apply_specGrant_win hAGrant fv.lg e m ua fv.w E wn { srvApi.srvChan γ ρ.lw with loan := loan }
          iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗
            ⌜st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
              uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
          □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw)
          iprop(hookDone γ TM ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
            ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw)
          iprop((applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
            applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw) ∗ srvTag E γr (A ++ [m])) x rq g id0 RD
          (fun ot id => waitRegdOpt ρ.wait id ot) (fun ot id => waitGoneOpt ρ.wait id ot) ot F
          _ _ U (kvClaim γr.kv A) hg.1 hg0 $$ [Hclh Hlro Hst Happ Hrtm Hbe HlhB HubB HKV Htt HRD HFSE HRS HLt Hhk HEv Hrv Hge] as %ar %id
            ⟨Hclh, Hlro, HRD, HFS, Htt, Hrt, #Har, HTr, %Hid, %x', %out, HKV, Hout, HLt, HEv, -, HRS, %Hgo, HGr, HVr,
              %Hstep0, HRes, -, #Hdel⟩
      · iframe Hgrant Hwok' HRD He HKV Htt HFSE HSp HRS Hhk HLt HEv HGf Hrv Hgpq Hclh Hlro Hge
        isplitr
        · iunfold entryRegd at Hreg
          ihave ⟨#Hr1, -⟩ := Hreg $$ %rq %id0 %(⟨hdec, hid⟩)
          iexact Hr1
        isplitr
        · iexact Hlgnn
        iframe Hst Happ Hrtm Hbe HlhB HubB HcpT
        ipureintro; exact ⟨hpre, hdecL, hid, hrq'⟩
      ihave HKV := srvApplyKVW_of E wn ua x' Hwn.1 $$ HKV
      have HnSk : ¬ apply.claimSkips (kvClaim γr.kv A) rq true := (apply.not_claimSkips_kind (by rw [hg.1]; decide))
      replace Hstep0 := And.intro (apply.applyStep_of_Cl HnSk Hstep0.1) Hstep0.2
      have hkeep := applyStep_grant rq hg true x x' out Hstep0.1
      have hc' := hkeep.1
      have hmod : (sa, x'.log, kvTable γr.kv.c0 x.chain (kvLeases γr.kv A) m) =
          kvEntryOn γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m := by
        rw [hkeepM, hkeep.2]
      have Htie : authTie sa x.log (kvLeases γr.kv A) rq out :=
        authTie_nonAuthKV sa x.log _ rq out (by rw [hg.1]; rfl)
      ihave #HqA : apply.authQueryAr ar rq sa out $$ []
      · iapply (apply.authQueryAr_other ar rq sa out (authQueryOf_none_of_eq rq hg.1 (by decide)))
      ihave #HpR : putRejTie ar rq sa out $$ []
      · iapply (putRejTie_nonPut ar rq sa out (by rw [hg.1]; decide))
      ihave #HtA : adminTieAr ar rq sa (adminNext rq sa) out $$ []
      · iapply (adminTieAr_nonAdmin ar rq sa (adminNext rq sa) out hna)
      ihave HFS : srvFS s $$ [HFS]
      · rw [← HEo.1]; iexact HFS
      ihave ⟨HLt, HRS⟩ := revokeA_drop E rq _ out _ _ _ (by rw [hg.1]; decide) $$ [$HLt $HRS]
      ihave HEv := srvEver_grant E A m rq true out U Htyp hdata hdec (plainOrCmpG_lg E rq hpG) HUok
        $$ HEv
      ihave ⟨HGr, HRes, #Hgrq⟩ := grantReqA_of_res E rq true x.log ar out $$ [$HGr $HRes]
      ihave HRS : srvRestMB E γr k0 (A ++ [m]) $$ [HLt HRS HEv]
      · rw [show srvRestMB (GF := GF) E γr k0 (A ++ [m]) =
            srvRestTB E γr k0 (appliedTableM γr (A ++ [m])) (A ++ [m]) from rfl]
        iapply srvRestT_applyG E γr A m rq true x x' out f _ _ Htyp hdata hdec HkA.2 hTt0
          (by rw [hg.1]; decide) (fun _ => hgr) (fun r => restOut_grant rq true x x' out r hg Hstep0.1)
          Hstep0.1 Hfb
        iframe HGI HRq Hgrq HLt HRS HEv
        ipureintro; exact Hgo
      ihave #Plea : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease $$ []
      · iPkgInit
      ihave #HlI : (go_etcd_io.etcd.server.v3.lease.leaseInit : IProp GF) $$ []
      · iapply isPkgInit_access $$ Plea
      ihave HAu : authnArM true E ar rq out $$ []
      · iapply (authnArM_of_ne true E ar rq out (by rw [hg.1]; decide))
      ihave HGA0 := grantArM_of_resW E ar rq out $$ HGr
      ihave HVA0 := opArM_otherW E (kvLeases γr.kv A).ids (kvAlarms γr.kv.c0 A) ar rq out (by rw [hg.1]; decide) HnaK
      ihave Hj : iprop(|={⊤}=> ∃ st1 : ApplyState, applyThreadOpt γ qo st1 ∗
          ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗
          unbumpWit ρ.lw ∗ srvTag E γr (A ++ [m]) ∗ ⌜st1 = ⟨m.index, m.index, m.index, false⟩ ∨ st1 = { st with p := m.index }⌝) $$ [Hout Hskip]
      · ihave Hout := cPost_true_cases _ _ _ $$ Hout
        icases Hout with (⟨⟨Hst, Happ, Hrtm, Hbe, Hlh, Hub⟩, Htag⟩ | ⟨⟨Hst, Happ, Hrtm, Hbe, Hlh, -, -, Hub⟩, %Hne⟩)
        · imodintro; iexists _; iframe Hst Happ Hrtm Hbe Hlh Hub Htag; ipureintro; left; rfl
        · have hno := grant_no_write hg hg0 Hstep0.1 Hgo Hne.2
          ihave Htag := Hskip $$ %hno
          imod gops.skip γ st m.index γr ρ.lw E k0 A m rq Hp hi hlt hiA.symm Htyp hdata hdec hgr hv Hch0 g hg0
            (by rw [← HxchP]; exact hno) (hidE (by rw [hkeepM]))
            $$ Hinv Hlp HAm Hst with Hst
          imodintro; iexists _; iframe Hst Happ Hrtm Hbe Hlh Hub Htag; ipureintro; right; rfl
      imod Hj with ⟨%st1, Hst, Happ, Hrtm, Hbe, Hlh, Hub, Htag, %hst1⟩
      ihave ⟨Hgr, Hq⟩ := Hlrb $$ Hlro
      ihave Hrt := bkRTOf_srv E dB Hd $$ Hrt
      ihave Hbo := Hbo $$ Hpl Hrt Hlh Hub Hq
      iunfold apply.applyTok at Htt
      irename Htt => Hmr
      imod applyKV_writer hPers hReach E HwOk ua x' $$ HsI HKV with ⟨HKV, #Hcert, #Hcx', #Hrcx', %Hwf'⟩
      have Hlen : x'.log.length < 2 ^ 63 := by obtain ⟨_, -, h⟩ := Hwf'; omega
      have Hwfl : mvcc.LogWf' x'.log ∧ x'.log.length + 3 ≤ 2 ^ 63 := by
        obtain ⟨_, hr, h⟩ := Hwf'; exact ⟨(mvcc.api.reach_logWf _ hr).1, h⟩
      imod revAuth_step E x.log x'.log (applyStep_grow Hstep0.1) Hlen ⊤ $$ HRA with ⟨HRA, HMint⟩
      ihave Hka : kvAppliedLOn γr.raft γr.kv (A ++ [m]) (sa, x'.log, (kvTable γr.kv.c0 x.chain (kvLeases γr.kv A) m)) $$ [Hka]
      · rw [hmod]; iexact Hka
      ihave ⟨Hka, -, %Hafter⟩ := kvAppliedLOn_cert _ _ _ _ $$ Hka
      ihave ⟨Hka, #HkL⟩ := kvApplied_nextOn γr A m x' sa _ m.index hiA (hc'.trans (Hxch.trans HchA.symm))
        (crevOf_applyStepOn γr.kv A m rq true x x' out (fun hk => plainEntryOn_cmpOk Hpe Htyp hdata rq hdec hk)
          Htyp hdata hdec (decide_eq_true hv) Hstep0.1 Hxch Hxcr) $$ Hka
      imod srvAuthApplyResB_publish s ua E γa sa hM $$ Hb HAR with ⟨HAR, #HpA⟩
      ihave HRS : srvRestM E γr k0 (A ++ [m]) $$ [HRS Hclh Htag]
      · iunfold srvRestM
        rw [srvClaimM_snoc_req γr A m rq Htyp hdata hdec hv, srvClaimM_true]
        iframe HRS Hclh Htag
      icases srvRestM_floor E γr (A ++ [m]) m.index (by rw [List.length_append, List.length_singleton]; push_cast; omega) $$ [HRS HAm] with ⟨Hcq, #Hnf, HRSw⟩
      · iframe HRS HAm
      imod applied_predepositM s E γr v m.index x.log x'.log Hvi
        (applyStep_prefix rq true x x' out Hstep0.1) (srvClaimM γr (A ++ [m])) $$ Hainv Hao HLv HkL Hcq Hnf with ⟨Hpre, Hcq⟩
      ihave HRS := HRSw $$ Hcq
      imod srvApplyKVW_leasePublished E γr (A ++ [m]) hpreE $$ [HKV HRS HAm] with ⟨HKV, HRS, #HleasePub⟩
      · iframe HKV HRS HAm
      icases srvAppliedPre_log γr v m.index x'.log $$ Hpre with ⟨Hpre, #HLpre⟩
      ihave HKV : iprop(∃ (x'' : apply.ApplyKV) (out' : apply.ApplyOut) (sa'' : auth.AuthState),
          srvApplyKVOn s E ρ.wait γ ρ.lw x'' sa'' (srvBeOwnLent s E ρ.lw) { srvApi.srvChan γ ρ.lw with loan := loan } ∗ ⌜entryStep (srvClaimM γr A) m true x x'' out'⌝ ∗
          entryDelivered ρ.wait m ot out' ∗ srvAppliedPre γr v m.index x''.log ∗
          kvAppliedOn γr.raft γr.kv (A ++ [m]) x'' sa'' (kvLeases γr.kv (A ++ [m])) ∗ srvRestM E γr k0 (A ++ [m]))
          $$ [HKV Hua Hbo HRD HRA HAR Hrdat Hpre Hka HRS]
      · iexists x', out, sa
        iframe Hpre Hka HRS
        isplitl
        · repack
        isplitr
        · ipureintro; unfold entryStep; rw [ite_eq_right hdata]
          exact ⟨rq, id0, hdec, hid, apply.applyStepCl_of HnSk Hstep0.1⟩
        iunfold entryDelivered
        icases Hdel with (%Hwv | #Hg)
        · ileft; ipureintro; right; exact Hwv
        · iright; iexists rq, id0; iframe Hg; ipureintro; exact ⟨hdec, hid⟩
      (try wp_auto)
      wp_if_destruct
      · (try wp_auto)
        tail_anyG
      iunfold apply.resultErrOk at Har
      icases Har with (%Hnull | ⟨%err, #Herr, #HerrIs⟩)
      · exact absurd Hnull Hif
      have Har0 : ar ≠ null := Hif
      ihave HGA := HGA0 $$ %Har0
      ihave HVA := HVA0 $$ %Har0
      ihave Hei : (go_etcd_io.etcd.server.v3.etcdserver.errors.errorsInit : IProp GF) $$ []
      · iapply isPkgInit_access $$ Perrs
      icases Hei with ⟨⟨%ens, #Hens, %Hensp⟩, -⟩
      have HnsT : noSpaceTie (kvAlarms γr.kv.c0 A) rq out :=
        noSpaceTie_of_step _ rq x x' out HxchC Hstep0.1
      ns_test ({ srvApi.srvChan γ ρ.lw with loan := loan })
      iunfold waitInvM at Hwok
      icases Hwok with ⟨⟨%RD0, Hwok⟩, #Hwn⟩
      iunfold isWait at Hwok
      icases Hwok with ⟨%wi, %Hwi, -, #HTrig, -⟩
      subst Hid
      ihave #Hcl0a : idClaimAny ρ.ids id m.data γf $$ []
      · iunfold idClaimAny; iexists kid0; iexact Hcl0
      ihave #HeW : iprop(entryWitOn E ρ rq x.log sa (kvLeases γr.kv A) (kvAlarms γr.kv.c0 A) (kvClaim γr.kv A)) $$ []
      · iunfold entryWitOn
        iexists A ++ [m], A.length, m, id, γf
        simp only [ReqNames.raft, ReqNames.kv, Hrd]
        iframe HAm Hcl0a
        isplitr
        · ipureintro
          refine ⟨by simp, Htyp, hdec, hid, ?_, by rw [List.take_left' rfl], by rw [List.take_left' rfl]; simp [reqClaim, ReqNames.kv, Hrd]⟩
          rw [List.take_left' rfl, ← Hxl]
        have htk : (A ++ [m]).take (A.length + 1) = A ++ [m] := List.take_of_length_le (by simp)
        rw [htk]; iframe HleasePub
        isplitl
        · rw [← Hafter]
          iexact HpA
        unfold kvModel; rw [← Hafter]; iexact Hcert
      ihave #HT := HTrig $$ %id %(interface.mkOk (go.GoType.PointerType
        go_etcd_io.etcd.server.v3.etcdserver.apply.Result.ty) #ar)
      ihave %Hot := entryRegd_none_key ρ.wait ρ.ids m ot rq id γf kid0 ⟨hdec, hid⟩ $$ Hreg Hcl0
      -- `Trigger`'s premise for the result, whoever triggers (#89 piece F)
      ihave HP : trigPre ρ.wait (reqWaitRM ρ E) id (interface.mkOk (go.GoType.PointerType
          go_etcd_io.etcd.server.v3.etcdserver.apply.Result.ty) #ar) $$ [Hdel HRes HTr HMint HAu HGA HVA]
      · iunfold trigPre
        icases Hdel with (%Hwv | #Hg)
        · have Hwvf : kid0 = ρ.ids.key → out.waived = false := fun _ => Hwv
          trig_on
        · cases ot with
          | some t => ileft; iexists t; iunfold waitGoneOpt at Hg; iexact Hg
          | none =>
            have Hwvf : kid0 = ρ.ids.key → out.waived = false := fun h => absurd h (Hot rfl hdata)
            trig_on
      ns_run tail_anyG

end proof

end EtcdGrove
end Perennial
