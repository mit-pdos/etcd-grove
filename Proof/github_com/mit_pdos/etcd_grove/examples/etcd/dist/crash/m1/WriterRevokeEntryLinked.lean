module

public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeasePublish
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterGrantLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterRevokeNoWrite
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.RevokeServerLinked

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 6000000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver.cindex
  _root_.Perennial.EtcdGrove.go_etcd_io.etcd.server.v3.storage go_etcd_io.etcd.server.v3.etcdserver
  _root_.Perennial.EtcdGrove.go_etcd_io.etcd.server.v3 _root_.Perennial.go_etcd_io.etcd.pkg.v3 go_uber_org go_etcd_io.raft.v3

section linked
variable [GooseExts] [GooseSemantics] [GooseInterp] [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt] [HasExt idIssueExt]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

open etcd_dist.Skel
variable [ExtSemantics clockExt] [ClockSemOk] [HasExt clockExt] [HasExt reflectExt]

variable {lw : GName} {Ch : apply.KChan GF} {γA : ApplyNames} {γr0 : SrvRaft}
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



theorem applyKV_revokePre {BLf : mvcc.KBReal → Loc → backend.RView → IProp GF} (v3 : Bool) (E : apply.AEnv GF) (wn : Option lease.LWin) (ua : GoInterface)
    (x : apply.ApplyKV) {rq : apply.IRRModel} (T : List w64) {X : apply.Outcome → Prop} (Pre Q Post : IProp GF) :
    apply.applyKV { E with win := wn } Ch ua x ∗ apply.bkToksRev E Ch rq x.log T X Pre Q Post cl BLf ∗ Pre ⊢
      ∃ p : Loc, ⌜ua = interface.mkOk
          (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.apply.uberApplier.ty) #p⌝ ∗
        apply.uberOwn { E with win := wn } Ch p x.chain ∗ apply.kvOwnPreRev true v3 { E with win := wn } Ch x.chain rq x.log T X Pre Q Post cl BLf ∗
        apply.cmpOwn { E with win := wn } x.crev Ch.loan := by
  have h : apply.bkToksRev E Ch rq x.log T X Pre Q Post cl BLf = apply.bkToksRev { E with win := wn } Ch rq x.log T X Pre Q Post cl BLf := rfl
  rw [h]
  iintro ⟨Hkv, Ht, HP⟩
  iunfold apply.applyKV at Hkv
  icases Hkv with ⟨%p, %Hp, Ho, Hk, Hc⟩
  iexists p
  iframe Ho Hc
  isplitr
  · ipureintro; exact Hp
  simp only [apply.kvOwnPreRev, ↓reduceIte]
  iframe Hk Ht HP

theorem Apply_revokeSpecL_win (h : apply.Apply.kvSpecL (GF := GF) (hG := hG) true) :
    ∀ (lg e : Loc) (m : EntryModel) (ua w : GoInterface) (v3 : Bool) (E : apply.AEnv GF) (wn : Option lease.LWin)
    (Pre Q Post : IProp GF) (x : apply.ApplyKV) (rq : apply.IRRModel) (id : w64) (RD : IProp GF)
    (K G : Option GName → w64 → IProp GF) (ot : Option GName) (F : mvcc.Log) (rs : apply.RestM)
    (ci : apply.Chain) (L : List auth.AuthState → IProp GF) (hs : List auth.AuthState) (T : List w64) (cl : w64) (cap : Bool),
  {{ isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver.apply ∗
      apply.uberKVC ua { E with win := wn } Ch ci L true ∗ waitOk w RD K G ∗ RD ∗ K ot id ∗ zapLoggerOk lg ∗ entryAt e m ∗
      (∃ p : Loc, ⌜ua = interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.server.v3.etcdserver.apply.uberApplier.ty) #p⌝ ∗
        apply.uberOwn { E with win := wn } Ch p x.chain ∗ apply.kvOwnPreRev true v3 { E with win := wn } Ch x.chain rq x.log T
          (apply.capOut cap rq (apply.kvOutLT E.authMode E.lg hs (auth.authInfoM (apply.principalOf rq)) ci rq x.log T)) Pre Q Post cl apply.bkRd ∗
        apply.cmpOwn { E with win := wn } x.crev Ch.loan) ∗
      apply.certPreVW v3 E x.chain rq x.log (fun oc => And (Not (apply.claimSkips cl rq v3))
        (apply.capOut cap rq (apply.kvOutLT E.authMode E.lg hs (auth.authInfoM (apply.principalOf rq)) ci rq x.log T) oc)) ∗
      ⌜apply.irrDecodeLe m.data rq ∧ apply.irrId rq = some id ∧ apply.rqOk E.lm x.log rq ∧
        apply.dispatchOk E.authOn rq⌝ ∗ ⌜(E.lg = true → ¬ apply.claimSkips cl rq v3 → apply.capFree cap rq → apply.winTgtL E.authMode hs (auth.authInfoM (apply.principalOf rq)) ci rq x.log wn T) ∧
          (E.lg = false → wn = none)⌝ ∗
      srvApi.kvLogLb E.γs F ∗ apply.applyTok E ∗
      E.FS ∗ (if v3 then apply.ciSplit E Pre else iprop(True)) ∗ E.RO rs ∗
      apply.ltHalf E T ∗ apply.revokeOwn E rq ∗ L hs ∗
      ⌜x.chain = apply.alarmChain E.authOn cap false ∧ apply.authKVKind (apply.dispatchKind rq) = true ∧
        apply.revokeGate true v3 E rq cl⌝ ∗
      apply.claimHalf E cl ∗ apply.lrOwn E }}
    (App (App (App (App (App (Val (@! go_etcd_io.etcd.server.v3.etcdserver.apply.Apply))
      (Val #lg)) (Val #e)) (Val #ua)) (Val #w)) (Val #v3))
  {{ (ar : Loc) (id' : w64), RET (PairV #ar #id'); apply.claimHalf E (apply.claimNext cl rq v3) ∗ apply.lrOwn E ∗
      apply.applyTok E ∗ apply.bkRTOf E ∗
      RD ∗ E.FS ∗ apply.revokeOwn E rq ∗
      apply.resultErrOk ar ∗ apply.resTrace ar ∗
      ⌜id' = id⌝ ∗
      ∃ (x' : apply.ApplyKV) (out : apply.ApplyOut), apply.applyKV { E with win := wn } Ch ua x' ∗
        apply.cPost v3 Pre Post (apply.applyNoEff rq v3 x x' T rs out) ∗
        apply.ltHalf E (apply.revokeIdsA rq v3 out T) ∗
        E.RO (apply.revokeRestA T rq v3 out (apply.restOut rq v3 out rs)) ∗ apply.opAnsRA E rq T rs out ar ∗
        ⌜apply.applyStepCl cl rq v3 x x' out ∧ apply.applyFloorOk rq v3 F x.log out⌝ ∗
        apply.applyResultIs rq v3 x.log ar out ∗ apply.applyAuthRes E.authMode x.chain rq v3 out ∗
        L hs ∗
        ⌜∀ o b, out = .dispatched o b → v3 = true →
          apply.capOut cap rq (apply.kvOutLCl E.authMode cl hs (auth.authInfoM (apply.principalOf rq)) ci rq x.log) o⌝ ∗
        ⌜∀ o b, out = .dispatched o b → v3 = true → E.lg = true → apply.leaseExactL T rq x.log o⌝ ∗
        apply.putWhyAr E.authMode hs (auth.authInfoM (apply.principalOf rq)) rq ar out ∗
        (⌜out.waived = false⌝ ∨ G ot id) }} :=
  fun lg e m ua w v3 E wn Pre Q Post x rq id RD K G ot F rs ci L hs T cl cap => h lg e m ua w v3 { E with win := wn } Ch Pre Q Post x rq id RD K G ot F rs ci L hs T cl cap

theorem EtcdServer.applyEntryNormal.wp_proofApplyEntryRevokeCrBootOpt [HasExt reflectExt] (γil : GName) (qo : Option Qp) (W : WriterPr GF)
    (CIPc : Cluster → GName → GName → w64 → w64 → w64 → IProp GF)
    (Tripc : Cluster → w64 → w64 → w64 → IProp GF)
    (TMsc : Cluster → TMFam GF)
    {TMsch : Cluster → ApplyNames → TMFam GF}
    (nops : NormalLinkOps (GF := GF) (fun γr _ lw => crLink γr lw γr.raft.raft.boot.length γil) qo true)
    (hci : ∀ cl greg gdn i t rt, Tripc cl i t rt ⊢ CIPc cl greg gdn i t rt) :
    EtcdServer.applyEntryNormal.specRevoke (GF := GF) (hG := hG)
      (fun γr _ lw => crLink γr lw γr.raft.raft.boot.length γil)
      (fun γr _ ls => W.P γr γr.raft.raft.boot.length ls) qo CIPc Tripc
      (crHookAt Tripc (qo.getD (1 : Qp).half)) (TMsc := TMsc) (TMsch := TMsch)
      (Chan := fun γ lw => { srvApi.srvChan γ lw with loan := true }) := by
  let links : ReadNames → Nat → GName → TLink GF := fun γr _ lw => crLink γr lw γr.raft.raft.boot.length γil
  let prs := fun (γr : ReadNames) (_ : Nat) ls => W.P γr γr.raft.raft.boot.length ls
  let HkSp := crHookAt Tripc (qo.getD (1 : Qp).half)
  have hCIK := crHookAt_kit (qo.getD (1 : Qp).half) CIPc Tripc hci
  have hGI := raftpb.Entry.wp_GetIndex (GF := GF) (hG := hG)
  have hGT := raftpb.Entry.wp_GetTerm (GF := GF) (hG := hG)
  have hC := consistentIndex.wp_ConsistentIndex (GF := GF) (hG := hG)
  have hS := consistentIndex.wp_SetConsistentIndex (GF := GF) (hG := hG)
  have hIs := errors.wp_Is (GF := GF) (hG := hG)
  have hAG := v3alarm.AlarmStore.wp_Get (GF := GF) (hG := hG)
  have hLg := EtcdServer.wp_Logger (GF := GF) (hG := hG)
  have hZS := zap.wp_String (GF := GF) (hG := hG)
  have hZI := zap.wp_Int64 (GF := GF) (hG := hG)
  have hZE := zap.wp_Error (GF := GF) (hG := hG)
  have hHB := go_humanize.wp_Bytes (GF := GF) (hG := hG)
  have hW := zap.Logger.wp_Warn (GF := GF) (hG := hG)
  have hGA := EtcdServer.wp_GoAttach (GF := GF) (hG := hG)
  have hMID := EtcdServer.wp_MemberID (GF := GF) (hG := hG)
  have hPers := mvcc.api.mvccApi_persistent_law_holds (GF := GF) (hG := hG)
  have hReach := mvcc.api.mvccApi_mvccState_reachable_law_holds (GF := GF) (hG := hG)
  have hK := apply_apply_revoke_latest (GF := GF) (hG := hG)
  intro s γ ci TM E ρ b e m st x γr k0 ot v A γa sa rt hM hrt0 hbt hdata0 rq0 hdec0 hgr0 hrs
  have hGI := wp_entryAt_GetIndex hGI
  have hGT := wp_entryAt_GetTerm hGT
  wp_start as ⟨Hrtm, #Hsup, #Hsrv, #Hewo, #Hreg, #He, Hst, Hbe, Hlr, Hgr, Hmr, HKV, Hwt, HFS, Hlc, Hawt, Hao, #HLv,
    #Hcm, Hka, HRS, %Hmc, #HAm, %HkA', %Hvi, %Hpo, Hv3, Htok⟩
  have HkA : uint.Z v = uint.Z γr.raft.ai0 + A.length ∧
      true = decide (uint.Z γr.kv.c0 < uint.Z m.index) :=
    ⟨HkA'.1, (decide_eq_true HkA'.2).symm⟩
  obtain ⟨Hp, Hok, Htyp, Hrb⟩ := Hpo
  iunfold srvRestM at HRS
  icases HRS with ⟨HRS, Hclh, Htag⟩
  ihave Htag := srvTag_mono E γr A (A ++ [m]) (List.prefix_append _ _) $$ Htag
  ihave #HsrvL := Hsrv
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
      have Hwn2 : E.lg = true → ∀ s0 T0, wn = some (s0, T0) → T0 = srvApi.itemsOfLog
          (kvEntryOn γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m).2.1 :=
        fun hlg s0 T0 h => by obtain ⟨s1, hs1⟩ := Hwn.2 hlg; rw [hs1] at h; cases h; rfl
      obtain ⟨HEP, HEf, HEnn⟩ := HE
      ihave #Hhook' := Hhook
      iunfold crHookAt at Hhook'
      icases Hhook' with ⟨-, %hRow⟩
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
      have hr := hgr.2
      have hk := hr.1
      have HnaK : apply.dispatchKind rq ≠ .alarm := by rw [hk]; decide
      have HchA := HchNA rq hdec HnaK
      have hcfr : apply.capFree (nsAt γr.kv A) rq := fun _ => apply.cappedRefuses_eq_false rq (Or.inr (Or.inr hk))
      have hna : apply.needAdminPermission rq = false := hr.2.1
      have hkv' : apply.isKVKind (apply.dispatchKind rq) = false := by rw [hk]; rfl
      have hpG : plainOrCmpG E.lm rq := Or.inr (Or.inr (Or.inl hgr))
      icases HtokA with ⟨Htok, -⟩
      have hrq' : apply.rqOk E.lm x.log rq :=
        hrq.resolve_right (not_or.2 ⟨fun h => adminKindOk_nonRevoke rq h hk, fun h => (authQueryOk_other rq h).2.2.2.1 hk⟩)
      -- D14i: the snapshot right and the consistent index's resources, lent out of `Pre`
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
      ihave HSpT : iprop(if true = true then apply.ciSplit E iprop(applyThreadOpt γ qo st ∗
          ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗ ⌜st.pending = false ∧
            m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
            uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
          □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw) else iprop(True)) $$ []
      · simp only [↓reduceIte]; iexact HSp
      ihave ⟨Hrv, Hrdb⟩ := revokeOwn_take E rq (Or.inl hpG) $$ [$Hrdat $HGI]
      icases srvAuthApplyResB_open s E γa sa hM $$ HAR with ⟨%stl, %bel, %T, %Pk, %Wb, %hs, %HPk, #Hwbc,
        #Hasf, #Hlend, #Hwba, #Hsteps, Hfu, Htie, %Hhl, HT, Htp, Hcl⟩
      ihave ⟨%stl', #Hasf', #HUK⟩ := srvUberOn_revoke_win s E wn γa ua hM hgr.1 T $$ []
      · iframe Hb Hsite; iPkgInit
      icombine Hasf Hasf' gives %Hst
      have Hst' := apply.mkOk_ptr_inj _ _ _ Hst
      subst Hst'
      ihave ⟨HL, HLback⟩ := auth.ownFuT_lend stl γa hs $$ [Hfu Htie]
      · iframe Hfu Htie
      ihave HL : auth.latestResC stl (.on γa) T hs $$ [HL HT]
      · iunfold auth.latestResC; iframe HL; simp only [auth.authWHeldM]; iexact HT
      -- the model's state at the entry: its keys' leases live, no id `0`
      imod (kvInvOn_log0 γr.raft γr.kv) $$ HkI' with %Hln0
      have hSm : (sa, x.log, kvLeases γr.kv A) =
          kvRaftOfOn γr.kv.c0 γr.kv.ch0 (srvAuthSt0, γr.kv.log0, []) (kvMask γr.kv.c0 A) := Hxl
      have hSm' : (sa, x.log, kvLeases γr.kv A) = kvFold γr.kv A := Hxl
      have hlive : liveSt (kvLeases γr.kv A).ids (mvcc.stateAfter x.log) := by
        have h := liveSt_kvRaftOfOn γr.kv.c0 γr.kv.ch0 (kvMask γr.kv.c0 A) (srvAuthSt0, γr.kv.log0, [])
          (fun kv hkv => Or.inl (mvcc.stateAfter_leaseZero γr.kv.log0 Hln0 kv hkv))
        rw [← hSm] at h; exact h
      have h0 : W64 0 ∉ (kvLeases γr.kv A).ids := by
        have h := kvRaftOfOn_ne0 γr.kv.c0 γr.kv.ch0 (srvAuthSt0, γr.kv.log0, []) (kvMask γr.kv.c0 A)
          (by simp [LeaseTable.ids])
        rw [← hSm] at h; exact h
      icases srvBeOwnLent_poolQ s E $$ Hbo with ⟨%dB, %Hd, #Hbro, Hpl, Hrt, HlhB, HubB, Hq, Hbo⟩
      ihave ⟨Hlro, Hlrb⟩ := srvLrOwn_lend s γ ci TM E ρ γr dB Hd (links γr k0 ρ.lw) (prs γr k0 γ.ph.ls) (CIP := CIPc γr.raft.raft.cl) (HkS := HkSp) (TMs := TMsc γr.raft.raft.cl) (TMh := TMsch γr.raft.raft.cl) $$ HsrvL Hgr Hq
      imod nops.nxT γ st γr ρ.lw E k0 A m hiA hpre.2.1 hpre.2.2.1 $$ Hinv Hlp HAm HlhB Hst with ⟨HlhB, Hst, #HnxT⟩
      ihave #HnxE : iprop(□ E.NxT (kvEntryOn γr.kv.c0 x.chain (sa, x.log, kvLeases γr.kv A) m).2.1) $$ []
      · rw [srvEnvOk_nxT HEo]; simp only [ReqNames.raft, Hrd]; rw [← hKm]; imodintro; iexact HnxT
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
      icases srvTag_split E γr (A ++ [m]) (appliedTableM γr (A ++ [m]) ≠ appliedTableM γr A)
        $$ Htag with ⟨Htag, Hskip⟩
      ihave Hhk : apply.bkToksRev E { srvApi.srvChan γ ρ.lw with loan := true } rq x.log
          (srvIds E (appliedTableM γr A).ids)
          (apply.capOut (nsAt γr.kv A) rq (apply.kvOutLT E.authMode E.lg hs (auth.authInfoM (apply.principalOf rq))
            (.quota .backend) rq x.log (srvIds E (appliedTableM γr A).ids)))
        iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗
          ⌜st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
            uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
                □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw)
        iprop(hookDone γ TM ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
          ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw)
        iprop((applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
          applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw) ∗ srvTag E γr (A ++ [m])) (kvClaim γr.kv A) apply.bkRd $$ [Hrt Htag]
      · iunfold apply.bkToksRev
        rw [Hd]
        iintro %B HT
        iunfold srvBkTie at HT
        icases HT with %hB
        subst B
        iframe Hrt
        isplitr
        · iunfold srvBkTie; ipureintro; rfl
        isplitr
        · rw [HEP]
          iapply (hookAt_runOpt (Tripc γr.raft.raft.cl) _ qo rfl γ ci γr.raft.raft.cl TM ρ.lw E.f dB st m.index m.term rt b (unbumpWit ρ.lw) (apply.bkRd dB) HEnn
            (fun hr => ⟨hbn, hbP, hbt dB Hd, rfl⟩))
          iapply (hCIK.1 _ _ _ _ _ _); rw [← HEf]; iexact Hhook
        · iintro %lid %hlid %_ %hpass
          iunfold apply.revokeUpdate
          obtain ⟨oc, hX, hneoc⟩ := hpass
          rw [apply.capOut_of_free _ hcfr] at hX
          have hX' := hX.1
          rw [hM] at hX'
          obtain ⟨hno, -⟩ | ⟨-, hyes⟩ := kvGrantedL_of_kvOutL γa hs sa Hhl (.quota .backend) rq x.log oc hX'
          · exact absurd hno hneoc
          have hgE : E.lg = true := apply.AEnv.lg_true_of_lm (by rw [hgr.1]; decide)
          rw [srvIds_lg E _ hgE]
          have hnew (hmem : lid ∈ (appliedTableM γr A).ids) :
              appliedTableM γr (A ++ [m]) = (appliedTableM γr A).filter (·.1 != lid) := by
            exact congrArg Prod.fst (ilModel_revoke γr k0 A m rq lid Htyp hdata hdec hr hlid hv
              Hch0 (by rw [hpreE, List.nil_append]; exact hrs)
              (by rw [hpreE, List.nil_append, ← hSm']; exact hyes) hmem)
          iapply srvTag_plan E γr (A ++ [m]) _ _ _ _ _ ?_
          · intro _ hmem id
            change id ∈ (appliedTableM γr (A ++ [m])).ids ↔ _
            rw [hnew hmem]
            simp [LeaseTable.ids, List.filter_map]
          iframe HAm
          isplitl [Htag]
          · iintro %hmem
            iapply Htag
            ipureintro
            intro he
            have hd := hnew hmem
            rw [← he, hd] at hmem
            simp [LeaseTable.ids, List.mem_map] at hmem
          iintro %hmem
          rw [appliedTableM_true] at hmem
          have hne : lid ≠ W64 0 := by
            rw [hpreE, List.nil_append] at hmem
            intro heq; exact h0 (heq ▸ hmem)
          have hlog : x.log = kvModel γr.kv A := congrArg (fun z : OnState => z.2.1) hSm'
          simp only [apply.revokeClose, HPrB, HEP, hlog]
          iapply (writerRevokeCr_closeOpt qo γ TM γr ρ.lw E γr.raft.raft.boot.length γil A m st ci b rt
            hiA hpre rq Htyp hdata hdec hr lid hlid hv
            Hch0 (by rw [hpreE, List.nil_append]; exact hrs)
            (by rw [hpreE, List.nil_append, ← hSm']; exact hyes) hne hmem hRow W)
          iframe Hinv Hlp Hrl HAm
      ihave Htt : apply.applyTok (GF := GF) E $$ [Hmr]
      · iunfold apply.applyTok; iexact Hmr
      ihave #HcpW : apply.certPreVW true E x.chain rq x.log
          (apply.capOut (nsAt γr.kv A) rq (apply.kvOutLT E.authMode E.lg hs (auth.authInfoM (apply.principalOf rq))
            (.quota .backend) rq x.log (srvIds E (appliedTableM γr A).ids))) $$ []
      · iapply certPreVW_of_log E γr.raft γr.kv HNx x.chain rq x.log _ _ (fun oc hX => by
          rw [apply.capOut_of_free _ hcfr] at hX
          have h1 := hX.1; rw [hM] at h1
          exact revoke_log_cap γr.kv A x.chain (sa, x.log, kvLeases γr.kv A) m rq Htyp hdata hdec hv hr γa hs Hhl hlive h0 Hdet HxchC oc h1)
        isplitl []
        · iexact Hkc
        · iexact HnxE
      ihave #HcpW := apply.certPreVW_guard (kvClaim γr.kv A) true E x.chain rq x.log _ $$ HcpW
      ihave HKV := applyKV_revokePre true E wn ua x (srvIds E (appliedTableM γr A).ids)
          iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗
            ⌜st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
              uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
          □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw)
          iprop(hookDone γ TM ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
            ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw)
          iprop((applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
            applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw) ∗ srvTag E γr (A ++ [m])) $$ [HKV Hhk Hst Happ Hrtm Hbe HlhB HubB]
      · iframe HKV Hhk Hst Happ Hrtm Hbe HlhB HubB HcpT; ipureintro; exact hpre
      (try wp_auto)
      wp_apply Apply_revokeSpecL_win (Ch := { srvApi.srvChan γ ρ.lw with loan := true }) hK fv.lg e m ua fv.w true E wn
          iprop(applyThreadOpt γ qo st ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗
            ⌜st.pending = false ∧ m.index = st.p + 1 ∧ uint.Z st.p < uint.Z m.index ∧
              uint.Z (ciEff γ st.k) < uint.Z m.index ∧ stLoaded γ st = st⌝ ∗
          □ Tripc γr.raft.raft.cl m.index m.term rt ∗ unbumpWit ρ.lw)
          iprop(hookDone γ TM ∗ applyThreadOpt γ qo { st with k := m.index, pending := true } ∗
            ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw)
          iprop((applyThreadOpt γ qo ⟨m.index, m.index, m.index, false⟩ ∗ ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗
            applyBackend γ ci b ∗ lendRead ρ.lw false ∗ unbumpWit ρ.lw) ∗ srvTag E γr (A ++ [m])) x rq id0 RD
          (fun ot id => waitRegdOpt ρ.wait id ot) (fun ot id => waitGoneOpt ρ.wait id ot) ot F
          _ (.quota .backend) (auth.latestResC stl (.on γa) T) hs _
          (kvClaim γr.kv A) (nsAt γr.kv A) $$ [Hclh Hlro HKV Htt HRD HFSE HSpT HRS HLt Hrv HL] as %ar %id
            ⟨Hclh, Hlro, Htt, Hrt, HRD, HFS, Hrv, #Har, HTr, %Hid, %x', %out, HKV, Hout, HLt, HRS, HVr, %Hstep0,
              HRes, -, HL, %HXo, -, -, #Hdel⟩
      · simp only [↓reduceIte]
        iframe HUK Hwok' HRD He HKV Htt HcpW HFSE HSpT HRS HLt Hrv HL Hclh Hlro
        isplitr
        · iunfold entryRegd at Hreg
          ihave ⟨#Hr1, -⟩ := Hreg $$ %rq %id0 %(⟨hdec, hid⟩)
          iexact Hr1
        isplitr
        · iexact Hlgnn
        iframe HcF
        isplitr
        · ipureintro; exact ⟨hdecL, hid, hrq', HaOn ▸ hdk⟩
        ipureintro
        refine ⟨⟨fun hlg _ _ ⟨oc, hX, hne⟩ => winTgt_of_log wn rq x.log _ _ (Hwn2 hlg) (fun oc' hb _ => by
            have h1 : apply.kvOutL (.on γa) hs (auth.authInfoM (apply.principalOf rq)) (.quota .backend) rq x.log oc' := by
              have := kvOutL_of_pass _ hs _ _ rq x.log oc oc' hX hne (Or.inl hb); rwa [hM] at this
            exact revoke_log_cap γr.kv A x.chain (sa, x.log, kvLeases γr.kv A) m rq Htyp hdata hdec hv hr γa hs Hhl hlive h0 Hdet HxchC oc' h1), Hwn.1⟩,
          by rw [HxchC, hAuthOn], by rw [hk]; rfl, show apply.revokeGate true true E rq _ from ⟨rfl, hk⟩⟩
      ihave HKV := srvApplyKVW_of E wn ua x' Hwn.1 $$ HKV
      -- (lease timing S5 stage B, ledger 2026-12-07) the apply thread's claim `kvClaim` of the applied log
      by_cases hsk : apply.claimSkips (kvClaim γr.kv A) rq true
      · exact absurd ((claimSkips_iff_revokeSkipped Htyp hdata hdec (decide_eq_true hv).symm).mp hsk) hrs
      have HnSk := hsk
      replace Hstep0 := And.intro (apply.applyStep_of_Cl hsk Hstep0.1) Hstep0.2
      have hsk' : ¬ revokeSkipped γr.kv.c0 (kvClaim γr.kv A) m :=
        fun h => hsk ((claimSkips_iff_revokeSkipped Htyp hdata hdec (decide_eq_true hv).symm).mpr h)
      have HXo' : ∀ o b, out = .dispatched o b → apply.kvOutL (.on γa) hs
          (auth.authInfoM (apply.principalOf rq)) (.quota .backend) rq x.log o := by
        intro o b h; have hx := HXo o b h rfl; rw [apply.capOut_of_free _ hcfr] at hx
        have := apply.kvOutL_of_Cl HnSk hx; rwa [hM] at this
      obtain ⟨hc', o, bo, lt'', hout, hmod, hob⟩ := revokeOn_after_cap γr.kv A sa
        (kvLeases γr.kv A) x x' m rq out Htyp hdata hdec hv hr γa hs Hhl
        hlive h0 Hdet HxchC Hstep0.1 HXo'
      have Htie : authTie sa x.log (kvLeases γr.kv A) rq out :=
        authTie_of_kvOutL γa hs sa Hhl rq x.log _ out HXo'
          (fun o _ _ => leaseExact_revoke rq hk _ x.log o)
      ihave #HqA : apply.authQueryAr ar rq sa out $$ []
      · iapply (apply.authQueryAr_other ar rq sa out (authQueryOf_none_of_eq rq hk (by decide)))
      ihave #HpR : putRejTie ar rq sa out $$ []
      · iapply (putRejTie_nonPut ar rq sa out (by rw [hk]; decide))
      ihave #HtA : adminTieAr ar rq sa (adminNext rq sa) out $$ []
      · iapply (adminTieAr_nonAdmin ar rq sa (adminNext rq sa) out hna)
      iunfold auth.latestResC at HL
      icases HL with ⟨HL, HT⟩
      simp only [auth.authWHeldM]
      ihave ⟨Hfu, Htie'⟩ := HLback $$ HL
      ihave HAR := Hcl $$ %hs %sa Hfu Htie' %Hhl HT Htp
      ihave HFS : srvFS s $$ [HFS]
      · rw [← HEo.1]; iexact HFS
      ihave HEv := srvEver_snoc E A m $$ HEv
      ihave Hrdat := Hrdb $$ Hrv
      -- the auth-on table before and after: the model's (an empty raft prefix, `srvKVInvs`)
      have hpre0 : γr.raft.pre = [] := hpreE
      have hTA : appliedTableM γr A = kvLeases γr.kv A := by
        rw [appliedTableM_true, hpre0, List.nil_append]
      have hTA' : appliedTableM γr (A ++ [m]) = lt'' := by
        rw [appliedTableM_snoc_chain γr A m x.chain (by rw [hpre0, List.nil_append]; exact hsk') HxchP Hch0, hpre0,
          List.nil_append, ← hSm', ← hmod]
      have hoT : ∃ o b, out = .dispatched o b ∧
          ((o = .rejected .auth ∧ appliedTableM γr (A ++ [m]) = appliedTableM γr A) ∨
            (∃ l ns, o = .applied l ns ∧
              appliedTableM γr (A ++ [m]) = backendTable rq (appliedTableM γr A))) := by
        refine ⟨o, bo, hout, ?_⟩
        rw [hTA', hTA]
        exact hob
      ihave HRS : srvRestMB E γr k0 (A ++ [m]) $$ [HLt HRS HEv]
      · rw [show srvRestMB (GF := GF) E γr k0 (A ++ [m]) =
            srvRestTB E γr k0 (appliedTableM γr (A ++ [m])) (A ++ [m]) from rfl]
        iapply srvRestT_applyR E γr A m rq out f _ _ Htyp hdata hdec HkA.2 hgr hoT Hfb
        iframe HGI HRq HLt HRS HEv
      ihave #Plea : isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.lease $$ []
      · iPkgInit
      ihave #HlI : (go_etcd_io.etcd.server.v3.lease.leaseInit : IProp GF) $$ []
      · iapply isPkgInit_access $$ Plea
      ihave HAu := authnArM_of_ne E.authOn E ar rq out (by rw [hk]; decide)
      isimp only [hAuthOn] at HAu
      ihave HGA0 := grantArM_not_grantW E ar rq out (by rw [hk]; decide)
      ihave HVA0 := opArM_of_resW E _ _ (kvAlarms γr.kv.c0 A) ar rq out (fun h => absurd h HnaK) $$ HVr
      ihave Hj : iprop(|={⊤}=> ∃ st1 : ApplyState, applyThreadOpt γ qo st1 ∗
          ciApplying ci m.index m.term ∗ ciRaftTerm γ.ci rt ∗ applyBackend γ ci b ∗ lendRead ρ.lw false ∗
          unbumpWit ρ.lw ∗ srvTag E γr (A ++ [m]) ∗ ⌜st1 = ⟨m.index, m.index, m.index, false⟩ ∨ st1 = { st with p := m.index }⌝) $$ [Hout Hskip]
      · ihave Hout := cPost_true_cases _ _ _ $$ Hout
        icases Hout with (⟨⟨Hst, Happ, Hrtm, Hbe, Hlh, Hub⟩, Htag⟩ | ⟨⟨Hst, Happ, Hrtm, Hbe, Hlh, -, -, Hub⟩, %Hne⟩)
        · imodintro; iexists _; iframe Hst Happ Hrtm Hbe Hlh Hub Htag; ipureintro; left; rfl
        · have heids := Hne.2.2.1
          rw [srvIds_lg E _ (apply.AEnv.lg_true_of_lm (by rw [hgr.1]; decide))] at heids
          have hkeep := revoke_no_write_table rq out _ _ hk hoT heids
          ihave Htag := Hskip $$ %(fun hn => hn hkeep)
          obtain ⟨hrev, hcl, hiI⟩ := revoke_no_write_model γr γr.raft.raft.boot.length A m rq Htyp hdata hdec hk hkeep
          imod skip_done_crOpt qo γ st m.index γr ρ.lw E γr.raft.raft.boot.length γil A m Hp hi hlt hiA.symm
            (hidE (by rw [← hmod]; exact Hne.1)) ⟨hrev, hcl⟩ hiI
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
      ihave Hka : kvAppliedLOn γr.raft γr.kv (A ++ [m]) (sa, x'.log, lt'') $$ [Hka]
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
          srvApplyKVOn s E ρ.wait γ ρ.lw x'' sa'' (srvBeOwnLent s E ρ.lw) { srvApi.srvChan γ ρ.lw with loan := true } ∗ ⌜entryStep (srvClaimM γr A) m true x x'' out'⌝ ∗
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
      ihave HVA : opArM E (kvLeases γr.kv A).ids (kvAlarms γr.kv.c0 A) ar rq out $$ [HVA]
      · iExactEq HVA
        rw [srvIds_lg E _ (apply.AEnv.lg_true_of_lm (by rw [hgr.1]; decide)), appliedTableM, hpreE, List.nil_append]
      ihave Hei : (go_etcd_io.etcd.server.v3.etcdserver.errors.errorsInit : IProp GF) $$ []
      · iapply isPkgInit_access $$ Perrs
      icases Hei with ⟨⟨%ens, #Hens, %Hensp⟩, -⟩
      have HnsT : noSpaceTie (kvAlarms γr.kv.c0 A) rq out :=
        noSpaceTie_of_step _ rq x x' out HxchC Hstep0.1
      ns_test ({ srvApi.srvChan γ ρ.lw with loan := true })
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


end linked
end EtcdGrove
end Perennial
