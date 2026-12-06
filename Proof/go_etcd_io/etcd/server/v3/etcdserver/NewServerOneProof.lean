/- Lean-first (no Rocq counterpart).

**The one `NewServer` triple's proof** (the one-spec plan's M2, step 2, `notes/etcd-one-spec-plan.md` §1.4):
`NewServer.wp_proof … κ ds on cmp hU : NewServer.specCase κ ds on cmp`, by cases on the custody and the data
directory's state (Go's `haveWAL` branches):
- `(solo, fresh ctxs)`: the first start's core `NewServer.specGAtA` (the hypothesis `hF`, `NewServer.wp_proofGAtA`'s),
  behind the bundles' elim laws;
- `(solo, stopped w)`: the graceful restart's core `NewServer.specRAt` (the hypothesis `hR`, `NewServer.wp_proofRG`'s),
  with `MemberDir.restartKV_nil` at an empty applied log;
- `(gen, stopped _)`: the directory predicate is `False`;
- `(solo, crashed _)`, `(gen, fresh _)`, `(gen, crashed _)`: the gated law `hU` (`NewServer.arm.law`, `dsProved` fails).
-/
module

public import Spec.go_etcd_io.etcd.server.v3.etcdserver.NewServer
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerArm
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerRAt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthCompRows
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseApiFirst

@[expose] public section

set_option linter.unusedSectionVars false

noncomputable section

namespace Perennial
namespace EtcdGrove

open Iris Iris.BI go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section proof
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-! ### The bundles' cases, as entailments -/

theorem srvMemberDir_solo_stopped (γ : SrvRaft) (ρ : ReqNames) (id : w64) (dd : GoString) (w : DirImage) :
    srvMemberDir (GF := GF) .solo γ ρ id dd (.stopped w) ⊢
      (letI : MemStorReg GF := ⟨γ.reg⟩
       iprop(⌜restartNames w.ρo ρ ∧ ¬ clusterNoSnap γ.cl⌝ ∗
        srvDiskImageAt γ w.ρo id dd w.S w.σ w.i w.A w.D w.mb w.M)) := by
  unfold srvMemberDir; exact .rfl

theorem bootContract_stopped (R : IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (w : DirImage) :
    MemberDir.bootContract (GF := GF) R cfg U γ id N dir (.stopped w) ⊢
      (letI : MemStorReg GF := ⟨γ.reg⟩; bootstrapRestartContract cfg U γ id N dir) := by
  unfold MemberDir.bootContract; exact .rfl

theorem envOk_elim :
    MemberDir.envOk (GF := GF) ⊢
      isPkgInit (PROP := IProp GF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver ∗ context.isClosedchanInit ∗
      ⌜EtcdVerifyOff (GF := GF) ∧ threadBound GF ≤ backend.rdPoolN ∧ receiptBound GF ≤ 2 ^ 48 ∧
        apply.backendUnderQuota ∧ storage.diskOk⌝ := by
  unfold MemberDir.envOk; exact .rfl

theorem kvMember_elim (on : Bool) (ρ : ReqNames) (E₀ : apply.AEnv GF) :
    MemberDir.kvMember on ρ E₀ ⊢
      ⌜ρ.rd.kv.c0 = W64 0 ∧ ρ.rd.kv.ch0 = apply.alarmChain on false false ∧ ρ.rd.kv.log0 = [[], []] ∧
        E₀.cmp = ρ.rd.kv.cmp ∧ E₀.Nx = srvApi.kvNx ρ.rd on⌝ ∗
      kvInvM on ρ.rd.raft ρ.rd.kv ∗ srvApi.newServerStoreFreshA E₀.γs ∗
      ghostMapAuth ρ.rd.kv.cok 1 (∅ : GMap w64 mvcc.Log) ∗ ghostMapAuth E₀.γrev 1 (∅ : GMap w64 Unit) ∗
      srvReadNamesFreshNK ρ.rd := by
  unfold MemberDir.kvMember MemberDir.kvFresh; exact .rfl

theorem srvDirErr_solo : ⊢ srvDirErr (GF := GF) .solo := by
  unfold srvDirErr; exact .rfl

theorem srvDirRun_solo (γ : SrvRaft) (id : w64) (dd : GoString) (γrn : RNNames GF) :
    ⊢ srvDirRun (GF := GF) .solo γ id dd γrn := by
  unfold srvDirRun; exact .rfl

/-- `startKV` with auth off is `restartKV` at every applied log, under `kvMember`'s facts. -/
theorem startKV_false (kv : KVNames) (hlog : kv.log0 = [[], []])
    (hch : kv.ch0 = apply.alarmChain false false false) (A' : List EntryModel) :
    MemberDir.startKV false kv A' = restartKV kv A' := by
  cases A' with
  | nil => exact (MemberDir.restartKV_nil kv hlog hch).symm
  | cons _ _ => rfl

theorem srvServed_off (srv : Loc) (E : apply.AEnv GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) :
    srvServeStock srv E ∗ srvWatchBuilt srv E ∗ srvServeBuilt srv E cfg ∗ srvSVRes srv E ∗
        srvMonitorCfg srv cfg ∗ srvReadyCloser srv E ∗
        srvCfgFieldAddr srv go!"ClientCertAuthEnabled" ↦□ cfg.ClientCertAuthEnabled' ⊢
      MemberDir.srvServed srv E cfg false := by
  unfold MemberDir.srvServed
  iintro ⟨H1, H2, H3, H4, H5, H6, #H7⟩
  iframe H1 H2 H3 H4 H5 H6 H7
  imodintro
  iintro %h
  cases h

theorem srvLeaseRun_stopped (on : Bool) (srv : Loc) (E : apply.AEnv GF) (m : lease.Mode) (vs : List w64)
    (w : DirImage) (D' : backend.Data) :
    (∃ (recs : List (w64 × w64 × w64)) (ls : List Loc) (mt : w64),
      ⌜backend.bktEnts ((D'.lookup go!"lease").getD ∅) = recs.map lease.leaseRecEnc ∧ ls.length = recs.length⌝ ∗
      lease.srvInvAt on srv E m (lease.recMap (recs.zip ls), ∅, lease.recTTLs mt recs)) ⊢
      MemberDir.srvLeaseRun (GF := GF) on srv E m vs (.stopped w) D' := by
  unfold MemberDir.srvLeaseRun
  iintro H
  isplitl [H]
  · iexact H
  itrivial

/-- The restart's built part is the one triple's at auth off (`startKV_false`). -/
theorem srvBuiltR_S (γa : auth.AuthNames) (srv : Loc) (γA : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (E₀ : apply.AEnv GF) (id : w64) (γn : NetNames GF) (γk : GName)
    (γrn : RNNames GF) (b : GoInterface) (at₀ : w64) (A' : List EntryModel) (N : Nat)
    (hlog : ρ.rd.kv.log0 = [[], []]) (hch : ρ.rd.kv.ch0 = apply.alarmChain false false false) :
    srvBuiltR srv γA ci TM E ρ ρ.rd
        (srvErM false ρ E₀ (W64 0) (W64 0) (restartKV ρ.rd.kv A') id (srvTrKey γn γk) (srvTrStopK γk))
        γrn b (W64 0) at₀ (W64 0) (restartKV ρ.rd.kv A') N ⊢
      MemberDir.srvBuiltS false γa srv γA ci TM E ρ E₀ id γn γk γrn b at₀ A' N
        (rnWalTokLM (SrvCustody.keeps (GF := GF) .solo) γrn (srvRAddr srv)) := by
  unfold MemberDir.srvBuiltS srvBuiltR
  rw [startKV_false ρ.rd.kv hlog hch A']
  exact .rfl

/-- **`(solo, stopped w)`**: the graceful restart's core `NewServer.specRAt`, behind the bundles' elim laws. -/
theorem NewServer.wp_proof_stopped (hR : NewServer.specRAt (GF := GF) (hG := hG)) (w : DirImage) (on cmp : Bool) :
    NewServer.specCase (GF := GF) (hG := hG) .solo (.stopped w) on cmp := by
  intro cfg U γ id ρ E₀ N γn dir m γl γa R hmode
  obtain ⟨rfl, rfl⟩ : on = false ∧ cmp = false := hmode
  letI : MemStorReg GF := ⟨γ.reg⟩
  iintro %Φ ⟨Henv, Hcfg, Hboot, Htok, Hdir, #Hsrl, Hids, Hkv, Hlease, -, Hnet, HR⟩ HΦ
  icases envOk_elim $$ Henv with ⟨#Hpkg, #Hcci, %henv⟩
  obtain ⟨Hvoff, Hbnd, Hrb, Hbuq, Hdisk⟩ := henv
  iunfold MemberDir.cfgOk at Hcfg
  icases Hcfg with ⟨%hc1, %hc2, %hc3, %hc4, #Hfg, #Hlcp, #Hzlg, #Hcfgro⟩
  obtain ⟨Hbco, -, Hcbl, Hmrb, Hmto, Hrnc, Hmmap, Hfnc, Hdwd, -, Hfgp⟩ := hc1
  obtain ⟨Hcb, Hcrc, -, -, -, Hlbc⟩ := hc2
  obtain ⟨HρRaft, Hrule, Hblen, HpU, HfU, HfC⟩ := hc3
  obtain ⟨HrbN, Hbwb⟩ := hc4
  ihave #HbootR := (bootContract_stopped R cfg U γ id N dir w).trans
    (bootstrapAtR_of_restart cfg U γ id N dir w.σ w.i w.A w.D w.M) $$ Hboot
  icases srvMemberDir_solo_stopped γ ρ id cfg.DataDir' w $$ Hdir with ⟨%hd, Himg⟩
  obtain ⟨HrN, Hnsm⟩ := hd
  icases srvReqIds_elim ρ E₀ id $$ Hids with
    ⟨%Hpfx, #Hidc, #Hpfxi, #Hidk, #HNZ0, Hids, Hwtok, #Hpmint, #Hrdctx⟩
  icases kvMember_elim false ρ E₀ $$ Hkv with ⟨%hkv, #Hkvinv, Hkvs, Hcok, Hrev, Hrd⟩
  obtain ⟨Hc0, Hch0, Hlog0, HEcmp, HNx0⟩ := hkv
  ihave Hlslot := lease.lessorFresh_elim γl $$ Hlease
  icases rafthttp.memberNet_elim γn (srvNet γ) γ.vs id dir $$ Hnet with ⟨#Hnet, -, %hn⟩
  obtain ⟨Hγn1, Hγn2, Hdirok, Hrdirs⟩ := hn
  have Hγn : γn.N = srvNet γ ∧ γn.dir = dir := ⟨Hγn1, Hγn2⟩
  have h' := hR cfg U γ id ρ w.ρo E₀ N (fun _ => srvFloorFact E₀) γn dir m w.S w.σ w.i w.A w.D w.mb w.M γl
    HρRaft HrN Hrule Hnsm Hc0 Hch0 Hlog0 Hcbl Hmrb Hmto
    -- (the `cmp` removal's Stage A1) the auto-compactor off: a compactor needs compaction mode (`srvModeOk`;
    -- `cfgOk`'s coupling since Stage B)
    (Classical.byContradiction fun hr => Bool.false_ne_true (Hcrc hr))
    HEcmp HNx0 Hbnd Hrb HrbN Hblen
    Hpfx rfl Hfgp Hdirok HpU HfU HfC Hrnc Hrdirs Hlbc Hbco Hfnc Hdwd Hbwb
  iapply h' $$ [-HΦ HR]
  · isplitl [Hlslot]
    · iexact Hlslot
    iframe
    iframe %Hγn
    iframe %Hvoff
    iframe %Hbuq
    iframe %Hdisk
    iframe %Hmmap
    iframe #
  inext
  iintro %srv %err Hpost
  iapply HΦ
  isplitl [HR]
  · iexact HR
  icases Hpost with (⟨%He, Htok⟩ | ⟨%He, Htok, %γA, %ci, %TM, %E, %γrn, %b, %γk, %τ, %at₀, %A', %D', %Hq,
    Hss, Hwb, Hbuilt, Hsb, Hsv, Hmc, Hrc, Hnm, Htt, Hres, Hls, #Hcc, Hsk⟩)
  · ileft
    isplitr
    · ipureintro; exact He
    iframe Htok
    iapply (srvDirErr_solo (GF := GF))
  iright
  isplitr
  · ipureintro; exact He
  iframe Htok
  iexists γA, ci, TM, E, γrn, b, γk, τ, at₀, A', D'
  isplitr
  · ipureintro
    exact ⟨Hq.1, Hq.2.1, fun h => absurd h Bool.false_ne_true, Hq.2.2.2, Hq.2.2.1⟩
  isplitl [Hbuilt]
  · iapply srvBuiltR_S γa srv γA ci TM E ρ E₀ id γn γk γrn b at₀ A' N Hlog0 Hch0 $$ Hbuilt
  isplitl [Hss Hwb Hsb Hsv Hmc Hrc]
  · iapply srvServed_off srv E cfg
    iframe Hss Hwb Hsb Hsv Hmc Hrc Hcc
  isplitl [Hnm Htt Hres]
  · iunfold MemberDir.netUp
    iframe Hnm Htt Hres
  isplitl [Hls]
  · iapply srvLeaseRun_stopped _ srv E m γ.vs w D' $$ Hls
  isplitl [Hsk]
  · iexact Hsk
  iapply (srvDirRun_solo (GF := GF) γ id cfg.DataDir' γrn)

/-! ### The proof -/

/-- A stopped image is never in the generation's keep slot: the directory predicate is `False`. -/
theorem srvMemberDir_gen_stopped (X : SrvKeepCtx) (L : GooseLocalGS GF) (γph γt : GName) (kr : SrvKeepKey GF)
    (γp : GName) (B : SrvRowsB GF) (KbL KbcL : GooseLocalGS GF → SrvKN GF → IProp GF) (γ : SrvRaft) (ρ : ReqNames) (id : w64) (dd : GoString)
    (w : DirImage) :
    srvMemberDir (GF := GF) (.gen X L γph γt kr γp B KbL KbcL) γ ρ id dd (.stopped w) ⊢ False := by
  unfold srvMemberDir; exact .rfl

/-- **The cases outside `dsProved`**: the gated law, but at `(gen, stopped)`, where the directory is `False`. -/
theorem NewServer.wp_proof_gated (κ : SrvCustody GF) (ds : DirState) (on cmp : Bool)
    (hn : ¬ dsProved κ ds) (hU : ¬ dsProved κ ds → NewServer.arm.law (GF := GF) (hG := hG) κ ds on cmp) :
    NewServer.specCase (GF := GF) (hG := hG) κ ds on cmp := by
  cases κ with
  | solo =>
    cases ds with
    | fresh ctxs => exact absurd (dsProved_solo_fresh ctxs) hn
    | stopped w => exact absurd (dsProved_solo_stopped w) hn
    | crashed w => exact hU hn
  | gen X L γph γt kr γp B KbL KbcL =>
    cases ds with
    | fresh ctxs => exact hU hn
    | crashed w => exact hU hn
    | stopped w =>
      intro cfg U γ id ρ E₀ N γn dir m γl γa R _
      iintro %Φ ⟨-, -, -, -, Hdir, -⟩ _
      iexfalso
      iapply srvMemberDir_gen_stopped X L γph γt kr γp B KbL KbcL γ ρ id cfg.DataDir' w
      iexact Hdir

/-- **`start`'s construction premise less the stop's slot** (`isServerBuiltM_C`'s rows without `srvStop.slot`,
whose `∃ cfg γk` would lose the post's `γk`): the one triple's built part `srvBuiltRC`. -/
theorem isServerBuiltM_RC (C : AuthC) (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (Er : RNEnv GF) (γn : RNNames GF)
    (b : GoInterface) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat)
    (LW : IProp GF := rnWalTokL γn (srvRAddr s))
    (hC : E.authMode = C.mode) :
    isServerBuiltM (GF := GF) C.isOn s γ ci TM E ρ γr Er γn b ai₀ at₀ c₀ x₀ N LW ⊢
      srvBuiltRC C s γ ci TM E ρ γr Er γn b ai₀ at₀ c₀ x₀ N LW := by
  have hK := srvKVInvsM_C (GF := GF) C s E γr
  cases C with
  | off =>
    have hA := applyBuilt_C (GF := GF) s γ ci b E γr ai₀ c₀ x₀ hC
    dsimp only [AuthC.isOn, srvKVInvsM] at hK
    unfold isServerBuiltM isServerBuilt srvBuiltRC
    simp only [AuthC.isOn, srvReqBuiltM_false, srvAppliedInvM_false, srvCM_false]
    iintro ⟨#Hci, #Hfb, #Hreqb, #Hrdb, #Hrunb, Hcrun, #Hsab, #Hai, #Hkvi, #Hti, #Hci', #Hrn, %HEr, Hrunh, Hwth, Hwtl, #Hdisk, #Hslg, #Hρrd, #Hmid, #Hmidc, #HmetaSnap, Hsnap, Hloop, Hsend, Happly, Hrdone, #HNR, #Hcv, #Hcci, #Hwci, #Hbound, #Hrvkb, Hw, Haw, Htpp, Hdone, Hstop, Hstopping, Hctx, Hcancel, Hread, Hlc, Hsc, Hscu, Hwg, HwgMu, Hcomm, Hnot, Happ, Hlr, Hlrl, Hfcr, HWB, Hwtok, Hsnapb⟩
    obtain ⟨h1, h2, h3, h4⟩ := HEr
    ihave Happ := hA.1 $$ Happ
    ihave HBr := srvBuiltRestartR_first .off s γ ci b E γr γn ai₀ at₀ c₀ x₀ h4.1 h3.2.2
      (by have := h3.1; have := h3.2.2; subst ai₀; word) h4.2 $$ [Hsnap Hloop Happly Happ Hsnapb]
    · iframe Hsnap Hloop Happly Happ Hsnapb
    iframe Hci Hfb Hreqb Hrdb Hrunb Hcrun Hsab Hai Hti Hci' Hrn Hrunh Hwth Hwtl Hdisk Hslg Hρrd Hmid Hmidc HmetaSnap HBr Hsend Hrdone HNR Hcv Hcci Hwci Hbound Hrvkb Hw Haw Htpp Hdone Hstop Hstopping Hctx Hcancel Hread Hlc Hsc Hscu Hwg HwgMu Hcomm Hnot Hlr Hlrl Hfcr HWB Hwtok
    isplitr
    · iapply hK.1 $$ Hkvi
    ipureintro; exact ⟨h1, h2, h3⟩
  | on γa =>
    have hA := applyBuiltOn_C (GF := GF) γa s γ ci b E γr ai₀ c₀ x₀ hC
    dsimp only [AuthC.isOn] at hK
    unfold isServerBuiltM isServerBuiltOn srvBuiltRC
    simp only [AuthC.isOn]
    iintro ⟨#Hci, #Hfb, #Hreqb, #Hrdb, #Hrunb, Hcrun, #Hsab, #Hai, #Hkvi, #Hti, #Hci', #Hrn, %HEr, Hrunh, Hwth, Hwtl, #Hdisk, #Hslg, #Hρrd, #Hmid, #Hmidc, #HmetaSnap, Hsnap, Hloop, Hsend, Happly, Hrdone, #HNR, #Hcv, #Hcci, #Hwci, #Hbound, #Hrvkb, Hw, Haw, Htpp, Hdone, Hstop, Hstopping, Hctx, Hcancel, Hread, Hlc, Hsc, Hscu, Hwg, HwgMu, Hcomm, Hnot, Happ, Hlr, Hlrl, Hfcr, HWB, Hwtok, Hsnapb⟩
    obtain ⟨h1, h2, h3, h4⟩ := HEr
    ihave Happ := hA.1 $$ Happ
    ihave HBr := srvBuiltRestartR_first (.on γa) s γ ci b E γr γn ai₀ at₀ c₀ x₀ h4.1 h3.2.2
      (by have := h3.1; have := h3.2.2; subst ai₀; word) h4.2 $$ [Hsnap Hloop Happly Happ Hsnapb]
    · iframe Hsnap Hloop Happly Happ Hsnapb
    iframe Hci Hfb Hreqb Hrdb Hrunb Hcrun Hsab Hai Hti Hci' Hrn Hrunh Hwth Hwtl Hdisk Hslg Hρrd Hmid Hmidc HmetaSnap HBr Hsend Hrdone HNR Hcv Hcci Hwci Hbound Hrvkb Hw Haw Htpp Hdone Hstop Hstopping Hctx Hcancel Hread Hlc Hsc Hscu Hwg HwgMu Hcomm Hnot Hlr Hlrl Hfcr HWB Hwtok
    isplitr
    · iapply hK.1 $$ Hkvi
    ipureintro; exact ⟨h1, h2, h3⟩

/-- A first start's built part is the one triple's at the start point `[]`, `at₀ = 0`. -/
theorem srvBuiltG_S (on : Bool) (γa : auth.AuthNames) (srv : Loc) (γA : ApplyNames) (ci : Loc)
    (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (E₀ : apply.AEnv GF) (id : w64)
    (γn : NetNames GF) (γk : GName) (γrn : RNNames GF) (b : GoInterface) (N : Nat)
    (hon : E.authOn = on) (hC : on = true → E.authMode = .on γa) :
    srvBuiltG on srv γA ci TM E ρ ρ.rd
        (srvErM on ρ E₀ (W64 0) (W64 0) (bootKVOf on) id (srvTrKey γn γk) (srvTrStopK γk))
        γrn b (W64 0) (W64 0) (bootKVOf on) N ∗ srvBuildGap srv γrn ρ.rd.cursor (W64 0) (W64 0) ⊢
      MemberDir.srvBuiltS on γa srv γA ci TM E ρ E₀ id γn γk γrn b (W64 0) [] N
        (rnWalTokLM (SrvCustody.keeps (GF := GF) .solo) γrn (srvRAddr srv)) := by
  refine (isServerBuilt_of_gapM on srv γA ci TM E ρ ρ.rd _ γrn b (W64 0) (W64 0) (W64 0) (bootKVOf on) N).trans ?_
  unfold MemberDir.srvBuiltS
  cases on with
  | false =>
    exact isServerBuiltM_RC .off srv γA ci TM E ρ ρ.rd _ γrn b (W64 0) (W64 0) (W64 0) _ N _
      (E.authMode_off_of_authOn hon)
  | true =>
    exact isServerBuiltM_RC (.on γa) srv γA ci TM E ρ ρ.rd _ γrn b (W64 0) (W64 0) (W64 0) _ N _
      (hC rfl)

/-- A first start's lease rows are the one triple's at the empty data (no recovered lease). -/
theorem srvLeaseRun_fresh (on : Bool) (srv : Loc) (E : apply.AEnv GF) (m : lease.Mode) (vs : List w64)
    (ctxs : List (List w8)) :
    lease.srvInv on srv E m ∗ leaseTTLRowR srv vs ⊢
      MemberDir.srvLeaseRun (GF := GF) on srv E m vs (.fresh ctxs) ∅ := by
  unfold MemberDir.srvLeaseRun
  iintro ⟨#Hi, Hr⟩
  ihave #Hi := lease.srvInv_srvInvAt on srv E m $$ Hi
  isplitl []
  · iexists [], [], (W64 0)
    isplitr
    · ipureintro
      refine ⟨?_, rfl⟩
      have hLe : ((∅ : backend.Data).lookup go!"lease").getD ∅ = ∅ := rfl
      rw [hLe]; simp [backend.bktEnts]
    have h1 : lease.recMap (([] : List (w64 × w64 × w64)).zip ([] : List Loc)) = ∅ := rfl
    have h2 : lease.recTTLs (W64 0) ([] : List (w64 × w64 × w64)) = ∅ := rfl
    rw [h1, h2]
    iexact Hi
  iexact Hr

theorem srvMemberDir_solo_fresh (γ : SrvRaft) (ρ : ReqNames) (id : w64) (dd : GoString) (ctxs : List (List w8)) :
    srvMemberDir (GF := GF) .solo γ ρ id dd (.fresh ctxs) ⊢
      (letI : MemStorReg GF := ⟨γ.reg⟩
       iprop(memberAreasFresh dd ∗ raft.nodeStartAt γ.cl srvClusterN γ.vs id (.boot ctxs) ∗
        snap.dirFresh (γ.snapLoc id) ∗ memStorRegAuth (∅ : GMap Loc MemStorNamesRec))) := by
  unfold srvMemberDir; exact .rfl

theorem bootContract_fresh (R : IProp GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (U : BootURLs)
    (γ : SrvRaft) (id : w64) (N : Nat) (dir : w64 → List GoString) (ctxs : List (List w8)) :
    MemberDir.bootContract (GF := GF) R cfg U γ id N dir (.fresh ctxs) ⊢
      (letI : MemStorReg GF := ⟨γ.reg⟩; bootstrapContractF R cfg U γ id ctxs N dir) := by
  unfold MemberDir.bootContract; exact .rfl

theorem namesFresh_ite (on : Bool) (γa : auth.AuthNames) :
    auth.namesFresh (GF := GF) on γa ⊢ (if on then srvAuthNamesFresh γa else iprop(True)) := by
  cases on
  · simp only [Bool.false_eq_true, ↓reduceIte]; exact true_intro
  · simp only [↓reduceIte]; exact (MemberDir.namesFresh_true_iff_srv γa).1

/-- **`(solo, fresh ctxs)`**: the first start's core `NewServer.specGAtA`, behind the bundles' elim laws. -/
theorem NewServer.wp_proof_fresh (hF : ∀ on cmp : Bool, NewServer.specGAtA (GF := GF) (hG := hG) on cmp)
    (ctxs : List (List w8)) (on cmp : Bool) :
    NewServer.specCase (GF := GF) (hG := hG) .solo (.fresh ctxs) on cmp := by
  intro cfg U γ id ρ E₀ N γn dir m γl γa R _
  letI : MemStorReg GF := ⟨γ.reg⟩
  iintro %Φ ⟨Henv, Hcfg, Hboot, Htok, Hdir, #Hsrl, Hids, Hkv, Hlease, Hauth, Hnet, HR⟩ HΦ
  icases envOk_elim $$ Henv with ⟨#Hpkg, #Hcci, %henv⟩
  obtain ⟨Hvoff, Hbnd, Hrb, Hbuq, Hdisk⟩ := henv
  iunfold MemberDir.cfgOk at Hcfg
  icases Hcfg with ⟨%hc1, %hc2, %hc3, %hc4, #Hfg, #Hlcp, #Hzlg, #Hcfgro⟩
  obtain ⟨Hbco, Hbcf, Hcbl, Hmrb, Hmto, Hrnc, Hmmap, -, Hdwd, Hnsc, Hfgp⟩ := hc1
  obtain ⟨Hcb, -, -, Hkcmp, Hatok, Hlbc⟩ := hc2
  obtain ⟨HρRaft, Hrule, Hblen, HpU, HfU, HfC⟩ := hc3
  obtain ⟨HrbN, Hbwb⟩ := hc4
  ihave #Hboot := bootContract_fresh R cfg U γ id N dir ctxs $$ Hboot
  icases srvMemberDir_solo_fresh γ ρ id cfg.DataDir' ctxs $$ Hdir with ⟨Hareas, Hns, Hsd, Hrauth⟩
  ihave Hwdf := wal.bootRes_intro cfg cfg.DataDir' rfl Hdwd $$ Hareas
  ihave Hnboot := (raft.nodeStartAt_boot_iff γ.cl srvClusterN γ.vs id ctxs).1 $$ Hns
  icases snap.dirFresh_elim (γ.snapLoc id) $$ Hsd with ⟨%γd, %Hsloc, Hsdir⟩
  icases srvReqIds_elim ρ E₀ id $$ Hids with
    ⟨%Hpfx, #Hidc, #Hpfxi, #Hidk, #HNZ0, Hids, Hwtok, #Hpmint, #Hrdctx⟩
  icases kvMember_elim on ρ E₀ $$ Hkv with ⟨%hkv, #Hkvinv, Hkvs, Hcok, Hrev, Hrd⟩
  obtain ⟨Hc0, Hch0, Hlog0, HEcmp, HNx0⟩ := hkv
  ihave Hlslot := lease.lessorFresh_elim γl $$ Hlease
  ihave Hγa := namesFresh_ite on γa $$ Hauth
  icases rafthttp.memberNet_elim γn (srvNet γ) γ.vs id dir $$ Hnet with ⟨#Hnet, -, %hn⟩
  obtain ⟨Hγn1, Hγn2, Hdirok, Hrdirs⟩ := hn
  have Hγn : γn.N = srvNet γ ∧ γn.dir = dir := ⟨Hγn1, Hγn2⟩
  have h' := hF on cmp cfg U γ id ctxs ρ E₀ N (fun _ => srvFloorFact E₀) γn dir γd m γl γa R
    HρRaft Hrule Hnsc Hc0 Hch0 Hlog0 Hkcmp Hcbl Hmrb Hmto Hcb (HEcmp.trans Hkcmp) HNx0 Hbnd Hrb HrbN Hblen
    Hpfx rfl Hfgp Hdirok HpU HfU HfC Hrnc Hrdirs Hatok Hlbc Hbco Hbcf Hbwb
  iapply h' $$ [-HΦ]
  · isplitl [Hγa]
    · iexact Hγa
    isplitl [Hlslot]
    · iexact Hlslot
    iframe
    iframe %Hγn
    iframe %Hsloc
    iframe %Hvoff
    iframe %Hbuq
    iframe %Hdisk
    iframe %Hmmap
    iframe #
  inext
  iintro %srv %err ⟨HR, Hpost⟩
  iapply HΦ
  isplitl [HR]
  · iexact HR
  icases Hpost with (⟨%He, Htok⟩ | ⟨%He, Htok, %γA, %ci, %TM, %E, %γrn, %b, %γk, %τ, %Hq,
    Hss, Hwb, Hbuilt, Hgap, Hsb, Hsv, Hmc, Hrc, Hnm, Htt, Hres, #Hli, Httl, #Hcc, #Hao, Hsk⟩)
  · ileft
    isplitr
    · ipureintro; exact He
    iframe Htok
    iapply (srvDirErr_solo (GF := GF))
  iright
  isplitr
  · ipureintro; exact He
  iframe Htok
  iexists γA, ci, TM, E, γrn, b, γk, τ, (W64 0), ([] : List EntryModel), (∅ : backend.Data)
  isplitr
  · ipureintro
    exact ⟨Hq.1, Hq.2.1, Hq.2.2.1, Hq.2.2.2, rfl, rfl⟩
  isplitl [Hbuilt Hgap]
  · iapply srvBuiltG_S on γa srv γA ci TM E ρ E₀ id γn γk γrn b N Hq.2.1 Hq.2.2.1 $$ [Hbuilt Hgap]
    iframe Hbuilt Hgap
  isplitl [Hss Hwb Hsb Hsv Hmc Hrc]
  · iunfold MemberDir.srvServed
    iframe Hss Hwb Hsb Hsv Hmc Hrc Hcc Hao
  isplitl [Hnm Htt Hres]
  · iunfold MemberDir.netUp
    iframe Hnm Htt Hres
  isplitl [Httl]
  · iapply srvLeaseRun_fresh on srv E m γ.vs ctxs $$ [Httl]
    iframe Hli Httl
  isplitl [Hsk]
  · iexact Hsk
  iapply (srvDirRun_solo (GF := GF) γ id cfg.DataDir' γrn)

/-- **The one triple** (§1.4): the cores' cases (`(solo, fresh)`: `hF`, `NewServer.wp_proofGAtA`'s spec;
`(solo, stopped)`: `hR`, `NewServer.wp_proofRG`'s), `False` at `(gen, stopped)`, the gated law `hU` elsewhere. -/
theorem NewServer.wp_proof (hF : ∀ on cmp : Bool, NewServer.specGAtA (GF := GF) (hG := hG) on cmp)
    (hR : NewServer.specRAt (GF := GF) (hG := hG))
    (κ : SrvCustody GF) (ds : DirState) (on cmp : Bool)
    (hU : ¬ dsProved κ ds → NewServer.arm.law (GF := GF) (hG := hG) κ ds on cmp) :
    NewServer.specCase (GF := GF) (hG := hG) κ ds on cmp := by
  by_cases hd : dsProved κ ds
  · cases κ with
    | gen X L γph γt kr γp B KbL KbcL => cases ds <;> exact (hd : False).elim
    | solo =>
      cases ds with
      | fresh ctxs => exact NewServer.wp_proof_fresh hF ctxs on cmp
      | stopped w => exact NewServer.wp_proof_stopped hR w on cmp
      | crashed w => exact (hd : False).elim
  · exact NewServer.wp_proof_gated κ ds on cmp hd hU

end proof

end EtcdGrove
end Perennial

end
