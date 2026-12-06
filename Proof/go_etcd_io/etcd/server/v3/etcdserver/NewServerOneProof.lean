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
      ⌜EtcdVerifyOff (GF := GF) ∧ threadBound GF ≤ backend.rdPoolN ∧ receiptBound GF ≤ 2 ^ 48 ∧ authRecordsFit ∧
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

theorem srvLeaseRun_stopped (srv : Loc) (E : apply.AEnv GF) (m : lease.Mode) (vs : List w64) (w : DirImage)
    (D' : backend.Data) :
    (∃ (recs : List (w64 × w64 × w64)) (ls : List Loc) (mt : w64),
      ⌜backend.bktEnts ((D'.lookup go!"lease").getD ∅) = recs.map lease.leaseRecEnc ∧ ls.length = recs.length⌝ ∗
      lease.srvInvAt false srv E m (lease.recMap (recs.zip ls), ∅, lease.recTTLs mt recs)) ⊢
      MemberDir.srvLeaseRun (GF := GF) false srv E m vs (.stopped w) D' := by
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
  obtain ⟨Hvoff, Hbnd, Hrb, Haufit, Hbuq, Hdisk⟩ := henv
  iunfold MemberDir.cfgOk at Hcfg
  icases Hcfg with ⟨%hc1, %hc2, %hc3, %hc4, #Hfg, #Hlcp, #Hzlg, #Hcfgro⟩
  obtain ⟨Hbco, -, Hcbl, Hmrb, Hmto, Hrnc, Hmmap, Hfnc, Hdwd, -, Hfgp⟩ := hc1
  obtain ⟨Hcb, -, Hkcmp, -, Hlbc⟩ := hc2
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
    HρRaft HrN Hrule Hnsm Hc0 Hch0 Hlog0 Hkcmp Hcbl Hmrb Hmto Hcb (HEcmp.trans Hkcmp) HNx0 Hbnd Hrb HrbN Hblen
    Hpfx rfl Hfgp Hdirok HpU HfU HfC Hrnc Hrdirs Hlbc Hbco Hfnc Hdwd Hbwb
  iapply h' $$ [-HΦ HR]
  · isplitl [Hlslot]
    · iexact Hlslot
    iframe
    iframe %Hγn
    iframe %Hvoff
    iframe %Haufit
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
  · iapply srvLeaseRun_stopped srv E m γ.vs w D' $$ Hls
  isplitl [Hsk]
  · iexact Hsk
  iapply (srvDirRun_solo (GF := GF) γ id cfg.DataDir' γrn)

/-! ### The proof -/

/-- A stopped image is never in the generation's keep slot: the directory predicate is `False`. -/
theorem srvMemberDir_gen_stopped (X : SrvKeepCtx) (L : GooseLocalGS GF) (γph γt : GName) (kr : SrvKeepKey GF)
    (KbL KbcL : GooseLocalGS GF → SrvKN GF → IProp GF) (γ : SrvRaft) (ρ : ReqNames) (id : w64) (dd : GoString)
    (w : DirImage) :
    srvMemberDir (GF := GF) (.gen X L γph γt kr KbL KbcL) γ ρ id dd (.stopped w) ⊢ False := by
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
  | gen X L γph γt kr KbL KbcL =>
    cases ds with
    | fresh ctxs => exact hU hn
    | crashed w => exact hU hn
    | stopped w =>
      intro cfg U γ id ρ E₀ N γn dir m γl γa R _
      iintro %Φ ⟨-, -, -, -, Hdir, -⟩ _
      iexfalso
      iapply srvMemberDir_gen_stopped X L γph γt kr KbL KbcL γ ρ id cfg.DataDir' w
      iexact Hdir

end proof

end EtcdGrove
end Perennial

end
