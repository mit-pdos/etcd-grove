/- Lean-first (no Rocq counterpart).

**A first start's built member as the restart's row at the empty applied log** (v6 §2.4 item 3, "Use `srvBuiltRCL` for
both producers ... specialize the shared row to `[]` on fresh startup"; v6.1 "one built result, one Start consumer";
member-start lead 7, 2026-12-12; I-R, I-W, I-B, I-S, I-CU). `NewServer`'s first-start core (`NewServer.wp_proofFreshCore`,
`skel/Specs/NewServerFresh.lean`) builds `srvBuiltGF (some i0) q` with its build gap; the restart's core builds `builtRF K`
(`restart/NewServerRestartBuilt.lean`). This module turns the former into the latter, at any seam `K`, from the inputs the
first start's row lacks:
* `srvSnapBootL_of_F`: the snapshot path's boot rows at the mode `some L` from `srvSnapBootF` at the mode's removal
  facts `L.Rm` (P0: the data store's, one invariant) and the install ticket tied to E.BkTie at the applied index `0`;
* `srvBuiltRCL_of_gapF`: `srvBuiltRCL (some L)` (the restart's built part, `a0 = []`, `t0 = 0`) from `srvBuiltGF (some i0)
  L.Rm`, the build gap, the loop's WAL view (`rnWalViewKF … rnViewK0 f`) and the snapshot inputs above (the slot-free form of
  `isServerBuiltC_of_gapL`: the stop's slot is `Start`'s, `srvStop.slot_introL` from `builtRF`'s keep);
* `builtRF_of_fresh`: `builtRF K cfg …` at the applied log `A' = []` and the empty data (no recovered lease), from the
  first start's rows, the inputs above at the mode `K.modeAt srv γrn.commit0`, the seam's member fact there (G1), its
  `Qo`/`Qs`, the monitors-off rows (G2) and the keep at the seam's directory row `K.RD`.
What the first start's producer still owes at the end of `NewServer` (the loop's view, the ticket, `Rm`, G1 and the
stage's narrowing 1 → 2, `skel/DbCert`'s `bootClosed`) is the fresh path's handover, moved from `Start` to `NewServer`'s
end: `notes`/HANDOFF (member-start lead 7). Defs tier. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Specs.NewServerFreshBuilt
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.NewServerRestartBuilt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthCompRowsL
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseApiFirst
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MemberDir

@[expose] public section

set_option linter.unusedSectionVars false
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.raft.v3

section rows
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext]
variable {GF : BundledGFunctors} [hG : HeapGS HasLC.hasLC GF]
variable [sem : go.Semantics]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]
variable [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]

/-- (I-B, I-S) **A first start's snapshot boot rows at the mode**: the rows of `srvSnapBootF (some i0) L.Rm` (the
release evidence at the mode's removal facts, P0) and the install ticket at the applied index `0` from the backend designated by E.BkTie. -/
theorem srvSnapBootL_of_F (L : SrvLent GF) (i0 : Fs.Ino) (s ci : Loc) (E : apply.AEnv GF)
    (γr : ReadNames) (γA : ApplyNames) (hlm : γr.kv.lm ≠ .revocable) (hdf : L.dfSlot = none) :
    srvSnapBootF (GF := GF) (some i0) L.Rm s ci E γr γA ∗
        (∃ D : mvcc.KBReal, ⌜E.BkTie = srvBkTie D⌝ ∗ ∀ J : Fs.Ino, L.Tk D.γB i0 J (W64 0)) ⊢
      srvSnapBootL (some L) s ci E γr γA := by
  rw [srvSnapBootL.eq_2, srvSnapResL.eq_2]
  simp only [SrvLent.pathAt, SrvLent.offAt, hdf,
    srvEpochOpen, Option.isSome, Bool.false_eq_true, ↓reduceIte]
  unfold srvSnapBootF srvSnapResM srvBkPathM
  iintro ⟨⟨#Hro, ⟨%d, %al, %dd, %Htie, #Hsc, Hbo, #Hal, #Hdd, ⟨%J, Hp⟩, HdfOff, Hbf⟩⟩, Htk⟩
  icases Htk with ⟨%D, %hD, Htk⟩
  have hDeq : D = d := srvBkTie_inj (GF := GF) D d (hD.symm.trans Htie)
  subst D
  ihave Htk := Htk $$ %J
  isplitr
  · iexact Hro
  isplitr
  · ipureintro; exact fun h => absurd h hlm
  iexists i0, J, d, al, dd
  iframe Hsc Hbo Hal Hdd Hp HdfOff Hbf Htk
  ipureintro; exact Htie

/-- (I-R, I-W, I-B, I-S, I-CU) **A first start's built part as the restart's, at the mode** (`isServerBuiltC_of_gapL`
without the stop's slot, from `srvBuiltGF` at the mode's removal facts): from `NewServer`'s first-start built part
`srvBuiltGF (some i0) L.Rm` and its build gap, the loop's WAL view that raft's lend parks (`rnWalViewKF … rnViewK0 f`)
and the ticket tied to the actual backend, the restart's built part `srvBuiltRCL (some L)` at
the empty applied log (`γn.a0 = []`, `γn.t0 = 0`, the first start's) with the loop's keep-mode share. -/
theorem srvBuiltRCL_of_gapF (L : SrvLent GF) (i0 : Fs.Ino) (f : Bool) (γa : auth.AuthNames) (s : Loc)
    (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames)
    (Er : RNEnv GF) (γn : RNNames GF) (b : GoInterface) (ai₀ at₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat)
    (hC : E.authMode = (AuthC.on γa).mode) (hlm : γr.kv.lm ≠ .revocable) (hdf : L.dfSlot = none) (Lk : TLink GF := srvLink γr.raft.raft ρ.lw)
    (PrW : GMap GoString backend.BktData → IProp GF := fun _ => iprop(True))
    (qo : Option Qp := none) :
    srvBuiltGF (some i0) L.Rm s γ ci TM E ρ γr Er γn b ai₀ c₀ x₀ N L.Own L.Cb L.Hn Lk PrW qo ∗ srvBuildGap s γn γr.cursor ai₀ at₀ ∗
        rnWalViewKF γn.walK rnViewK0 f ∗
        (∃ D : mvcc.KBReal, ⌜E.BkTie = srvBkTie D⌝ ∗ ∀ J : Fs.Ino, L.Tk D.γB i0 J (W64 0)) ⊢
      srvBuiltRCL (some L) (.on γa) s γ ci TM E ρ γr (γr.raft.raft.boot.length) Er γn b ai₀ at₀ c₀ x₀ N
        (rnWalTokLK γn (srvRAddr s)) Lk PrW qo := by
  have hK := srvKVInvsM_C (GF := GF) (.on γa) s E γr
  try dsimp only [AuthC.isOn] at hK
  unfold srvBuiltGF srvBuildGap srvUberRowM
  iintro ⟨⟨#Hci, #Hlp, ⟨%v, #Hfb⟩, #Hreqb, ⟨%vr, #Hrdb⟩, #Hrunb, Hcrun, #Hsab, #Hai, #Hkvi, #Hti, #Hci',
      #Hrn, %HEr, Hrunh, Hwth, Hwtl, %Hdisk, %Hslg, %Hρrd, #Hmid, %Hmidc, #HmetaSnap, Hloop, Hsend, Happly, Hrdone,
      #Hcci, #Hwci, Hw, Haw, Htpp, Hdone, Hstop, Hstopping,
      Hctx, Hcancel, Hread, Hlc, Hsc, Hscu, Hwg, HwgMu, Hcomm, Hnot, Happ, Hlr, Hlrl, Hfcr,
      ⟨%kv, #Hkv, #HisKV, %HkvE⟩, HWB, #HNR, #Hcv, %Hbound, #Hrvkb,
      ⟨%ua, Hua, #HuB, #Hfor, Hakv⟩, Hwtok, Hsnapb⟩, Hsnap, Hview, Htk⟩
  obtain ⟨h1, h2, h3, h4a, h4b⟩ := HEr
  -- the loop's token from the parked view
  ihave Hloop := rnLoopTok_of_preKF γn f $$ [Hloop Hview]
  · iframe Hloop Hview
  -- the snapshot path's rows at the mode, with the ticket
  ihave Hsnapb := srvSnapBootL_of_F L i0 s ci E γr γ hlm hdf $$ [Hsnapb Htk]
  · iframe Hsnapb Htk
  -- the apply thread's resources directly at `applyBuiltR ... qo`
  ihave %Hrw := srvKVInvsM_rows true s E γr $$ Hkvi
  have hcEq : c₀ = ai₀ := by have := h3.1; have := h3.2.2; subst ai₀; word
  ihave Happ : applyBuiltR (.on γa) s γ ci b E γr γr.raft.raft.boot.length ai₀ c₀ x₀ [] ai₀ (W64 0) ρ.lw qo $$ [Happ Hua Hakv]
  · have hT : ∀ k, srvTokRights γr.raft E k = acTok (GF := GF) γr.raft (.on γa) k :=
      fun k => srvTokRights_eq γr.raft (.on γa) E k hC
    cases qo with
    | none =>
      unfold applyBuiltNAMOpt applyBuiltNAM applyBuiltNAOn applyBuiltR
      rw [srvRestM_nil E γr (Hrw rfl).2]
      icases Happ with ⟨%st₀, %a, %t, %fl, Hth, %Hok, Hbe, %Hbt, Hca, Hrt, Hlg, Hbm, Hrdk, Hbo, Hra, Har, Hrdat, Hao, Hal,
        Hkr, Hrest, Hap, Hfs, Htok⟩
      iexists st₀, a, t, fl, ai₀, srvAuthSt0
      rw [← hT]
      iframe Hth Hbe Hca Hrt Hlg Hbm Hrdk Hbo Hra Hrdat Hao Hal Hrest Hap Hfs Htok
      isplitr
      · ipureintro; exact ⟨loopOk_of_L Hok.1, by rw [← hcEq]; exact Hok.2, by simp⟩
      isplitr
      · ipureintro; exact Hbt
      isplitl [Hua Har Hakv]
      · iexists ua
        ihave Hres : acRes (.on γa) s E (srvApi.srvChan γ ρ.lw) ua srvAuthSt0 $$ [Har]
        · iapply (acRes_any (.on γa) s E ua srvAuthSt0).2; iframe HuB Har
        iframe Hua Hres Hfor Hakv
      isplitl [Hkr]
      · iapply (kvRunM_nil_on γr ai₀ c₀ x₀).1; iapply kvRun_nil_on $$ Hkr
      iapply (ciLoadSup_of_loaded _ _ _ Hok.1.2.2)
    | some q =>
      unfold applyBuiltNAMOpt applyBuiltNAOnQ applyBuiltR
      rw [srvRestM_nil E γr (Hrw rfl).2]
      icases Happ with ⟨%st₀, %a, %t, %fl, Hth, %Hok, Hbe, %Hbt, Hca, Hrt, Hlg, Hbm, Hrdk, Hbo, Hra, Har, Hrdat, Hao, Hal,
        Hkr, Hrest, Hap, Hfs, Htok⟩
      iexists st₀, a, t, fl, ai₀, srvAuthSt0
      rw [← hT]
      iframe Hth Hbe Hca Hrt Hlg Hbm Hrdk Hbo Hra Hrdat Hao Hal Hrest Hap Hfs Htok
      isplitr
      · ipureintro; exact ⟨loopOk_of_L Hok.1, by rw [← hcEq]; exact Hok.2, by simp⟩
      isplitr
      · ipureintro; exact Hbt
      isplitl [Hua Har Hakv]
      · iexists ua
        ihave Hres : acRes (.on γa) s E (srvApi.srvChan γ ρ.lw) ua srvAuthSt0 $$ [Har]
        · iapply (acRes_any (.on γa) s E ua srvAuthSt0).2; iframe HuB Har
        iframe Hua Hres Hfor Hakv
      isplitl [Hkr]
      · iapply (kvRunM_nil_on γr ai₀ c₀ x₀).1; iapply kvRun_nil_on $$ Hkr
      iapply (ciLoadSup_of_loaded _ _ _ Hok.1.2.2)
  ihave HBr : srvBuiltRestartRL (some L) (.on γa) s γ ci b E γr γr.raft.raft.boot.length γn ai₀ at₀ c₀ x₀ ρ.lw qo $$ [Hsnap Hloop Happly Happ Hsnapb]
  · icases Hsnap with ⟨%ms, #Hms, Hsnap⟩
    iunfold srvBuiltRestartRL
    iexists []
    rw [h4a, h4b]
    rw [show W64 (([] : List EntryModel).length) = ai₀ by rw [h3.2.2]; rfl]
    iframe Hloop Happly Happ
    isplitr
    · ipureintro; exact ⟨List.nil_prefix, Or.inl rfl⟩
    isplitl [Hsnap]
    · iexists ms; iframe Hms
      iapply rnSnapOnceR_first $$ Hsnap
    rw [show ai₀ + ai₀ = W64 0 by rw [h3.2.2]; rfl]
    icases srvSnapOwnL_of_boot (some L) s ci E γr γ $$ Hsnapb with ⟨Hso, -⟩
    iexact Hso
  ihave #Hfb2 : (∃ v : SrvFields, srvFieldsBuilt s γ ci γr.raft.raft.cl TM E γr.kv γr.raft.raft ρ.lw v PrW) $$ []
  · unfold srvFieldsBuiltNA
    iexists v
    unfold srvFieldsBuilt
    try dsimp only [SrvLent.tmhOpt]
    iframe Hfb
  ihave #Hrdb2 : (∃ v : ReadFields, srvReadBuilt s E v) $$ []
  · unfold srvReadBuiltNK
    iexists { vr with kv := kv }
    unfold srvReadBuilt
    iframe Hkv HisKV Hrdb
    ipureintro; exact HkvE
  ihave #Hkvi2 := hK.1 $$ Hkvi
  have HEr3 : Er.C = srvCM ρ E ai₀ c₀ x₀ ∧ Er.γr = γr ∧ (uint.Z c₀ ≤ uint.Z ai₀ ∧ γn.pre = [] ∧ ai₀ = W64 0) :=
    ⟨h1, h2, h3⟩
  unfold srvBuiltRCL
  try dsimp only [SrvLent.tmhOpt]
  ihave Hwth : srvWalAt (some L) γn s (1 : Qp).half γr $$ [Hwth]
  · simp only [srvWalAt]
    iframe Hwth
    iintro !> %h
    exact absurd h hlm
  iframe Hci Hlp Hfb2 Hreqb Hrdb2 Hrunb Hcrun Hsab Hai Hkvi2 Hti Hci' Hrn Hrunh Hwth Hwtl Hmid HmetaSnap HBr Hsend
  iframe Hrdone HNR Hcv Hcci Hwci Hrvkb Hw Haw Htpp Hdone Hstop Hstopping Hctx Hcancel Hread Hlc Hsc Hscu Hwg HwgMu
  iframe Hcomm Hnot Hlr Hlrl Hfcr HWB Hwtok
  iframe %

/-- (I-R, I-W, I-B, I-S, I-CU) **A first start's built member is `builtRF` at the empty applied log** (v6 §2.4 item 3,
the shared row specialized to `[]`): at any seam `K`, from the first-start core's rows (`NewServer.specFreshK`'s success
post: `srvBuiltGF (some i0) q` at `bootKVOn`, the build gap, the serve, monitor, network and lease rows), the loop's
parked WAL view, the mode's release evidence and install ticket at `K.modeAt srv γrn.commit0`, the seam's member fact
there (G1), its `Qo γrn`, the stop's WAL token and `Qs i0 h`, the monitors-off rows (G2), the keep at the seam's
directory row and the deployment's KV start facts (`kvMember`'s: `restartKV ρ.rd.kv [] = bootKVOn`) and auth setting
off. The applied log `A' = []` and the data `D' = ∅` (no recovered lease: `lease.srvInv_srvInvAt` at the empty
snapshot). -/
theorem builtRF_of_fresh (K : RestartSeam GF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (srv : Loc)
    (ρ : ReqNames) (E₀ : apply.AEnv GF) (lg : Loc) (γn : NetNames GF) (idm : w64) (lm : lease.Mode) (γl : GName)
    (hlog : ρ.rd.kv.log0 = [[], []]) (hch : ρ.rd.kv.ch0 = apply.alarmChain true false false)
    (hau : ρ.rd.kv.au = false) (hlm : ρ.rd.kv.lm ≠ .revocable)
    (γa : auth.AuthNames) (γA : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF) (E : apply.AEnv GF)
    (γrn : RNNames GF) (b : GoInterface) (γk : GName) (τ : SrvTr GF) (i0 : Fs.Ino) (h : WalH GF)
    (f : Bool)
    (hE : cfg.Logger' = lg ∧ envAgree E E₀ ∧ E.authMode = .on γa ∧ mvcc.api.mvccLeases E.γ = γl ∧ γrn.wal.h = h)
    (hMem : K.Mem srv ρ.rd γrn.id γrn.commit0)
    (links : ReadNames → Nat → GName → TLink GF := fun γr _ lw => srvLink γr.raft.raft lw)
    (prs : ReadNames → Nat → GName → GMap GoString backend.BktData → IProp GF := fun _ _ _ _ => iprop(True))
    (qo : Option Qp := none) :
    K.Qo γrn ∗ K.Qs i0 h ∗
      srvWatchBuilt srv E ∗
      srvBuiltGF (some i0) K.Rm srv γA ci TM E ρ ρ.rd
        (srvErM ρ E₀ (W64 0) (W64 0) bootKVOn idm (srvTrKey γn γk) (srvTrStopK γk) true) γrn b (W64 0) (W64 0) bootKVOn
        (2 ^ 48 - 1) K.Sd K.Cb K.Hn (links ρ.rd ρ.rd.raft.raft.boot.length ρ.lw) (prs ρ.rd ρ.rd.raft.raft.boot.length γA.ph.ls) qo ∗
      srvBuildGap srv γrn ρ.rd.cursor (W64 0) (W64 0) ∗
      rnWalViewKF γrn.walK rnViewK0 f ∗
      (∃ D : mvcc.KBReal, ⌜E.BkTie = srvBkTie D⌝ ∗ ∀ J : Fs.Ino, K.TkS srv γrn.commit0 D.γB i0 J (W64 0)) ∗
      srvServeBuilt srv E cfg ∗ srvSVRes srv E ∗
      -- (#99 boot6, 2026-12-19; until then the raw serving stock and `srvMonitorsOff`) the monitors' run configuration
      -- with the gRPC run pool's stocks, the checks as the deployment says (the fresh producer's)
      srvMonitorCfg srv cfg ∗ srvMonitorsRun srv E ρ.rd true ∗
      srvReadyCloser srv E ∗
      srvNetMember γn srv idm τ ∗ srvTrTok γn τ ∗ srvServeSlots γn τ ∗
      lease.srvInv srv E lm ∗
      srvCfgFieldAddr srv go!"ClientCertAuthEnabled" ↦□ cfg.ClientCertAuthEnabled' ∗
      □ srvAuthStoreOn srv E.authMode E.RD ∗
      srvStop.keepL srv cfg E γrn γk K.RD ⊢
    builtRF K cfg srv ρ E₀ lg γn idm lm γl links prs qo := by
  obtain ⟨hlg, hag, hγa, hγl, hh⟩ := hE
  have hkv : restartKV ρ.rd.kv [] = bootKVOn := MemberDir.restartKV_nil ρ.rd.kv hlog hch
  iintro ⟨Hqo, Hqs, Hwb, Hsb, Hgap, Hview, Htk, Hserve, Hsv, Hmc, HmonR, Hrc, Hnm, Htr, Hslots,
    #Hls, #Hcca, #Hau, Hkeep⟩
  ihave Hsb := srvBuiltRCL_of_gapF (K.modeAt srv γrn.commit0) i0 f γa srv γA ci TM E ρ ρ.rd _ γrn b
    (W64 0) (W64 0) (W64 0) bootKVOn (2 ^ 48 - 1) (by rw [hγa]; rfl) hlm rfl
    (links ρ.rd ρ.rd.raft.raft.boot.length ρ.lw) (prs ρ.rd ρ.rd.raft.raft.boot.length γA.ph.ls) qo $$ [Hsb Hgap Hview Htk]
  · have hRm : (K.modeAt srv γrn.commit0).Rm = K.Rm := rfl
    have hTk : (K.modeAt srv γrn.commit0).Tk = K.TkS srv γrn.commit0 := rfl
    have hOwn : (K.modeAt srv γrn.commit0).Own = K.Sd := rfl
    have hCb : (K.modeAt srv γrn.commit0).Cb = K.Cb := rfl
    have hHn : (K.modeAt srv γrn.commit0).Hn = K.Hn := rfl
    rw [hRm, hTk, hOwn, hCb, hHn]
    iframe Hsb Hgap Hview Htk
  ihave #Hli := lease.srvInv_srvInvAt srv E lm $$ Hls
  iunfold builtRF
  iexists γa, γA, ci, TM, E, γrn, b, γk, τ, (W64 0), ([] : List EntryModel), (∅ : backend.Data), i0, h,
    ρ.rd.raft.raft.boot.length
  rw [hkv]
  iframe Hqo Hqs Hwb Hsb Hserve Hsv Hmc HmonR Hrc Hnm Htr Hslots Hcca Hau Hkeep
  isplitr
  · ipureintro; exact ⟨hlg, hag, hγa, hγl, hh, hMem, hau⟩
  iexists [], [], (W64 0)
  isplitr
  · ipureintro
    refine ⟨?_, rfl⟩
    have hLe : ((∅ : backend.Data).lookup go!"lease").getD ∅ = ∅ := rfl
    rw [hLe]; simp [backend.bktEnts]
  have h1 : lease.recMap (([] : List (w64 × w64 × w64)).zip ([] : List Loc)) = ∅ := rfl
  have h2 : lease.recTTLs (W64 0) ([] : List (w64 × w64 × w64)) = ∅ := rfl
  rw [h1, h2]
  iexact Hli

end rows

end Skel
end etcd_dist
end EtcdGrove
end Perennial
