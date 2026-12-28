/- I-F, I-W, I-B, I-R, I-S. The first start at the one-row facade.
The code-side resources are kept together at the return of NewServer.
The constructor assembles the actual BuiltR once the two stores and
raft supply their running rows. No Start kit or boot-only member. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterStage
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.CorruptRows
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.SrvLentWrite
public import Spec.go_etcd_io.etcd.server.v3.etcdserver.EtcdServer__Start
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.NewServerImageLaw4
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Specs.FacadeRun
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.NewServerFreshSeam
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.FreshBuiltRF
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.FacadeFresh
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.RestartGlue
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.BootDist
public import Proof.go_etcd_io.raft.v3.BootMarshal

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur)

/-- I-R. The core's built server exposes the raft member's read-only ID. -/
private theorem fresh_member_id [GooseExts] [GooseSemantics] [GooseInterp]
    [GoGlobalContext] {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
    [go.Semantics] [go_etcd_io.raft.v3.Assumptions] [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    (t : Option Fs.Ino) (q : w64 → IProp GF) (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (Er : RNEnv GF) (γn : RNNames GF)
    (b : GoInterface) (ai₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat) (Own : w64 → IProp GF) (Lk : TLink GF)
    (PrW : GMap GoString backend.BktData → IProp GF) (qo : Option Qp := none) :
    srvBuiltGF t q s γ ci TM E ρ γr Er γn b ai₀ c₀ x₀ N Own (Lk := Lk) (PrW := PrW) (qo := qo) ⊢ srvMemberIDAddr s ↦□ γn.id := by
  iintro H
  iunfold srvBuiltGF at H
  iNamedPrefix H "F"
  iexact FHmid

set_option maxHeartbeats 1000000 in
/-- I-W. Install the seam's durable commit translation and its floor-raise witness's conversion (WAL lead 84) in the
apply thread's WAL half. All other fields stay at the same link and floor. -/
private theorem srvBuiltGF_with_cb [GooseExts] [GooseSemantics] [GooseInterp]
    [GoGlobalContext] {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
    [go.Semantics] [go_etcd_io.raft.v3.Assumptions] [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    (t : Option Fs.Ino) (q : w64 → IProp GF) (s : Loc) (γ : ApplyNames) (ci : Loc) (TM : MetaCI → IProp GF)
    (E : apply.AEnv GF) (ρ : ReqNames) (γr : ReadNames) (Er : RNEnv GF) (γn : RNNames GF)
    (b : GoInterface) (ai₀ c₀ : w64) (x₀ : apply.ApplyKV) (N : Nat) (Own : w64 → IProp GF)
    (Lk : TLink GF) (Cb : Nat → IProp GF) (Hn : IProp GF) (PrW : GMap GoString backend.BktData → IProp GF)
    (qo : Option Qp := none) :
    srvBuiltGF t q s γ ci TM E ρ γr Er γn b ai₀ c₀ x₀ N Own (Lk := Lk) (PrW := PrW) (qo := qo) ⊢
      □ (∀ j : Nat, rnCommitLb γn.walK.γc j -∗ Cb j) -∗
      □ (∀ l : List LogEntry, Perennial.EtcdGrove.walCommitLb γn.wal l -∗ ⌜l ≠ []⌝ -∗ Hn) -∗
      srvBuiltGF t q s γ ci TM E ρ γr Er γn b ai₀ c₀ x₀ N Own Cb Hn (Lk := Lk) (PrW := PrW) (qo := qo) := by
  unfold srvBuiltGF
  iintro ⟨Hci, Hlp, Hfb, Hreqb, Hrdb, Hrunb, Hcrun, Hsab, Hai, Hkvi, Hti, Hci', Hrn, HEr,
    Hrunh, Hwth, Hrest⟩ #Hcb #Hhn
  iframe Hci Hlp Hfb Hreqb Hrdb Hrunb Hcrun Hsab Hai Hkvi Hti Hci' Hrn HEr Hrunh Hrest
  iunfold rnWalTokA at Hwth
  icases Hwth with ⟨%st, Hst, Hwo, Hwap, Hdur, Hrdw, Hsave, Hsdo, Hown, -, Hbc, -⟩
  iunfold rnWalTokA
  iexists st
  iframe Hst Hwo Hwap Hdur Hrdw Hsave Hsdo Hown Hcb Hbc Hhn

/-- (#99 boot9) **`srvBuiltGF`'s storage clause** (kept; as `CorruptionCheck.srvBuiltRCL_storage`): the applied-index
invariant and the hash storage's store invariant (`hashStoreInv_of_kvInvsU`). -/
private theorem srvBuiltGF_storage [GooseExts] [GooseSemantics] [GooseInterp]
    [GoGlobalContext] {GF : BundledGFunctors} [hG : HeapGS .hasLC GF]
    [go.Semantics] [go_etcd_io.raft.v3.Assumptions] [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
    {t : Option Fs.Ino} {q : w64 → IProp GF} {s : Loc} {γ : ApplyNames} {ci : Loc} {TM : MetaCI → IProp GF}
    {E : apply.AEnv GF} {ρ : ReqNames} {γr : ReadNames} {Er : RNEnv GF} {γn : RNNames GF}
    {b : GoInterface} {ai₀ c₀ : w64} {x₀ : apply.ApplyKV} {N : Nat} {Own : w64 → IProp GF}
    {Cb : Nat → IProp GF} {Hn : IProp GF} {Lk : TLink GF} {PrW : GMap GoString backend.BktData → IProp GF}
    {qo : Option Qp} (hc : apply.chainCompacts γr.kv.ch0 = true) :
    srvBuiltGF t q s γ ci TM E ρ γr Er γn b ai₀ c₀ x₀ N Own Cb Hn (Lk := Lk) (PrW := PrW) (qo := qo) ⊢
      srvBuiltGF t q s γ ci TM E ρ γr Er γn b ai₀ c₀ x₀ N Own Cb Hn (Lk := Lk) (PrW := PrW) (qo := qo) ∗
      □ (srvAppliedInvM s E γr ∗ CorruptionCheck.hashStoreInv E.kv E.γ γr E.γs) := by
  apply BI.persistent_entails_left
  unfold srvBuiltGF
  iintro ⟨-, -, -, -, -, -, -, -, #Hai, #Hkvi, -⟩
  imodintro
  iframe Hai
  iapply (CorruptionCheck.hashStoreInv_of_kvInvsU s E γr hc) $$ Hkvi

section pin
variable [GooseExts] [GooseSemantics] [GooseInterp]
variable [go_gctx : GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics] [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable (R : ImgR GF)

/-- I-B, I-S. The handover carries a single ticket for the actual backend and inode.
The server's persistent directory field binds it after the constructor returns. -/
def freshTicket (K : RestartSeam GF) (γB : backend.BNames) (i0 : Fs.Ino) (L : GooseLocalGS GF) : IProp GF :=
  letI : HeapGS HasLC.hasLC GF := ⟨G, Robust.atCtxD L⟩
  iprop(∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (srv : Loc) (c0 : Nat) (J : Fs.Ino),
    ⌜R.cfgOk cfg⌝ -∗ srvCfgFieldAddr srv go!"DataDir" ↦□ cfg.DataDir' -∗ K.TkS srv c0 γB i0 J (W64 0))

/-- (I-B, I-S; W45 Addendum 7, P1.b′) **The data store's handover at a floor named before it**: `ImgR.dataHandover.spec`
at the floor `γf` of a persistent pin `P L γd γf` (the pre-open handle's, `dataHandoverPin.spec`). -/
abbrev ImgR.dataHandoverAt.spec (KS : RestartSeams GF) (P : GooseLocalGS GF → GName → GName → IProp GF)
    (Ho : FreshBackendHo GF := fun L => (R.FD L).backendHoU) : Prop :=
  ∀ (L : GooseLocalGS GF) (E : CoPset) (γd γf : GName) (bk : Loc) (Lk : TLink GF) (Ir : backend.BNames → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γw : GName) (γB : backend.BNames) (i0 : Fs.Ino),
    letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩;
    ∀ (RH WH RU FU : IProp GF) (γc γt γa : GName),
    ⊢ memberInvU R.K RH WH RU FU R.cl R.id γw γd γc γt γa -∗
      snapAvailR (GF := GF) γa 0 -∗ P L γd γf -∗ (R.FD L).isDataStoreO γd -∗ Ho L γd bk Lk Ir cfg γB i0 -∗ R.PreD L γd ={E}=∗
      ∃ (DS tokD : IProp GF), ⌜Persistent DS ∧ ImgR.dataCrash R L γd (R.SD L γd γf) (R.WLb L γf) (R.HN L γf) DS tokD⌝ ∗
        DS ∗ tokD ∗ freshTicket R (KS L γw γd γf) γB i0 L ∗ R.PinT L γf ∗
        -- (I-W; WAL lead 19, ledger "W02's `hWh` realized at the member") the boot pin the pending slot freezes, at an
        -- unsynced WAL: `WLb`'s boot arm gives only `0` (the WAL's handover reads it)
        ∃ w0 : Perennial.EtcdGrove.Robust.WalAbs, R.WB L γf w0 ∗ ⌜¬ Perennial.EtcdGrove.Skel.Model.walSyncedPos (R.K.αw w0)⌝

/-- (I-B, I-S; W45 Addendum 7, P1.b′: the floor is known from the store's allocation on) **D59 at a pinned floor**: some
persistent pin `P L γd γf` refining `pinF` that the data store's pre-open handle (`codeFresh`'s `isDataStoreU γd`) names, and the
store's handover at that floor (`dataHandoverAt.spec`). So a first start knows the floor `γf`, and the seam's snapshot
hook at it, before `NewServer` starts raft's node. At X04, `P := bornPinD` (`X04.dataHandoverPin`). -/
abbrev ImgR.dataHandoverPin.spec (KS : RestartSeams GF) : Prop :=
  ∃ P : GooseLocalGS GF → GName → GName → IProp GF, (∀ L γd γf, Persistent (P L γd γf)) ∧
    (∀ L γd γf, P L γd γf ⊢ (R.FD L).pinF γd γf) ∧
    (∀ (L : GooseLocalGS GF) (γd : GName), (R.FD L).isDataStoreU γd ⊢ ∃ γf, P L γd γf) ∧
    ImgR.dataHandoverAt.spec R KS P

/-- (I-B, I-S; W02 selected handover, ledger "W02 selected handover: the fresh seams at the open's apply names")
`dataHandoverPin.spec` with the handover at the open's apply names `γA` (a reading one, as the core's handover gives
it): the seam `KSA γA` and the backend's handover part `Ho γA` may name them (at X04's selected owner,
`X04.dataHandoverAtSelected`). The pin is the same at every `γA`: the core reads it before the open. -/
abbrev ImgR.dataHandoverPinA.spec (KSA : ApplyNames → RestartSeams GF) (Ho : ApplyNames → FreshBackendHo GF) : Prop :=
  ∃ P : GooseLocalGS GF → GName → GName → IProp GF, (∀ L γd γf, Persistent (P L γd γf)) ∧
    (∀ L γd γf, P L γd γf ⊢ (R.FD L).pinF γd γf) ∧
    (∀ (L : GooseLocalGS GF) (γd : GName), (R.FD L).isDataStoreU γd ⊢ ∃ γf, P L γd γf) ∧
    ∀ γA : ApplyNames, γA.rd = true → ImgR.dataHandoverAt.spec R (KSA γA) P (Ho γA)

/-- The ordinary instance: one seam family and the default handover part at every `γA`. -/
theorem ImgR.dataHandoverPinA_of_pin {KS : RestartSeams GF} (hD : ImgR.dataHandoverPin.spec R KS) :
    ImgR.dataHandoverPinA.spec R (fun _ => KS) (fun _ L => (R.FD L).backendHoU) := by
  obtain ⟨P, h1, h2, h3, h4⟩ := hD
  exact ⟨P, h1, h2, h3, fun _ _ => h4⟩

/-- (I-W, I-B, I-R, I-S; W45 Addendum 7) **The fresh keep's handover at a pinned floor** (design §3; `server.go:531`, before
`go s.run()`, `:601`; run by `NewServer`'s core at its last step): with the code's token `γh` and `notCrashed` (which
refute the cell's live and crashed arms), the cell's pre-handover parts go to the components' handovers (`walHandover`,
`dataHandoverAt.spec` at the floor `γf` of its pin), and the cell becomes live with the keeps and their crash laws; the
code gets the live handles at that `γf`. (WAL lead 11, 2026-12-13; ledger "The fresh handover reads the keep from raft's
lender") It opens the member invariant (one credit): arm `U` is refuted by receipt 0, raft's unstarted part
`memberRaftU ∗ U` by the persistent refutation of `U` (raft's lend's), so arm `R` holds the mark `RHf`; its `γp` refutes
the cell's StartNode arm, so the cell holds `PreR ∗ γs`. The mark `RH` and `γs` go to the WAL's handover (with the
second credit), and `RHf` is closed with the mark it returns. -/
theorem fresh_handoverAt (KS : RestartSeams GF) (P : GooseLocalGS GF → GName → GName → IProp GF)
    {Ho : FreshBackendHo GF} (hDhA : ImgR.dataHandoverAt.spec R KS P Ho)
    (Rc : GooseLocalGS GF → GName → GName → IProp GF)
    (Rn : GooseLocalGS GF → GName → GName → WalNamesK GF → WalH GF → IProp GF) (hWh : ImgR.walHandover.spec R Rc Rn)
    [hTw : ∀ L γ, Timeless (R.PreW L γ)] [hTd : ∀ L γ, Timeless (R.PreD L γ)]
    (L : GooseLocalGS GF) (hL : L.goose_go_local_context = lctx)
    (γw γd γc γt γa γh γp γl γs γf : GName) (h bk : Loc) (Lk : TLink GF) (Ir : backend.BNames → IProp GF)
    (C : List R.K.P.Ent) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γB : backend.BNames) (i0 : Fs.Ino) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩;
    ⊢ memberInvU R.K (RHf R L γw γp γs) (R.WH L γw) (R.U L γw) ((R.FD L).preFinU γd) R.cl R.id γw γd γc γt γa -∗
      £ 1 -∗ £ 1 -∗ □ (R.U L γw -∗ False) -∗ □ Rc L γw γf -∗ □ R.rows L -∗
      P L γd γf -∗ freshCell R L γw γd γa γh γp γl γs -∗ token (GF := GF) γh -∗
      notCrashed (hC := L.goose_crashGS) -∗
      snapAvailR (GF := GF) γa 0 -∗ R.K.Clb C -∗ (R.FW L).walHandleHoU γw h -∗
      (R.FD L).isDataStoreO γd -∗ Ho L γd bk Lk Ir cfg γB i0 ={⊤}=∗
      notCrashed (hC := L.goose_crashGS) ∗ R.CodeWF L γw γf h ∗ freshTicket R (KS L γw γd γf) γB i0 L ∗
        (∀ (νk : WalNamesK GF) (wh : WalH GF), □ Rn L γw γf νk wh -∗ rnWalViewKF νk rnViewK0 true) := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, L⟩
  iintro #Hmi Hlc Hlc2 #HnU #HRc #Hrows HP #Hcell Hth Hnc #H0 #HC Hwh Hds Hbk
  unfold memberInvU
  imod inv_acc (show (↑memberUN : CoPset) ⊆ ⊤ from CoPset.subseteq_top) $$ Hmi with ⟨Hi, Hclose⟩
  imod lc_fupd_elim_later $$ Hlc Hi with Hi
  icases Hi with (⟨%w, %d, %Cl, -, -, -, -, Ha, -, -⟩ | ⟨%d, %A, %Cl, Hd, Ha, #Hrs, #HCl, %hmk, Hwh2, Htk, Hr⟩ |
    ⟨Hcr, -⟩)
  · iexfalso; iapply snapAvailR_empty $$ H0 Ha
  rotate_left
  · iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  -- raft's part: its unstarted form is refuted (raft's lend lent the WAL), so the mark `RHf`
  icases Hr with (⟨-, HU⟩ | Hr)
  · iexfalso; iapply HnU $$ HU
  iunfold RHf at Hr
  icases Hr with ⟨Hrh, Htp⟩
  iunfold freshCell at Hcell
  have hE' : (↑freshCellN : CoPset) ⊆ ⊤ \ ↑memberUN := fun p hp =>
    Iris.Std.LawfulSet.mem_diff.2 ⟨CoPset.mem_full, fun hm =>
      ndot_ne_disjoint nroot (show "etcdFreshCell" ≠ "etcdMemberU" by decide) p ⟨hp, hm⟩⟩
  imod inv_acc hE' $$ Hcell with ⟨Hc, Hclose2⟩
  icases Hc with (⟨HPw, HPd, Hrp⟩ | Hlive | ⟨Hcr, -⟩)
  rotate_left
  · ihave Hf : ▷ (False : IProp GF) $$ [Hlive Hth]
    · inext
      icases Hlive with ⟨%γf', %WK, %tokW, %DS, %tokD, -, -, -, -, -, -, Hth2⟩
      iapply token_exclusive $$ Hth Hth2
    imod Hf
    iexfalso; iexact Hf
  · imod Hcr
    iexfalso; iapply notCrashed_crashed $$ Hnc Hcr
  imod HPw
  imod HPd
  -- the cell's raft part: the mark's `γp` refutes the StartNode arm, so the cell holds `γs`
  ihave Hx : ▷ (token (GF := GF) γs ∗ token (GF := GF) γp) $$ [Hrp Htp]
  · inext
    icases Hrp with (Htp2 | ⟨-, Hts⟩)
    · iexfalso; iapply token_exclusive $$ Htp Htp2
    · iframe Hts Htp
  imod Hx with ⟨Hts, Htp⟩
  imod hDhA L ((⊤ \ ↑memberUN) \ ↑freshCellN) γd γf bk Lk Ir cfg γw γB i0
    (RHf R L γw γp γs) (R.WH L γw) (R.U L γw) ((R.FD L).preFinU γd) γc γt γa $$ [] H0 HP Hds Hbk HPd
    with ⟨%DS, %tokD, %hDS, HDS, HtD, HcD, HPT, HWB⟩
  · iunfold memberInvU; iexact Hmi
  imod hWh L γw γd γf γs h C hL $$ Hwh HPw HC HPT HRc Hrows HWB Hrh Hts HnU Hlc2 with ⟨%WK, %tokW, %hWK, HWK, HtW, HcW, Hrh, Hvw⟩
  imod Hclose2 $$ [HWK HDS HtW HtD Hth] with -
  · inext; iright; ileft; iexists γf, WK, tokW, DS, tokD; iframe HWK HDS HtW HtD H0 Hth
    ipureintro; exact ⟨hWK.1, hDS.1, hWK.2, by subst hL; exact hDS.2⟩
  imod Hclose $$ [Hd Ha Hwh2 Htk Hrh Htp] with -
  · inext; iright; ileft; iexists d, A, Cl; iframe Hd Ha Hrs HCl Hwh2 Htk
    isplitr
    · ipureintro; exact hmk
    iright; iunfold RHf; iframe Hrh Htp
  imodintro
  iframe Hnc HcW HcD Hvw

end pin

section law4

variable [ExtSemantics clockExt] [ClockSemOk]  -- the clock's semantics (lease-timing S3)
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]


/-- I-F, I-R, I-B, I-W, I-S. The single built row once the running
resources at the floor chosen by the stores have been supplied. -/
def freshComplete (R : ImgR etcdDistGF) (KS : RestartSeams etcdDistGF)
    (L : GooseLocalGS etcdDistGF) (srv : Loc) (ρ : ReqNames) (E₀ : apply.AEnv etcdDistGF)
    (lg : Loc) (γn : NetNames etcdDistGF) (id : w64) (γl : GName)
    (γw γd γf : GName) (γrn : RNNames etcdDistGF) (i0 : Fs.Ino) (ci : Loc) (E : apply.AEnv etcdDistGF)
    (γil : GName) (qo : Option Qp := none) (I : SrvStore etcdDistGF → Prop := selInstG L γw γd γf) : IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop(∀ (f : Bool),
      -- (ledger "W02 selected member guarantee: the install obligation as a parameter") at the store's install
      -- obligation `I` (its static install law, or the selected store's identity)
      ⌜(∀ s c0, SrvLent.startOkI I ((KS L γw γd γf).modeAt s c0)) ∧
        (KS L γw γd γf).Mem srv ρ.rd γrn.id γrn.commit0 ∧
        (KS L γw γd γf).Rm = (R.FD L).Rm γd γf⌝ -∗
      -- (#99 boot6) `Start` with the gRPC run pool (the row's monitors run)
      ⌜∀ s c0, EtcdServer.Start.spec (GF := etcdDistGF) (some ((KS L γw γd γf).modeAt s c0)) srvStopLeft
        (stageLink γil) stagePr qo true⌝ -∗
      (KS L γw γd γf).Qo γrn -∗ (KS L γw γd γf).Qs i0 γrn.wal.h -∗ (KS L γw γd γf).RD -∗
      rnWalViewKF γrn.walK rnViewK0 f -∗
      □ (∀ j : Nat, rnCommitLb γrn.walK.γc j -∗ (KS L γw γd γf).Cb j) -∗
      -- (I-W; WAL lead 84) the node's non-empty log converts to the mode's floor-raise witness
      □ (∀ l : List LogEntry, Perennial.EtcdGrove.walCommitLb γrn.wal l -∗ ⌜l ≠ []⌝ -∗ (KS L γw γd γf).Hn) -∗
      R.BuiltR L srv ρ E₀ lg γn id .none γl)

/-- I-F, I-W, I-B, I-R, I-S. At the return of NewServer, after the fresh keep's handover, which the core runs at its
last step (ledger 2026-12-12, "the fresh keep's handover at NewServer's last step"): the code's live WAL and data
handles at the floor `γf` the data store chose, the data directory share, and the wand that finishes the common built
row once W27's seam supplies its running rows at those names. -/
def freshReturn (R : ImgR etcdDistGF) (KS : RestartSeams etcdDistGF) (γsd : GName) (γ0 : SrvRaft)
    (Rn : GooseLocalGS etcdDistGF → GName → GName → WalNamesK etcdDistGF → WalH etcdDistGF → IProp etcdDistGF)
    (L : GooseLocalGS etcdDistGF) (srv : Loc) (ρ : ReqNames) (E₀ : apply.AEnv etcdDistGF)
    (lg : Loc) (γn : NetNames etcdDistGF) (id : w64) (γl : GName)
    (qo : Option Qp := none) (I : GName → GName → GName → SrvStore etcdDistGF → Prop := selInstG L) : IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop(∃ (γw γd γf : GName) (wh : Loc) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
      (γrn : RNNames etcdDistGF) (i0 : Fs.Ino) (ci : Loc) (E : apply.AEnv etcdDistGF) (γil : GName),
    -- (I-R, I-S; WAL lead 24, ledger "W02's `freshSeam.law` split by owner") the core's raft names, the member's up to
    -- the registry (`srvMemberBoot_allocK`'s `ρ.rd.raft = ⟨{γ0 with reg := r}, [], 0⟩`), for the seam's `Mem`
    ⌜γrn.id = id ∧ ρ.rd.raft.raft.snapLoc γrn.id = some γsd ∧ R.cfgOk cfg ∧
      ∃ r : GName, ρ.rd.raft.raft = { γ0 with reg := r }⌝ ∗
    R.CodeWF L γw γf wh ∗
    -- (I-W, I-R; WAL lead 23, ledger "W02's `freshSeam.law`: the node's WAL rows carried from the give") the started
    -- node's own WAL rows (raft's lend's take-back at its deposit and lent WAL), for `freshSeamW.law`
    □ Rn L γw γf γrn.walK γrn.wal.h ∗
    -- (I-W, I-R; WAL lead 26, ledger "W02's `hView`") the loop's half of the started node's own WAL view, which the
    -- fresh keep's handover released (`ImgR.walHandover.spec`) at the node's deposit (`Rn`'s)
    rnWalViewKF γrn.walK rnViewK0 true ∗
    freshComplete R KS L srv ρ E₀ lg γn id γl γw γd γf γrn i0 ci E γil qo (I γw γd γf))

/-- I-S, I-W (ledger "the fresh core starts raft at the seam's snapshot hook"). **The received-snapshot row at a first
start**, at the member's raft names `{c.γ with reg := r}` and snapshot location `γsd`: the member invariant (`codeFresh`'s),
the data store's pin at the floor `γf`, receipt 0 and the opened store (given back) give `NodeStartSpec`'s `#Hsdr`
row (`seamRecvRow`) at the seam's hook `(KS L γw γds γf).Sd`. At X04 it is `recv_row` (`X04.freshRecv`). -/
abbrev ImgR.freshRecv.spec (R : ImgR etcdDistGF) (KS : RestartSeams etcdDistGF) (γsd : GName) (c : ClusterNames)
    (id : w64) : Prop :=
  ∀ (L : GooseLocalGS etcdDistGF) (r γw γds γc γmt γma γp γst γf : GName),
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    ({ c.γ with reg := r } : SrvRaft).snapLoc id = some γsd →
    ⊢ memberInvU R.K (RHf (G := G) R L γw γp γst) (R.WH L γw) (R.U L γw) ((R.FD L).preFinU γds) R.cl R.id
        γw γds γc γmt γma -∗
      (R.FD L).pinF γds γf -∗ snapAvailR (GF := etcdDistGF) γma 0 -∗ (R.FD L).isDataStoreO γds -∗
      (R.FD L).isDataStoreO γds ∗
      □ (∀ j : w64, □ (∀ γd' : GName, ⌜({ c.γ with reg := r } : SrvRaft).snapLoc id = some γd'⌝ -∗ snapSaved γd' j) -∗
        £ 1 -∗ |NC={⊤}=> □ (KS L γw γds γf).Sd j)

/-- **`wal.Exist(cfg.WALDir())` before `NewServer` on a first start's WAL probe** (#99 boot6, 2026-12-19; `MainLogger`'s
`restart := wal.Exist(cfg.WALDir())`, f8b106da6e0): at the realization's configuration, the probe answers some `b` and
stays a probe (`Exist` only reads, `server/storage/wal/util.go:36-42`; `NewServer`'s `bootstrap` examines it again). At
the X04 realization: `WalU.walU_exist_spec` and `WalU.walProbeU_of_exist` (`FreshExistStep.lean`). -/
abbrev freshExistProbe.law (R : ImgR etcdDistGF) : Prop :=
  ∀ (L : GooseLocalGS etcdDistGF), L.goose_go_local_context = lctx →
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γw : GName), R.cfgOk cfg →
    {{ isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.storage.wal ∗ (R.FW L).walProbeU γw }}
      (App (Val (@! go_etcd_io.etcd.server.v3.storage.wal.Exist)) (Val #cfg.DedicatedWALDir'))
    {{ (b : Bool), RET #b; (R.FW L).walProbeU γw }}

/-- I-F. The member's first NewServer call through the success boundary
where the running store rows are needed. -/
abbrev newServerFresh.toHandover (R : ImgR etcdDistGF) (KSA : ApplyNames → RestartSeams etcdDistGF) (γsd : GName)
    (Rn : GooseLocalGS etcdDistGF → GName → GName → WalNamesK etcdDistGF → WalH etcdDistGF → IProp etcdDistGF)
    (c : ClusterNames) (d : Deployment) (boot : List LogEntry) (i : Nat)
    (qo : Option Qp := none) (IA : SelInst (GF := etcdDistGF) := selInstDef) : Prop :=
  ∀ (L : GooseLocalGS etcdDistGF) (γm : GName)
    (cv : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Config) (lg : Loc),
    L.goose_go_local_context = lctx →
    @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads →
    letI : GooseLocalGS etcdDistGF := atCtx L;
    letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    EtcdVerifyOff (GF := etcdDistGF) →
    (⊢ isPkgInit (PROP := IProp etcdDistGF) pkg_id.github_com.mit_pdos.etcd_grove.examples.etcd.dist.server -∗
      zapLoggerOk lg -∗ configRepr cv d i -∗
      memberDistFacts c d boot i -∗
      etcdstart.clusterFacts (memberClD c d boot).γ (memberClD c d boot).γk (memberClD c d boot).issued
        (memberClD c d boot).cnt (memberClD c d boot).wn (memberClD c d boot).fs (memberClD c d boot).gen -∗
      (ImgR.IB R).code γm L .fresh -∗
      server.MainLogger.nsStepB
        -- (W02 selected handover) at the seam of the open's apply names `γA` (the core's, its ticket's), a reading one
        (fun srv ρ E₀ γl => iprop(∃ γA : ApplyNames, ⌜γA.rd = true⌝ ∗
          freshReturn R (KSA γA) γsd c.γ Rn L srv ρ E₀ lg (memberNet c.net (dirD d) c.γ c.γk) (memberIdD d i) γl qo (IA γA L)))
        (fun _ => True) cv lg (d.members.map peerOf) (c.view false) false (Robust.serveMemberAt c false false))

set_option maxHeartbeats 3200000 in
/-- **I-F. The first start of law (4) at any member realization** (see the file header). Hypotheses: the deployment's (theorem A's: `Hd`,
`Hcls`, `hb`, `Henv`, `Hfips`, `hSO`), the core's triple (`hCore`, linked), the walk's contract (`hW`, G1), the stores'
rows (`hDs`, `hWs`), raft's lend (`hLend`), `proto.Marshal`'s spec (`hMarsh`, linked), the mvcc names' inhabitant
(`hnn`, linked), and the facade's laws (`Specs/FacadeRun.lean`) at the deployment's values. -/
theorem newServerFresh_to_handover_of_core (R : ImgR etcdDistGF) (c : ClusterNames) (d : Deployment) (bl : List LogEntry)
    (i : Nat) (γsd : GName)
    -- (WAL lead 17) raft's lend's hook and receipt families (`codeR_lend.law`'s), the realization's
    (SdL : GooseLocalGS etcdDistGF → GName → w64 → IProp etcdDistGF) (Rc : GooseLocalGS etcdDistGF → GName → GName → IProp etcdDistGF)
    -- (WAL lead 23) raft's lend's node-row family (`codeR_lend.law`'s), the realization's
    (Rn : GooseLocalGS etcdDistGF → GName → GName → WalNamesK etcdDistGF → WalH etcdDistGF → IProp etcdDistGF)
    (Hd : d.WellFormed) (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) (Henv : EtcdEnv d) (Hfips : crypto.fips140.GodebugFips140Off)
    (hSO : Robust.MemberDiskI.StartOk c d bl)
    -- (W02 selected handover, ledger "W02 selected handover: the fresh seams at the open's apply names") the core's
    -- backend share `qo` and handover part `Ho` (the ordinary instance: `none`, `backendHoU`)
    {qo : Option Qp} {Ho : ApplyNames → FreshBackendHo etcdDistGF}
    (hCore : ∀ L : GooseLocalGS etcdDistGF, L.goose_go_local_context = lctx →
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      bootFreshK.law R L true qo Ho → codeR_lend.law R SdL Rc Rn L → NewServer.specFreshK R SdL Rc Rn L qo Ho)
    (hOpen : ∀ (L : GooseLocalGS etcdDistGF) (ρ : ReqNames) (γil r : GName),
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      ρ.rd.raft = ⟨{ c.γ with reg := r }, [], W64 0⟩ → ρ.rd.kv.c0 = W64 0 →
      srvRaftLogInv (GF := etcdDistGF) ρ.rd.raft ⊢
        (R.FD L).openLinkU (writerLink (srvLink { c.γ with reg := r } ρ.lw) ρ.rd ρ.rd.raft.raft.boot.length γil)
          ρ.rd ρ.rd.raft.raft.boot.length)
    -- (W02 selected handover) the core's boot law at `qo`, `Ho` (the ordinary instance: `bootFreshK_of_walk` from the
    -- walk's contract and the stores' rows; the selected one: `X04.bootFreshK_sel`)
    (hBoot : ∀ L : GooseLocalGS etcdDistGF, L.goose_go_local_context = lctx →
      @ThreadGS.threadBound etcdDistGF L.goose_threadGS = etcdThreads →
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩; bootFreshK.law R L true qo Ho)
    (hLend : ∀ L : GooseLocalGS etcdDistGF, L.goose_go_local_context = lctx →
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩; codeR_lend.law R SdL Rc Rn L)
    (hMarsh : ∀ L : GooseLocalGS etcdDistGF,
      proto.MarshalBootConfChange.spec (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    (hnn : mvcc.api.names_nonempty.law)
    (hRun : facadeRun.law R c.cnt c.wn c.fs (idPfxOf (W16 (uint.Z (memberIdD d i)))))
    (hRows : facadeRows.law R (memberClD c d bl).γ (memberIdD d i) γsd)
    (hPfx : dataPfx.law R c.gen (idPfxOf (W16 (uint.Z (memberIdD d i)))))
    (hClId : clId.law R c.γ.cl (memberIdD d i))
    -- (W02 selected handover) the base seam `KS` (raft's snapshot hook, the received row) and the seam at the open's
    -- apply names `KSA γA` (the ticket, the built row; the ordinary instance: `fun _ => KS`)
    (KS : RestartSeams etcdDistGF) (KSA : ApplyNames → RestartSeams etcdDistGF)
    -- (ledger "W02 selected member guarantee: the install obligation as a parameter") the store's install obligation
    -- at the chosen seam (the ordinary instance: `selInstDef`)
    (IA : SelInst (GF := etcdDistGF))
    (hBuilt : ∀ γA : ApplyNames, γA.rd = true → builtR.selLinkLaw R (KSA γA) (IA γA))
    -- (W02 selected handover) the chosen seam's snapshot hook is the base seam's (raft's, started before the open)
    (hSdA : ∀ (γA : ApplyNames) L γw γd γf, (KSA γA L γw γd γf).Sd = (KS L γw γd γf).Sd) (hClb : clbNil.law R) (hMade : αwMadeNil.law R)
    (hCfg : cfgOk.law R d i)
    (hDn : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      dataNamesOk.law R L c.γ.cl (memberNet c.net (dirD d) c.γ c.γk).N.img γsd)
    -- (W02, ledger 2026-12-12) the stores' handovers W45, D59 (run by the core at its last step) and their
    -- pre-handover parts' timelessness (`FreshSpecs.preT`); (W45 Addendum 7, P1.b′) D59 at the floor the data store
    -- pinned, so that the core starts raft's node at the seam's snapshot hook at it
    (hWh : ImgR.walHandover.spec R Rc Rn) (hDhP : ImgR.dataHandoverPinA.spec R KSA Ho)
    -- (I-S, I-W; WAL lead 17, ledger "W02's `hWh`: P1 fails …", A) raft's lend's hook at the floor is the seam's
    (hSdL : ∀ L γw γd γf, (KS L γw γd γf).Sd = SdL L γf)
    (hPreT : ∀ L γw γd, Timeless (R.PreW L γw) ∧ Timeless (R.PreD L γd))
    -- (I-W; WAL lead 19) the rows are persistent (`FreshSpecs.rowsP`): the WAL's handover reads them
    (hRowsP : ∀ L, Persistent (R.rows L))
    -- (I-S, I-W; ledger "the fresh core starts raft at the seam's snapshot hook") the received row at the seam's hook
    (hRecv : ImgR.freshRecv.spec R KS γsd c (memberIdD d i))
    -- (#99 boot6, 2026-12-19) `MainLogger`'s `wal.Exist` before `NewServer` on the probe, and the #99 premises
    (hExP : freshExistProbe.law R)
    (hCL : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF)) :
    newServerFresh.toHandover R KSA γsd Rn c d bl i qo IA := by
  intro L γm cv lg hL h3
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  simp only at hL
  subst lc
  -- (kernel) the heap at `atCtx L`, the statement's own form: at `⟨G, L⟩` the kernel's check of the package facts
  -- against the core's (at `atCtx L`) unfolded `isPkgInit` (> 300 GB, 2026-12-11)
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx ⟨fl, lctx, nh, gs, th, cr⟩⟩
  intro HEnvOff
  haveI : ∀ L, Persistent (R.rows L) := hRowsP
  obtain ⟨Hcok, Hγb, Hbf⟩ := hSO
  iintro #Hpkg #Hzlg #Hcfg #Hdf #Hcf
  have γmv : mvcc.api.MvccName := Classical.choice hnn.1
  simp only [memberClOk, memberClD, memberClOf] at Hcok
  obtain ⟨hiss, hwn, hfs, hgen, hc0, hch, hlog, hvs, hklg, hpo, hns, hcau, hlt⟩ := Hcok
  simp only [ImgR.IB, ImgR.I, codeI]
  iunfold codeFresh
  iintro Hcode
  icases Hcode with ⟨%γw, %γds, %γc, %γmt, %γma, %γh, %γp, %γcl, %γst, %γr, %x, %dd0, Hws, Hds, #Hmi, Hbpre,
    #Hcell, Hth, Hts, Hvac, Hreg, Hrun, #Hrows⟩
  icases (hRows ⟨fl, lctx, nh, gs, th, cr⟩) $$ Hrows with %hRows'
  -- (R1) the prefix's invariant from the data store's handle; the run's request-id key and store log
  icases (BI.persistent_entails_left (hPfx ⟨fl, lctx, nh, gs, th, cr⟩ γds)) $$ Hds with ⟨Hds, #Hpi0⟩
  -- (P1.b′, W45 Addendum 7) the floor `γf` the data store pinned at its allocation, named by its pre-open handle: the
  -- seam's snapshot hook at it is raft's own-snapshot hook from `newRaftNode` on
  obtain ⟨P, hPp, hPinF, hPin, hDhA⟩ := hDhP
  haveI : ∀ L γd γf, Persistent (P L γd γf) := hPp
  icases (BI.persistent_entails_left (hPin ⟨fl, lctx, nh, gs, th, cr⟩ γds)) $$ Hds with ⟨Hds, HPex⟩
  icases HPex with ⟨%γf, #HPf⟩
  icases (hRun ⟨fl, lctx, nh, gs, th, cr⟩) $$ Hrun with ⟨%inc, %slog, Hkey, Hwt0, #Hkf0, Hslog⟩
  -- the deployment's facts
  iunfold memberDistFacts at Hdf
  icases Hdf with ⟨#Hpaf, #Hat, #Hnbg⟩
  iunfold etcdstart.clusterFacts at Hcf
  icases Hcf with ⟨#Hsrl0, #Hcl0, #H00, #Hpm0, #Hrc0, #Hkv0, -⟩
  simp only [memberClD, memberClOf]
  iunfold configRepr at Hcfg
  icases Hcfg with ⟨%m, %Hm', -⟩
  obtain ⟨hm, Hcv⟩ := Hm'
  haveI : ReceiptBoundLe etcdDistGF (2 ^ 48) := ⟨by unfold etcdSteps at hb; omega⟩
  haveI : ThreadBoundLe etcdDistGF (2 ^ 28) := ⟨by rw [h3]; unfold etcdThreads; omega⟩
  have Hrb48 : receiptBound etcdDistGF ≤ 2 ^ 48 := ReceiptBoundLe.receiptBound_le
  have Htb : threadBound etcdDistGF ≤ 2 ^ 28 := by rw [h3]; unfold etcdThreads; omega
  obtain ⟨Hidnd, -⟩ := Hd.idsNodup
  have hidm' : memberIdD d i = memberId (go!"http://" ++ m.peer) d.token := ids_getD d i m hm
  have Hdirm : go!"http://" ++ m.peer ∈ dirD d (memberIdD d i) := by
    rw [hidm', dirD_self d Hidnd i m hm]; simp
  generalize hcl' : cv.Cluster' = cl at Hcv
  subst Hcv
  -- `NewServer`'s step
  iunfold server.MainLogger.nsStepB
  iintro %cfg %cluster %M %pu %cu %fgp %bch %Φe Hpre HΦe
  icases Hpre with ⟨%Hsc, #Hclm, #Hsls, #Hpu, #Hcu, #Hfg, #Hfgc, #Hflc, #Hnp, Htok⟩
  obtain ⟨Hcfgeq, Hfgp, Hdom, Hct⟩ := Hsc
  have hCfgOk := hCfg m cl lg cluster pu cu
    (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp) hm
  rw [← Hcfgeq] at hCfgOk
  -- (#99 boot6) `restart := wal.Exist(cfg.WALDir())` on the first start's WAL probe (`freshExistProbe.law`)
  wp_apply (hExP ⟨fl, lctx, nh, gs, th, cr⟩ rfl cfg γw hCfgOk) $$ [Hws] as %rb Hws
  · iframe Hws
  iapply HΦe
  iintro %Φ' HΦ'
  rw [memberCfg_off (configOf d m cl) lg cluster pu cu _ Hcls.1] at Hcfgeq
  have hwd : cfg.DedicatedWALDir' = srvWalDirOf cfg.DataDir' := by
    rw [Hcfgeq]; unfold memberCfg; exact srvWalDirOf_lit _
  subst Hcfgeq
  -- the generation's fresh names: the lessor's slot, the auth names, the store's state names at the run's log
  imod (Robust.lessorSlot_allocR (hG := hG)) with ⟨%γl, -, Hlh, Hls⟩
  imod (auth.namesFresh_alloc (GF := etcdDistGF)) with ⟨%γa, Hγa⟩
  imod (ghostVar_alloc (GF := etcdDistGF) ((([[], []] : mvcc.Log), (none : Option (List mvcc.Change)))))
    with ⟨%gst, Hst⟩
  imod (ghostVar_alloc (GF := etcdDistGF) (-1 : Int)) with ⟨%gcr, Hcr⟩
  imod (mono_list_own_alloc (GF := etcdDistGF) ([[], []] : mvcc.Log)) with ⟨%gnl, Hnl, -⟩
  imod (ghost_map_alloc_empty (GF := etcdDistGF) (K := w64) (V := mvcc.Log)) with ⟨%cok, Hcok'⟩
  imod (ghost_map_alloc_empty (GF := etcdDistGF) (K := w64) (V := Unit)) with ⟨%rev, Hrev⟩
  -- the request names at the generation's registry `γr` and the run's key (`srvMemberBoot_allocK`)
  ihave #Hkvr : kvInv ⟨{ c.γ with reg := γr }, [], W64 0⟩ c.γk $$ []
  · iapply (kvInv_reg c.γ γr c.γk); iexact Hkv0
  ihave #Hclk : idClusterInv c.γk.ids.issued c.cnt c.γk.ids.wn c.γk.ids.fs c.γk.ids.gen srvFloorFacts $$ []
  · rw [hiss, hwn, hfs, hgen]; iexact Hcl0
  ihave #Hpik : idPfxInv c.γk.ids.gen (idPfxOf (W16 (uint.Z (memberIdD d i)))) $$ []
  · rw [hgen]; iexact Hpi0
  ihave #Hkfk : idKeyFactAt c.γk.ids.fs (idPfxOf (W16 (uint.Z (memberIdD d i))), inc) slog $$ []
  · rw [hfs]; iexact Hkf0
  ihave #H0k : idNoZero c.γk.ids $$ []
  · iunfold idNoZero; rw [hiss]; iexact H00
  imod (srvMemberBoot_allocK (GF := etcdDistGF) { c.γ with reg := γr } c.cnt c.γk (memberIdD d i) cok slog inc
    (fun h => by rw [hklg] at h; cases h) hpo) $$ Hkvr Hclk Hpik Hkfk H0k Hkey [Hwt0]
    with ⟨%ρ, %Hρ, #Hkvρ, Hrdn, Hlw, Hmem⟩
  · rw [hwn]; iexact Hwt0
  obtain ⟨hraft, hst, hc0', hch', hlog', hcok, hiss', hcnt, hpfx, hrl', hcr', hklg', hwn', hfs', hinc',
    hgen', hcg, hau'⟩ := Hρ
  icases idutil.idMember_elim ρ.ids slog _ srvFloorFacts $$ Hmem with ⟨%-, #Hidc, #Hpfxi, #Hidk, #HNZ0, Hsh, Hwt⟩
  -- raft's names, the cluster's rows at them
  have hγ : ρ.rd.raft.raft = { c.γ with reg := γr } := by rw [hraft]
  ihave #Hsrl : srvRaftLogInv ρ.rd.raft $$ []
  · rw [hraft]; iapply (srvRaftLogInv_reg c.γ γr); iexact Hsrl0
  -- I-L. The opener and the installed writer use this same generation's flag.
  imod dghostVar_alloc (GF := etcdDistGF) false with ⟨%γil, HilFlag⟩
  ihave #HilOpen := hOpen ⟨fl, lctx, nh, gs, th, cr⟩ ρ γil γr hraft (hc0'.trans hc0) $$ Hsrl
  ihave #Hpmint : srvPropMint ρ.rd.raft ρ.ids $$ []
  · rw [hraft, ← srvPropMint_congr _ c.γk.ids ρ.ids (by rw [hiss'])]
    iapply (srvPropMint_reg c.γ γr c.γk.ids); iexact Hpm0
  ihave #Hrdctx : srvRdCtxInv ρ.rd.raft ρ.ids.issued $$ []
  · rw [hraft, hiss', hiss]; iapply (srvRdCtxInv_reg c.γ γr c.issued); iexact Hrc0
  -- the node's boot fact (`nodeBootG` with `proto.Marshal`'s contract)
  ihave #Hpp : isPkgInit (PROP := IProp etcdDistGF) pkg_id.google_golang_org.protobuf.proto $$ []
  · iPkgInit
  ihave #Hmarsh := bootMarshal_of_spec (hMarsh ⟨fl, lctx, nh, gs, th, cr⟩) _ _ _ Hbf.wire $$ Hpp
  letI : MemStorReg etcdDistGF := ⟨γr⟩
  ihave #Hnb0 : nodeBoot c.γ.cl srvClusterN (distPs d) (distCtxs d) (memberIdD d i) $$ []
  · iapply (nodeBoot_of_G c.γ.cl srvClusterN (distPs d) (distCtxs d) (memberIdD d i) (LogEntry.toEntries bl 0))
    iframe Hnbg Hmarsh
  -- the deployment's pure facts (as `SlotNewServerF.slotNS_fresh`)
  have Hbgo := BootGoD.of_wf Hd
  obtain ⟨-, -, Hnok, Hmlen, Hnlen⟩ := Hd.members
  simp only [typed.maxMembers] at Hmlen
  have HnL : m.name.length ≤ 200 := by
    have h := Hnlen m (List.mem_of_getElem? hm); unfold typed.maxNameLen at h; exact h
  have Hdok : netDirOk (dirD d) := dirD_ok Hd
  have Hmm : m ∈ d.members := List.mem_of_getElem? hm
  have Hpf : addrFits m.peer := by
    refine etcd_dist.addrOk_addrFits (Hd.addrs.2 m.peer ?_)
    unfold Deployment.addrs
    exact List.mem_append_left _ (List.mem_flatMap.2 ⟨m, Hmm, by simp⟩)
  have Hcfit : addrFits m.client := by
    refine etcd_dist.addrOk_addrFits (Hd.addrs.2 m.client ?_)
    unfold Deployment.addrs
    exact List.mem_append_left _ (List.mem_flatMap.2 ⟨m, Hmm, by simp⟩)
  have Hbc : rafthttp.bootCfg (dirD d) (distPs d) := rafthttp.bootCfg_of_le _ (distPs d)
    (fun f => by rw [dirD_ne_nil Hd, Hbgo.perm.mem_iff])
    (by rw [Hbgo.perm.length_eq, ids_length]; unfold peersMax; exact Nat.le_trans Hmlen (by decide))
  have hblen : bl.length = d.ids.length := by rw [Hbf.boot.1, Hbgo.perm.length_eq]
  have Hbl : (LogEntry.toEntries bl 0).length ≤ 2 ^ 60 := by
    simp [LogEntry.toEntries, hblen, ids_length]; omega
  have Hret : d.cfg.retention = W64 0 := by
    have h := Hcls.2.2
    word
  have HrbN : receiptBound etcdDistGF ≤ (2 ^ 48 - 1) + 1 := by have := Hrb48; omega
  have HwbN : (2 ^ 48 - 1) + 7 + bootWB ≤ backend.wbInit := by unfold bootWB backend.wbInit; omega
  have HU8 : ∀ k, (M.lookup k).isSome → utf8Valid k := by
    intro k hk
    have h := (Hdom k).1 hk
    rw [peerOf_names] at h
    obtain ⟨mm, hmm, rfl⟩ := List.mem_map.1 h
    exact utf8Valid_of_ascii _ (nameOk_ascii _ (Hnok mm hmm))
  have Hurls : urlsN (gmsD d) (gmOf m) ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ :=
    ⟨rfl, rfl, fun n => by rw [Hdom n, peerOf_names, ← gms_names], rfl⟩
  obtain ⟨Hidr, HU⟩ := Hbgo.go (gmOf m) (memberIdD d i) (by rw [hidm']; exact gms_zip_mem d i m hm)
  obtain ⟨hplain, hps, hctxs, hdir, hid, hnp, hune, hiok, -, -, -, -⟩ := HU _ Hurls
  have hidG : bootGo.id (memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp))
      ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ = memberIdD d i := by
    unfold bootGo.id; exact hid
  have hvsγ : ({ c.γ with reg := γr } : SrvRaft).vs = distPs d := hvs
  have hγboot : ({ c.γ with reg := γr } : SrvRaft).boot = LogEntry.toEntries bl 0 := Hγb.1
  have hbootlog : BootLog (distPs d) (distCtxs d) bl := Hbf.boot
  have hlmρ : ρ.rd.kv.lm = .none := hklg'.trans hklg
  have hslg : lease.runCfg (GF := etcdDistGF) ρ.rd.kv.lm .none := by rw [hlmρ]; exact lease.runCfg_none
  ihave #Hsls' : [∗map] n ↦ sl ∈ M, sl ↦*□ iuOf (gmsD d) n $$ []
  · rw [← iuP_peerOf]; iexact Hsls
  ihave #Hcci : context.isClosedchanInit (GF := etcdDistGF) $$ []
  · iapply context.isClosedchanInit_of_init
    iPkgInit
  ihave #Pesrv : isPkgInit (PROP := IProp etcdDistGF) pkg_id.go_etcd_io.etcd.server.v3.etcdserver $$ []
  · iPkgInit
  ihave #Hnet : netHttpOk (memberNet (hG := hG) c.net (dirD d) c.γ c.γk) (memberIdD d i) $$ []
  · iapply netHttpOk_of_facts c.net c.γ c.γk d (memberIdD d i) (dirD_ok Hd).1
    isplitr
    · iexact Hpaf
    iexact Hnp
  ihave #Hpao : peerAddrsOk (memberNet (hG := hG) c.net (dirD d) c.γ c.γk) $$ []
  · iapply peerAddrsOk_of_facts c.net c.γ c.γk d
    isplitr
    · iexact Hpaf
    iexact Hnp
  ihave #Hpeers : □ ∀ (pid : w64) (a : GoString),
      ⌜pid ∈ ({ c.γ with reg := γr } : SrvRaft).vs ∧ pid ≠ memberIdD d i ∧ go!"http://" ++ a ∈ dirD d pid⌝ -∗
      http.httpProtoAtG (Gg := hG.goose_globalGS) a (raftProto (netRh (memberNet (hG := hG) c.net (dirD d) c.γ c.γk))) $$ []
  · imodintro
    iintro %pid %a %ha
    iapply (peerFactAt c.net c.γ c.γk d pid a ha.2.2)
    iexact Hpaf
  have htok : (memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp)).InitialClusterToken'
      = d.token := rfl
  ihave #Hbnet : ∃ H : http.HttpNet etcdDistGF, bootNetOk H (memberCfg { configOf d m cl with Auth' := false } lg
      cluster pu cu (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp))
      ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ $$ []
  · iapply (bootNetOk_of_bootRTOk { c.γ with reg := γr } (memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp))
        (⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ : BootURLs) (by rw [htok, hps]; exact hvsγ))
    rw [hidG, htok, hdir]
    iunfold bootRTOk
    iexists memberNet (hG := hG) c.net (dirD d) c.γ c.γk
    isplitr
    · iexact Hpeers
    iapply noProxyEnv_http $$ Hnp
  -- (#90 pg13) at the mode `none` no registration right (as `CompFirst.compCodeRows_first`)
  ihave Hspn := spWand_vac (GF := etcdDistGF) (γk := ρ.rd.kv) (memberIdD d i) (ρ.rd.kv.lm = .revocable)
    (by rw [hlmρ]; exact fun h => nomatch h)
  -- the core's triple, at the seam's law and raft's lend
  have hB := hBoot ⟨fl, lctx, nh, gs, th, cr⟩ rfl h3
  have hNS := hCore ⟨fl, lctx, nh, gs, th, cr⟩ rfl hB (hLend _ rfl)
  have HbFok : bootFreshOk (memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp))
      ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ { c.γ with reg := γr } := by
    refine ⟨by unfold bootGo.idRaftOk; rw [hidG]; exact Hidr, hune, hplain, Hfips, by rw [htok]; exact hiok,
      by rw [htok, hps]; exact hvsγ, ⟨bl, by rw [htok, hps, hctxs]; exact hbootlog, hγboot⟩, hwd⟩
  have Hmem0 : memBoot ({ c.γ with reg := γr } : SrvRaft).boot = bootGo.memMap
      ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩
      (memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp)).InitialClusterToken' := by
    rw [hγboot, htok]
    exact memBoot_bootLog _ _ bl hplain hnp (by rw [hps, hctxs]; exact hbootlog)
  -- the generation's rows `NewServer` takes, in its precondition's shapes
  ihave Hγa' : srvAuthNamesFresh γa $$ [Hγa]
  · iapply (MemberDir.namesFresh_true_iff_srv γa).1; iexact Hγa
  ihave Hkvs : srvApi.newServerStoreFreshA (⟨gst, gcr, slog, gnl⟩ : srvApi.KVSNames) $$ [Hst Hcr Hslog Hnl]
  · iunfold srvApi.newServerStoreFreshA; iframe
  ihave Hcok2 : ghostMapAuth ρ.rd.kv.cok 1 (∅ : GMap w64 mvcc.Log) $$ [Hcok']
  · rw [hcok]; iexact Hcok'
  ihave Hnboot : nodeBoot ({ c.γ with reg := γr } : SrvRaft).cl srvClusterN ({ c.γ with reg := γr } : SrvRaft).vs
      (distCtxs d) (memberIdD d i) ∗ nodeVacantA ({ c.γ with reg := γr } : SrvRaft).cl (memberIdD d i) x $$ [Hvac]
  · isplitr
    · rw [hvsγ]; iexact Hnb0
    iExactEq Hvac
    rw [hClId.1, hClId.2]
  ihave #Hro : bootCfgRO (memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp))
      ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ $$ []
  · iunfold bootCfgRO
    isplitr
    · iExactEq Hpu; rfl
    isplitr
    · iExactEq Hcu; rfl
    isplitr
    · iExactEq Hclm; rfl
    isplitr
    · iExactEq Hsls'; rfl
    ipureintro; exact fun _ => etcd_dist.advOk_iuOf (by assumption) m (by first | assumption | exact List.mem_of_getElem? (by assumption))
  iapply (hNS (memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp))
      ⟨[httpURL m.peer], [httpURL m.client], M, iuOf (gmsD d)⟩ { c.γ with reg := γr } (memberIdD d i)
      (distCtxs d) ρ (env₀ γmv ⟨gst, gcr, slog, gnl⟩ rev (srvApi.kvNx ρ.rd)) (2 ^ 48 - 1)
      (fun _ => srvFloorFacts slog) (memberNet (hG := hG) c.net (dirD d) c.γ c.γk) (dirD d) γsd .none γl γa
      γw γds γc γmt γma γh γp γcl γst γil x dd0
      (fun γA γB i0 => iprop(⌜γA.rd = true⌝ ∗ ∃ hl : Loc, R.CodeWF ⟨fl, lctx, nh, gs, th, cr⟩ γw γf hl ∗
        freshTicket R (KSA γA ⟨fl, lctx, nh, gs, th, cr⟩ γw γds γf) γB i0 ⟨fl, lctx, nh, gs, th, cr⟩ ∗
        (∀ (νk : WalNamesK etcdDistGF) (wh : WalH etcdDistGF), □ Rn ⟨fl, lctx, nh, gs, th, cr⟩ γw γf νk wh -∗
          rnWalViewKF νk rnViewK0 true)))
      (KS ⟨fl, lctx, nh, gs, th, cr⟩ γw γds γf).Sd γf (hSdL _ _ _ _)
      hraft (by show c.γ.rule = _; exact Hγb.2) (fun h => absurd h hns)
      (by rw [hc0', hc0]) (by rw [hch', hch]) (by rw [hlog', hlog]) (hau'.trans hcau)
      (by simp [KVNames.lg_eq, hlmρ])
      (show mvcc.batchLimitOk (W64 0) from ⟨by simp, by simp [mvcc.rangeLimitMax]⟩)
      (show v3rpc.etcdMaxRequestBytesOk (uint.nat (W64 1572864)) by
          simp [v3rpc.etcdMaxRequestBytesOk, v3rpc.etcdMaxRecvMsgSize, v3rpc.grpcOverheadBytes])
      v3rpc.maxTxnOpsOk_default (v3compactor.bootCfg_off _ _ _ Hret) rfl Htb Hrb48 HrbN
      (by show c.γ.boot.length ≤ 2 ^ 60; rw [Hγb.1]; exact Hbl) hpfx rfl ⟨fgp, Hfgp, rfl⟩
      Hdok (peerURLsDir_httpURL _ (memberIdD d i) m.peer Hdok Hdirm) (etcdURLsFit_httpURL m.peer Hpf)
      (etcdURLsFit_httpURL m.client Hcfit) (nameFits_of m.name HnL) (raftNode.bootCfg_of _ rfl) (lease.minTTLCfg_of _ rfl rfl rfl (etcdstart.memberLtOk_of_kvCongr hcg hlt).1
        (etcdstart.memberLtOk_of_kvCongr hcg hlt).2) (by rw [hvsγ]; exact Hbc)
      (memberCfg_tokenOk _ _ _ _ _ _)
      (lease.bootCfg_of_run hslg)
      (bootCfgOk_ofQ _ Hd.quota_le rfl rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl) ⟨rfl, discoveryZero_len, HU8, dirFits_memberDataDir m.name HnL⟩
      HwbN hClId.1 hClId.2 hCfgOk (hDn _) HbFok hidG.symm (by rw [htok]; exact hctxs.symm)
      (by rw [htok]; exact hdir.symm) Hmem0)
    $$ [Hγa' Hlh Hls Htok Hws Hds Hbpre Hth Hts Hreg Hnboot Hsh Hwt Hspn Hkvs Hcok2 Hrev Hrdn Hlw HilFlag]
  · iframe Hbnet Hγa' Htok Hro Hws Hds Hmi Hbpre Hcell Hth Hts Hnboot Hsrl Hidc Hpfxi HNZ0 Hpmint
      Hrdctx Hsh Hwt Hspn Hcok2 Hrdn Hlw HilFlag HilOpen Hnet Hpao Hcci
    isplitl [Hlh Hls]
    · ihave Hlsl : iprop(ghostMapAuth γl (1 : Qp).half (∅ : GMap Bool lease.LessorGV) ∗
          lease.lessorSlot (Gg := hG.goose_globalGS) γl) $$ [Hlh Hls]
      · iframe Hlh Hls
      iExactEq Hlsl; rfl
    -- (kernel) the package's facts at the triple's own instance (framing `Pesrv` made the kernel unfold `isPkgInit`)
    isplitr
    · iPkgInit
    isplitr
    · iExactEq Hfg; rfl
    isplitr
    · iExactEq Hflc; rfl
    isplitr
    · -- (W02, ledger 2026-12-12) the fresh keep's handover, which the core runs at its last step
      iintro Hlc1 Hlc2 #HnU #HRc Hth' #H0' %γA %γB %i0 %hrd Hhb HdsO' Hnc
      icases Hhb with ⟨%hl, %bkl, Hwh, Hbk⟩
      haveI : ∀ L γ, Timeless (R.PreW L γ) := fun L γ => (hPreT L γ γ).1
      haveI : ∀ L γ, Timeless (R.PreD L γ) := fun L γ => (hPreT L γ γ).2
      ihave #HC : R.K.Clb [] $$ []
      · iapply hClb
      imod (fresh_handoverAt R (KSA γA) P (hDhA γA hrd) Rc Rn hWh ⟨fl, lctx, nh, gs, th, cr⟩ rfl γw γds γc γmt γma γh γp γcl γst
        γf hl bkl _ (fun _ => iprop(True)) [] _ γB i0) $$ Hmi Hlc1 Hlc2 HnU HRc Hrows HPf Hcell Hth' Hnc H0' HC Hwh HdsO' Hbk
        with ⟨Hnc, Hcw, Hcd, Hvw⟩
      imodintro
      iframe Hnc
      isplitr
      · ipureintro; exact hrd
      iexists hl
      iframe Hcw Hcd Hvw
    isplitr
    · iExactEq Hzlg; rfl
    isplitr
    · ipureintro; exact HEnvOff
    isplitl [Hreg]
    · iExactEq Hreg; rfl
    isplitr
    · iExactEq Hidk; rfl
    isplitl [Hkvs]
    · iExactEq Hkvs; rfl
    isplitl [Hrev]
    · iExactEq Hrev; rfl
    isplitr
    · rw [hraft]; iexact Hkvρ
    isplitr
    · ipureintro; exact ⟨rfl, rfl⟩
    isplitr
    · ipureintro; exact hRows'
    isplitr
    · -- (I-S, I-W) the received row at the seam's hook, at the pin's floor `γf` (`hDhP`'s, `Sd`'s)
      iintro !> #Hav HdsO
      ihave #Hpf : (R.FD ⟨fl, lctx, nh, gs, th, cr⟩).pinF γds γf $$ []
      · iapply (hPinF ⟨fl, lctx, nh, gs, th, cr⟩ γds γf); iexact HPf
      iapply (hRecv ⟨fl, lctx, nh, gs, th, cr⟩ γr γw γds γc γmt γma γp γst γf hRows') $$ Hmi Hpf Hav HdsO
    isplitr
    · ipureintro; exact Henv.disk
    ipureintro; exact (bootCfgOk_ofQ _ Hd.quota_le rfl rfl rfl ⟨rfl, rfl⟩ rfl rfl rfl).1
  -- On success package the common built row at the seam chosen by handover.
  iintro !> %srv %err Hres
  icases Hres with (⟨%Hse, Htok⟩ | ⟨%Herr, Htok, %γA, %ci, %TM, %E, %γrn, %b, %γk, %τ, %i0, %h, %D, %HE, #HddSrv,
    ⟨%hrdA, %hl, Hcw, Hcd, Hvw⟩, #HRn, Hstk, Hwb, Hbg, Hgap, Hserve, Hsv, Hmon, Hraw, Hrc, #Hnm, Htokp, Hslots, Hli,
    Httl, Hcca, #Hauth, Hkeep⟩)
  · iapply HΦ'
    ileft
    iframe Htok
    ipureintro; exact Hse.2
  -- (#99 boot6) the corruption checks' resources, from the post's raw materials and the stop's keep
  -- (`srvCorruptRes_initCheck`, as the X04 arm): the running monitors' for the row, and the initial check, which
  -- borrows a store token from the keep and gives it back before the row is built (valid at either `Exist` answer)
  have hmemOf : v3rpc.memberOf ⟨c.γ, [], W64 0⟩ c.γk ρ.rd :=
    ⟨by rw [hraft], by rw [hc0', hc0], by rw [hch', hch], by rw [hlog', hlog]⟩
  icases (BI.persistent_entails_left (lease.srvInv_peerRt srv E _)) $$ Hli with ⟨Hli, #Hprt⟩
  -- (#99 boot7) the storage facts of `srvCheckFacts`, kept from the built row (walx's `srvBuiltRCL_storage`)
  -- (#99 boot9) the row's pin and installed facts first: the storage facts are the inner `srvBuiltRCL`'s
  icases Hbg with ⟨%γf', #Hpin', #HilInstalled, Hbg⟩
  icases srvBuiltGF_storage (by rw [hch', hch]; rfl) $$ Hbg with ⟨Hbg, #Hst⟩
  icases Hst with ⟨#Hai, #Hsi⟩
  ihave #Hcf : CorruptionCheck.srvCheckFacts srv E (dirD d) ⟨c.γ, [], W64 0⟩ c.γk ρ.rd $$ []
  · -- (#99 boot8) the peers clause: mux's tie and length step, the directory from the start's peer facts
    iapply (CorruptionCheck.srvCheckFacts_of_dir (memberNet (hG := hG) c.net (dirD d) c.γ c.γk)
        (CorruptionCheck.hkvProtoLen_net _) srv E (dirD d) _ _ ρ.rd
        (etcd_dist.memberNet_htie c.net (dirD d) c.γ c.γk))
    iframe Hcci Hprt Hai Hsi
    isplitr
    · iPkgInit
    iapply (CorruptionCheck.peerDirOk_of_addrs _ (dirD d) rfl Hdok)
    iexact Hpao
  icases CorruptionCheck.srvCorruptRes_initCheck (hCL ⟨fl, lctx, nh, gs, th, cr⟩).1 srv E (dirD d)
      ⟨c.γ, [], W64 0⟩ c.γk ρ.rd hmemOf
      (srvStop.keepL_borrow (hCL ⟨fl, lctx, nh, gs, th, cr⟩).1.2.2.2.2.2.2 _ _ _ _ _ _)
      $$ [Hraw] Hkeep with ⟨Hcres, Hic⟩
  · iframe Hcf Hraw
  have hLv : srvLevels (GF := etcdDistGF) := by
    unfold srvLevels; rw [h3]; unfold srvLevelK srvRevokeK etcdThreads; omega
  iunfold srvMonitorCfg at Hmon
  icases Hmon with ⟨#Hmc, #Hmd, #Hmf, Hlgm, #Hmw⟩
  iapply HΦ'
  iright
  isplitr
  · ipureintro; exact Herr
  iframe Htok
  iexists ρ, env₀ γmv ⟨gst, gcr, slog, gnl⟩ rev (srvApi.kvNx ρ.rd), γl
  isplitr
  · ipureintro; exact ⟨⟨hcg, hmemOf⟩, trivial⟩
  iright
  iapply Hic
  iintro Hkeep
  ihave HmonR : srvMonitorsRun srv E ρ.rd true $$ [Hcres Hstk]
  · iapply (CorruptionCheck.srvMonitorsRun_of_res srv E ρ.rd
      (memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu
        (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp))
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp) bch
      rfl rfl (by exact Hct) rfl hLv)
    iframe Hcres Hstk
    isplitr
    · iExactEq Hmc; rfl
    isplitr
    · iExactEq Hmd; rfl
    isplitr
    · iExactEq Hmf; rfl
    isplitr
    · iexact Hfgc
    iExactEq Hmw; rfl
  iexists γA
  isplitr
  · ipureintro; exact hrdA
  iunfold freshReturn
  iexists γw, γds, γf, hl,
    (memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp)),
    γrn, i0, ci, E, γil
  ihave #Hpin := hPinF ⟨fl, lctx, nh, gs, th, cr⟩ γds γf $$ HPf
  ihave %heqf := (R.FD ⟨fl, lctx, nh, gs, th, cr⟩).pinF_agree γds γf γf' $$ Hpin Hpin'
  subst γf'
  ihave ⟨Hbg, #Hrid⟩ := BI.persistent_entails_left
    (fresh_member_id _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (writerLink (srvLink { c.γ with reg := γr } ρ.lw) ρ.rd ρ.rd.raft.raft.boot.length γil) _ (qo := qo)) $$ Hbg
  ihave #Hnm0 := Hnm
  iunfold srvNetMember at Hnm0
  icases Hnm0 with ⟨⟨%γsd', #Hproc⟩, -⟩
  iunfold srvProcOk at Hproc
  icases Hproc with ⟨%ll, %cc, %st', %rr, -, -, #Hnid, -⟩
  icombine Hrid Hnid gives %hid
  isplitr
  · ipureintro
    refine ⟨hid, ?_, hCfgOk, γr, hγ⟩
    rw [hid, hγ]
    exact hRows'
  iunfold srvStop.keepL at Hkeep
  icases Hkeep with ⟨H1, H2, Hgt, H3, H4, H5, H6, H7, H8, H9, H10, H11, H12, Hdir⟩
  iframe Hcw
  isplitr
  · obtain ⟨-, -, -, hrh, -⟩ := HE
    rw [hrh]; iexact HRn
  -- (WAL lead 26) the released view, at the started node's deposit
  isplitl [Hvw]
  · obtain ⟨-, -, -, hrh, -⟩ := HE
    iapply Hvw $$ %γrn.walK %γrn.wal.h
    rw [hrh]; iexact HRn
  iunfold freshComplete
  iintro %f %hk %hStart HQo HQs HRD Hview #Hcb #Hhn
  ihave Htk : iprop(∃ d0 : mvcc.KBReal, ⌜E.BkTie = srvBkTie d0⌝ ∗
      ∀ J : Fs.Ino, (KSA γA ⟨fl, lctx, nh, gs, th, cr⟩ γw γds γf).TkS srv γrn.commit0 d0.γB i0 J (W64 0)) $$ [Hcd]
  · iexists D
    isplitr; · ipureintro; exact HE.2.2.2.2.2
    iintro %J
    iunfold freshTicket at Hcd
    iapply Hcd $$ %_ %srv %γrn.commit0 %J %hCfgOk HddSrv
  iapply (hBuilt γA hrdA ⟨fl, lctx, nh, gs, th, cr⟩ γw γds γf
    (memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp))
    _ _ _ _ _ _ _ _ (stageLink γil) stagePr qo)
  isplitr
  · ipureintro; exact ⟨⟨⟨rfl, rfl, rfl⟩, rfl, rfl, rfl, (by first | exact hwd | exact srvWalDirOf_lit _)⟩, hk.1⟩
  isplitr
  · ipureintro; exact hStart

  ihave Hbg := srvBuiltGF_with_cb _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    (KSA γA ⟨fl, lctx, nh, gs, th, cr⟩ γw γds γf).Cb (KSA γA ⟨fl, lctx, nh, gs, th, cr⟩ γw γds γf).Hn _ (qo := qo) $$ Hbg Hcb Hhn
  isimp only [← hk.2.2, ← hγ, ← hSdA γA] at Hbg
  iapply (builtRF_of_fresh (KSA γA ⟨fl, lctx, nh, gs, th, cr⟩ γw γds γf)
    (memberCfg { configOf d m cl with Auth' := false } lg cluster pu cu
      (interface.mkOk (go.GoType.PointerType go_etcd_io.etcd.pkg.v3.featuregate.featureGate.ty) #fgp))
    srv ρ (env₀ γmv ⟨gst, gcr, slog, gnl⟩ rev (srvApi.kvNx ρ.rd)) lg
    (memberNet c.net (dirD d) c.γ c.γk) (memberIdD d i) .none γl
    (hlog'.trans hlog) (hch'.trans hch) (hau'.trans hcau) (by rw [hlmρ]; decide)
    γa γA ci TM E γrn b γk τ i0 γrn.wal.h f
    ⟨rfl, HE.1, HE.2.1, HE.2.2.1, rfl⟩ hk.2.1
    (stageLink γil) stagePr qo)
  -- I-L. Only the installed member's names are constrained by the deployment.
  obtain ⟨hlink, hpr⟩ := installedSelection (GF := etcdDistGF) γil ρ.rd
    ρ.rd.raft.raft.boot.length ρ.lw γA.ph.ls hlmρ (hau'.trans hcau)
  rw [hlink, hpr]
  iframe HQo HQs Hwb Hbg Hgap Hview Htk Hserve Hsv HmonR Hrc Hnm Htokp Hslots Hli Hcca Hauth
  isplitl [Hlgm]
  · iunfold srvMonitorCfg; iframe Hmc Hmd Hmf Hlgm Hmw
  iunfold srvStop.keepL
  iframe H1 H2 Hgt H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 HRD

/-- I-W, I-R, I-S, I-B. **W27's own rows at a first start** (WAL lead 24, ledger "W02's `freshSeam.law` split by
owner"): at the core's raft names (the member's up to the registry `r`, which `freshReturn` carries) and the started
node's snapshot location `γsd`, the seam's start facts but the member guarantee (`TkMono`, `rmOpt`), its member fact
`Mem`, its removal facts the data store's (`Rm`), the commit receipt's conversion (`cb.law`), the floor-raise
witness's (`hn.law`, WAL lead 84) and the directory row
`RD`. Pure in the generation's names: no resource is read. At X04: `X04.freshSeamR`, from `X04.seams`' definitions. -/
abbrev freshSeamR.law (R : ImgR etcdDistGF) (KS : RestartSeams etcdDistGF) (γsd : GName) (γ0 : SrvRaft) : Prop :=
  ∀ (L : GooseLocalGS etcdDistGF), L.goose_go_local_context = lctx →
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    ∀ (srv : Loc) (ρ : ReqNames) (γw γd γf : GName) (γrn : RNNames etcdDistGF) (r : GName),
    ρ.rd.raft.raft = { γ0 with reg := r } → ρ.rd.raft.raft.snapLoc γrn.id = some γsd →
      (∀ s c0, ((KS L γw γd γf).modeAt s c0).TkMono ∧
        SrvLent.rmOpt (GF := etcdDistGF) (some ((KS L γw γd γf).modeAt s c0))) ∧
      (KS L γw γd γf).Mem srv ρ.rd γrn.id γrn.commit0 ∧
      (KS L γw γd γf).Rm = (R.FD L).Rm γd γf ∧ RestartSeam.cb.law (KS L γw γd γf) ∧
      RestartSeam.hn.law (KS L γw γd γf) ∧ (⊢ (KS L γw γd γf).RD)

/-- I-M, I-S. **The member guarantee at the start's modes** (WAL lead 24, ledger "W02's `freshSeam.law` split by
owner"; codex-1's / D67's: `seams_memOkS` over `bornInstall`): `startOk`'s last conjunct at every mode of the
generation, shared with restart. -/
abbrev freshSeamMem.law (KS : RestartSeams etcdDistGF) (I : SelInstG (GF := etcdDistGF) := selInstG) : Prop :=
  ∀ (L : GooseLocalGS etcdDistGF), L.goose_go_local_context = lctx →
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    ∀ (γw γd γf : GName) (s : Loc) (c0 : Nat), ((KS L γw γd γf).modeAt s c0).memOkSI (I L γw γd γf)

/-- I-W, I-R. **W27's WAL rows at a first start** (WAL lead 23, ledger "W02's `freshSeam.law`: the node's WAL rows carried
from the give"; codex-1's caller tie): from the code's live WAL handle at the floor `γf` and the started node's own WAL
rows (`freshReturn`'s `Rn`, raft's lend's take-back at the node's deposit `γrn.walK` and lent WAL `γrn.wal.h`), the seam's
raft `Qo` at the node and WAL `Qs` at its WAL; the handle is given back (`freshSeam.law` takes it). -/
abbrev freshSeamW.law (R : ImgR etcdDistGF) (KS : RestartSeams etcdDistGF)
    (Rn : GooseLocalGS etcdDistGF → GName → GName → WalNamesK etcdDistGF → WalH etcdDistGF → IProp etcdDistGF) : Prop :=
  ∀ (L : GooseLocalGS etcdDistGF), L.goose_go_local_context = lctx →
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
    ∀ (γw γd γf : GName) (wh : Loc) (γrn : RNNames etcdDistGF) (i0 : Fs.Ino),
    ⊢ R.CodeWF L γw γf wh -∗ □ Rn L γw γf γrn.walK γrn.wal.h ={⊤}=∗
      R.CodeWF L γw γf wh ∗ (KS L γw γd γf).Qo γrn ∗ (KS L γw γd γf).Qs i0 γrn.wal.h

/-- I-F, I-M. **Law (4) at a first start** from the constructor through the handover (`toHandover`) and W27's supply
(`freshSeam.law`): the supply runs at `NewServer`'s value, under the WP's postcondition update (`wp_fupd`). -/
theorem newServerFresh_law_of_handover (R : ImgR etcdDistGF) (KSA : ApplyNames → RestartSeams etcdDistGF) (γsd : GName)
    (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
    (Rn : GooseLocalGS etcdDistGF → GName → GName → WalNamesK etcdDistGF → WalH etcdDistGF → IProp etcdDistGF)
    {qo : Option Qp} {IA : SelInst (GF := etcdDistGF)}
    -- (W02 selected handover) the seam's laws at every reading apply names (the open's, `toHandover` returns them)
    (hH : newServerFresh.toHandover R KSA γsd Rn c d bl i qo IA)
    (hSW : ∀ γA : ApplyNames, γA.rd = true → freshSeamW.law R (KSA γA) Rn)
    (hSR : ∀ γA : ApplyNames, γA.rd = true → freshSeamR.law R (KSA γA) γsd c.γ)
    (hS : ∀ γA : ApplyNames, γA.rd = true → freshSeamMem.law (KSA γA) (IA γA))
    (hStart : ∀ (γA : ApplyNames) (L : GooseLocalGS etcdDistGF) (γw γd γf γil : GName) (s : Loc) (c0 : Nat),
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      γA.rd = true → SrvLent.startOkI (IA γA L γw γd γf) ((KSA γA L γw γd γf).modeAt s c0) →
        EtcdServer.Start.spec (GF := etcdDistGF) (some ((KSA γA L γw γd γf).modeAt s c0)) srvStopLeft
          (stageLink γil) stagePr qo true) :
    newServerFresh.law (ImgR.IB R) c d bl i := by
  intro L γm cv lg hL h3
  obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
  simp only at hL
  subst lc
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx ⟨fl, lctx, nh, gs, th, cr⟩⟩
  intro HEnvOff
  iintro #Hpkg #Hzlg #Hcfg #Hdf #Hcf Hcode
  isimp only [↓reduceIte, show lease.Mode.none ≠ .revocable by decide] at Hcode
  ihave Hns := hH ⟨fl, lctx, nh, gs, th, cr⟩ γm cv lg rfl h3 HEnvOff $$ Hpkg Hzlg Hcfg Hdf Hcf Hcode
  iunfold server.MainLogger.nsStepB at Hns
  iunfold server.MainLogger.nsStepB
  iintro %cfg %cluster %M %pu %cu %fgp %bch %Φe Hpre HΦe
  iapply Hns $$ %cfg %cluster %M %pu %cu %fgp %bch %Φe Hpre
  iintro %rb HNS
  iapply HΦe
  iintro %Φ HΦ
  iapply wp_fupd
  iapply HNS
  iintro %srv %err Hres
  icases Hres with (Herr | ⟨%Herr, Htok, %ρ, %E₀, %γl, %hk, Hret⟩)
  · imodintro
    iapply HΦ
    ileft
    iexact Herr
  -- (#99 boot6) the row from the handover's return is an update (W27's supply, `freshComplete`): at either `Exist`
  -- answer, under the initial check's give-back for a restart (`srvInitCheckOk_mono_upd`)
  ihave Hconv : iprop((∃ γA : ApplyNames, ⌜γA.rd = true⌝ ∗
      freshReturn R (KSA γA) γsd c.γ Rn ⟨fl, lctx, nh, gs, th, cr⟩ srv ρ E₀ lg (memberNet c.net (dirD d) c.γ c.γk) (memberIdD d i) γl qo
        (IA γA ⟨fl, lctx, nh, gs, th, cr⟩)) ={⊤}=∗
      R.BuiltR ⟨fl, lctx, nh, gs, th, cr⟩ srv ρ E₀ lg (memberNet c.net (dirD d) c.γ c.γk) (memberIdD d i) .none γl) $$ []
  · iintro Hret
    icases Hret with ⟨%γA, %hrdA, Hret⟩
    iunfold freshReturn at Hret
    icases Hret with ⟨%γw, %γd, %γf, %wh, %cfg', %γrn, %i0, %ci, %E, %γil, %hr, Hcw, #HRn, Hview, Hfin⟩
    obtain ⟨hid, hsl, hcok, r, hreg⟩ := hr
    imod (hSW γA hrdA ⟨fl, lctx, nh, gs, th, cr⟩ rfl γw γd γf wh γrn i0) $$ Hcw HRn with ⟨Hcw, HQo, HQs⟩
    obtain ⟨hTR, hmem, hrm, hcb, hhn, hRD⟩ := hSR γA hrdA ⟨fl, lctx, nh, gs, th, cr⟩ rfl srv ρ γw γd γf γrn r hreg hsl
    have hok : ∀ s c0, SrvLent.startOkI (IA γA ⟨fl, lctx, nh, gs, th, cr⟩ γw γd γf)
        ((KSA γA ⟨fl, lctx, nh, gs, th, cr⟩ γw γd γf).modeAt s c0) := fun s c0 =>
      ⟨(hTR s c0).1, (hTR s c0).2, hS γA hrdA ⟨fl, lctx, nh, gs, th, cr⟩ rfl γw γd γf s c0⟩
    ihave HRD : (KSA γA ⟨fl, lctx, nh, gs, th, cr⟩ γw γd γf).RD $$ []
    · iapply hRD
    icases hcb i0 γrn.wal.h γrn $$ [$HQs $HQo] with ⟨HQs, HQo, #Hcb⟩
    icases hhn i0 γrn.wal.h γrn $$ [$HQs $HQo] with ⟨HQs, HQo, #Hhn⟩
    iunfold freshComplete at Hfin
    ihave HB := Hfin $$ %true %(And.intro hok (And.intro hmem hrm))
      %(fun s c0 => hStart γA ⟨fl, lctx, nh, gs, th, cr⟩ γw γd γf γil s c0 hrdA (hok s c0)) HQo HQs HRD Hview Hcb Hhn
    imodintro
    iExactEq HB; rfl
  icases Hret with (⟨%hrb, Hret⟩ | Hret)
  · imod Hconv $$ Hret with HB
    imodintro
    iapply HΦ
    iright
    isplitr
    · ipureintro; exact Herr
    iframe Htok
    iexists ρ, E₀, γl
    isplitr
    · ipureintro; exact hk
    ileft
    isplitr
    · ipureintro; exact hrb
    iExactEq HB; rfl
  ihave HB := srvInitCheckOk_mono_upd srv _ _ $$ [Hret Hconv]
  · iframe Hret Hconv
  imodintro
  iapply HΦ
  iright
  isplitr
  · ipureintro; exact Herr
  iframe Htok
  iexists ρ, E₀, γl
  isplitr
  · ipureintro; exact hk
  iright
  iExactEq HB; rfl

end law4
end Skel
end etcd_dist
end EtcdGrove
end Perennial
