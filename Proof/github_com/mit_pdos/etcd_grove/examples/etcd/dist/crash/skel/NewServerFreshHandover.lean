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
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.Specs.NewServerFreshBuilt
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.NewServerRestartBuilt
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.AuthCompRowsL
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.LeaseApiFirst
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.MemberDir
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

end law4
end Skel
end etcd_dist
end EtcdGrove
end Perennial
