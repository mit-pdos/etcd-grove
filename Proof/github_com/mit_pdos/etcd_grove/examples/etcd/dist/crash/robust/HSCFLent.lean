/- Lean-first (no Rocq counterpart).

**`NewServer` at the component custody's lent first start** (#92 7607355847 and its rulings P1-P12; `hSCF` of
`CompPKLaws` at `Ln = some _`): `NewServer.specCaseComp` at `compK … (some Ln) (.fresh cs)`, from `NewServer.specLent`
(`NewServer.wp_proofLent`'s statement, a hypothesis: this is a defs module, import tiers) at a kit built from the
custody's rows:
* `bootstrap`'s contract `bootContractL` from compK's `boot` at a lent first start (P11b: `bootFirstS S T` with the
  `bootGo` ties and the peers' network), the WAL and data rows of compK's `.fresh` `dir` passed through as the kit's
  `Pb`, with the keep slot's accessor `btfSlotAcc` (P7's `s0_btfSlotAcc`, from the creation token `s0SW_fresh` hands
  code), `Create`'s accessor `btfCreUpd` (`dataCreateUpdX`, over `memberInvX`, which the data side's `Pm = memberInvXs` gives) and code's phase
  half (P7), framed;
* the lend from `compLend` (P7) at the phase's arm, which is the vacancy's (P12: `s0ArmMark_agree`);
* the snapshot directory's law from the data side's `btfSnapDirF.law` (a hypothesis on `S`, open until the data side's
  instance, `notes/hsc-laws.md`).
The kit's take-back lands in compK's lent `run` (P9) and `lent` (`srvStop.keepL … RD`).

Defs tier: no `wp_proof`; the linking module that has `NewServer.wp_proofLent` applies it.
-/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.CompLendFresh
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BootFirstComp
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BtFCreateUpd
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.BtFDataDefs
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.RestartComp
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerLentSpec
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.NewServerFreshRows

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Robust

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
open Perennial.EtcdGrove.Robust

section lent

attribute [local instance] etcdNetExts etcdNetExtsStall etcdNetExtsInterp etcdNetExts_hasIdIssue
  etcdNetExts_hasReflect etcdNetExts_hasClock etcdNetExts_hasFs etcdNetExts_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] [go.BasicIntoValInj]
  [G : GooseGlobalGS .hasLC etcdDistGF] [π : NetProtoGS]

/-- **The data side's snapshot directory at a lent first start** (a law on `S`, #92 D9's law C; open until the data
side's instance, `notes/hsc-laws.md`): from code's share of the data directory's claims (`bootOkK`'s crash-mode
`dataHalfKA`, D30) and what `bootstrap`'s first-start branch left of the data store (`S.Qk`, `S.Fr`), the store's snapshot
directory and the stop image's directory row `RD`, the rest `Qs`. (#92 7608668884 P17, route (A); P21 7608881033) The
directory is the data store's, allocated at its `Mkdir` (at `bootstrapSnapshot`'s return, in the open state): its open
handle at the network's image certificate `cl.imgC` and the store's removal facts `dataRmG dc g`; until then
`snapDir_init`'s inputs, from which `NewServer` allocated its own. -/
abbrev btfSnapDirF.law (L : GooseLocalGS etcdDistGF) (S : BtFData etcdDistGF (hG := ⟨G, atCtx L⟩))
    (RD : IProp etcdDistGF) (Qs : Fs.Ino → WalH etcdDistGF → IProp etcdDistGF) : Prop :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (dc : DataN) (cl : DataCl etcdDistGF) (g : DataG)
    (γt : GName) (d' : DataAbs) (i0 : Fs.Ino) (h : WalH etcdDistGF), dc.dd = cfg.DataDir' →
    dataHalfKA cfg.DataDir' ∗ S.Qk cfg dc cl g γt d' i0 ∗ S.Fr cfg dc cl g γt ⊢ |={⊤}=>
      snapDirInvH (config.snapDirOf cfg.DataDir') dc.γd cl.imgC (dataRmG dc g) ∗ RD ∗ Qs i0 h

/-- (#92 P13, 7608547864, D13) **The open's certificate law at the data side's create mode, at the member's client
`cl` and cluster `clr`** (`bootFirstS`'s pre row, which was `BtFData.ok.hIc` at every client: false at `cl.IC :=
False`). A law on the one client `cl` of the member, discharged by `btfIcF_of_client` from the client's law at its
payload, the row the restart contract takes (`BootRestartComp`'s pre). -/
abbrev btfIcF.law (L : GooseLocalGS etcdDistGF) (S : BtFData etcdDistGF (hG := ⟨G, atCtx L⟩))
    (cl : DataCl etcdDistGF) (clr : Cluster) : Prop :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  -- (#92 D28 (2)) at the open's inputs: the client's certificate and output, saved at any names
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (dc : DataN) (g : DataG) (γt : GName) (fo : DataFO etcdDistGF),
    fo.IC = cl.IC → fo.Out = cl.Out →
    ⊢ □ ∀ i0 : Fs.Ino, bootIcLaw clr (bootP (storage.openLimit cfg)) ((S.mf cfg dc cl g γt fo).at i0)

/-- (#92 P13) **`btfIcF.law`'s discharge**: at the data side's create mode `btfMf` (the instance's `mf`), from the
client's certificate law at its payload `cl.KBc` (the crash mode over `cl.KBc` at the create open's saved predicates,
the form `BootRestartComp`'s pre takes), through `dataIcLaw`. -/
theorem btfIcF_of_client (L : GooseLocalGS etcdDistGF) (S : BtFData etcdDistGF (hG := ⟨G, atCtx L⟩))
    (cl : DataCl etcdDistGF) (clr : Cluster)
    (hmf : ∀ cfg dc g γt fo, BtFData.mf (hG := ⟨G, atCtx L⟩) S cfg dc cl g γt fo =
      btfMf (hG := ⟨G, atCtx L⟩) cfg dc cl g γt fo)
    (hc : ∀ (P : backend.BParams) (g : DataG) (gic gout : GName), ⊢ (letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      iprop(□ ∀ i : Fs.Ino, bootIcLaw clr P (.crash i cl.KBc cl.IC cl.Out gic gout g.γfo rfl cl.hKBt)))) :
    btfIcF.law L S cl clr := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro cfg dc g γt fo hIC hOut
  rw [hmf]
  unfold btfMf
  rw [hIC, hOut]
  iapply dataIcLaw
  iapply (hc _ g fo.gic fo.gout)

/-- (#92 P20, 7608759900, D20) **`bootFirstS`'s pre-birth premise at M5's client class**: at a client whose class is
the pre-images (`cl.C.preCreate := bkPreImage`, M5's), the premise is `id`. -/
theorem btfPreCreate_of_eq (cl : DataCl etcdDistGF)
    (h : cl.C.preCreate = Perennial.EtcdGrove.bkImage.bkPreImage) :
    ∀ D, Perennial.EtcdGrove.bkImage.bkPreImage D → cl.C.preCreate D := by
  rw [h]; exact fun _ hD => hD

/-- (#92 P25) **compK's image tie is dischargeable**: at M5's client (`cl.imgC = srvImageM C.γ`) it holds at every call
`γ = { C.γ with reg := r }` (the producer's `ρ.rd.raft` tie, as `compCodeX`'s): the image certificate does not name the
storage registry. -/
theorem compImgTie_reg (L : GooseLocalGS etcdDistGF) (C : MemberCl) (cl : DataCl etcdDistGF) (r : GName)
    (hI : ∀ j D, cl.imgC j D = srvImageM (hG := ⟨G, atCtx L⟩) C.γ j D) :
    ∀ j D, cl.imgC j D = srvImageM (hG := ⟨G, atCtx L⟩) { C.γ with reg := r } j D :=
  fun j D => (hI j D).trans rfl

/-- (#92 F14, E OK 7618348864) **The fresh law at a generation's client** (`bootFirstS`'s premise at `atK`): from
`DataClF.KBfresh`. -/
theorem btfFresh_atK (cl : DataClF etcdDistGF) (γ : GName) (κ : cl.Key) :
    ⊢ □ ((cl.atK γ κ).KBown ∗ (cl.atK γ κ).Rk0 ==∗ (cl.atK γ κ).KBc ∅ ∅) := by
  iintro !> H
  iapply (cl.KBfresh γ κ)
  iexact H

/-- The lent rows at S0's slot: the data side's `RD`, `Qs` and the member's id and directory; the vacancy's arm is
the slot's arm mark (P12). -/
def s0LentK (RD : IProp etcdDistGF) (Qs : Fs.Ino → WalH etcdDistGF → IProp etcdDistGF) (id : w64) (dd : GoString) :
    CompLentK etcdDistGF :=
  ⟨RD, Qs, id, dd, fun n x => s0ArmMark n.γs x⟩

theorem lent_storeSlot : (↑walStoreN : CoPset) ⊆ ⊤ \ ↑s0SlotN :=
  lend_subDiff CoPset.subseteq_top (lend_nrootDisj "robustWalStore" "etcdS0Slot" (by decide))

/-- **`hSCF` at a lent first start** (#92 7607355847, P1-P12): `NewServer.specCaseComp` at the component custody
`compK … (some (s0LentK RD Qs id0 dd0)) (.fresh cs)` at S0's keep slot and writers (`s0SrvK`, `s0SW`, `s0SW'` at the
member's `id0` and WAL area `walA`) and the first-start branch `bootFirstS S T`, from `NewServer.wp_proofLent`'s
statement (`hNS`). The data side `S` enters through its member fact `Pm = memberInvXs` (`hPm`, the instance's pin: `memberInvX` with the snapshot location's tie, from `hsl`) and its
snapshot directory's law (`hSD`); `walA` holds at the member's area (`hwalA`, `compWalAOf`'s membership). -/
theorem specCaseComp_lentFresh (L : GooseLocalGS etcdDistGF)
    (hNS : NewServer.specLent (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    (S : BtFData etcdDistGF (hG := ⟨G, atCtx L⟩)) (T : BtFWal etcdDistGF (hG := ⟨G, atCtx L⟩))
    (hPm : ∀ X Cc dc g γnm γhw γds, BtFData.Pm (hG := ⟨G, atCtx L⟩) S X Cc dc g γnm γhw γds =
      memberInvXs (hG := ⟨G, atCtx L⟩) X Cc dc g γnm γhw γds)
    (RD : IProp etcdDistGF) (Qs : Fs.Ino → WalH etcdDistGF → IProp etcdDistGF)
    (hSD : btfSnapDirF.law L S RD Qs)
    (C : MemberCl) (id0 : w64) (dd0 : GoString) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (hwalA : ∀ a : WalA etcdDistGF, (a.r, a.jr) ∈ a.R → a.dir = srvWalDirOf dd0 → walA L a)
    (N : CompN) (cl : DataClF etcdDistGF)
    -- (#92 P20) the client's pre-birth class contains the pre-images (`btfPreCreate_of_eq` at M5's)
    (hPCi : ∀ D, Perennial.EtcdGrove.bkImage.bkPreImage D → cl.C.preCreate D)
    -- (#92 F14, E OK 7618348864) the run's fresh authorities are its key's `Pk` (`kbRunClF_PkOf` at M5's)
    (hPk : DataClF.PkOf.law cl)
    (n : CompRN etcdDistGF) (rows : ImgRowsK etcdDistGF)
    -- (#92 P13) the open's certificate law at the member's client and cluster (#92 D28 (1): the generation's, `atK` at the run's key) (`btfIcF_of_client`)
    (hIc : btfIcF.law L S (cl.atK N.γkb (cl.keyOf C.γ n.ρo n.γq n.γpf n.γph)) C.γ.cl)
    (Bt : IProp etcdDistGF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs → SrvRaft → w64 → Nat →
      (w64 → List GoString) → DirImage → IProp etcdDistGF)
    (cs : List (List w8))
    -- (#92 S2) the restart's directory row (read only at `.crashed`)
    (RDr : IProp etcdDistGF) :
    NewServer.specCaseComp (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
      (compK (hG := ⟨G, atCtx L⟩) C N cl n (s0SrvK C id0 walA L) rows Bt (bootFirstS (hG := ⟨G, atCtx L⟩) S T)
        (s0SW C id0 walA L) (s0SW' C id0 walA L) RDr (some (s0LentK RD Qs id0 dd0))) (.fresh cs) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro cfg U γ id ρ E₀ Nb γn dir m γl γa R _hmode
  letI : MemStorReg etcdDistGF := ⟨γ.reg⟩
  iintro %Φ ⟨Henv, Hcfg, Hboot, Htok, Hdir, #Hsrl, Hids, Hkv, Hlease, Hauth, Hnet, HR⟩ HΦ
  isimp only [compK, s0LentK] at Hboot Hdir
  icases Hboot with ⟨%hties, ⟨%H, #Hbn⟩, #Hbf⟩
  icases Hdir with ⟨Hleft, Hns, ⟨%x', Hvac, #Hmk'⟩, Hrauth, ⟨%w, Hw⟩, Hdat, Hlc3, Hpf, Hphk, Hsw, Hctx, %htie⟩
  obtain ⟨hid, hdd, hcl, hsl, hNdd, hadir, harR, hjd, hext, hbn, hpn, himg⟩ := htie _ rfl
  simp only at hid hdd
  subst hid hdd
  iunfold compKCtx at Hctx
  icases Hctx with ⟨%hslC, %γt, %γtw, %γtm, #Hds, #Hws, #Hai, #Hmi, #Hsk⟩
  icases envOk_elim $$ Henv with ⟨#Hpkg, #Hcci, %henv⟩
  obtain ⟨Hvoff, Hbnd, Hrb, Hbuq, Hdisk⟩ := henv
  iunfold MemberDir.cfgOk at Hcfg
  icases Hcfg with ⟨%hc1, %hc2, %hc3, %hc4, #Hfg, #Hlcp, #Hzlg, #Hcfgro⟩
  obtain ⟨Hbco, Hbcf, Hcbl, Hmrb, Hmto, Hrnc, Hmmap, -, Hdwd, Hnsc, Hfgp⟩ := hc1
  obtain ⟨Hcb, Hatok, Hlbc⟩ := hc2
  obtain ⟨HρRaft, Hrule, Hblen, HpU, HfU, HfC⟩ := hc3
  obtain ⟨HrbN, Hbwb⟩ := hc4
  obtain ⟨hidr, hune, hplain, hfips, hinit, hvs, hbl, hmb, hidg, hcs, hdirg⟩ := hties
  icases srvReqIds_elim ρ E₀ id $$ Hids with
    ⟨%Hpfx, #Hidc, #Hpfxi, #Hidk, #HNZ0, Hids, Hwtok, #Hpmint, #Hrdctx⟩
  icases kvMember_elim ρ E₀ $$ Hkv with ⟨%hkv, #Hkvinv, Hkvs, Hcok, Hrev, Hrd, Hlw⟩
  obtain ⟨Hc0, Hch0, Hlog0, HNx0⟩ := hkv
  ihave Hlslot := lease.lessorFresh_elim γl $$ Hlease
  ihave Hγa := (MemberDir.namesFresh_true_iff_srv γa).1 $$ Hauth
  icases rafthttp.memberNet_elim γn (srvNet γ) γ.vs id dir $$ Hnet with ⟨#Hnet, -, %hn⟩
  obtain ⟨Hγn1, Hγn2, Hdirok, Hrdirs⟩ := hn
  have Hγn : γn.N = srvNet γ ∧ γn.dir = dir := ⟨Hγn1, Hγn2⟩
  -- the member fact at the store's payload (`memberInvXs`, the data side's `Pm`), and `Create`'s accessor
  ihave #Hpmx : memberInvXs (compWalLife N.γwf n.γbn n.γpn n.g.γwt) (cl.atK N.γkb (cl.keyOf C.γ n.ρo n.γq n.γpf n.γph)) N.c n.g n.γnm n.γhw n.γds $$ []
  · iunfold memberInvXs
    iexists C, id, N.γwf, γtm, n.γrl, cl.KBshot N.γkb
    isplitr
    · ipureintro; exact ⟨cl.hKSt N.γkb, cl.KBreset N.γkb, cl.KBshoot N.γkb⟩
    isplitr
    · ipureintro; rw [hbn, hpn]; exact ⟨rfl, hslC⟩
    iexact Hmi
  ihave #Hpmx0 := memberInvXs_x _ _ _ _ _ _ _ $$ Hpmx
  ihave #Hcu := dataCreateUpdX _ _ _ _ _ _ _ $$ Hpmx0
  -- (#92 KBshoot) the member's shot at `Create`'s end, from the same fact
  ihave #Hsh := dataCreateShootX _ _ _ _ _ _ _ $$ Hpmx0
  -- the generation runs: code's writer at the fresh phase, its creation token and arm mark
  iapply (wp_notCrashed_acc (G := HeapGS.goose_globalGS) (L := HeapGS.goose_localGS) _ _ rfl)
  iintro Hnc
  imod s0SW_fresh C id walA L N n γtw w none ⊤ CoPset.subseteq_top lent_storeSlot $$ Hsk Hws Hnc Hw Hsw
    with ⟨Hnc, Hw, %x, Hph, Hcr, #Hmk⟩
  -- (#92 D28 (2), E #92 7610301042) the first open's inputs: the client's certificate and output, their saved
  -- predicates at fresh names (allocated here, under the generation's update: an `imod` inside `bootContractL`'s
  -- bullet, at its `wp` goal, sent the kernel into a blow-up)
  imod (dataFOIn_allocV n.g (cl.atK N.γkb (cl.keyOf C.γ n.ρo n.γq n.γpf n.γph)).IC (cl.atK N.γkb (cl.keyOf C.γ n.ρo n.γq n.γpf n.γph)).Out) with ⟨%fo, ⟨%hfoI, %hfoO⟩, #Hfo⟩
  ihave %hx := s0ArmMark_agree n.γs x x' $$ [Hmk Hmk']
  · iframe Hmk Hmk'
  subst hx
  ihave Hsa := s0_btfSlotAcc C id walA L N n $$ Hsk Hcr
  imodintro
  isplitl [Hnc]
  · iexact Hnc
  -- the kit
  let K : NSLentKit etcdDistGF :=
    { Pb := iprop(compLeftAK n.a N.c.dd ∗ walRWF n.γw n.γk n.γhw n.γhw2 w none ∗ btfSlotAcc n.a n.γhw ∗
          (∃ d : DataAbs, ⌜d.pend = none⌝ ∗
            (⌜d.db = none ∨ ∃ D, d.db = some D ∧ bkImage.bkPreImage D⌝ ∨ iprop(∃ i : Nat, walNamedMark n.γnm i)) ∗
            dataCodeF N.c (cl.atK N.γkb (cl.keyOf C.γ n.ρo n.γq n.γpf n.γph)) n.g d) ∗
          ghostVar (s0PhN n.γs) (1 : Qp).half (S0Ph.fresh x) ∗
          -- (#92 P15 F-d) the first open's credits, from the custody's `.fresh` arm
          £ 3 ∗
          -- (#92 F14) code's first payload's input, from the custody's `.fresh` arm (the run's fresh authorities)
          (cl.atK N.γkb (cl.keyOf C.γ n.ρo n.γq n.γpf n.γph)).Rk0)
      Qb := fun i0 h => iprop(⌜h.toWalA = n.a⌝ ∗
          walCreatedS n.γw n.γhw h (walMetaEnc id (bootGo.cid U cfg.InitialClusterToken')) ∗
          (∃ d' : DataAbs, S.Qk cfg N.c (cl.atK N.γkb (cl.keyOf C.γ n.ρo n.γq n.γpf n.γph)) n.g γt d' i0) ∗ S.Fr cfg N.c (cl.atK N.γkb (cl.keyOf C.γ n.ρo n.γq n.γpf n.γph)) n.g γt ∗
          ghostVar (s0PhN n.γs) (1 : Qp).half (S0Ph.fresh x))
      Eb := iprop(True)
      x := x
      Qr := fun h => s0PhL L n x h
      Qa := fun _ νk => iprop(rnWalViewKF νk rnViewK0 true ∗ s0SW' C id walA L n.γs)
      Qk := fun i0 h => iprop((∃ d' : DataAbs, S.Qk cfg N.c (cl.atK N.γkb (cl.keyOf C.γ n.ρo n.γq n.γpf n.γph)) n.g γt d' i0) ∗ S.Fr cfg N.c (cl.atK N.γkb (cl.keyOf C.γ n.ρo n.γq n.γpf n.γph)) n.g γt ∗
          walHdlS n.γhw h ∗ ⌜h.toWalA = n.a⌝)
      RD := RD
      Qs := fun i0 h => iprop(Qs i0 h ∗ walHdlS n.γhw h ∗ ⌜h.toWalA = n.a⌝)
      -- (P17) the store's removal facts: the member's snapshot directory is the data store's
      Rm := dataRmG N.c n.g
      ka := true }
  have h' := hNS cfg U γ id cs ρ E₀ Nb (fun _ => srvFloorFact E₀) γn dir N.c.γd m γl γa R K
    HρRaft Hrule Hnsc Hc0 Hch0 Hlog0 Hcbl Hmrb Hmto Hcb HNx0 Hbnd Hrb HrbN Hblen
    Hpfx rfl Hfgp Hdirok HpU HfU HfC Hrnc Hrdirs Hatok Hlbc Hbco Hbcf Hbwb
  -- `bootstrap`'s contract at the kit, from the first-start branch `bootFirstS`
  ihave #HbL : bootContractL K R cfg U γ id cs Nb dir $$ []
  · iunfold bootContractL
    imodintro
    iintro %Lk %Ir %Φ' !> ⟨HR', ⟨Hleft', Hw', Hsa', Hd', Hph', Hlc3', Hrk'⟩, Htok', %hc, #Hz, #Hfg', %Hv, #Hro, Hra, #Htp, HLB,
      HIr⟩ HΦ'
    iunfold bootFirstS at Hbf
    ihave Htr := Hbf $$ %n.a %(compWalLife N.γwf n.γbn n.γpn n.g.γwt) %n.γw %n.γk %n.γhw %n.γhw2 %n.γnm %n.γds %γtw
      %w %N.c %(cl.atK N.γkb (cl.keyOf C.γ n.ρo n.γq n.γpf n.γph)) %n.g %γt %fo %Lk %Ir
    ispecialize Htr $$ %(⟨hc.1, hc.2.1, hc.2.2.1, hc.2.2.2, hidr, hune, hplain, hfips, hinit, hvs, hbl, hmb,
      Nat.le_trans Hbnd (by decide), Nat.le_trans Hrb (by decide), hidg, hcs, hdirg, hadir, Hdwd, hNdd,
      fun _ => inferInstance, hext, hjd, hsl, hPCi, cl.KBsync N.γkb (cl.keyOf C.γ n.ρo n.γq n.γpf n.γph),
      cl.KBstep N.γkb (cl.keyOf C.γ n.ρo n.γq n.γpf n.γph), btfFresh_atK cl N.γkb _⟩)
    have hIc' := hIc cfg N.c n.g γt fo hfoI hfoO
    rw [← hcl] at hIc'
    ihave #Hic := hIc'
    -- (#92 P27) `bootFirstS` takes the law at `bootstrap`'s row `Ir` (`bootIcLawAt`); the member's law is at every row
    ihave #Hic := bootIcLaw_atI _ _ (fun i0 => (S.mf cfg N.c (cl.atK N.γkb (cl.keyOf C.γ n.ρo n.γq n.γpf n.γph)) n.g γt fo).at i0) Ir $$ Hic
    wp_apply Htr $$ [Htok' Hleft' Hw' Hsa' Hd' Hra HLB HIr Hlc3' Hrk'] as %b %err Hpost
    · rw [hPm]
      have hfo : fo.IC = (cl.atK N.γkb (cl.keyOf C.γ n.ρo n.γq n.γpf n.γph)).IC ∧ fo.Out = (cl.atK N.γkb (cl.keyOf C.γ n.ρo n.γq n.γpf n.γph)).Out := ⟨hfoI, hfoO⟩
      iframe; iframe Hzlg Hro Hai Hcu Hsh Hpmx Hds Htp Hws Hic Hfo
      iframe %hfo
      isplitr
      · iexact Hfg'
      isplitr
      · ipureintro; exact Hv
      iexists H; iexact Hbn
    iapply HΦ'
    iframe HR'
    icases Hpost with ⟨Htok', (%Herr | ⟨%Herr, %i0, %h, Hok, %hh, Hcre, Hqk, Hfr⟩)⟩
    · iframe Htok'; ileft; iframe %Herr
    · iframe Htok'; iright; isplitr; · ipureintro; exact Herr
      iexists i0, h
      simp only [K]
      iframe Hok Hqk Hfr Hph'
      isplitr
      · ipureintro; exact hh
      iExactEq Hcre; rfl
  -- the lend at the phase's arm (`compLend`), and what `bootstrap` left after it
  ihave Hlend : (∀ (i0 : Fs.Ino) (h : WalH etcdDistGF), K.Qb i0 h ={⊤}=∗
      rnFreshLendK γ id h K.x (fun _ => iprop(True)) (K.Qr h) (K.Qa h) ∗ K.Qk i0 h) $$ []
  · iintro %i0 %h HQb
    simp only [K, walCreatedS]
    icases HQb with ⟨%hh, ⟨#Hhs, -⟩, Hqk, Hfr, Hph⟩
    ihave Hlnd := compLend C id walA L N n cl.C ((cl.at N.γkb).KBnone) (cl.KBshot N.γkb) γtm γtw γ x h (fun _ => iprop(True)) hcl (hwalA n.a harR hadir) hh
      $$ Hsk Hmi Hws [Hph]
    · unfold s0PhL; iframe Hph Hhs
    imodintro
    iframe Hlnd Hqk Hfr Hhs
    ipureintro; exact hh
  -- the snapshot directory's law at the kit (`btfSnapDirF.law`)
  -- (P17, P21) the store's directory is at the network's certificate: `cl.imgC` is `srvImageM γ` (compK's lent tie)
  have himgN : cl.imgC = γn.N.img := by
    rw [Hγn1]; funext j D; exact himg j D
  ihave Hsdir : (∀ (i0 : Fs.Ino) (h : WalH etcdDistGF), dataHalfKSel K.ka cfg.DataDir' ∗ K.Qk i0 h ={⊤}=∗
      snapDirInvH (config.snapDirOf cfg.DataDir') N.c.γd γn.N.img K.Rm ∗ K.RD ∗ K.Qs i0 h) $$ []
  · iintro %i0 %h ⟨Hdh, HQk⟩
    simp only [K, dataHalfKSel, ↓reduceIte]
    icases HQk with ⟨⟨%d', Hqk⟩, Hfr, #Hhs, %hh⟩
    imod (hSD cfg N.c (cl.atK N.γkb (cl.keyOf C.γ n.ρo n.γq n.γpf n.γph)) n.g γt d' i0 h hNdd) $$ [Hdh Hqk Hfr] with ⟨#Hsh, Hrd, Hqs⟩
    · iframe Hdh Hqk Hfr
    imodintro
    rw [← himgN]
    iframe Hsh Hrd Hqs Hhs
    ipureintro; exact hh
  ihave HPb : K.Pb $$ [Hleft Hw Hsa Hdat Hph Hlc3 Hpf Hphk]
  · simp only [K]
    iframe Hleft Hw Hsa Hdat Hph Hlc3
    iapply (hPk C.γ n.ρo n.γq n.γpf n.γph)
    iframe Hpf Hphk
  ihave Hnboot : (nodeBoot γ.cl srvClusterN γ.vs cs id ∗ nodeVacantA γ.cl id K.x) $$ [Hns Hvac]
  · iframe Hns Hvac
  iapply h' $$ [-HΦ]
  · simp only [K]
    isplitl [Hγa]
    · iexact Hγa
    isplitl [Hlslot]
    · iexact Hlslot
    iframe
    iframe %Hγn
    iframe %hsl
    iframe %Hvoff
    iframe %Hbuq
    iframe %Hdisk
    iframe %Hmmap
    iframe #
  inext
  iintro %srv %err ⟨HR, Hpost⟩
  iapply HΦ
  iframe HR
  icases Hpost with (⟨%He, Htok⟩ | ⟨%He, Htok, %γA, %ci, %TM, %E, %γrn, %b, %γk, %τ, %i0, %h, %Hq, HQa, HQs,
    Hss, Hwb, Hbuilt, Hgap, Hsb, Hsv, Hmc, Hrc, Hnm, Htt, Hres, #Hli, Httl, #Hcc, #Hao, Hkeep⟩)
  · ileft
    isplitr
    · ipureintro; exact He
    iframe Htok
    simp only [compK]
    itrivial
  iright
  isplitr
  · ipureintro; exact He
  iframe Htok
  iexists γA, ci, TM, E, γrn, b, γk, τ, (W64 0), ([] : List EntryModel), (∅ : backend.Data)
  obtain ⟨hq1, hq2, hq3, hwh, -⟩ := Hq
  simp only [compK, MemberDir.srvBuiltSK, MemberDir.srvKeepK, K, s0LentK]
  isplitr
  · ipureintro; exact ⟨hq1, hq2, hq3, rfl, rfl⟩
  isplitl [Hbuilt Hgap]
  · isplitr
    · ipureintro; first | rfl | trivial
    iexists i0, (dataRmG N.c n.g)
    unfold MemberDir.srvBuiltSL
    iframe Hbuilt Hgap
  isplitl [Hss Hwb Hsb Hsv Hmc Hrc]
  · iunfold MemberDir.srvServed
    iframe Hss Hwb Hsb Hsv Hmc Hrc Hcc Hao
  isplitl [Hnm Htt Hres]
  · iunfold MemberDir.netUp
    iframe Hnm Htt
    iExactEq Hres; rfl
  isplitl [Httl]
  · iapply srvLeaseRun_fresh srv E m γ.vs cs $$ [Httl]
    iframe Hli Httl
  isplitl [Hkeep]
  · iexact Hkeep
  icases HQa with ⟨Hview, Hsw'⟩
  icases HQs with ⟨Hqs, #Hhs, %hh⟩
  iframe Hsw'
  isplitr
  · iexists h
    iframe Hhs
    ipureintro; exact ⟨hh, hwh⟩
  iframe Hview
  iexists i0
  rw [hwh]
  iexact Hqs

end lent

end Robust
end etcd_dist
end EtcdGrove
end Perennial
