/- Lean-first (no Rocq counterpart).

**`NewServer` at the component custody's lent first start** (#92 7607355847 and its rulings P1-P12; `hSCF` of
`CompPKLaws` at `Ln = some _`): `NewServer.specCaseComp` at `compK … (some Ln) (.fresh cs)`, from `NewServer.specLent`
(`NewServer.wp_proofLent`'s statement, a hypothesis: this is a defs module, import tiers) at a kit built from the
custody's rows:
* `bootstrap`'s contract `bootContractL` from compK's `boot` at a lent first start (P11b: `bootFirstS S T` with the
  `bootGo` ties and the peers' network), the WAL and data rows of compK's `.fresh` `dir` passed through as the kit's
  `Pb`, with the keep slot's accessor `btfSlotAcc` (P7's `s0_btfSlotAcc`, from the creation token `s0SW_fresh` hands
  code), `Create`'s accessor `btfCreUpd` (`dataCreateUpdX`, the data side's `Pm` being `memberInvX`) and code's phase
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
side's instance, `notes/hsc-laws.md`): from code's halves of the data directory's claims (`bootOkK`'s crash-mode
`dataHalfK`) and what `bootstrap`'s first-start branch left of the data store (`S.Qk`, `S.Fr`), `snapDir_init`'s inputs
and the stop image's directory row `RD`, the rest `Qs`. -/
abbrev btfSnapDirF.law (L : GooseLocalGS etcdDistGF) (S : BtFData etcdDistGF (hG := ⟨G, atCtx L⟩))
    (RD : IProp etcdDistGF) (Qs : Fs.Ino → WalH etcdDistGF → IProp etcdDistGF) : Prop :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  ∀ (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (dc : DataN) (cl : DataCl etcdDistGF) (g : DataG)
    (γt : GName) (d' : DataAbs) (i0 : Fs.Ino) (h : WalH etcdDistGF), dc.dd = cfg.DataDir' →
    dataHalfK cfg.DataDir' ∗ S.Qk cfg dc cl g γt d' i0 ∗ S.Fr cfg dc cl g γt ⊢ |={⊤}=>
      snap.snapDirOwn (snap.snapDBPath (config.snapDirOf cfg.DataDir')) ∗
      snapFreeAll (snap.snapDBPath (config.snapDirOf cfg.DataDir')) ∗ RD ∗ Qs i0 h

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
statement (`hNS`). The data side `S` enters through its member fact `Pm = memberInvX` (`hPm`, the instance's pin) and its
snapshot directory's law (`hSD`); `walA` holds at the member's area (`hwalA`, `compWalAOf`'s membership). -/
theorem specCaseComp_lentFresh (L : GooseLocalGS etcdDistGF)
    (hNS : NewServer.specLent (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩))
    (S : BtFData etcdDistGF (hG := ⟨G, atCtx L⟩)) (T : BtFWal etcdDistGF (hG := ⟨G, atCtx L⟩))
    (hPm : ∀ X Cc dc g γnm γhw γds, BtFData.Pm (hG := ⟨G, atCtx L⟩) S X Cc dc g γnm γhw γds =
      memberInvX (hG := ⟨G, atCtx L⟩) X Cc dc g γnm γhw γds)
    (RD : IProp etcdDistGF) (Qs : Fs.Ino → WalH etcdDistGF → IProp etcdDistGF)
    (hSD : btfSnapDirF.law L S RD Qs)
    (C : MemberCl) (id0 : w64) (dd0 : GoString) (walA : GooseLocalGS etcdDistGF → WalA etcdDistGF → Prop)
    (hwalA : ∀ a : WalA etcdDistGF, (a.r, a.jr) ∈ a.R → a.dir = srvWalDirOf dd0 → walA L a)
    (N : CompN) (cl : DataCl etcdDistGF) (n : CompRN etcdDistGF) (rows : ImgRowsK etcdDistGF)
    (Bt : IProp etcdDistGF → go_etcd_io.etcd.server.v3.config.ServerConfig → BootURLs → SrvRaft → w64 → Nat →
      (w64 → List GoString) → DirImage → IProp etcdDistGF)
    (cs : List (List w8)) :
    NewServer.specCaseComp (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩)
      (compK (hG := ⟨G, atCtx L⟩) C N cl n (s0SrvK C id0 walA L) rows Bt (bootFirstS (hG := ⟨G, atCtx L⟩) S T)
        (s0SW C id0 walA L) (s0SW' C id0 walA L) (some (s0LentK RD Qs id0 dd0))) (.fresh cs) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro cfg U γ id ρ E₀ Nb γn dir m γl γa R _hmode
  letI : MemStorReg etcdDistGF := ⟨γ.reg⟩
  iintro %Φ ⟨Henv, Hcfg, Hboot, Htok, Hdir, #Hsrl, Hids, Hkv, Hlease, Hauth, Hnet, HR⟩ HΦ
  isimp only [compK, s0LentK] at Hboot Hdir
  icases Hboot with ⟨%hties, ⟨%H, #Hbn⟩, #Hbf⟩
  icases Hdir with ⟨Hleft, Hns, ⟨%x', Hvac, #Hmk'⟩, Hrauth, ⟨%w, Hw⟩, Hdat, Hsw, Hctx, %htie⟩
  obtain ⟨hid, hdd, hcl, hsl, hNdd, hadir, harR, hjd, hext, hbn, hpn⟩ := htie _ rfl
  simp only at hid hdd
  subst hid hdd
  iunfold compKCtx at Hctx
  icases Hctx with ⟨%γt, %γtw, %γtm, #Hds, #Hws, #Hai, #Hmi, #Hsk⟩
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
  -- the member fact at the store's payload (`memberInvX`, the data side's `Pm`), and `Create`'s accessor
  ihave #Hpmx : memberInvX (compWalLife N.γwf n.γbn n.γpn n.g.γwt) cl.C N.c n.g n.γnm n.γhw n.γds $$ []
  · iunfold memberInvX
    iexists C, id, N.γwf, γtm, n.γrl
    isplitr
    · ipureintro; rw [hbn, hpn]
    iexact Hmi
  ihave #Hcu := dataCreateUpdX _ _ _ _ _ _ _ $$ Hpmx
  -- the generation runs: code's writer at the fresh phase, its creation token and arm mark
  iapply (wp_notCrashed_acc (G := HeapGS.goose_globalGS) (L := HeapGS.goose_localGS) _ _ rfl)
  iintro Hnc
  imod s0SW_fresh C id walA L N n γtw w none ⊤ CoPset.subseteq_top lent_storeSlot $$ Hsk Hws Hnc Hw Hsw
    with ⟨Hnc, Hw, %x, Hph, Hcr, #Hmk⟩
  ihave %hx := s0ArmMark_agree n.γs x x' $$ [Hmk Hmk']
  · iframe Hmk Hmk'
  subst hx
  ihave Hsa := s0_btfSlotAcc C id walA L N n $$ Hsk Hcr
  imodintro
  isplitl [Hnc]
  · iexact Hnc
  trace_state
  sorry

end lent

end Robust
end etcd_dist
end EtcdGrove
end Perennial
