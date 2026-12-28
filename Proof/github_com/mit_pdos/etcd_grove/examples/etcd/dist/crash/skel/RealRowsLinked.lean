/- X04. Assembly at the integrated image facade. Each residual law is supplied
at this member only. The diagnostic in notes/x04 is outside the library. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.ThmAImageLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalExtra
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalKeepROps
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FacadeAlloc
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FacadeLaws
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornOpen
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornFreshUI
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornCrashR
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornHandover
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.ImgRCode
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.MapsLaws
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.WalPinF
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.NewServerImageLaw4
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalUCreateLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.StartImageRow
public import Proof.go_etcd_io.etcd.server.v3.etcdserver.StartLentLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestTransfer
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalPreRec
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalCrashW33R
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataFloorReg
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.CorruptLaws

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 2400000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur WalAbs DiskImage)
open Perennial.EtcdGrove.Skel.Model (MOk WOk recover)
variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk
section member
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04
/-- I-M, I-W, I-B. Only inputs without a concrete choice on the integration head.
The same seams index both the restart walk and its built result. -/
structure Inputs where
  codeWF : GooseLocalGS etcdDistGF → GName → GName → Loc → IProp etcdDistGF
  codeDF : GooseLocalGS etcdDistGF → GName → GName → Loc → IProp etcdDistGF
  lb : GooseLocalGS etcdDistGF → GName → Nat → IProp etcdDistGF
  seams : RestartSeams etcdDistGF

variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)

/-- I-S. The network image at this member's cluster and the local context of this generation. -/
def image (L : GooseLocalGS etcdDistGF) : w64 → backend.Data → IProp etcdDistGF :=
  srvImageM (hG := ⟨G, atCtx L⟩) (memberClD c d bl).γ

theorem image_gen (L L' : GooseLocalGS etcdDistGF) :
    ⊢ (□ (∀ j D, image c d bl L j D -∗ image c d bl L' j D) : IProp etcdDistGF) := by
  unfold image atCtx
  iintro !> %j %D H
  iapply srvImageM_gen G L L' (memberClD c d bl).γ j D $$ H

/-- I-S. Compare exactly what the integrated skelP projection records. -/
def sameImage (D D' : backend.Data) : Prop := dataOf D = dataOf D'

/-- I-W, I-S. The member's cross-generation certificate form (`QF`; ledger "the member's RestW keeps a saved WAL's
cross-generation record"): `memberQF` at the member's registry and snapshot directory. -/
def qfM (L : GooseLocalGS etcdDistGF) : GName → w64 → IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  memberQF (memberDataNU c d bl i).γr (memberDataNU c d bl i).γsd

/-- The member's `QF` reads only global ghost state: it is the same at every generation. -/
theorem qfM_gen (L L' : GooseLocalGS etcdDistGF) : qfM c d bl i L = qfM c d bl i L' := rfl

/-- I-W. Keep the closed-handle resources and the pending right for the later
Raft handoff. Both are indexed by the store allocated in this generation. -/
def codeW (L : GooseLocalGS etcdDistGF) (γw γf : GName) : IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop((∃ n : Nat, WalKeepR.walCodeRC (memberWalLoc (memberNameD d i)) γw
    (memberClD c d bl).γ.cl (memberIdD d i) (bkImage.srvSnapSd (memberDataNU c d bl i).γsd γf)
    ((memberClD c d bl).γ.snapLoc (memberIdD d i)) (qfM c d bl i L) n) ∗
    WalKeepR.allocPendR γw (1 : Qp).half ∗
    ∃ (Hs : WalHist) (S : RaftState) (γb : GName) (xc : CrashNames),
      WalKeepR.histSR γw Hs S ∗ ⌜Perennial.EtcdGrove.Robust.walNz Hs ≠ []⌝ ∗
      wal.crashImageR c.γ.cl S ((walRead Hs).getD walFresh) ∗ WalKeepR.storeBindR γw γb xc ∗
      -- (I-W; ledger "The restart mode's commit receipt is the generation's WAL bound") the open's shot pin, so the
      -- node's WAL commit converts to the generation's bound `walLbF γf`
      walPinF γf (γw, γb) ∗
      (rnCommitLb γb ((walRead Hs).getD walFresh).commit ∗ ⌜walRead Hs = some ((walRead Hs).getD walFresh)⌝) ∗
      (□ ∀ j, walLbF (P := skelP) walOf γf j -∗ rnCommitLb γb j) ∗ memberRowsD c d bl i ∗
      (∃ g : GName, WalKeepR.sdAtR γw g γf) ∗
      -- (I-W; WAL lead 84) the restart's floor-raise witness, by the boot arm (`floorNz_restart`): the seam's `Hn`
      floorNz γf ∗
      -- (WAL lead 81) the store's names of the member's torn flag (the restart's `nr` premise of `walKeepR_open`)
      (∃ γm : GName, WalKeepR.tornNmR γw (c.tornF (memberIdD d i)) γm) ∗
      -- (WAL lead 85) the generation's boot pin at `γf` (`walOpen`'s `WB`), the non-return witness's (`codeW_tornNR`)
      ∃ w0 : WalAbs, walBootPin γf w0)

/-- (I-S, I-W; WAL lead 81 + agy-1 W* switch) **The member's non-return witness**: its torn flag's lower bound
(`monoNatLbOwn (c.tornF (memberIdD d i)) 1`). Generation- and WAL-independent; persistent and timeless. -/
def memberNr (_L : GooseLocalGS etcdDistGF) (_w : WalAbs) : IProp etcdDistGF :=
  monoNatLbOwn (c.tornF (memberIdD d i)) 1

instance memberNr_persistent (L : GooseLocalGS etcdDistGF) (w : WalAbs) :
    Persistent (memberNr c d i L w) := by
  unfold memberNr; infer_instance

instance memberNr_timeless (L : GooseLocalGS etcdDistGF) (w : WalAbs) :
    Timeless (memberNr c d i L w) := by
  unfold memberNr; infer_instance

/-- (I-S, I-W) **Shared born-store bound `W* := walLbN (memberNr c d i L) L`** (`walLbF walOf γf j ∨ nrBOf memberNr L γf`):
used uniformly by fresh (`FDB`), restart (`dataOpen`, `CodeDBc`), and the unified server seam (`X04.seams` / `seamDM`),
while `R.WLb` stays `walLbF` for `walKeep_crash.spec` and `walR.toC.law`. -/
abbrev seamLbStar (L : GooseLocalGS etcdDistGF) (γf : GName) (j : Nat) : IProp etcdDistGF :=
  walLbN (G := G) (memberNr c d i L) L γf j

instance seamLbStar_persistent (L : GooseLocalGS etcdDistGF) (γf : GName) (j : Nat) :
    Persistent (seamLbStar c d i L γf j) := by
  unfold seamLbStar; infer_instance

instance seamLbStar_timeless (L : GooseLocalGS etcdDistGF) (γf : GName) (j : Nat) :
    Timeless (seamLbStar c d i L γf j) := by
  unfold seamLbStar; infer_instance

/-- (I-S, I-W) **`CodeDBc` bound parameterized by `a.lb`**: `a.lb L γf j ∨ nrBOf (memberNr c d i L) L γf`.
Agrees definitionally with `seamLbStar` whenever `a.lb = seamLb` (`walLbF`). -/
def codeLbStar (a : Inputs) (L : GooseLocalGS etcdDistGF) (γf : GName) (j : Nat) : IProp etcdDistGF :=
  iprop(a.lb L γf j ∨ nrBOf (memberNr c d i L) L γf)

/-- I-W, I-B, I-R. The two stores share the floor and the WAL pin. -/
def extra (a : Inputs) : MemberExtra etcdDistGF :=
  realExtra c d bl i (codeW c d bl i)
    (fun L γd γf => CodeDBc (memberDataNU c d bl i) (image c d bl) sameImage L γd γf (codeLbStar c d i a L γf))
    a.codeWF a.codeDF (builtRE a.seams) a.lb (fun _ => walBootPin)

/-- I-B, I-F, I-S. The member's parts on the born data store (`DataBorn`: `RestDBwFN`, `FDB ... seamLbStar`, `PreDB`),
with the WAL and raft parts from `memberParts`. -/
def parts (a : Inputs) : ImgR.Parts etcdDistGF :=
  { memberParts c d bl i (image c d bl) ⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩ (W64 0) (extra c d bl i a) with
    -- (WAL lead 81; I-W, I-S) the unborn WAL's pre-handover part with the member's torn flag's authority, clear: the
    -- fresh store never mints it, and its crashes (`crashU`/`crashR`/`crashRS`, the fresh keep's `tokW`) give it back
    -- to the next generation's at-rest WAL (`walRestWM`)
    PreW := fun L γw => iprop(WalU.PreW L γw ∗ monoNatAuthOwn (c.tornF (memberIdD d i)) 1 0)
    RestD := fun L w dd => RestDBwFN (memberDataNU c d bl i) (image c d bl) sameImage (memberNr c d i L) w L dd
    FD := fun L => FDB (memberDataNU c d bl i) (image c d bl) sameImage ⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩ L
      (seamLbStar c d i L)
    PreD := PreDB }

/-- I-M, I-W. DataBorn and the WAL share the member identity. A saved cut
retains the member ID in its bytes and a commit covering the bootstrap prefix.
`NR` is the member's torn flag lower bound (`memberNr`). -/
def member (a : Inputs) : ImgR etcdDistGF :=
  { ImgR.ofParts (parts c d bl i a) c d bl i with
    NR := memberNr c d i
    RestW := fun L w => letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩
      iprop(WalKeepR.walRestWM (memberWalLoc (memberNameD d i)) (memberClD c d bl).γ.cl (qfM c d bl i L)
          (c.tornF (memberIdD d i)) w ∗
        ⌜WalKeepR.savedBootR c.γ.cl (memberIdD d i) w⌝) }

/-- (I-S, I-W; WAL lead 81 + agy-1 W* switch) **The member's non-return witness is its torn flag's lower bound**
(what the restart's open takes as its `nr` premise, `restart_wal_open`): `.rfl` now that `NR := memberNr`. -/
theorem member_nrLb (a : Inputs) (L : GooseLocalGS etcdDistGF) (w : WalAbs) :
    (member c d bl i a).NR L w ⊢ monoNatLbOwn (c.tornF (memberIdD d i)) 1 :=
  .rfl

/-- (I-S, I-W; WAL lead 85, ledger "The restart's torn result carries the flag's lower bound") **The restart's torn
result is the member's non-return witness at the code's boot pin**: the code handle names the member's flag
(`tornNmR` at `c.tornF id`) and keeps the generation's boot pin at `γf`; the scan's torn result (`tornLbR`, the
member's `seamWI.tornR`) carries the flag's lower bound at the store's names, which agree. What `X04.restart_backend_Wstar`'s
torn arm takes in place of a premise `tornRR ⊢ NRw`. -/
theorem codeW_tornNR (L : GooseLocalGS etcdDistGF) (γw γf : GName) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    codeW c d bl i L γw γf ⊢ codeW c d bl i L γw γf ∗
      □ (WalKeepR.tornLbR γw -∗ ∃ w0 : WalAbs, □ walBootPin γf w0 ∗ monoNatLbOwn (c.tornF (memberIdD d i)) 1) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  unfold codeW
  iintro ⟨Hw, Ha, %Hs, %S, %γb, %xc, #Hr, Hnz, #Hci, #Hb, #Hpn, #Hcm, #Hcv, #Hrows, #Hrec, #Hfz, #Hnm, #Hbp⟩
  isplitl
  · iframe Hw Ha
    iexists Hs, S, γb, xc
    iframe Hr Hnz Hci Hb Hpn Hcm Hcv Hrows Hrec Hfz Hnm Hbp
  icases Hnm with ⟨%γm, #Hnm⟩
  icases Hbp with ⟨%w0, #Hbp⟩
  iintro !> Ht
  iunfold WalKeepR.tornLbR at Ht
  icases Ht with ⟨-, %γT, %γm', #Hnm', #Hlb⟩
  ihave %h := WalKeepR.tornNmR_agree γw (c.tornF (memberIdD d i)) γT γm γm' $$ Hnm Hnm'
  obtain ⟨rfl, -⟩ := h
  iexists w0
  iframe Hbp Hlb

/-- (I-S; WAL lead 90) **The code's WAL handle carries the floor's witness** (lead 84's `floorNz γf` conjunct of
`codeW`): what the restart's recovery install raises the floor with (`bornRestartRec_open`). -/
theorem codeW_floorNz (L : GooseLocalGS etcdDistGF) (γw γf : GName) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    codeW c d bl i L γw γf ⊢ codeW c d bl i L γw γf ∗ □ floorNz γf := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  unfold codeW
  iintro ⟨Hw, Ha, %Hs, %S, %γb, %xc, #Hr, Hnz, #Hci, #Hb, #Hpn, #Hcm, #Hcv, #Hrows, #Hrec, #Hfz, #Hnm, #Hbp⟩
  isplitl
  · iframe Hw Ha
    iexists Hs, S, γb, xc
    iframe Hr Hnz Hci Hb Hpn Hcm Hcv Hrows Hrec Hfz Hnm Hbp
  iexact Hfz

/-- The early crashes' images have no `Save`. -/
theorem unsaved_of {w : WalAbs} (h : w = .none ∨ ∃ md, w = .made md [] 0) : ¬ WalKeepR.walSavedAbs w := by
  rcases h with rfl | ⟨md, rfl⟩ <;> intro h <;> exact h

/-- (I-S; WAL lead 64, ledger "the member's pending slot carries the floor's membership"; codex-1 #92 7679742562)
**The born store at its floor `γf` has `γf` in its member's registry.** A named premise until WAL lead 63
(`wal-floor`) keeps `floorInvB` in `dataStoreB`: proved by `bornStoreFloor_holds`. -/
def bornStoreFloor.law (M : DataNU) : Prop :=
  ∀ (img : GooseLocalGS etcdDistGF → w64 → backend.Data → IProp etcdDistGF) (eqD : backend.Data → backend.Data → Prop)
    (L : GooseLocalGS etcdDistGF) (g : DataGB) (γd γf : GName) (WLb : Nat → IProp etcdDistGF),
    dataStoreB (G := G) M img eqD L g γd γf WLb ⊢
      (letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩; floorMem M.γr γf)

/-- (WAL lead 64) **`bornStoreFloor.law` holds**: the born store's registry slot (`dataStoreB`'s `floorInvB`, WAL lead
63) registers its floor. -/
theorem bornStoreFloor_holds (M : DataNU) : bornStoreFloor.law M := by
  intro img eqD L g γd γf WLb
  iintro Hs
  iunfold dataStoreB at Hs
  icases Hs with ⟨-, -, -, Hfl⟩
  iunfold floorInvB at Hfl
  icases Hfl with ⟨%S, -, %hS, #Htab⟩
  icases Htab $$ %γf %hS with ⟨Hm, -⟩
  iExactEq Hm; rfl

/-- (I-S; WAL lead 72) **The born store's code handle holds its floor registry** (`dataStoreB`'s `floorInvB` slot, at
the handle's names), which the restart walk's `sdAt` carries to the scan. -/
theorem codeDBc_floorInv (M : DataNU) (img : GooseLocalGS etcdDistGF → w64 → backend.Data → IProp etcdDistGF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS etcdDistGF) (γd γf : GName)
    (WLb : Nat → IProp etcdDistGF) :
    CodeDBc (G := G) M img eqD L γd γf WLb ⊢ CodeDBc (G := G) M img eqD L γd γf WLb ∗
      (letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩; floorInvB M.γr M.γsd γd γf) := by
  iintro H
  iunfold CodeDBc at H
  icases H with ⟨%g, #Hs, #Hb, Hpermit, Hv, Hpv⟩
  ihave #Hs' := Hs
  iunfold dataStoreB at Hs'
  icases Hs' with ⟨-, -, -, #Hfl⟩
  isplitl [Hpermit Hv Hpv]
  · iunfold CodeDBc
    iexists g
    iframe Hs Hb Hpermit Hv Hpv
  iExactEq Hfl; rfl

variable (a : Inputs)
theorem initialDirectory :
    facade_restFirst.law (ImgR.bootOnly (ImgR.ofParts (parts c d bl i a) c d bl i))
      c d bl i (RD0U (memberDataNU c d bl i)) := by
  intro L
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro H0 Ht ⟨%γsd, %he, Ha⟩ Hfr
  have hs : (memberDataNU c d bl i).γsd = γsd := by
    simp only [memberDataNU, he, Option.getD_some]
  subst γsd
  have hh : ⊢ RD0U (memberDataNU c d bl i) L -∗
      idPfxTok (memberClD c d bl).gen (idPfxOf (W16 (uint.Z (memberIdD d i)))) -∗
      ghostMapAuth (memberDataNU c d bl i).γsd 1 (∅ : GMap w64 Unit) -∗
      ghostMapAuth (memberDataNU c d bl i).γr 1 (∅ : GMap GName Unit) ={⊤}=∗
      RestDBwF (memberDataNU c d bl i) (image c d bl) sameImage .none (atCtx L) DA.fresh :=
    restFirstB (G := G) (memberDataNU c d bl i) (image c d bl) sameImage L
  imod hh $$ H0 Ht Ha [Hfr] with H
  · iExactEq Hfr; simp only [memberDataNU]
  imodintro
  simp only [ImgR.bootOnly, ImgR.ofParts, parts]
  iapply RestDBwF_to_N
  iExactEq H
  rfl

/-- I-W, I-B. Store joins still missing on robust-int. These are the actual field types. -/
structure StoreLaws (R : ImgR etcdDistGF) : Prop where
  /-- W28/D27. -/
  restTransfer : ∀ (L0 L L' : GooseLocalGS etcdDistGF) (Q : Fs.OsState → Fs.OsState → Prop) (V' : Fs.Hist) w d,
    L0 = atCtx L → L'.goose_go_local_context = lctx → (∀ st st', Q st st' → WalFs.W1 walCodec st st') →
    letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, L⟩;
    ⊢ R.RestW L0 w -∗ R.RestD L0 w d -∗ crashed (hC := L.goose_crashGS) -∗ Fs.crashRest Q (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := L')) -∗ Fs.osInv (L := L') ={⊤}=∗
      R.RestW L' w ∗ R.RestD L' w d
  /-- D28. -/
  restTransferD : ∀ (L0 L L' : GooseLocalGS etcdDistGF) (Q : Fs.OsState → Fs.OsState → Prop) (V' : Fs.Hist) w d,
    L0 = atCtx L → L'.goose_go_local_context = lctx → (∀ st st', Q st st' → WalFs.W1 walCodec st st') →
    letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, L⟩;
    ⊢ R.RestD L0 w d -∗ R.CrD L L' Q V' -∗ crashed (hC := L.goose_crashGS) -∗
      idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := L')) ={⊤}=∗ R.RestD L' w d
  /-- D29. -/
  dataOpen : ∀ (L : GooseLocalGS etcdDistGF) (E : CoPset) (γd : GName) (w : WalAbs) (d : DA) (C : List R.K.P.Ent)
      (A : List Nat),
    ¬ Perennial.EtcdGrove.Skel.Model.allBlank R.K.P (Perennial.EtcdGrove.Skel.Model.hist (R.K.αw w)) → MOk C (R.K.αd d) A →
    letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, L⟩;
    ⊢ (⌜Perennial.EtcdGrove.Skel.Model.WDOk (R.K.αw w) (R.K.αd d)⌝ ∨ R.NR L w) -∗ R.RestW L w -∗ R.RestD L w d -∗ R.K.Clb C -∗ dataAbsU (GF := etcdDistGF) γd (1 : Qp).half d ={E}=∗
      R.RestW L w ∗ ∃ γf : GName, (□ ∀ j, ⌜j ∈ A⌝ → R.SD L γd γf j) ∗ □ R.WB L γf w ∗ R.PinT L γf ∗
      ∃ DS tokD, ⌜Persistent DS ∧ ImgR.dataCrash R L γd (R.SD L γd γf) (R.WLb L γf) (R.HN L γf) DS tokD⌝ ∗ DS ∗ tokD ∗ R.CodeD L γd γf
  /-- W33. -/
  walOpen : ∀ (L : GooseLocalGS etcdDistGF) (E : CoPset) (γd γf : GName) (w : WalAbs) (d : DA) (C : List R.K.P.Ent)
      (A : List Nat) (x : DiskImage) (m : Skel.Model.MemberDur R.K.P),
    ¬ Perennial.EtcdGrove.Skel.Model.allBlank R.K.P (Perennial.EtcdGrove.Skel.Model.hist (R.K.αw w)) → WOk C (R.K.αw w) A →
    recover R.K.P (R.K.αw w) (R.K.αd d) = some m → R.RecRel (.image x) m →
    letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, L⟩;
    ⊢ R.RestW L w -∗ R.K.Clb C -∗ (□ ∀ j, ⌜j ∈ A⌝ → R.SD L γd γf j) -∗ R.WB L γf w -∗ R.PinT L γf -∗ R.ProtoP L (.image x) ={E}=∗
      ∃ γw γr WK tokW, ⌜Persistent WK ∧ ImgR.walCrash R L (R.SD L γd γf) (R.WLb L γf) (R.HN L γf) WK tokW⌝ ∗
        R.WH L γw ∗ R.RH L γw γr ∗ WK ∗ tokW ∗ R.CodeW L γw γf ∗ R.CodeR L γw (.image x)
  /-- W41/D39/D40. -/
  alloc : ∀ (L : GooseLocalGS etcdDistGF) (w : WalAbs) (dd : DA) (E : CoPset), (↑Fs.osShN : CoPset) ⊆ E →
    -- (integrator round 4) FreshSpecs.alloc's armU premise (ledger 5a7ca5fb6d3) and Clb premise (#92 7664315563)
    ∀ (C : List R.K.P.Ent), R.K.armU C w dd →
    letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩;
    (⊢ R.K.Clb C -∗ R.RestW L w -∗ R.RestD L w dd ={E}=∗
      ∃ γw γd : GName, walAbsU γw (1 : Qp).half w ∗ (R.FW L).walProbeU γw ∗ (R.FW L).walInvU γw ∗
        dataAbsU γd (1 : Qp).half dd ∗ (R.FD L).isDataStoreU γd ∗ (R.FD L).dataInvU γd ∗
        R.PreW L γw ∗ R.PreD L γd ∗ R.U L γw ∗ (R.FD L).preFinU γd)

/-- I-R. The image protocol, crash projections and both identities are already available. -/
theorem specs (h : StoreLaws (member c d bl i a)) : (member c d bl i a).Specs where
  nrPers := fun L w => memberNr_persistent c d i L w
  nrBlank := by
    intro L w
    letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩
    dsimp only [member, ImgR.ofParts, parts, memberParts, memberNr, skelK]
    iintro ⟨⟨Hw, Hsv⟩, Hlb⟩
    icases WalKeepR.walRestWM_nr (hG := ⟨G, L⟩) (memberWalLoc (memberNameD d i)) (memberClD c d bl).γ.cl
        (qfM c d bl i L) (c.tornF (memberIdD d i)) w $$ [$Hw $Hlb] with ⟨Hw, %hs⟩
    iframe Hw Hsv
    ipureintro
    exact WalKeepR.notBlank_of_walSavedAbs hs
  nrCrash := by
    intro L L' w w' _ _
    show ⊢ memberNr c d i L w -∗ crashed (hC := L.goose_crashGS) ={⊤}=∗ memberNr c d i L' w'
    dsimp only [memberNr]
    iintro H -; imodintro; iexact H
  restTransfer := h.restTransfer
  restTransferD := h.restTransferD
  dataOpen := h.dataOpen
  walOpen := h.walOpen
  crashW := by
    intro L L' Q V'
    simp only [member, ImgR.ofParts, parts, memberParts]
    iintro Hw Ho
    iframe Hw Ho
  crashI := by
    intro L L'
    simp only [member, ImgR.ofParts, parts, memberParts, extra, realExtra]
    iintro H
    iexact H
  protoCrash := realE_protoCrashS c d bl i (image c d bl) ⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩ (W64 0)
    (codeW c d bl i) (extra c d bl i a).CodeD a.codeWF a.codeDF (builtRE a.seams) a.lb (fun _ => walBootPin)
  protoRest := realE_protoRestS c d bl i (image c d bl) ⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩ (W64 0)
    (codeW c d bl i) (extra c d bl i a).CodeD a.codeWF a.codeDF (builtRE a.seams) a.lb (fun _ => walBootPin)

variable [π : NetProtoGS]
/-- I-F, I-W. A fresh start and its early crashes leave no saved cut, so
the saved WAL condition holds immediately at every resulting directory. -/
theorem freshCfg (Hd : d.WellFormed) (hb : receiptBound etcdDistGF ≤ etcdSteps)
    (h : StoreLaws (member c d bl i a))
    -- (WAL lead 63) the U/R crash cores' retired floor at the crashed WAL's evidence (`crashCoreUF.law`, `crashCoreRF.law`)
    (hcU : crashCoreUF.law (GF := etcdDistGF)) (hcR : crashCoreRF.law (GF := etcdDistGF)) (lm : lease.Mode := .none) :
    FreshSpecs (member c d bl i a) c d bl i lm where
  rowsP := facade_rowsP (parts c d bl i a) c d bl i
  relFresh := fun _ => Iff.rfl
  nrBlank := by
    intro L w
    letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩
    dsimp only [member, ImgR.ofParts, parts, memberParts, memberNr, skelK]
    iintro ⟨⟨Hw, Hsv⟩, Hlb⟩
    icases WalKeepR.walRestWM_nr (hG := ⟨G, L⟩) (memberWalLoc (memberNameD d i)) (memberClD c d bl).γ.cl
        (qfM c d bl i L) (c.tornF (memberIdD d i)) w $$ [$Hw $Hlb] with ⟨Hw, %hs⟩
    iframe Hw Hsv
    ipureintro
    exact WalKeepR.notBlank_of_walSavedAbs hs
  clEq := rfl
  idEq := rfl
  whEq := fun _ _ => rfl
  first := by
    intro Addr L m σ hL hm hs
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    have hf := facade_firstT (parts c d bl i a) c d bl i Hd (RD0U (memberDataNU c d bl i))
      (facade_files_split d i Hd hb (memberDataNU c d bl i) rfl (memberWalLoc (memberNameD d i)) ⟨rfl, rfl⟩)
      (initialDirectory c d bl i a) lm Addr L m σ hL hm hs
    simp only [ImgR.bootOnly, ImgR.ofParts, member] at hf ⊢
    iintro Hs Hf
    imod hf $$ Hs Hf with ⟨H1, Hn, H2, ⟨-, Hw⟩, Hd, H3, H4, Hfa⟩
    imodintro
    iframe H1 Hn H2 Hd H3 H4
    isplitl [Hw Hfa]
    · iapply WalKeepR.walRestWM_of_unsaved _ _ _ _ WalAbs.none (fun h => h) $$ [Hw Hfa]
      isplitl [Hw]
      · iExactEq Hw; rfl
      iexact Hfa
    ipureintro; intro _ he; contradiction
  ifFirst := skelK_ifFirst (memberClD c d bl).γ.cl
  protoOut := facade_protoOut (parts c d bl i a) c d bl i
  protoIn := facade_protoIn (parts c d bl i a) c d bl i
  alloc := h.alloc
  preT := by
    intro L γw γd
    simp only [member, ImgR.ofParts, parts, memberParts, WalU.PreW]
    exact ⟨inferInstance, inferInstance⟩
  preRT := by
    intro L γs
    simp only [member, ImgR.ofParts, parts, memberParts]
    infer_instance
  ifCrashU := skelK_IF_crashU (memberClD c d bl).γ.cl
  ifCrashR := skelK_IF_crashR (memberClD c d bl).γ.cl
  runAlloc := facade_runAlloc (parts c d bl i a) c d bl i
  crashU := by
    intro L L' V' γw γd q w dd hL hL' C hU
    obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
    obtain ⟨fl', lc', nh', gs', th', cr'⟩ := L'
    simp only at hL hL'
    subst lc lc'
    let L0 : GooseLocalGS etcdDistGF := ⟨fl, lctx, nh, gs, th, cr⟩
    let L0' : GooseLocalGS etcdDistGF := ⟨fl', lctx, nh', gs', th', cr'⟩
    letI : GooseLocalGS etcdDistGF := L0
    letI : HeapGS .hasLC etcdDistGF := ⟨G, L0⟩
    have hren : dd.ren = none := by
      have hU' := (skelK_armU_iff (memberClD c d bl).γ.cl C w dd).1 hU
      exact hU'.2.2.2.1
    simp only [member, ImgR.ofParts, parts, memberParts, WalU.FW, WalU.PreW, FDB, skelK]
    iintro HC Hwi Hdi ⟨Hpw, Hfa⟩ Hpd HU Hpf Hw Hda - #Hcr Hrest Hic #Hos
    iunfold dataInvB at Hdi
    icases Hdi with ⟨%γf, %g, %w0, #Hbd, %hgw, #HDS, #Hbp⟩
    iunfold PreDB at Hpd
    icases Hpd with ⟨%γf0, %g0, #Hbd0, %hgn0, Htok, ⟨Hpend, -⟩, -⟩
    iunfold preFinB_U at Hpf
    icases Hpf with ⟨%γf1, %g1, #Hbd1, %hgn1, Hpf⟩
    ihave %heqf0 := bornPinD_agree γd γf γf0 $$ Hbd Hbd0
    subst heqf0
    obtain rfl : g = g0 := gnAtB_agree hgw.1 hgn0
    ihave %heqf1 := bornPinD_agree γd γf γf1 $$ Hbd Hbd1
    subst heqf1
    obtain rfl : g = g1 := gnAtB_agree hgw.1 hgn1
    ihave #Himg := image_gen c d bl L0 L0'
    ihave #Hdet : □ (∀ (k : w64) (D1 D2 : backend.Data),
        image c d bl L0' k D1 -∗ image c d bl L0' k D2 -∗ ⌜sameImage D1 D2⌝) $$ []
    · unfold image sameImage
      iapply srvImageM_hDet (hG := ⟨G, atCtx L0'⟩) (memberClD c d bl).γ
    imod walDataB_crashU (memberWalLoc (memberNameD d i)) (memberDataNU c d bl i)
        (image c d bl) sameImage rfl L0 L0' V' γw γd γf g q w w0 dd C hcU hgw.2.2 hU
        (memberNr c d i L0) (monoNatAuthOwn (c.tornF (memberIdD d i)) 1 0)
        (fun _ => by
          iintro ⟨Hfa, Hlb⟩
          iunfold memberNr at Hlb
          ihave %hv := monoNatLbOwn_valid (c.tornF (memberIdD d i)) 1 0 1 $$ Hfa Hlb
          ipureintro; omega)
        $$ Himg Hdet [HC] Hwi HDS Hfa Hpw HU Htok Hpend Hbp Hpf Hw Hda Hcr Hrest Hic Hos
        with ⟨Hfa, %w', %d', %C', HC', %hp, Hwr, Hdr⟩
    · iExactEq HC; simp only [memberDataNU]
    imodintro
    iexists w', d', C'
    ihave Hsave : ⌜WalKeepR.savedBootR c.γ.cl (memberIdD d i) w'⌝ $$ []
    · ipureintro
      rcases hp.2.2 with rfl | ⟨md, rfl⟩ <;> intro _ he <;> contradiction
    isplitl [HC']
    · iExactEq HC'; simp only [memberDataNU]
    ihave Hwr := WalKeepR.walRestWM_of_unsaved (hG := ⟨G, L0'⟩) (memberWalLoc (memberNameD d i))
      (memberClD c d bl).γ.cl (qfM c d bl i L0') (c.tornF (memberIdD d i)) w' (unsaved_of hp.2.2) $$ [Hwr Hfa]
    · iframe Hwr Hfa
    ihave Hdr := RestDBwF_to_N (memberDataNU c d bl i) (image c d bl) sameImage (memberNr c d i L0') w' L0' d' $$ Hdr
    iframe Hwr Hdr Hsave
    ipureintro
    exact hp.2.1
  crashR := by
    intro L L' V' γw γd q dd C A hL hL' hM
    obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
    obtain ⟨fl', lc', nh', gs', th', cr'⟩ := L'
    simp only at hL hL'
    subst lc lc'
    let L0 : GooseLocalGS etcdDistGF := ⟨fl, lctx, nh, gs, th, cr⟩
    let L0' : GooseLocalGS etcdDistGF := ⟨fl', lctx, nh', gs', th', cr'⟩
    letI : GooseLocalGS etcdDistGF := L0
    letI : HeapGS .hasLC etcdDistGF := ⟨G, L0⟩
    simp only [member, ImgR.ofParts, parts, memberParts, WalU.FW, WalU.PreW, FDB, skelK]
    iintro HC Hwi Hdi ⟨Hpw, Hfa⟩ Hpd Hwh HU Hda - #Hcr Hrest Hic #Hos
    iunfold dataInvB at Hdi
    icases Hdi with ⟨%γf, %g, %w0, #Hbd, %hgw, #HDS, #Hbp⟩
    iunfold PreDB at Hpd
    icases Hpd with ⟨%γf0, %g0, #Hbd0, %hgn0, Htok, ⟨Hpend, -⟩, -⟩
    ihave %heqf0 := bornPinD_agree γd γf γf0 $$ Hbd Hbd0
    subst heqf0
    obtain rfl : g = g0 := gnAtB_agree hgw.1 hgn0
    ihave #Himg := image_gen c d bl L0 L0'
    ihave #Hdet : □ (∀ (k : w64) (D1 D2 : backend.Data),
        image c d bl L0' k D1 -∗ image c d bl L0' k D2 -∗ ⌜sameImage D1 D2⌝) $$ []
    · unfold image sameImage
      iapply srvImageM_hDet (hG := ⟨G, atCtx L0'⟩) (memberClD c d bl).γ
    imod walDataB_crashR (memberWalLoc (memberNameD d i)) (memberDataNU c d bl i)
        (image c d bl) sameImage rfl L0 L0' V' γw γd γf g q w0 dd C A hcR hgw.2.2 hM
        (memberNr c d i L0) (monoNatAuthOwn (c.tornF (memberIdD d i)) 1 0)
        (fun _ => by
          iintro ⟨Hfa, Hlb⟩
          iunfold memberNr at Hlb
          ihave %hv := monoNatLbOwn_valid (c.tornF (memberIdD d i)) 1 0 1 $$ Hfa Hlb
          ipureintro; omega)
        $$ Himg Hdet [HC] Hwi HDS Hfa Hpw HU Hwh Htok Hpend Hbp Hda Hcr Hrest Hic Hos
        with ⟨Hfa, %md, %d', %C', HC', %hp, Hwr, Hdr⟩
    · iExactEq HC; simp only [memberDataNU]
    imodintro
    iexists md, d', C'
    ihave Hsave : ⌜WalKeepR.savedBootR c.γ.cl (memberIdD d i) (.made md [] 0)⌝ $$ []
    · ipureintro; intro _ he; contradiction
    ihave Hwr := WalKeepR.walRestWM_of_unsaved (hG := ⟨G, L0'⟩) (memberWalLoc (memberNameD d i))
      (memberClD c d bl).γ.cl (qfM c d bl i L0') (c.tornF (memberIdD d i)) (.made md [] 0)
      (unsaved_of (.inr ⟨md, rfl⟩)) $$ [Hwr Hfa]
    · iframe Hwr Hfa
    ihave Hdr := RestDBwF_to_N (memberDataNU c d bl i) (image c d bl) sameImage (memberNr c d i L0') (.made md [] 0) L0' d' $$ Hdr
    iframe Hwr Hdr Hsave
    isplitl [HC']
    · iExactEq HC'; simp only [memberDataNU]
    ipureintro
    exact hp.2
  crashRS := by
    intro L L' V' γw γd γs q dd C A hL hL' hM
    obtain ⟨fl, lc, nh, gs, th, cr⟩ := L
    obtain ⟨fl', lc', nh', gs', th', cr'⟩ := L'
    simp only at hL hL'
    subst lc lc'
    let L0 : GooseLocalGS etcdDistGF := ⟨fl, lctx, nh, gs, th, cr⟩
    let L0' : GooseLocalGS etcdDistGF := ⟨fl', lctx, nh', gs', th', cr'⟩
    letI : GooseLocalGS etcdDistGF := L0
    letI : HeapGS .hasLC etcdDistGF := ⟨G, L0⟩
    simp only [member, ImgR.ofParts, parts, memberParts, WalU.FW, WalU.PreW, FDB, skelK, memberRH]
    iintro HC Hwi Hdi ⟨Hpw, Hfa⟩ Hpd Hwh Hda HRH - Hts #Hcl Hlc #Hcr Hrest Hic #Hos
    iunfold dataInvB at Hdi
    icases Hdi with ⟨%γf, %g, %w0, #Hbd, %hgw, #HDS, #Hbp⟩
    iunfold PreDB at Hpd
    icases Hpd with ⟨%γf0, %g0, #Hbd0, %hgn0, Htok, ⟨Hpend, -⟩, -⟩
    ihave %heqf0 := bornPinD_agree γd γf γf0 $$ Hbd Hbd0
    subst heqf0
    obtain rfl : g = g0 := gnAtB_agree hgw.1 hgn0
    ihave #Himg := image_gen c d bl L0 L0'
    ihave #Hdet : □ (∀ (k : w64) (D1 D2 : backend.Data),
        image c d bl L0' k D1 -∗ image c d bl L0' k D2 -∗ ⌜sameImage D1 D2⌝) $$ []
    · unfold image sameImage
      iapply srvImageM_hDet (hG := ⟨G, atCtx L0'⟩) (memberClD c d bl).γ
    ihave Hlc : £ (2 + 2) $$ Hlc
    icases lc_split.1 $$ Hlc with ⟨Hl2, -⟩
    imod facadeB_crashRS_stores (memberWalLoc (memberNameD d i)) (memberDataNU c d bl i)
        (image c d bl) sameImage rfl (memberIdD d i)
        (Bk := fun γw γf νk => WalU.freshRecU (GF := etcdDistGF) γw (memberDataNU c d bl i).γsd γf νk)
        (SdF := memberSdL (G := G) (memberDataNU c d bl i).γsd L0) L0 L0' V' γw γd γf γs g q w0 dd C A hcR hgw.2.2 hM
        (memberNr c d i L0) (monoNatAuthOwn (c.tornF (memberIdD d i)) 1 0)
        (fun _ => by
          iintro ⟨Hfa, Hlb⟩
          iunfold memberNr at Hlb
          ihave %hv := monoNatLbOwn_valid (c.tornF (memberIdD d i)) 1 0 1 $$ Hfa Hlb
          ipureintro; omega)
        $$ Himg Hdet [HC] Hwi HDS Hfa Hpw Htok Hpend Hbp Hwh Hda [HRH] Hts [Hcl] Hl2 Hcr Hrest Hic Hos
        with ⟨Hfa, %md, %d', %C', HC', %hp, Hwr, Hdr, Hrs, Hvac⟩
    · iExactEq HC; simp only [memberDataNU]
    · icases HRH with (⟨%γ, %γB, %γK, %x, %hcl, -, #Hinv, Hntok, HK⟩ | Hts2)
      · ileft
        iexists γ, γB, γK, x
        iframe Hinv Hntok HK
        ipureintro; exact hcl
      · iright; iexact Hts2
    · iExactEq Hcl; simp only [memberDataNU]
    imodintro
    iexists md, d', C'
    ihave Hsave : ⌜WalKeepR.savedBootR c.γ.cl (memberIdD d i) (.made md [] 0)⌝ $$ []
    · ipureintro; intro _ he; contradiction
    ihave Hwr := WalKeepR.walRestWM_of_unsaved (hG := ⟨G, L0'⟩) (memberWalLoc (memberNameD d i))
      (memberClD c d bl).γ.cl (qfM c d bl i L0') (c.tornF (memberIdD d i)) (.made md [] 0)
      (unsaved_of (.inr ⟨md, rfl⟩)) $$ [Hwr Hfa]
    · iframe Hwr Hfa
    ihave Hdr := RestDBwF_to_N (memberDataNU c d bl i) (image c d bl) sameImage (memberNr c d i L0') (.made md [] 0) L0' d' $$ Hdr
    iframe Hwr Hdr Hsave
    isplitl [HC']
    · iExactEq HC'; simp only [memberDataNU]
    isplitr
    · ipureintro; exact hp.2
    isplitl [Hrs]
    · iExactEq Hrs; simp only [memberDataNU]
    · iExactEq Hvac; simp only [memberDataNU]

/-- Specialization retained for the original auth-off boot proofs. -/
theorem fresh (Hd : d.WellFormed) (_ha : d.cfg.auth = false) (hb : receiptBound etcdDistGF ≤ etcdSteps)
    (h : StoreLaws (member c d bl i a))
    (hcU : crashCoreUF.law (GF := etcdDistGF)) (hcR : crashCoreRF.law (GF := etcdDistGF)) :
    FreshSpecs (member c d bl i a) c d bl i :=
  freshCfg c d bl i a Hd hb h hcU hcR

include sem in
/-- I-F, I-W, I-B. W41/D39/D40 (hole #9): combined WAL + born data store allocation at the actual member. -/
theorem alloc (Hd : d.WellFormed) :
    let R := member c d bl i a
    ∀ (L : GooseLocalGS etcdDistGF) (w : WalAbs) (dd : DA) (E : CoPset), (↑Fs.osShN : CoPset) ⊆ E →
    ∀ (C : List R.K.P.Ent), R.K.armU C w dd →
    letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩;
    (⊢ R.K.Clb C -∗ R.RestW L w -∗ R.RestD L w dd ={E}=∗
      ∃ γw γd : GName, walAbsU γw (1 : Qp).half w ∗ (R.FW L).walProbeU γw ∗ (R.FW L).walInvU γw ∗
        dataAbsU γd (1 : Qp).half dd ∗ (R.FD L).isDataStoreU γd ∗ (R.FD L).dataInvU γd ∗
        R.PreW L γw ∗ R.PreD L γd ∗ R.U L γw ∗ (R.FD L).preFinU γd) := by
  intro R L w dd E _ C hU
  letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩
  dsimp only [R, member, ImgR.ofParts, parts, memberParts, skelK]
  -- (WAL lead 81) an unborn WAL (`armU`) is not saved: the flag's authority is clear, and goes to `PreW`
  have hns : ¬ WalKeepR.walSavedAbs w := by
    intro hs
    have hnb := WalKeepR.notBlank_of_walSavedAbs hs
    rcases ((skelK_armU_iff (memberClD c d bl).γ.cl C w dd).1 hU).1 with h0 | ⟨md, H, m, h0, -, hb⟩
    · apply hnb; rw [h0]; rfl
    · apply hnb; rw [h0]; exact hb
  iintro Hcl ⟨Hw, -⟩ Hd0
  icases WalKeepR.walRestWM_rest (hG := ⟨G, L⟩) (memberWalLoc (memberNameD d i)) (memberClD c d bl).γ.cl
      (qfM c d bl i L) (c.tornF (memberIdD d i)) w $$ Hw with ⟨Hw, %n, Hfa, %hn⟩
  obtain rfl : n = 0 := hn hns
  icases RestDBwFN_strip (memberDataNU c d bl i) (image c d bl) sameImage (memberNr c d i L) w L dd
      (monoNatAuthOwn (c.tornF (memberIdD d i)) 1 0)
      (by
        iintro ⟨Hfa, Hlb⟩
        iunfold memberNr at Hlb
        ihave %hv := monoNatLbOwn_valid (c.tornF (memberIdD d i)) 1 0 1 $$ Hfa Hlb
        ipureintro; omega) $$ [$Hfa $Hd0] with ⟨Hfa, Hd0⟩
  ihave Hw : WalU.RestW (memberWalLoc (memberNameD d i)) L w $$ [Hw]
  · iunfold WalU.RestW
    iexact Hw
  imod allocB_stores_pinnedN c d bl i (image c d bl) sameImage
    ⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩ (memberNr c d i L) Hd L w dd E C hU $$ Hcl Hw Hd0 with
      ⟨%γw, %γd, H1, H2, H3, H4, H5, H6, Hpw, H8, H9, H10⟩
  imodintro
  iexists γw, γd
  iframe H1 H2 H3 H4 H5 H6 H8 H9 H10
  iframe Hpw Hfa

/-- I-B, I-S, I-W. D29 (hole #7): `ImgR.Specs.dataOpen` on `DataBorn` + `RestDBw` at the actual member
(with `a.lb` equal to `walLbF walOf`, as W24 chooses). -/
theorem dataOpen (hname : (memberNameD d i).length ≤ 200) (hFl : bornStoreFloor.law (memberDataNU c d bl i))
    (hlb : ∀ L γf j, a.lb L γf j = walLbF (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) (P := skelP) walOf γf j)
    (hcore : crashCoreF.law (GF := etcdDistGF)) :
    let R := member c d bl i a
    ∀ (L : GooseLocalGS etcdDistGF) (E : CoPset) (γd : GName) (w : WalAbs) (dd : DA) (C : List R.K.P.Ent)
      (A : List Nat),
    ¬ Perennial.EtcdGrove.Skel.Model.allBlank R.K.P (Perennial.EtcdGrove.Skel.Model.hist (R.K.αw w)) →
    MOk C (R.K.αd dd) A →
    letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, L⟩;
    ⊢ (⌜Perennial.EtcdGrove.Skel.Model.WDOk (R.K.αw w) (R.K.αd dd)⌝ ∨ R.NR L w) -∗ R.RestW L w -∗ R.RestD L w dd -∗ R.K.Clb C -∗ dataAbsU (GF := etcdDistGF) γd (1 : Qp).half dd ={E}=∗
      R.RestW L w ∗ ∃ γf : GName, (□ ∀ j, ⌜j ∈ A⌝ → R.SD L γd γf j) ∗ □ R.WB L γf w ∗ R.PinT L γf ∗
      ∃ DS tokD, ⌜Persistent DS ∧ ImgR.dataCrash R L γd (R.SD L γd γf) (R.WLb L γf) (R.HN L γf) DS tokD⌝ ∗
        DS ∗ tokD ∗ R.CodeD L γd γf := by
  intro R L E γd w dd C A hnb hM
  letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩
  have hdf : Fs.DirFits (memberDataNU c d bl i).dd := dirFits_memberDataDir _ hname
  dsimp only [R, member, ImgR.ofParts, parts, memberParts, extra, realExtra, skelK, realSD] at hnb hM ⊢
  have hnr : ¬ noRecord w := by
    intro h0
    apply hnb
    unfold noRecord at h0
    rw [h0]
    unfold Skel.Model.allBlank
    rfl
  have hImg : ∀ D, dd.db = some D → Skel.Model.Img skelP C (dataOf D) := by
    intro D hD
    exact hM.1.1 (dataOf D) (durOut_dataAOf.2 ⟨D, .inl hD, rfl⟩)
  have hA : ∀ j ∈ A, j = 0 ∨ (∃ D, dd.db = some D ∧ j ≤ uint.nat (metaIdx D)) ∨ dd.snaps !! j ≠ none := by
    intro j hj
    rcases hM.2.2.2.1 j hj with hdb | ⟨D, hsn⟩
    · rcases hdd : dd.db with _ | D
      · exact absurd (by simp [dataAOf, hdd]) hM.2.2.1
      · right; left
        refine ⟨D, rfl, ?_⟩
        have hle := hdb (dataOf D) (durOut_dataAOf.2 ⟨D, .inl hdd, rfl⟩)
        simpa [dataOf] using hle
    · right; right
      simp only [dataAOf, Option.map_eq_some_iff] at hsn
      rcases hsn with ⟨a, ha, -⟩
      simp [ha]
  have hdbw : dd.db = none → noRecord w := fun h => absurd (by simp [dataAOf, h]) hM.2.2.1
  -- (WAL lead 86) the open's `hsy`: the WAL at rest with a record is synced (`walSyncedIn_of_rest`); (robust-int r26)
  -- the member's at-rest WAL is wal-rec's `walRestWM` (WAL lead 85), read through `walRestWM_rest` and kept whole
  have hR : WalKeepR.walRestWM (hG := ⟨G, L⟩) (memberWalLoc (memberNameD d i)) (memberClD c d bl).γ.cl
      (qfM c d bl i L) (c.tornF (memberIdD d i)) w ⊢ ⌜w.rest⌝ := by
    iintro Hw
    icases WalKeepR.walRestWM_rest (hG := ⟨G, L⟩) (memberWalLoc (memberNameD d i)) (memberClD c d bl).γ.cl
      (qfM c d bl i L) (c.tornF (memberIdD d i)) w $$ Hw with ⟨Hw, -⟩
    iunfold WalU.walRestW at Hw
    icases Hw with ⟨%aw, -, Hrep⟩
    iapply WalU.walRestRep_rest aw w $$ Hrep
  iintro Hj Hrw Hrd Hcl Hda
  icases Hrw with ⟨Hrw, %hsv⟩
  icases (BI.and_intro .rfl hR) $$ Hrw with ⟨Hrw, %hrest⟩
  ihave Hda' : dataAbsU (hG := ⟨G, Robust.atCtxD L⟩) γd (1 : Qp).half dd $$ [Hda]
  · iunfold dataAbsU at Hda; iunfold dataAbsU; iexact Hda
  imod dataOpenB_boot_pinN (memberDataNU c d bl i) (image c d bl) sameImage L E γd dd C (· ∈ A)
      (walLbF (hG := ⟨G, Robust.atCtxD L⟩) (P := skelP) walOf)
      (memberNr c d i L) (nrBOf (memberNr c d i L) L) w
      etcd_theFs hdf hImg hA (fun h => absurd h hnr) hdbw (fun h => walSyncedIn_of_rest hrest h)
      (by iintro _; ipureintro; exact hnr)
      (fun γf j hj => by iintro #HB; iunfold walLbF; iright; iexists w; iframe HB; ipureintro; exact hj)
      (fun γf => by iintro ⟨#HB, #Hn⟩; iunfold nrBOf; iexists w; iframe HB Hn)
      $$ Hj Hrd [Hcl] Hda'
      with ⟨%γf, %g, %hgn, #Hsd, #Hbp, #Hclb, #HDS, Htok, Hcode, -, Hpend, Hpermit⟩
  · iExactEq Hcl; simp only [memberDataNU]
  ihave #Hclosed : bootClosed (hG := ⟨G, Robust.atCtxD L⟩) g.γb $$ []
  · iapply Hclb; ipureintro; exact hnr
  have hlbEq : a.lb L γf = walLbF (hG := ⟨G, Robust.atCtxD L⟩) (P := skelP) walOf γf := by
    funext j; exact hlb L γf j
  have hWstarEq : codeLbStar c d i a L γf =
      (fun j => iprop(walLbF (hG := ⟨G, Robust.atCtxD L⟩) (P := skelP) walOf γf j ∨ nrBOf (memberNr c d i L) L γf)) := by
    funext j; unfold codeLbStar; rw [hlb L γf j]
  imodintro
  isplitl [Hrw]
  · iframe Hrw; ipureintro; exact hsv
  iexists γf
  isplitr; · iexact Hsd
  isplitr; · iexact Hbp
  isplitl [Hpend]
  · ihave #Hfm := hFl (image c d bl) sameImage L g γd γf _ $$ HDS
    isplitl [Hpend]
    · iexact Hpend
    · iExactEq Hfm; rfl
  let DS : IProp etcdDistGF :=
    dataKeepB (memberDataNU c d bl i) (image c d bl) sameImage L g γd γf
      (fun j => iprop(walLbF (hG := ⟨G, Robust.atCtxD L⟩) (P := skelP) walOf γf j ∨ nrBOf (memberNr c d i L) L γf))
  iexists DS, dataTokB (G := G) L g
  isplitr
  · ipureintro
    refine ⟨by unfold DS; infer_instance, ?_⟩
    intro L' Q V' hL' _ hQb
    obtain ⟨fl', lc', nh', gs', th', cr'⟩ := L'
    simp only at hL'
    subst lc'
    let L0' : GooseLocalGS etcdDistGF := ⟨fl', lctx, nh', gs', th', cr'⟩
    haveI : ∀ j, Timeless (walLbF (hG := ⟨G, Robust.atCtxD L⟩) (P := skelP) walOf γf j) :=
      fun j => walLbF_timeless (hG := ⟨G, Robust.atCtxD L⟩) (P := skelP) walOf γf j
    have hcr := dataBorn_crashN_holds Q L L0' V' (memberDataNU c d bl i) (image c d bl) sameImage hcore g γd γf
      (fun j => Robust.SDK (GF := etcdDistGF) (bkImage.srvSnapSd (memberDataNU c d bl i).γsd γf) j)
      (walLbF (hG := ⟨G, Robust.atCtxD L⟩) (P := skelP) walOf γf)
      (nrBOf (memberNr c d i L) L γf) (memberNr c d i L) (memberNr c d i L0')
      hQb (fun _ => .rfl) (image_gen c d bl L L0')
      (by unfold image sameImage; exact srvImageM_hDet (hG := ⟨G, atCtx L0'⟩) (memberClD c d bl).γ)
      (fun _ _ _ => by dsimp only [nrBOf, memberNr]; iintro !> ⟨%w0, -, #Hn⟩; isplitr <;> iexact Hn)
    intro w1 w' d1 C1 A1 A2 hM1 hcG
    dsimp only [member, ImgR.ofParts, parts, memberParts, extra, realExtra, realSD]
    rw [hlbEq]
    have hcr' := hcr w1 w' d1 C1 A1 A2 hM1 hcG
    dsimp only [dataStoreR_crashN.spec, skelK] at hcr'
    iintro #Hwlw #Hhn HC #Hds Hd1 #Hsd2 Htk Hcd #Hcr
    imod hcr' $$ [] [] [HC] Hds [Hd1] [] Htk [Hcd] Hcr with ⟨%dcur, %d', %C', HC', %hok, #Hrp, Hdr⟩
    · iintro !>; iexact Hwlw
    · iintro !>; iexact Hhn
    · iExactEq HC; simp only [memberDataNU]
    · iunfold dataAbsU at Hd1; iunfold dataAbsU; iexact Hd1
    · iintro !>; iExactEq Hsd2; rfl
    · iExactEq Hcd; rfl
    imodintro
    iexists dcur, d', C'
    iframe Hrp Hdr
    isplitl [HC']
    · iExactEq HC'; simp only [memberDataNU]
    ipureintro; exact hok
  isplitr
  · unfold DS; iunfold dataKeepB; iframe HDS Hclosed
  isplitl [Htok]; · iexact Htok
  rw [hWstarEq]
  -- (ledger "The restart's code handle carries `bootClosed`") the stage closed, at the handle's names
  iunfold CodeDB at Hcode
  icases Hcode with ⟨%g', #Hs', Hv, Hpv⟩
  ihave #Hs1 := Hs'
  iunfold dataStoreB at Hs1
  icases Hs1 with ⟨-, ⟨%hg', -⟩, -⟩
  have e := gnAtB_agree hgn hg'
  subst e
  iunfold CodeDBc
  iexists g; iframe Hs' Hclosed Hpermit Hv Hpv

/-- I-F, I-W. W49 at the member's actual directory (unconditional: `os.File.Write.specEmptyNE`
and `os.RemoveAll.specSubSNE` are both proved and linked inside `walU_create_specL`). -/
theorem create
    (L : GooseLocalGS etcdDistGF) (hL : L.goose_go_local_context = lctx) :
    ∀ cfg, (member c d bl i a).cfgOk cfg →
      walU.Create.spec (hG := ⟨G, atCtx L⟩) ((member c d bl i a).FW L) cfg := by
  intro cfg hc
  exact WalU.walU_create_specL (memberWalLoc (memberNameD d i)) L hL cfg hc.2

/-- I-R, I-W, I-B, I-S, I-CU, I-F. W09/W10: the start law (6) at this member. Its `BuiltR` is `builtRE a.seams`
(the facade's one row at every disk state, member-start lead 8), so `start_of_E` uses the startup proof
carried by that member. -/
theorem start {stop : Bool} :
    Robust.MemberDiskI.start.law (ImgR.IB (member c d bl i a)) c d bl i (wt := false) (stop := stop) := by
  intro L γm ds lg _ _ _ hrb high st _
  apply etcd_dist.server.MainLogger.startBAt_of_off (hG := ⟨G, atCtx L⟩) (wt := false) (stop := st)
  exact start_of_E (member c d bl i a) a.seams (by intros; rfl) L γm ds lg _ _ hrb

/-- I-F, I-B, I-S. D28: `ImgR.Specs.restTransferD` at this member on `RestDBw`. -/
theorem restTransferD (hname : (memberNameD d i).length ≤ 200) :
    ∀ (L0 L L' : GooseLocalGS etcdDistGF) (Q : Fs.OsState → Fs.OsState → Prop) (V' : Fs.Hist) w dd,
    L0 = atCtx L → L'.goose_go_local_context = lctx → (∀ st st', Q st st' → WalFs.W1 walCodec st st') →
    letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, L⟩;
    ⊢ (member c d bl i a).RestD L0 w dd -∗ (member c d bl i a).CrD L L' Q V' -∗ crashed (hC := L.goose_crashGS) -∗
      idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := L')) ={⊤}=∗ (member c d bl i a).RestD L' w dd := by
  intro L0 L L' Q V' w dd hL0 hL' hQ
  subst hL0
  obtain ⟨fl', lc', nh', gs', th', cr'⟩ := L'
  simp only at hL'
  subst lc'
  have hdf : Fs.DirFits (memberDataNU c d bl i).dd := dirFits_memberDataDir _ hname
  simp only [member, ImgR.ofParts, parts, memberParts]
  iintro Hd ⟨%Rd, Hin⟩ - Hic
  ihave Hin := (show WalU.dataIn L ⟨fl', lctx, nh', gs', th', cr'⟩ Q Rd (memberWalLoc (memberNameD d i)).dd V' ⊢
      dataInU (G := G) (atCtx L) ⟨fl', lctx, nh', gs', th', cr'⟩ Q Rd (memberDataNU c d bl i).dd V' from .rfl) $$ Hin
  ihave Hic := (show idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := ⟨fl', lctx, nh', gs', th', cr'⟩))
      ⊢ idIssueCrashStart (gooseIdIssueGS (L := Robust.atCtxD (atCtx L)))
      (gooseIdIssueGS (L := Robust.atCtxD ⟨fl', lctx, nh', gs', th', cr'⟩)) from .rfl) $$ Hic
  imod restDBwFN_crash_same Q (atCtx L) ⟨fl', lctx, nh', gs', th', cr'⟩ V' (memberDataNU c d bl i)
      (image c d bl) sameImage (memberNr c d i (atCtx L)) (memberNr c d i ⟨fl', lctx, nh', gs', th', cr'⟩) w .rfl dd Rd etcd_theFs hdf $$ [] Hd Hin Hic with Hd'
  · iapply image_gen
  imodintro
  iexact Hd'

/-- I-W, I-F. **The WAL at rest crosses a crash**, whatever the data directory holds: with the machine's roots `R0`, it leaves the crash's part for the
data directory (`dataInU`), which `restTransfer` and a lent data directory (`m1/MemberDirLendLinked.lean`) consume. -/
theorem restW_crash :
    ∀ (L0 L L' : GooseLocalGS etcdDistGF) (Qc : Fs.OsState → Fs.OsState → Prop) (V' : Fs.Hist) w (R0 : Fs.Roots),
      L0 = atCtx L → L'.goose_go_local_context = lctx →
      (∀ st st', Qc st st' → WalFs.W1 walCodec st st') →
      letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, L⟩;
      ⊢ (member c d bl i a).RestW L0 w -∗ Fs.osSharedInv (L := Robust.atCtxD L0) R0 -∗ crashed (hC := L.goose_crashGS) -∗
        Fs.crashRest Qc (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' -∗
        Fs.osInv (L := L') ={⊤}=∗
        (member c d bl i a).RestW L' w ∗
        dataInU (G := G) L0 L' Qc R0 (memberDataNU c d bl i).dd V' := by
  intro L0 L L' Qc V' w R0 hL0 hL' hQ
  subst hL0
  obtain ⟨fl', lc', nh', gs', th', cr'⟩ := L'
  simp only at hL'
  subst lc'
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  simp only [member, ImgR.ofParts, parts, memberParts]
  iintro ⟨Hw, Hsaved⟩ #Hsi0 #Hcr Hrest #Hos
  ihave Hrest := (show Fs.crashRest Qc (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := ⟨fl', lctx, nh', gs', th', cr'⟩))
      [] false V' ⊢ Fs.crashRest Qc (Fs.gooseOsGS (L := atCtx (atCtx L)))
      (Fs.gooseOsGS (L := atCtx ⟨fl', lctx, nh', gs', th', cr'⟩)) [] false V' from .rfl) $$ Hrest
  ihave #Hcr := (show crashed (hC := L.goose_crashGS) ⊢ crashed (hC := (atCtx (atCtx L)).goose_crashGS) from .rfl) $$ Hcr
  iunfold WalKeepR.walRestWM at Hw
  icases Hw with ⟨%a, %Hc, %iw, Har, Hrep, Hfl, Hrec⟩
  iunfold WalU.walAreaRest at Har
  icases Har with ⟨%hp, #Hai, Hak, Hct⟩
  icases WalU.walAreaFreshAK_facts a (memberWalLoc (memberNameD d i)).dir $$ Hak with ⟨%hfa, Hak⟩
  icases WalU.walAreaFreshAK_rb a (memberWalLoc (memberNameD d i)).dir $$ Hak with ⟨%hrb, -⟩
  imod WalU.walU_crashAreaR (atCtx L) ⟨fl', lctx, nh', gs', th', cr'⟩ (memberWalLoc (memberNameD d i)) Qc hQ V' R0 a
      $$ [] Hct Hcr Hos Hsi0 Hrest with ⟨Hin, %W', Hcw, Har⟩
  · iunfold WalU.walAreaKeepU
    iframe Hai
    ipureintro; exact ⟨hp.1, hp.2, hfa, hrb⟩
  have hctxL : atCtx ⟨fl', lctx, nh', gs', th', cr'⟩ = (⟨fl', lctx, nh', gs', th', cr'⟩ : GooseLocalGS etcdDistGF) := rfl
  ihave Hwr : WalKeepR.walRestWM (hG := ⟨G, ⟨fl', lctx, nh', gs', th', cr'⟩⟩) (memberWalLoc (memberNameD d i))
      (memberClD c d bl).γ.cl (qfM c d bl i ⟨fl', lctx, nh', gs', th', cr'⟩) (c.tornF (memberIdD d i)) w $$
      [Hcw Har Hrep Hfl Hrec]
  · by_cases hs : WalKeepR.walSavedAbs w
    · ihave ⟨#Hr, #Hdg, #Hs⟩ := Hrec $$ %hs
      rcases w with _ | ⟨md, _ | ⟨c0, H⟩, m⟩
      · exact hs.elim
      · exact hs.elim
      icases WalKeepR.walRestRepHI_saved_crash (atCtx ⟨fl', lctx, nh', gs', th', cr'⟩) a W'
        (memberClD c d bl).γ.cl (qfM c d bl i (atCtx L)) 0 (c.tornF (memberIdD d i)) iw Hc md c0 H m $$
        [Hcw Hrep Hfl] with ⟨Hrep', Hfl', #Hr'⟩
      · iframe Hcw Hrep Hfl Hr Hs
      iunfold WalKeepR.walRestWM
      iexists { a with W := W' }, Hc, 0
      isplitl [Har]
      · iExactEq Har; rfl
      isplitl [Hrep']
      · iExactEq Hrep'; rfl
      isplitl [Hfl']
      · iExactEq Hfl'; rfl
      iintro -
      isplitr
      · iExactEq Hr'; rfl
      isplitr
      · iExactEq Hdg; rfl
      · iExactEq Hs; rfl
    · iclear Hrec
      -- unsaved: the flag is clear (a set flag's history wrote something: `walRestRepHI_set`)
      icases WalKeepR.tornFlagR_cases _ a iw Hc $$ Hfl with (Hfa | ⟨-, -, %hz⟩)
      rotate_left
      · ihave Hset := WalKeepR.walRestRepHI_set a iw Hc w $$ [Hrep]
        · iframe Hrep; ipureintro; exact hz
        rcases w with _ | ⟨md, _ | ⟨c0, H⟩, m⟩
        · simp only [WalKeepR.walRestRepAt]; iexfalso; iexact Hset
        · simp only [WalKeepR.walRestRepAt]; iexfalso; iexact Hset
        · exact (hs trivial).elim
      ihave Hrep : WalKeepR.walRestRepH a Hc w $$ [Hrep]
      · iapply (WalKeepR.walRestRepH_iff a Hc w).2
        iexists iw; iexact Hrep
      ihave Hrep := WalKeepR.walRestRepH_rep a Hc w $$ Hrep
      ihave Hrep' := WalU.walRestRep_crash (atCtx ⟨fl', lctx, nh', gs', th', cr'⟩) a W' w $$ [Hcw Hrep]
      · iframe Hcw Hrep
      icases WalKeepR.walRestRep_H (hG := ⟨G, atCtx ⟨fl', lctx, nh', gs', th', cr'⟩⟩) { a with W := W' } w $$ Hrep'
        with ⟨%Hc', Hrep'⟩
      icases (WalKeepR.walRestRepH_iff _ Hc' w).1 $$ Hrep' with ⟨%i', Hrep'⟩
      iunfold WalKeepR.walRestWM
      iexists { a with W := W' }, Hc', i'
      isplitl [Har]
      · iExactEq Har; rfl
      isplitl [Hrep']
      · iExactEq Hrep'; rfl
      isplitl [Hfa]
      · ihave Hfl := WalKeepR.tornFlagR_clear _ { a with W := W' } i' Hc' $$ Hfa
        iExactEq Hfl; rfl
      iintro %h
      exact (hs h).elim
  imodintro
  iframe Hsaved
  isplitl [Hwr]
  · iExactEq Hwr; rfl
  iapply (show WalU.dataIn (atCtx L) ⟨fl', lctx, nh', gs', th', cr'⟩ Qc R0 (memberWalLoc (memberNameD d i)).dd V' ⊢
      dataInU (atCtx L) ⟨fl', lctx, nh', gs', th', cr'⟩ Qc R0 (memberDataNU c d bl i).dd V' from .rfl)
  iexact Hin

/-- I-W, I-F, I-B, I-S. W28/D27: `ImgR.Specs.restTransfer` at this member on `RestDBw`. -/
theorem restTransfer (hname : (memberNameD d i).length ≤ 200) :
    ∀ (L0 L L' : GooseLocalGS etcdDistGF) (Qc : Fs.OsState → Fs.OsState → Prop) (V' : Fs.Hist) w dd,
      L0 = atCtx L → L'.goose_go_local_context = lctx →
      (∀ st st', Qc st st' → WalFs.W1 walCodec st st') →
      letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, L⟩;
      ⊢ (member c d bl i a).RestW L0 w -∗ (member c d bl i a).RestD L0 w dd -∗ crashed (hC := L.goose_crashGS) -∗
        Fs.crashRest Qc (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' -∗
        idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := L')) -∗ Fs.osInv (L := L') ={⊤}=∗
        (member c d bl i a).RestW L' w ∗ (member c d bl i a).RestD L' w dd := by
  intro L0 L L' Qc V' w dd hL0 hL' hQ
  subst hL0
  obtain ⟨fl', lc', nh', gs', th', cr'⟩ := L'
  simp only at hL'
  subst lc'
  have hdf : Fs.DirFits (memberDataNU c d bl i).dd := dirFits_memberDataDir _ hname
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro Hw Hd #Hcr Hrest Hic #Hos
  ihave Hd := (show (member c d bl i a).RestD (atCtx L) w dd ⊢ RestDBwFN (memberDataNU c d bl i) (image c d bl) sameImage
      (memberNr c d i (atCtx L)) w (atCtx L) dd from .rfl) $$ Hd
  icases (BI.and_intro .rfl (restDBwFN_si (memberDataNU c d bl i) (image c d bl) sameImage (memberNr c d i (atCtx L)) w (atCtx L) dd)) $$ Hd with ⟨Hd, #Hsi⟩
  icases Hsi with ⟨%R0, #Hsi0⟩
  imod restW_crash c d bl i a (atCtx L) L ⟨fl', lctx, nh', gs', th', cr'⟩ Qc V' w R0 rfl rfl hQ $$ Hw Hsi0 Hcr Hrest Hos with ⟨Hw, Hin⟩
  ihave Hic := (show idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := ⟨fl', lctx, nh', gs', th', cr'⟩))
      ⊢ idIssueCrashStart (gooseIdIssueGS (L := Robust.atCtxD (atCtx L)))
      (gooseIdIssueGS (L := Robust.atCtxD ⟨fl', lctx, nh', gs', th', cr'⟩)) from .rfl) $$ Hic
  imod restDBwFN_crash_same Qc (atCtx L) ⟨fl', lctx, nh', gs', th', cr'⟩ V' (memberDataNU c d bl i)
      (image c d bl) sameImage (memberNr c d i (atCtx L)) (memberNr c d i ⟨fl', lctx, nh', gs', th', cr'⟩) w .rfl dd R0 etcd_theFs hdf $$ [] Hd Hin Hic with Hd'
  · iapply image_gen
  imodintro
  iframe Hw
  iExactEq Hd'; rfl

omit [π : NetProtoGS] in
attribute [local instance] Perennial.EtcdGrove.Skel.Model.walAbs_countable in
/-- I-W, I-F. WAL existence at an image. (#99 walx, 2026-12-19: moved here from `RestartWalLinked.lean`, unchanged,
so that `hyps` passes it to `newServer_law_image`'s `hEx`.) -/
theorem restart_wal_exist (L : GooseLocalGS etcdDistGF) (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig)
    (hc : (member c d bl i a).cfgOk cfg) :
    walR.Exist.spec (hG := ⟨G, atCtx L⟩) (member c d bl i a) cfg := by
  letI : GooseLocalGS etcdDistGF := atCtx L
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro γw γf
  simp only [member, ImgR.ofParts, parts, memberParts, extra, realExtra]
  let sd := bkImage.srvSnapSd (GF := etcdDistGF) (memberDataNU c d bl i).γsd γf
  letI : ∀ x, Timeless (sd x) := by
    intro x
    unfold sd bkImage.srvSnapSd snapSaved
    infer_instance
  iintro %Φ ⟨#Hpkg, Hc⟩ HΦ
  iunfold codeW at Hc
  icases Hc with ⟨⟨%n, Hc⟩, Hrest⟩
  wp_apply (WalKeepR.walKeepR_exist (sloc := (memberClD c d bl).γ.snapLoc (memberIdD d i)) (QF := qfM c d bl i (atCtx L))
      (by intros; exact walfs.wal.wp_Exist walCodec walSrvMr)
      (memberWalLoc (memberNameD d i)) cfg.DedicatedWALDir' hc.2 γw
      (memberClD c d bl).γ.cl (memberIdD d i) sd n) $$ [Hc] as %b ⟨%h, Hc⟩
  · iframe Hc
  iapply HΦ
  isplitr
  · ipureintro; exact h
  iunfold codeW
  isimp only [memberClD, memberClOf]
  iframe Hrest
  iexists n
  iexact Hc

/-- I-M. The fully assembled six fields. The walk and canonical Start are consumed
at the actual member names. No claim about other choices of deployment is needed. -/
theorem hyps (Hd : d.WellFormed)
    (Hcls : d.cfg.auth = false ∧ lmOf d = .none ∧ sint.Z d.cfg.retention = 0)
    (hb : receiptBound etcdDistGF ≤ etcdSteps) (he : EtcdEnv d)
    (hs : Robust.MemberDiskI.StartOk c d bl)
    (h : StoreLaws (member c d bl i a))
    (hcore : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      NewServer.specRCore (GF := etcdDistGF))
    -- (member-start lead 19, step F) raft's node restarted over the seam's restart input (`newServer_law_image`'s
    -- `hNS`; `codeR_restart.lawSeam` at X04's seam is to discharge it)
    (hns : ∀ (L : GooseLocalGS etcdDistGF) (γw γd γf r : GName),
      letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      NodeStartSpecRK (GF := etcdDistGF) { c.γ with reg := r } (memberIdD d i)
        (a.seams L γw γd γf).Sd (a.seams L γw γd γf).Pr
        (a.seams L γw γd γf).Qo)
    (himg : imgRestart.law (member c d bl i a) a.seams c d i)
    -- (#99 walx, 2026-12-19) the #99 premises, bundled (`CorruptionCheck.corruptLinks.law`, dist/CorruptLaws.lean)
    (hCK : ∀ L : GooseLocalGS etcdDistGF, letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩;
      CorruptionCheck.corruptLinks.law (GF := etcdDistGF))
    (hf : newServerFresh.law (ImgR.IB (member c d bl i a)) c d bl i)
    (hst : Robust.MemberDiskI.start.law (ImgR.IB (member c d bl i a)) c d bl i (wt := false))
    (hcU : crashCoreUF.law (GF := etcdDistGF)) (hcR : crashCoreRF.law (GF := etcdDistGF)) :
    ImgR.Hyps (member c d bl i a) c d bl i where
  specs := specs c d bl i a h
  cmp := skelK_Clb_cmp (memberClD c d bl).γ.cl
  rel := fun x m hm => ⟨rsOf x.σ, dataOf x.D, hm⟩
  fr := fresh c d bl i a Hd Hcls.1 hb h hcU hcR
  newServer := newServer_law_image (member c d bl i a) a.seams c d bl i Hd Hcls hb he hs
    mvcc.api.mvccApi_names_nonempty_law_holds hcore hns himg
    (builtR_law_of_E _ a.seams (by intros; rfl)
      (fun L => EtcdServer.wp_StartL (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) true (fun _ => (hCK L).2)))
    (by exact ⟨rfl, rfl⟩)
    (facadeL_cfgOk c d bl i (image c d bl) ⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩ (W64 0) (extra c d bl i a))
    (fun L cfg hc => restart_wal_exist c d bl i a L cfg hc) hCK hf
  start := hst
end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
