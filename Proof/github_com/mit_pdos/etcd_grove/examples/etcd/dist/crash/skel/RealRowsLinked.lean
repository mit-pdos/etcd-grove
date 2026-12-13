/- X04. Assembly at the integrated image facade. Each residual law is supplied
at this member only. The diagnostic in notes/x04 is outside the library. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.ThmAImageLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalExtra
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.real.WalKeepROps
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FacadeAlloc
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FacadeLaws
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornOpen
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.MapsLaws
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.WalPinF
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.NewServerImageLaw4
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WalUCreateLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataUTouchS
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.restart.StartImageRow
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestTransfer
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataURestDCrash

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

/-- I-W. Keep the closed-handle resources and the pending right for the later
Raft handoff. Both are indexed by the store allocated in this generation. -/
def codeW (L : GooseLocalGS etcdDistGF) (γw γf : GName) : IProp etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iprop((∃ n : Nat, WalKeepR.walCodeRC (memberWalLoc (memberNameD d i)) γw
    (memberClD c d bl).γ.cl (memberIdD d i) (bkImage.srvSnapSd (memberDataNU c d bl i).γsd γf) n) ∗
    WalKeepR.allocPendR γw (1 : Qp).half ∗
    ∃ (Hs : WalHist) (S : RaftState) (γb : GName) (xc : CrashNames),
      WalKeepR.histSR γw Hs S ∗ ⌜Perennial.EtcdGrove.Robust.walNz Hs ≠ []⌝ ∗
      wal.crashImageR c.γ.cl S ((walRead Hs).getD walFresh) ∗ WalKeepR.storeBindR γw γb xc ∗
      (□ ∀ j, walLbF (P := skelP) walOf γf j -∗ rnCommitLb γb j) ∗ memberRowsD c d bl i ∗
      ∃ g : GName, WalKeepR.sdAtR γw g γf)

/-- I-W, I-B, I-R. The two stores share the floor and the WAL pin. -/
def extra (a : Inputs) : MemberExtra etcdDistGF :=
  realExtra c d bl i (codeW c d bl i)
    (fun L γd γf => CodeDB (memberDataNU c d bl i) (image c d bl) sameImage L γd γf (a.lb L γf))
    a.codeWF a.codeDF (builtRE a.seams) a.lb (fun _ => walBootPin)

/-- I-B. The open limit in FDU is unused. Its write budget is the server budget. -/
def parts (a : Inputs) : ImgR.Parts etcdDistGF :=
  memberParts c d bl i (image c d bl) ⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩ (W64 0) (extra c d bl i a)

/-- I-M. Use the integrated facade, overriding the fresh-only data representation.
Both the born certificate and dataOpenB use this directory's own provenance.
The image certificate and removal law use the same WAL as the facade (I-B, I-W, I-S). -/
def member (a : Inputs) : ImgR etcdDistGF :=
  { ImgR.ofParts (parts c d bl i a) c d bl i with
    RestD := fun L w dd => RestDR (memberDataNU c d bl i) (image c d bl) sameImage dd.prov w L dd }

variable (a : Inputs)
theorem liftData (L : GooseLocalGS etcdDistGF) (w : WalAbs) (dd : DA) :
    (parts c d bl i a).RestD L w dd ⊢ (member c d bl i a).RestD L w dd :=
  RestDR_of_U (memberDataNU c d bl i) (image c d bl) sameImage dd.prov w L dd

theorem initialDirectory :
    facade_restFirst.law (ImgR.bootOnly (ImgR.ofParts (parts c d bl i a) c d bl i))
      c d bl i (RD0U (memberDataNU c d bl i)) := by
  intro L
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  iintro H0 Ht ⟨%γsd, %he, Ha⟩
  have hs : (memberDataNU c d bl i).γsd = γsd := by
    simp only [memberDataNU, he, Option.getD_some]
  subst γsd
  have hh : ⊢ RD0U (memberDataNU c d bl i) L -∗
      idPfxTok (memberClD c d bl).gen (idPfxOf (W16 (uint.Z (memberIdD d i)))) -∗
      ghostMapAuth (memberDataNU c d bl i).γsd 1 (∅ : GMap w64 Unit) ={⊤}=∗
      (parts c d bl i a).RestD (atCtx L) .none DA.fresh :=
    restFirstU (G := G) (memberDataNU c d bl i) (image c d bl) L
  imod hh $$ H0 Ht Ha with H
  imodintro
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
    Perennial.EtcdGrove.Skel.Model.WDOk (R.K.αw w) (R.K.αd d) →
    letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, L⟩;
    ⊢ R.RestW L w -∗ R.RestD L w d -∗ R.K.Clb C -∗ dataAbsU (GF := etcdDistGF) γd (1 : Qp).half d ={E}=∗
      R.RestW L w ∗ ∃ γf : GName, (□ ∀ j, ⌜j ∈ A⌝ → R.SD L γd γf j) ∗ □ R.WB L γf w ∗ R.PinT L γf ∗
      ∃ DS tokD, ⌜Persistent DS ∧ ImgR.dataCrash R L γd (R.SD L γd γf) (R.WLb L γf) DS tokD⌝ ∗ DS ∗ tokD ∗ R.CodeD L γd γf
  /-- W33. -/
  walOpen : ∀ (L : GooseLocalGS etcdDistGF) (E : CoPset) (γd γf : GName) (w : WalAbs) (d : DA) (C : List R.K.P.Ent)
      (A : List Nat) (x : DiskImage) (m : Skel.Model.MemberDur R.K.P),
    ¬ Perennial.EtcdGrove.Skel.Model.allBlank R.K.P (Perennial.EtcdGrove.Skel.Model.hist (R.K.αw w)) → WOk C (R.K.αw w) A →
    recover R.K.P (R.K.αw w) (R.K.αd d) = some m → R.RecRel (.image x) m →
    letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, L⟩;
    ⊢ R.RestW L w -∗ R.K.Clb C -∗ (□ ∀ j, ⌜j ∈ A⌝ → R.SD L γd γf j) -∗ R.WB L γf w -∗ R.PinT L γf -∗ R.ProtoP L (.image x) ={E}=∗
      ∃ γw γr WK tokW, ⌜Persistent WK ∧ ImgR.walCrash R L (R.SD L γd γf) (R.WLb L γf) WK tokW⌝ ∗
        R.WH L γw ∗ R.RH L γw γr ∗ WK ∗ tokW ∗ R.CodeW L γw γf ∗ R.CodeR L γw (.image x)
  /-- W41/D39/D40. -/
  alloc : ∀ (L : GooseLocalGS etcdDistGF) (w : WalAbs) (dd : DA) (E : CoPset), (↑Fs.osShN : CoPset) ⊆ E →
    -- (integrator round 4) FreshSpecs.alloc's armU premise (ledger 5a7ca5fb6d3)
    ∀ (C : List R.K.P.Ent), R.K.armU C w dd →
    letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩;
    (⊢ R.RestW L w -∗ R.RestD L w dd ={E}=∗
      ∃ γw γd : GName, walAbsU γw (1 : Qp).half w ∗ (R.FW L).walProbeU γw ∗ (R.FW L).walInvU γw ∗
        dataAbsU γd (1 : Qp).half dd ∗ (R.FD L).isDataStoreU γd ∗ (R.FD L).dataInvU γd ∗
        R.PreW L γw ∗ R.PreD L γd ∗ R.U L γw ∗ (R.FD L).preFinU γd)

/-- I-R. The image protocol, crash projections and both identities are already available. -/
theorem specs (h : StoreLaws (member c d bl i a)) : (member c d bl i a).Specs where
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
/-- I-F. Reuse the fresh proofs only at fresh outputs. Forget their empty-history evidence
and inject the newly allocated directory into the full data representation. -/
theorem fresh (Hd : d.WellFormed) (ha : d.cfg.auth = false) (hb : receiptBound etcdDistGF ≤ etcdSteps)
    (h : StoreLaws (member c d bl i a)) : FreshSpecs (member c d bl i a) c d bl i where
  rowsP := facade_rowsP (parts c d bl i a) c d bl i
  relFresh := fun _ => Iff.rfl
  clEq := rfl
  idEq := rfl
  whEq := fun _ _ => rfl
  first := by
    intro L m σ hL hm hs
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    have hf := facade_first (parts c d bl i a) c d bl i Hd ha (RD0U (memberDataNU c d bl i))
      (facade_files_split d i Hd hb (memberDataNU c d bl i) rfl (memberWalLoc (memberNameD d i)) ⟨rfl, rfl⟩)
      (initialDirectory c d bl i a) L m σ hL hm hs
    simp only [ImgR.bootOnly, ImgR.ofParts, member] at hf ⊢
    iintro Hs Hf
    imod hf $$ Hs Hf with ⟨H1, H2, ⟨-, Hw⟩, Hd, H3, H4⟩
    have hl := liftData c d bl i a (atCtx L) .none DA.fresh
    simp only [member] at hl
    ihave Hd := hl $$ Hd
    imodintro
    iframe H1 H2 Hw Hd H3 H4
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
    intro L L' V' γw γd q w dd hL hL'
    letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩
    have hc := facadeI_crashU c d bl i (image c d bl) ⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩ (W64 0)
      (extra c d bl i a) (image_gen c d bl) L L' V' γw γd q w dd hL hL'
    simp only [ImgR.bootOnly, ImgR.ofParts, parts, member] at hc ⊢
    iintro H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13
    imod hc $$ H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 with ⟨%w', %d', %hp, ⟨-, Hw⟩, Hd⟩
    have hl := liftData c d bl i a L' w' d'
    simp only [member, parts] at hl
    ihave Hd := hl $$ Hd
    imodintro
    iexists w', d'
    iframe Hw Hd
    ipureintro
    exact hp
  crashR := by
    intro L L' V' γw γd q dd hL hL'
    letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩
    have hc := facadeI_crashR c d bl i (image c d bl) ⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩ (W64 0)
      (extra c d bl i a) (image_gen c d bl) L L' V' γw γd q dd hL hL'
    simp only [ImgR.bootOnly, ImgR.ofParts, parts, member] at hc ⊢
    iintro H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12
    imod hc $$ H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 with ⟨%w', %d', %hp, ⟨-, Hw⟩, Hd⟩
    have hl := liftData c d bl i a L' (.made w' [] 0) d'
    simp only [member, parts] at hl
    ihave Hd := hl $$ Hd
    imodintro
    iexists w', d'
    iframe Hw Hd
    ipureintro
    exact hp
  crashRS := by
    intro L L' V' γw γd γs q dd hL hL'
    letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩
    have hc := facadeI_crashRS c d bl i (image c d bl) ⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩ (W64 0)
      (extra c d bl i a) (image_gen c d bl) L L' V' γw γd γs q dd hL hL'
    simp only [ImgR.bootOnly, ImgR.ofParts, parts, member] at hc ⊢
    iintro H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15
    imod hc $$ H1 H2 H3 H4 H5 H6 H7 H8 H9 H10 H11 H12 H13 H14 H15 with ⟨%w', %d', %hp, ⟨-, Hw⟩, Hd, Hs, Hv⟩
    have hl := liftData c d bl i a L' (.made w' [] 0) d'
    simp only [member, parts] at hl
    ihave Hd := hl $$ Hd
    imodintro
    iexists w', d'
    iframe Hw Hd Hs Hv
    ipureintro
    exact hp

/-- I-F, I-W. W49 at the member's actual directory. L02's two file laws remain
conditional. This proof cannot supply the disputed recursive deletion law. -/
theorem create
    (hWE : ∀ (L0 : GooseLocalGS etcdDistGF),
      ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      os.File.Write.specEmptyNE (GF := etcdDistGF) (hG := ⟨G, atCtx L0⟩))
    (hRA : ∀ (L0 : GooseLocalGS etcdDistGF),
      ∀ [ExtSemantics Fs.fsExt] [Fs.FsSemOk] [HasExt Fs.fsExt],
      os.RemoveAll.specSubSNE (GF := etcdDistGF) (hG := ⟨G, atCtx L0⟩))
    (L : GooseLocalGS etcdDistGF) (hL : L.goose_go_local_context = lctx) :
    ∀ cfg, (member c d bl i a).cfgOk cfg →
      walU.Create.spec (hG := ⟨G, atCtx L⟩) ((member c d bl i a).FW L) cfg := by
  intro cfg hc
  exact WalU.walU_create_specL hWE hRA (memberWalLoc (memberNameD d i)) L hL cfg hc.2

/-- I-F, I-B. D53 and D54 use the same configuration and directory as the constructor. -/
theorem touch (L : GooseLocalGS etcdDistGF)
    :
    ∀ cfg, (member c d bl i a).cfgOk cfg →
      dataU.touchData.spec (hG := ⟨G, atCtx L⟩) ((member c d bl i a).FD L) cfg ∧
      dataU.touchMember.spec (hG := ⟨G, atCtx L⟩) ((member c d bl i a).FD L) cfg := by
  intro cfg hc
  have hT := walfs.fileutil.wp_TouchDirAll (hG := (⟨G, atCtx L⟩ : HeapGS .hasLC etcdDistGF))
  exact ⟨dataU.touchData_holds (memberDataNU c d bl i) (image c d bl)
            ⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩ (W64 0) L cfg hc.1.symm hT,
         dataU.touchMember_holds (memberDataNU c d bl i) (image c d bl)
            ⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩ (W64 0) L cfg hc.1.symm hT⟩


/-- I-R, I-W, I-B, I-S, I-CU, I-F. W09/W10: the start law (6) at this member. Its `BuiltR` is `builtRE a.seams`
(the facade's one row at every disk state, member-start lead 8), so `start_of_E` gives it from the crash-mode
`Start` at every mode whose facts hold. -/
theorem start : Robust.MemberDiskI.start.law (ImgR.IB (member c d bl i a)) c d bl i := by
  intro L γm ds lg _ _ wpL hrb
  exact start_of_E (member c d bl i a) a.seams (by intros; rfl) L γm ds lg _ _ wpL hrb

/-- I-F, I-B. The machine's roots' shared invariant, read off the data directory at rest (either arm of `RestDR`). -/
theorem restDR_si (w : WalAbs) (L : GooseLocalGS etcdDistGF) (dd : DA) :
    RestDR (G := G) (memberDataNU c d bl i) (image c d bl) sameImage dd.prov w L dd ⊢
      □ ∃ R0 : Fs.Roots, Fs.osSharedInv (L := Robust.atCtxD L) R0 := by
  letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, Robust.atCtxD L⟩
  iintro H
  iunfold RestDR at H
  icases H with (H | H)
  · iunfold RestDU at H
    iunfold RestDUi at H
    icases H with ⟨-, ⟨%R0, -, Hroot⟩, -⟩
    iunfold dataRootU at Hroot
    icases Hroot with ⟨-, -, #Hsi0, -⟩
    imodintro; iexists R0; iexact Hsi0
  · iunfold RestDB at H
    iunfold RestDBR at H
    icases H with ⟨-, ⟨%R0, %jd, %jm, %js, %ii, %hd, %hm, %hs, %D, %M, %E, -, -, -, -, -, -, -, -, -, -, -, -, -,
      Hroot⟩, -⟩
    iunfold dataRootU at Hroot
    icases Hroot with ⟨-, -, #Hsi0, -⟩
    imodintro; iexists R0; iexact Hsi0

/-- I-F, I-B, I-S. **`RestDR` crosses a crash at rest, at its own WAL** (both arms): milestone 1's `RestDU` by
`restDU_crash`, the born `RestDB … w` by `restDBR_crash` with its removal law unchanged (`rmLawW w d`: the WAL the
row is indexed by is the same on both sides; the member's `RestD` uses the facade's WAL). -/
theorem restDR_crash (hname : (memberNameD d i).length ≤ 200) (Qc : Fs.OsState → Fs.OsState → Prop)
    (L L' : GooseLocalGS etcdDistGF) (V' : Fs.Hist) (R0 : Fs.Roots) (w : WalAbs) (dd : DA) :
    ⊢ RestDR (G := G) (memberDataNU c d bl i) (image c d bl) sameImage dd.prov w L dd -∗
      dataInU (G := G) L L' Qc R0 (memberDataNU c d bl i).dd V' -∗
      idIssueCrashStart (gooseIdIssueGS (L := Robust.atCtxD L)) (gooseIdIssueGS (L := Robust.atCtxD L')) ={⊤}=∗
      RestDR (G := G) (memberDataNU c d bl i) (image c d bl) sameImage dd.prov w L' dd := by
  have hdf : Fs.DirFits (memberDataNU c d bl i).dd := dirFits_memberDataDir _ hname
  iintro Hd Hin Hic
  iunfold RestDR at Hd
  icases Hd with (Hd | Hd)
  · imod restDU_crash Qc L L' V' (memberDataNU c d bl i) (image c d bl) dd R0 etcd_theFs hdf
      $$ [] Hd Hin Hic with Hd'
    · iapply image_gen
    imodintro
    iunfold RestDR; ileft; iexact Hd'
  · iunfold RestDB at Hd
    imod restDBR_crash Qc L L' V' (memberDataNU c d bl i) (image c d bl) sameImage dd.prov (rmLawW w dd)
      (rmLawW w dd) dd R0 etcd_theFs hdf $$ [] [] Hd Hin Hic with Hd'
    · iapply image_gen
    · iintro !> %k Hk; iexact Hk
    imodintro
    iunfold RestDR; iright; iunfold RestDB; iexact Hd'

/-- I-F, I-B, I-S. D28: `ImgR.Specs.restTransferD` at this member: the data half of the at-rest transfer, from the
WAL keep's `CrD` (`dataIn`, at the data root's roots). -/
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
  simp only [member, ImgR.ofParts, parts, memberParts]
  iintro Hd ⟨%Rd, Hin⟩ - Hic
  ihave Hin := (show WalU.dataIn L ⟨fl', lctx, nh', gs', th', cr'⟩ Q Rd (memberWalLoc (memberNameD d i)).dd V' ⊢
      dataInU (G := G) (atCtx L) ⟨fl', lctx, nh', gs', th', cr'⟩ Q Rd (memberDataNU c d bl i).dd V' from .rfl) $$ Hin
  ihave Hic := (show idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := ⟨fl', lctx, nh', gs', th', cr'⟩))
      ⊢ idIssueCrashStart (gooseIdIssueGS (L := Robust.atCtxD (atCtx L)))
      (gooseIdIssueGS (L := Robust.atCtxD ⟨fl', lctx, nh', gs', th', cr'⟩)) from .rfl) $$ Hic
  imod restDR_crash c d bl i hname Q (atCtx L) ⟨fl', lctx, nh', gs', th', cr'⟩ V' Rd w dd $$ Hd Hin Hic with Hd'
  imodintro
  iexact Hd'

/-- I-W, I-F, I-B, I-S. W28/D27: `ImgR.Specs.restTransfer` at this member, at every WAL at rest (no `mhist = []`
premise: `facadeI_restTransfer`'s proof never reads it). The WAL area's crash (`walU_crashArea`, the closed WAL
crashing to itself) at the roots read off the data directory (`restDR_si`), then the data directory's (`restDR_crash`). -/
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
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  simp only [member, ImgR.ofParts, parts, memberParts, WalU.RestW]
  iintro Hw Hd #Hcr Hrest Hic #Hos
  ihave Hrest := (show Fs.crashRest Qc (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := ⟨fl', lctx, nh', gs', th', cr'⟩))
      [] false V' ⊢ Fs.crashRest Qc (Fs.gooseOsGS (L := atCtx (atCtx L)))
      (Fs.gooseOsGS (L := atCtx ⟨fl', lctx, nh', gs', th', cr'⟩)) [] false V' from .rfl) $$ Hrest
  ihave Hic := (show idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := ⟨fl', lctx, nh', gs', th', cr'⟩))
      ⊢ idIssueCrashStart (gooseIdIssueGS (L := Robust.atCtxD (atCtx L)))
      (gooseIdIssueGS (L := Robust.atCtxD ⟨fl', lctx, nh', gs', th', cr'⟩)) from .rfl) $$ Hic
  ihave #Hcr := (show crashed (hC := L.goose_crashGS) ⊢ crashed (hC := (atCtx (atCtx L)).goose_crashGS) from .rfl) $$ Hcr
  iunfold WalU.walRestW at Hw
  icases Hw with ⟨%a, Har, Hrep⟩
  iunfold WalU.walAreaRest at Har
  icases Har with ⟨%hp, #Hai, Hak, Hct⟩
  icases WalU.walAreaFreshAK_facts a (memberWalLoc (memberNameD d i)).dir $$ Hak with ⟨%hfa, Hak⟩
  icases WalU.walAreaFreshAK_rb a (memberWalLoc (memberNameD d i)).dir $$ Hak with ⟨%hrb, -⟩
  ihave %hr := WalU.walRestRep_rest a w $$ Hrep
  icases (BI.and_intro .rfl (restDR_si c d bl i w (atCtx L) dd)) $$ Hd with ⟨Hd, #Hsi⟩
  icases Hsi with ⟨%R0, #Hsi0⟩
  imod WalU.walU_crashArea (atCtx L) ⟨fl', lctx, nh', gs', th', cr'⟩ (memberWalLoc (memberNameD d i)) Qc hQ V' R0 a w
      $$ [] Hct [Hrep] Hcr Hos Hsi0 Hrest with ⟨%w', %hwc, Hwr, Hin⟩
  · iunfold WalU.walAreaKeepU
    iframe Hai
    ipureintro; exact ⟨hp.1, hp.2, hfa, hrb⟩
  · iintro %W' Hcw
    imodintro
    iexists w
    isplitr
    · ipureintro; exact WalU.walAbsCrash_refl_rest hr
    iapply WalU.walRestRep_crash (atCtx ⟨fl', lctx, nh', gs', th', cr'⟩) a W' w
    iframe Hcw Hrep
  have e := Perennial.EtcdGrove.Robust.walAbsCrash_of_rest hr hwc
  subst w'
  imod restDR_crash c d bl i hname Qc (atCtx L) ⟨fl', lctx, nh', gs', th', cr'⟩ V' R0 w dd $$ Hd [Hin] Hic with Hd'
  · iapply (show WalU.dataIn (atCtx L) ⟨fl', lctx, nh', gs', th', cr'⟩ Qc R0 (memberWalLoc (memberNameD d i)).dd V' ⊢
        dataInU (atCtx L) ⟨fl', lctx, nh', gs', th', cr'⟩ Qc R0 (memberDataNU c d bl i).dd V' from .rfl)
    iexact Hin
  imodintro
  iframe Hwr
  iexact Hd'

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
    (hf : newServerFresh.law (ImgR.IB (member c d bl i a)) c d bl i)
    (hst : Robust.MemberDiskI.start.law (ImgR.IB (member c d bl i a)) c d bl i) :
    ImgR.Hyps (member c d bl i a) c d bl i where
  specs := specs c d bl i a h
  cmp := skelK_Clb_cmp (memberClD c d bl).γ.cl
  rel := fun x m hm => ⟨rsOf x.σ, dataOf x.D, hm⟩
  fr := fresh c d bl i a Hd Hcls.1 hb h
  newServer := newServer_law_image (member c d bl i a) a.seams c d bl i Hd Hcls hb he hs
    mvcc.api.mvccApi_names_nonempty_law_holds hcore hns himg
    (builtR_law_of_E _ a.seams (by intros; rfl))
    (by exact ⟨rfl, rfl⟩)
    (facadeL_cfgOk c d bl i (image c d bl) ⟨(memberClD c d bl).γ.cl, 2^48 - 1⟩ (W64 0) (extra c d bl i a)) hf
  start := hst
end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
