/- I-B, I-S (W45 Addendum 7, P1.b′). **D59 at the floor the data store pinned at its allocation, at X04's member**:
`ImgR.dataHandoverPin.spec (member …)` (`NewServerFreshHandover`), with the pin `bornPinD γd γf` that the born store's
pre-open handle (`isDataStoreUB`) and its pre-handover part (`PreDB`) carry from `dataAllocB_pinned` on.
* `dataBorn_handoverAt`: agy-1's `dataBorn_handover` (`m1/DataBornHandover`) with the pin as an input and the floor it
  names as the output's (`bornPinD_agree`); the same proof, DataBorn unchanged.
* `X04.dataHandoverPin`: the law at the member (`X04.dataHandover`, unused, deleted by WAL lead 64). Linking tier (it reads the
  member's realization, `RealRowsLinked`). -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RealRowsLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.NewServerFreshHandover
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.skel.RestartSeamsLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornHandover

@[expose] public section
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur WalAbs DiskImage atCtxD)

section handoverAt
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
variable [bk_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [Sf : ExtSemantics Fs.fsExt] [Of : Fs.FsSemOk] [Hf : HasExt Fs.fsExt] [go.BasicIntoValInj] [HasExt idIssueExt]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]

/-- (I-B, I-S; W45 Addendum 7 + T3 `W*`) **The born store's handover at its pinned floor and `W* := walLbN NR L`**:
`dataBorn_handoverN` with the pin `bornPinD γd γf` an input, and the output at that `γf`. -/
theorem dataBorn_handoverAt (c : DataNU) (img : GooseLocalGS GF → w64 → backend.Data → IProp GF)
    (eqD : backend.Data → backend.Data → Prop) (L : GooseLocalGS GF) (E : CoPset)
    (hcore : crashCoreF.law (GF := GF))
    (NR : WalAbs → IProp GF) (NR' : GooseLocalGS GF → WalAbs → IProp GF)
    [∀ w, Persistent (NR w)] [∀ w, Timeless (NR w)] [∀ L' w', Persistent (NR' L' w')]
    (γd γf : GName) (bk : Loc) (Lk : TLink GF) (Ir : backend.BNames → IProp GF)
    (cfg : go_etcd_io.etcd.server.v3.config.ServerConfig) (γB : backend.BNames) (i0 : Fs.Ino)
    (SD : GName → Nat → IProp GF)
    (hSD : ∀ γf j, SD γf j ⊢ (letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩; Robust.SDK (bkImage.srvSnapSd c.γsd γf) j))
    (hImg : ∀ L' : GooseLocalGS GF, ⊢ □ (∀ i D, img L i D -∗ img L' i D))
    (hDet : ∀ L' : GooseLocalGS GF, ⊢ □ (∀ (k : w64) (D1 D2 : backend.Data), img L' k D1 -∗ img L' k D2 -∗ ⌜eqD D1 D2⌝))
    (hNR : ∀ (L' : GooseLocalGS GF) (w w' : WalAbs),
      Skel.Model.walAbsCrashG (walOf w) (walOf w') → ⊢ □ (nrBOf NR L γf -∗ NR w ∗ NR' L' w')) :
    letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩;
    ⊢ bornPinD γd γf -∗ isDataStoreOB c img eqD L γd (walLbN NR L) -∗
      backendHoB c img eqD L γd bk Lk Ir cfg γB i0 (walLbN NR L) -∗
      PreDB L γd ={E}=∗
      ∃ (DS tokD : IProp GF),
        ⌜Persistent DS ∧
          ∀ (L' : GooseLocalGS GF) (Q : Fs.OsState → Fs.OsState → Prop) (V' : Fs.Hist),
            (∀ st st', Q st st' → bbolt.BoltCrashDb st st') →
            dataStoreR_crashN.spec (skelK (GF := GF) c.γ.cl) γd (SD γf) (walLbF (P := skelP) walOf γf) NR (floorNz γf)
              DS tokD
              iprop((∃ R, dataInU L L' Q R c.dd V') ∗
                idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')))
              (fun w' d' => RestDBwFN c img eqD (NR' L') w' L' d')⌝ ∗
        DS ∗ tokD ∗
        bornRunCode c img eqD L γd γf (walLbN NR L γf) γB i0 (W64 0) ∗
        (walPinPend γf ∗ runPermitB γf) ∗ ∃ w0 : WalAbs, walBootPin γf w0 ∗ ⌜¬ Perennial.EtcdGrove.Skel.Model.walSyncedPos (walOf w0)⌝ ∗
        -- (WAL lead 64) the born store at `γf` (its floor's membership, `bornStoreFloor.law`)
        ∃ (g : DataGB) (WLb : Nat → IProp GF), dataStoreB c img eqD L g γd γf WLb := by
  letI : HeapGS HasLC.hasLC GF := ⟨G, atCtxD L⟩
  iintro #Hpin _ Hho Hpre
  iunfold backendHoB at Hho
  icases Hho with ⟨%γf1, %g, %x, #Hbd, %hgn, #HDS, Hv, #Hx, Hbh, #Hcl, %hi, #Hrun⟩
  iunfold PreDB at Hpre
  icases Hpre with ⟨%γf0, %g0, #Hbd0, %hgn0, Htok, Hpend, Hwb⟩
  ihave %heqf := bornPinD_agree γd γf1 γf0 $$ Hbd Hbd0
  subst heqf
  ihave %heqp := bornPinD_agree γd γf γf1 $$ Hpin Hbd
  subst heqp
  obtain rfl : g = g0 := gnAtB_agree hgn hgn0
  imodintro
  iexists dataKeepB c img eqD L g γd γf (walLbN NR L γf), dataTokB L g
  isplitr
  · ipureintro
    refine ⟨inferInstance, fun L' Q V' hQ => ?_⟩
    exact dataBorn_crashN_holds Q L L' V' c img eqD hcore g γd γf (SD γf)
      (walLbF (P := skelP) walOf γf) (nrBOf NR L γf) NR (NR' L')
      hQ (hSD γf) (hImg L') (hDet L') (hNR L')
  isplitr
  · iunfold dataKeepB; iframe HDS Hcl
  iframe Htok Hpend
  isplitr [Hwb]
  · iunfold bornRunCode
    iexists g, 0, x
    isimp only [runWriterB]
    isimp only [BornPh.run] at Hv
    iframe HDS Hv Hrun
    ipureintro; exact ⟨hgn, hi, Nat.zero_le _⟩
  icases Hwb with ⟨%w0, #Hb0, %hw0⟩
  iexists w0; iframe Hb0
  isplitr
  · ipureintro; exact hw0.2
  iexists g, _
  iexact HDS

end handoverAt

variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  etcdFsSemOk
section member
variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04
variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat) (a : Inputs)

/-- The crash result depends on the store's disk and WAL rows. Both forms
of the live writer use this same conversion at the pinned floor. -/
theorem dataCrash_of_born
    (hlb : ∀ L γf j, a.lb L γf j = walLbF (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) (P := skelP) walOf γf j)
    (L : GooseLocalGS etcdDistGF) (γd γf : GName) (DS tokD : IProp etcdDistGF)
    (hDS : letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
      Persistent DS ∧
      ∀ (L' : GooseLocalGS etcdDistGF) (Q : Fs.OsState → Fs.OsState → Prop) (V' : Fs.Hist),
        (∀ st st', Q st st' → bbolt.BoltCrashDb st st') →
        dataStoreR_crashN.spec (skelK (memberDataNU c d bl i).γ.cl) γd
          (Robust.SDK (bkImage.srvSnapSd (memberDataNU c d bl i).γsd γf))
          (walLbF (P := skelP) walOf γf) (memberNr c d i L) (floorNz γf) DS tokD
          iprop((∃ R, dataInU L L' Q R (memberDataNU c d bl i).dd V') ∗
            idIssueCrashStart (gooseIdIssueGS (L := atCtxD L)) (gooseIdIssueGS (L := atCtxD L')))
          (fun w' d' => RestDBwFN (memberDataNU c d bl i) (image c d bl) sameImage (memberNr c d i L') w' L' d')) :
    let R := member c d bl i a
    Persistent DS ∧ ImgR.dataCrash R L γd (R.SD L γd γf) (R.WLb L γf) (R.HN L γf) DS tokD := by
  intro R
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  have hlbEq : ∀ γf, a.lb L γf = walLbF (hG := ⟨G, Robust.atCtxD L⟩) (P := skelP) walOf γf := by
    intro γf; funext j; exact hlb L γf j
  refine ⟨hDS.1, ?_⟩
  intro L' Q V' hL' _ hQb
  obtain ⟨fl', lc', nh', gs', th', cr'⟩ := L'
  simp only at hL'
  subst lc'
  let L0' : GooseLocalGS etcdDistGF := ⟨fl', lctx, nh', gs', th', cr'⟩
  have hcr := hDS.2 L0' Q V' hQb
  haveI : Persistent DS := hDS.1
  intro w1 w' d1 C1 A1 A2 hM1 hcG
  dsimp only [R, member, ImgR.ofParts, parts, memberParts, extra, realExtra, realSD, skelK]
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
  iframe Hrp
  isplitl [HC']
  · iExactEq HC'; simp only [memberDataNU]
  isplitr
  · ipureintro; exact hok
  iExactEq Hdr; rfl

/-- I-B, I-L, I-S (W45 Addendum 7, P1.b′). **D59 at the member's pinned floor** (`ImgR.dataHandoverPin.spec` on `FDB`):
the pin `bornPinD γd γf` (`isDataStoreUB`'s), and `dataBorn_handoverAt` at the member's snapshot names, image and lower
bound. -/
theorem dataHandoverPin (hFl : bornStoreFloor.law (memberDataNU c d bl i))
    (hlb : ∀ L γf j, a.lb L γf j = walLbF (GF := etcdDistGF) (hG := ⟨G, atCtx L⟩) (P := skelP) walOf γf j)
    (π : NetProtoGS) (hKS : a.seams = seams G π bl c d i)
    (hcore : crashCoreF.law (GF := etcdDistGF)) :
    ImgR.dataHandoverPin.spec (member c d bl i a) a.seams := by
  refine ⟨fun _ γd γf => bornPinD (GF := etcdDistGF) γd γf, fun _ _ _ => inferInstance, fun _ _ _ => .rfl, ?_, ?_⟩
  · intro L γd
    simp only [member, ImgR.ofParts, parts, FDB]
    iintro ⟨H, -⟩
    iunfold isDataStoreUB at H
    icases H with ⟨%γf, %g, #Hp, -, -, -⟩
    iexists γf
    iexact Hp
  intro L E γd γf bk Lk Ir cfg γw γB i0 RH WH RU FU γc γt γa
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  dsimp only [member, ImgR.ofParts, parts, memberParts, extra, realExtra, realSD, FDB]
  iintro #Hm #Hav #HP HO Hho Hpre
  imod dataBorn_handoverAt (memberDataNU c d bl i) (image c d bl) sameImage L E hcore
      (memberNr c d i L) (memberNr c d i) γd γf bk Lk Ir cfg γB i0
      (fun γf j => Robust.SDK (GF := etcdDistGF) (bkImage.srvSnapSd (memberDataNU c d bl i).γsd γf) j)
      (fun _ _ => .rfl) (fun L' => image_gen c d bl L L')
      (fun L' => by unfold image sameImage; exact srvImageM_hDet (hG := ⟨G, atCtx L'⟩) (memberClD c d bl).γ)
      (fun _ _ _ _ => by dsimp only [nrBOf, memberNr]; iintro !> ⟨%w0, -, #Hn⟩; isplitr <;> iexact Hn)
      $$ HP HO Hho Hpre with ⟨%DS, %tokD, %hDS, HDS, Htok, Hcode, ⟨Hpend, -⟩, Hwb⟩
  imodintro
  iexists DS, tokD
  isplitr
  · ipureintro; exact dataCrash_of_born c d bl i a hlb L γd γf DS tokD hDS
  icases Hwb with ⟨%w0, #Hb0, %hw0, %g, %WLb, #Hst⟩
  ihave #Hfm := hFl (image c d bl) sameImage L g γd γf WLb $$ Hst
  iframe HDS Htok
  isplitl [Hcode]
  · iunfold freshTicket
    iintro %cfg' %srv %c0 %J %hc #Hdd
    have heq : cfg'.DataDir' = (memberDataNU c d bl i).dd := hc.1
    rw [hKS]
    isimp only [seams, seamDM, restartDMB]
    isplitl [Hcode]
    · iunfold bornActive
      isplitl [Hcode]
      · iexists (none : Option GName); iExactEq Hcode; rfl
      iunfold bornMember
      iexists RH, WH, RU, FU, (memberIdD d i), γw, γc, γt, γa
      isplitr
      · iExactEq Hm; rfl
      iExactEq Hav; rfl
    · iExactEq Hdd; rw [heq]
  isplitl [Hpend]
  · isplitl [Hpend]
    · iexact Hpend
    · iExactEq Hfm; rfl
  iexists w0
  iframe Hb0
  ipureintro; exact hw0

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
