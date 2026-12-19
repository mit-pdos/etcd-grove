/- A restart ticket keeps the recovered writer through the first take.
   The live server chooses the mutable ticket at publication. -/
module
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeaseSpender
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartTicketsLinked

@[expose] public section

set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2400000

noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver
  go_etcd_io.etcd.server.v3.etcdserver.cindex etcdstart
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
variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
open WalKeepR
attribute [local instance] Perennial.EtcdGrove.Skel.Model.walAbs_countable

open Iris.Std Fs backend storage

/-- A successful restart open already carries the positive WAL witness.
Keep it for lease promotions even if the writer is subsequently replaced. -/
theorem memberRestart_floorNz (π : NetProtoGS) (a : Inputs) (L : GooseLocalGS etcdDistGF)
    (γw γd γf : GName) (γA : ApplyNames) (ρw : GName)
    (γB : BNames) (i0 : Fs.Ino) (h : WalH etcdDistGF) (σ : StorContents) (Hs : WalHist)
    (idx : w64) (A : List EntryModel) (D : backend.Data) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let K := memberRestartSeam c d bl i π a L γw γd γf γA ρw
    K.Qb γB i0 h σ Hs idx A D ⊢ K.Qb γB i0 h σ Hs idx A D ∗ floorNz γf := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro K
  simp only [K, memberRestartSeam, seamQb, memberSelectedRestartQd, selectedRestartQd]
  iintro ⟨Hidx, #Hlog, Hw, ⟨Hact, Hrd, #Hnz, Hrest⟩, Hmem, Hdir⟩
  iframe Hidx Hlog Hw Hact Hrd Hnz Hrest Hmem Hdir

/-- A take keeps the same retirement name, compacted log bound, and restart guard. -/
def memberRestartStore (L : GooseLocalGS etcdDistGF) (γd γf : GName) (γA : ApplyNames)
    (ρw : GName) (ic : Cluster → Prop) (key : Option GName := none) : SrvStore etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  let C := memberDataNU c d bl i
  let taken := fun I J j D =>
    iprop(bornTakenAt false C (image c d bl) sameImage L γd γf (seamLbStar c d i L γf)
      I J j D (some ρw) (fun γb r γB => selectedRestartWriterB C γb r γB ρw γA) key ∗
      ⌜γA.rd = true⌝ ∗ ∃ g : DataGB, ⌜gnAtB g γf⌝ ∗ bootClosed g.γb)
  { bornSrvStore C (image c d bl) sameImage (seamLbStar c d i) L γd γf (image c d bl L) taken ic with
    Tk := fun B I J a => memberRestartTk c d bl i L γd γf γA ρw B I J a key }

/-- I-S. Ordinary batches advance only the ticket’s upper bound. -/
theorem memberRestart_mono (π : NetProtoGS) (a : Inputs) (L : GooseLocalGS etcdDistGF) (γw γd γf : GName)
    (γA : ApplyNames) (ρw : GName) (s : Loc) (c0 : Nat) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    ((memberRestartSeam c d bl i π a L γw γd γf γA ρw).modeAt s c0).TkMono := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro γB I J k k' hle
  simp only [memberRestartSeam, RestartSeam.modeAt, memberRestartTk]
  iintro ⟨⟨Ht, Hrd, Hcl⟩, Hdd⟩
  iframe Hdd Hrd Hcl
  iunfold selectedRestartActiveAt at Ht
  icases Ht with ⟨⟨%g, %u, %r, %hx, Hs, Hv, Hw⟩, Hm⟩
  iunfold selectedRestartActiveAt
  iframe Hm
  iexists g, u, r
  iframe Hs Hv Hw
  ipureintro
  refine ⟨hx.1, hx.2.1, Nat.le_trans hx.2.2 ?_⟩
  have := uint_nat_eq k
  have := uint_nat_eq k'
  omega

/-- I-S. At each server described by Mem the mode agrees with the member store. -/
theorem memberRestart_eq (π : NetProtoGS) (a : Inputs) (L : GooseLocalGS etcdDistGF) (γw γd γf : GName)
    (γA : ApplyNames) (ρw : GName) (ic : Cluster → Prop) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    ∀ (s : Loc) (γr : ReadNames) (nid : w64) (c0 : Nat),
      let M := (memberRestartSeam c d bl i π a L γw γd γf γA ρw).modeAt s c0
      M.Mem s γr nid c0 →
      SrvLentAtEq M.Tk M.Rm M.Cb s γr nid (memberRestartStore c d bl i L γd γf γA ρw ic) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro s γr nid c0 M hM
  obtain ⟨-, -, ⟨r, hr⟩, hloc⟩ := hM
  refine ⟨fun γB I J a => rfl, rfl, rfl, ?_, ?_, ?_⟩
  · rw [hr]; exact hloc
  · intro j Dj; rw [hr]; rfl
  · intro D' m hm
    exact bornSrvStore_idx (memberDataNU c d bl i) (image c d bl) sameImage (seamLbStar c d i)
      L γd γf (image c d bl L) (fun _ _ _ _ => iprop(True)) ic D' m hm

theorem memberRestart_take (L : GooseLocalGS etcdDistGF) (γd γf : GName)
    (γA : ApplyNames) (ρw : GName) (ic : Cluster → Prop) (c0 : Nat) (key : Option GName := none) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    takePinned L (memberRestartStore c d bl i L γd γf γA ρw ic key) c0 := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  haveI : ∀ j, Timeless (seamLbStar c d i L γf j) := seamLbStar_timeless c d i L γf
  intro γB I J ai j hij hj
  simp only [memberRestartStore, memberRestartTk, selectedRestartActiveAt, bornSrvStore]
  iintro H1 H2 ⟨⟨Ht, Hm⟩, HB⟩ Hsv Hp Hnc
  let C := memberDataNU c d bl i
  have h := bornSrvStore_takeWith C (image c d bl) sameImage (seamLbStar c d i) L γd γf ic c0
    (fun _ : Unit => some ρw) (fun _ γb r b => selectedRestartWriterB C γb r b ρw γA) key γB I J ai j hij hj
  dsimp only [bornSrvStore] at h
  imod h $$ H1 H2 [Ht Hm] Hsv Hp Hnc with
    ⟨Hnc, %D, %js, %src, ⟨%_, Hout⟩, Himg, Hheld⟩
  · iframe Hm; iexists ()
    icases Ht with ⟨%g, %u, %r, Hx, Hs, Hv, Hw, -⟩
    iexists g, u, r; iframe Hx Hs Hv Hw
  imodintro
  iframe Hnc
  iexists D, js, src
  iframe HB Himg Hheld
  iExactEq Hout; rfl

/-- I-W. Sync gives the receipt at the current backend. Raise the floor
under the data invariant while retaining the writer at the same owner. -/
theorem memberRestart_floorT (π : NetProtoGS) (a : Inputs) (L : GooseLocalGS etcdDistGF) (γw γd γf : GName)
    (δ : ApplyNames) (ρw : GName) (s0 : Loc) (c0 : Nat)
    (TMf : Cluster → ApplyPhys → BNames → BParams → IProp etcdDistGF → (w64 → IProp etcdDistGF) → MetaCI →
      IProp etcdDistGF)
    (TMfh : Cluster → ApplyNames → TMFam etcdDistGF := fun cl _ => TMf cl) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let M := (memberRestartSeam c d bl i π a L γw γd γf δ ρw).modeAt s0 c0
    ∀ (s : Loc) (E : apply.AEnv etcdDistGF) (γA : ApplyNames) (cl : Cluster) (idx ai : w64),
      uint.Z ai ≤ uint.Z idx →
      ⊢ srvRmSup E ai M.Rm (srvSnapResL (some M) s E γA cl idx (TMf cl) (TMfh cl))
        (fun n => iprop(floorMem (memberDataNU c d bl i).γr γf ∗ monoNatLbOwn γf (uint.nat n))) M.Cb M.Hn := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro M s E γA cl idx ai hle
  unfold M
  iunfold srvRmSup
  have hn : ((memberRestartSeam c d bl i π a L γw γd γf δ ρw).modeAt s0 c0).Hn =
      floorNz (GF := etcdDistGF) γf := rfl
  rw [hn]
  iintro !> #Hsync #Hnz0 Hres Hnc
  simp only [srvSnapResL, memberRestartSeam, RestartSeam.modeAt, memberRestartTk]
  icases Hres with ⟨%I, %J, %b, %al, %dd, %hbk, #Hst, Hbo, #Hal, #Hdd, Hp, #HdfOff, #Hbf, ⟨⟨Htk, #Hrd, #Hcl⟩, #Hpx⟩⟩
  ihave #Hnz : □ (⌜0 < uint.nat ai⌝ → floorNz γf) $$ []
  · iintro !> -; iexact Hnz0
  iunfold selectedRestartActiveAt at Htk
  icases Htk with ⟨Hrun, #Hmem⟩
  icases Hrun with ⟨%g, %u, %r, %hx, #Hs, Hv, #Hw⟩
  -- Read the sync receipt without losing the selected writer.
  icases Hw with ⟨#Hr, #Hmove⟩
  ihave #Hw := Hr
  iunfold selectedRestartWriterB at Hr
  icases Hr with ⟨%P, %W, %Pk, %Pkh, %Pr, %IC, %Hk, %gic, %gout, #Hci⟩
  iunfold cmtInvKcH at Hci
  icases Hci with ⟨-, -, -, -, #Hg, #Hsv, -⟩
  iunfold pendingOut at Hsv
  imod srvKVSyncedAt_live E ai b I cl γA ρw r.2.2.2 gout hbk ⊤ (TMf cl) (TMfh cl) $$ [$Hsync $Hst $Hg $Hsv] with #Hlb
  -- Update the running half at this owner and retain the same writer.
  ihave #Hs2 := Hs
  iunfold dataStoreB at Hs2
  icases Hs2 with ⟨#Hinv, -, -, #Hfi⟩
  ihave #Hmember := floorInvB_current (memberDataNU c d bl i).γr (memberDataNU c d bl i).γsd γd γf $$ Hfi
  ihave Hacc := inv_nc_acc (P := dataRepB (memberDataNU c d bl i) sameImage L g γd γf (seamLbStar c d i L γf))
    (Q := token g.γt) (E := ⊤) (N := dataBN) (by simp) $$ Hinv
  imod Hacc $$ Hnc with ⟨Hnc, >Hi, Hclose⟩
  imod bornRunRep_rmRaise (memberDataNU c d bl i) sameImage L g γd γf (seamLbStar c d i L γf)
    (fun j k h => walLbN_mono (memberNr c d i L) L γf j k h) u (uint.nat ai) r (some ρw)
    $$ [Hi Hv] with ⟨Hrep, Hv, #Hf, #Hrm⟩
  · iframe Hi Hv Hnz
    isimp only [runCapB]
    iexact Hlb
  imod Hclose $$ [Hrep] with -
  · inext; iexact Hrep
  imodintro
  iframe Hnc
  isplitl [Hbo Hp Hv]
  · iexists I, J, b, al, dd
    iframe Hst Hbo Hal Hdd Hp HdfOff Hbf Hpx Hrd Hcl
    isplitr
    · ipureintro; exact hbk
    iunfold selectedRestartActiveAt
    iframe Hmem
    iexists g, max u (uint.nat ai), r
    iframe Hs Hv Hw Hmove
    ipureintro
    exact ⟨hx.1, hx.2.1, by have hu := hx.2.2; have := uint_nat_eq idx; have := uint_nat_eq ai; omega⟩
  isplitr
  · iintro !>
    iframe Hmember Hf
  iintro !> HCb %j %hj
  ihave #HWb : seamLbStar c d i L γf (uint.nat ai) $$ [HCb]
  · iExactEq HCb; rfl
  have hRm : rmTB γf (seamLbStar c d i L γf) j ⊢ (seams G π bl c d i L γw γd γf).Rm j := .rfl
  iapply hRm
  iapply Hrm $$ [HWb] %j
  · iexact HWb
  ipureintro
  have := uint_nat_eq j
  have := uint_nat_eq ai
  omega

theorem memberRestart_rmT (π : NetProtoGS) (a : Inputs) (L : GooseLocalGS etcdDistGF) (γw γd γf : GName)
    (δ : ApplyNames) (ρw : GName) (s0 : Loc) (c0 : Nat)
    (TMf : Cluster → ApplyPhys → BNames → BParams → IProp etcdDistGF → (w64 → IProp etcdDistGF) → MetaCI →
      IProp etcdDistGF)
    (TMfh : Cluster → ApplyNames → TMFam etcdDistGF := fun cl _ => TMf cl) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    SrvLent.rmOptTH TMf TMfh (some ((memberRestartSeam c d bl i π a L γw γd γf δ ρw).modeAt s0 c0)) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro s E γA cl idx ai hle
  ihave #Hrm := memberRestart_floorT c d bl i π a L γw γd γf δ ρw s0 c0 TMf TMfh s E γA cl idx ai hle
  iunfold srvRmSup at Hrm
  iunfold srvRmSup
  iintro !> #Hsync Hn Hres Hnc
  imod Hrm $$ Hsync Hn Hres Hnc with ⟨Hnc, Hres, #Hcap, #Hsup⟩
  imodintro; iframe Hnc Hres Hsup
  iintro !>
  icases Hcap with ⟨-, #Hf⟩
  ihave Hsd : bkImage.srvSnapSd (memberDataNU c d bl i).γsd γf ai $$ []
  · unfold bkImage.srvSnapSd; iright; iexact Hf
  iExactEq Hsd; rfl

theorem memberRestart_rm (π : NetProtoGS) (a : Inputs) (L : GooseLocalGS etcdDistGF) (γw γd γf : GName)
    (δ : ApplyNames) (ρw : GName) (s0 : Loc) (c0 : Nat) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    SrvLent.rmOpt (some ((memberRestartSeam c d bl i π a L γw γd γf δ ρw).modeAt s0 c0)) :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  memberRestart_rmT c d bl i π a L γw γd γf δ ρw s0 c0 (@metaTMR _ _ _ _ _)

abbrev memberRestartInst : ApplyNames → GName → SelInstG (GF := etcdDistGF) :=
  fun γA ρw L _ γd γf S => ∃ ic : Cluster → Prop, S = memberRestartStore c d bl i L γd γf γA ρw ic

theorem memberRestart_memOkSI (π : NetProtoGS) (a : Inputs) (L : GooseLocalGS etcdDistGF) (γw γd γf : GName)
    (γA : ApplyNames) (ρw : GName) (s : Loc) (j : Nat) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    ((memberRestartSeam c d bl i π a L γw γd γf γA ρw).modeAt s j).memOkSI
      (memberRestartInst c d bl i γA ρw L γw γd γf) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro s' γr nid c0 hM
  have hM' := hM
  obtain ⟨rfl, rfl, ⟨r, hr⟩, -⟩ := hM'
  refine ⟨memberRestartStore c d bl i L γd γf γA ρw (fun cl => cl = c.γ.cl),
    ⟨memberRestart_eq c d bl i π a L γw γd γf γA ρw _ s' γr nid c0 hM,
      take_of_pinned L _ c0 (memberRestart_take c d bl i L γd γf γA ρw _ c0), _, rfl⟩, ?_, rfl⟩
  show γr.raft.raft.cl = c.γ.cl
  rw [hr]

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
