/- A local SaveSnap updates the running ceiling but leaves the pin in
the snapshot ticket. Only installation can replace its generation. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterPinnedLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.LeaseSpender

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 2200000
noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend storage
  go_etcd_io.etcd.server.v3.etcdserver go_etcd_io.etcd.server.v3.etcdserver.cindex go_etcd_io.raft.v3
section memberSel
open Iris.ProgramLogic Robustness Net etcdstart github_com.mit_pdos.etcd_grove.examples.etcd.dist

variable [ExtSemantics clockExt] [ClockSemOk]
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [server_sem : github_com.mit_pdos.etcd_grove.examples.etcd.dist.server.Assumptions]
  [client_sem : go_etcd_io.etcd.client.v3.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.etcdserver.api.v3rpc.Assumptions]
  [G : GooseGlobalGS .hasLC etcdDistGF]

namespace X04
open WalKeepR
variable (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)

/-- I-W. Sync gives the receipt at the current backend. Raise the floor
under the data invariant without changing the pinned generation or its writer. -/
theorem memberPinned_floorT (π : NetProtoGS) (a : Inputs) (L : GooseLocalGS etcdDistGF) (γw γd γf : GName)
    (δ : ApplyNames) (p : GName) (s0 : Loc) (c0 : Nat)
    -- (ledger "Amendment D1 item 6") at any batch-lock family: the sync reads only the stop channels' tag
    (TMf : Cluster → ApplyPhys → BNames → BParams → IProp etcdDistGF → (w64 → IProp etcdDistGF) → MetaCI →
      IProp etcdDistGF)
    (TMfh : Cluster → ApplyNames → TMFam etcdDistGF := fun cl _ => TMf cl) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let M := (memberPinnedSeam c d bl i π a L γw γd γf δ p).modeAt s0 c0
    ∀ (s : Loc) (E : apply.AEnv etcdDistGF) (γA : ApplyNames) (cl : Cluster) (idx ai : w64),
      uint.Z ai ≤ uint.Z idx →
      ⊢ srvRmSup E ai M.Rm (srvSnapResL (some M) s E γA cl idx (TMf cl) (TMfh cl))
        (fun n => iprop(floorMem (memberDataNU c d bl i).γr γf ∗ monoNatLbOwn γf (uint.nat n))) M.Cb M.Hn := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro M s E γA cl idx ai hle
  unfold M
  iunfold srvRmSup
  have hn : ((memberPinnedSeam c d bl i π a L γw γd γf δ p).modeAt s0 c0).Hn =
      floorNz (GF := etcdDistGF) γf := rfl
  rw [hn]
  iintro !> #Hsync #Hnz0 Hres Hnc
  simp only [srvSnapResL, memberPinnedSeam, memberSelectedSeam, RestartSeam.modeAt, memberPinnedTk, memberSelectedStoreAt]
  icases Hres with ⟨%I, %J, %b, %al, %dd, %hbk, #Hst, Hbo, #Hal, #Hdd, Hp, #HdfOff, #Hbf,
    ⟨⟨%φ, %ρ, Hpin, #Hreg, Htk, #Hrd, #Hcl⟩, #Hpx⟩⟩
  ihave #Hnz : □ (⌜0 < uint.nat ai⌝ → floorNz γf) $$ []
  · iintro !> -; iexact Hnz0
  iunfold selectedActiveAt at Htk
  icases Htk with ⟨Hrun, #Hmem⟩
  icases Hrun with ⟨%g, %u, %r, %hx, #Hs, Hv, #Hw, #HmoveCell⟩
  -- Read the sync receipt without losing the selected writer.
  ihave #Hr := Hw
  iunfold selectedWriterB at Hr
  icases Hr with ⟨%P, %W, %Pk, %Pkh, %Pr, %IC, %Hk, %gic, %gout, #Hci⟩
  iunfold cmtInvKcH at Hci
  icases Hci with ⟨-, -, -, -, #Hg, #Hsv, -⟩
  iunfold pendingOut at Hsv
  imod srvKVSyncedAt_live E ai b I cl γA ρ r.2.2.2 gout hbk ⊤ (TMf cl) (TMfh cl) $$ [$Hsync $Hst $Hg $Hsv] with #Hlb
  -- Update the running half at this owner and retain the same writer.
  ihave #Hs2 := Hs
  iunfold dataStoreB at Hs2
  icases Hs2 with ⟨#Hinv, -, -, #Hfi⟩
  ihave #Hmember := floorInvB_current (memberDataNU c d bl i).γr (memberDataNU c d bl i).γsd γd γf $$ Hfi
  ihave Hacc := inv_nc_acc (P := dataRepB (memberDataNU c d bl i) sameImage L g γd γf (seamLbStar c d i L γf))
    (Q := token g.γt) (E := ⊤) (N := dataBN) (by simp) $$ Hinv
  imod Hacc $$ Hnc with ⟨Hnc, >Hi, Hclose⟩
  imod bornRunRep_rmRaise (memberDataNU c d bl i) sameImage L g γd γf (seamLbStar c d i L γf)
    (fun j k h => walLbN_mono (memberNr c d i L) L γf j k h) u (uint.nat ai) r (some ρ)
    $$ [Hi Hv] with ⟨Hrep, Hv, #Hf, #Hrm⟩
  · iframe Hi Hv Hnz
    isimp only [runCapB]
    iexact Hlb
  imod Hclose $$ [Hrep] with -
  · inext; iexact Hrep
  imodintro
  iframe Hnc
  isplitl [Hbo Hp Hv Hpin]
  · iexists I, J, b, al, dd
    iframe Hst Hbo Hal Hdd Hp HdfOff Hbf Hpx
    isplitr
    · ipureintro; exact hbk
    iexists φ, ρ
    iframe Hpin Hreg Hrd Hcl
    iunfold selectedActiveAt
    iframe Hmem
    iexists g, max u (uint.nat ai), r
    iframe Hs Hv Hw HmoveCell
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

/-- A claim consumes the database bound, without issuing a snapshot receipt. -/
theorem memberPinned_primary (π : NetProtoGS) (a : Inputs) (L : GooseLocalGS etcdDistGF) (γw γd γf : GName)
    (δ : ApplyNames) (p : GName) (s0 : Loc) (c0 : Nat)
    -- (ledger "Amendment D1 item 6") at any batch-lock family: the sync reads only the stop channels' tag
    (TMf : Cluster → ApplyPhys → BNames → BParams → IProp etcdDistGF → (w64 → IProp etcdDistGF) → MetaCI →
      IProp etcdDistGF)
    (TMfh : Cluster → ApplyNames → TMFam etcdDistGF := fun cl _ => TMf cl) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let M := (memberPinnedSeam c d bl i π a L γw γd γf δ p).modeAt s0 c0
    ∀ (s : Loc) (E : apply.AEnv etcdDistGF) (γA : ApplyNames) (cl : Cluster) (ai : w64) (Rest : IProp etcdDistGF),
      let T := srvSnapResL (some M) s E γA cl ai (TMf cl) (TMfh cl)
      floorNz γf ⊢ srvKVSyncedAt E ai -∗ (Rest ∗ T) -∗ |NC={⊤}=> (Rest ∗ T) ∗
        ∃ cap : GName, floorMem (memberDataNU c d bl i).γr cap ∗ monoNatLbOwn cap (uint.nat ai) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro M s E γA cl ai Rest T
  iintro #Hnz #Hsync ⟨HR, HT⟩ Hnc
  ihave #Hrm := memberPinned_floorT c d bl i π a L γw γd γf δ p s0 c0 TMf TMfh s E γA cl ai ai (Int.le_refl _)
  iunfold srvRmSup at Hrm
  ihave Hn : M.Hn $$ []
  · iExactEq Hnz; rfl
  imod Hrm $$ Hsync Hn HT Hnc with ⟨Hnc, HT, #Hcap, -⟩
  imodintro; iframe Hnc HR
  isplitl [HT]
  · iexact HT
  iexists γf; iexact Hcap

theorem memberPinned_rmT (π : NetProtoGS) (a : Inputs) (L : GooseLocalGS etcdDistGF) (γw γd γf : GName)
    (δ : ApplyNames) (p : GName) (s0 : Loc) (c0 : Nat)
    -- (ledger "Amendment D1 item 6") at any batch-lock family: the sync reads only the stop channels' tag
    (TMf : Cluster → ApplyPhys → BNames → BParams → IProp etcdDistGF → (w64 → IProp etcdDistGF) → MetaCI →
      IProp etcdDistGF)
    (TMfh : Cluster → ApplyNames → TMFam etcdDistGF := fun cl _ => TMf cl) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    SrvLent.rmOptTH TMf TMfh (some ((memberPinnedSeam c d bl i π a L γw γd γf δ p).modeAt s0 c0)) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro s E γA cl idx ai hle
  ihave #Hrm := memberPinned_floorT c d bl i π a L γw γd γf δ p s0 c0 TMf TMfh s E γA cl idx ai hle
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

end X04
end memberSel
end Perennial.EtcdGrove.etcd_dist.Skel
