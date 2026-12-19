/- The live snapshot mode retains its publication key under both startup paths. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterPinCommonLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterPinnedPermitLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.WriterPinnedFloorLinked

@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 2800000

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

/-- A live member uses the same directory and WAL resources under both
startup paths. The recovered writer option affects only the ticket. -/
def memberPinSeamFor (π : NetProtoGS) (a : Inputs) (L : GooseLocalGS etcdDistGF)
    (γw γd γf : GName) (owner : Option GName) (δ : ApplyNames) (p : GName)
    (key : Option GName) : RestartSeam etcdDistGF :=
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  let tk := (memberPinStore c d bl i L γd γf owner δ (fun _ => True) p key).Tk
  { memberPinnedSeam c d bl i π a L γw γd γf δ p with
    Qb := match owner with
      | none => (memberSelectedSeam c d bl i π a L γw γd γf δ).Qb
      | some ρ => (memberRestartSeam c d bl i π a L γw γd γf δ ρ).Qb
    Tk := tk
    TkS := fun s _ B I J idx =>
      iprop(tk B I J idx ∗ srvCfgFieldAddr s go!"DataDir" ↦□ (memberDataNU c d bl i).dd) }

section mode
variable (π : NetProtoGS) (a : Inputs) (L : GooseLocalGS etcdDistGF)
    (γw γd γf : GName) (owner : Option GName) (δ : ApplyNames) (p : GName) (s0 : Loc) (c0 : Nat)
    (key : GName) (slot : Loc → GName → GName → GoString → Ino → IProp etcdDistGF)

def memberPinModeFor : SrvLent etcdDistGF :=
  { (memberPinSeamFor c d bl i π a L γw γd γf owner δ p (some key)).modeAt s0 c0 with
    dfSlot := some slot }

local notation "Mlive" => memberPinModeFor c d bl i π a L γw γd γf owner δ p s0 c0 key slot

theorem memberPin_monoFor :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    (Mlive).TkMono := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro B I J k k' hle
  simp only [memberPinModeFor, memberPinSeamFor, RestartSeam.modeAt]
  iintro ⟨Ht, Hdd⟩
  iframe Hdd
  cases owner with
  | none =>
    simp only [memberPinStore_none, memberPinnedStore]
    iapply memberPinned_mono_ticket c d bl i L γd γf δ p B I J k k' hle (some key) $$ Ht
  | some ρw =>
    simp only [memberPinStore_some, memberRestartPinnedStore, memberRestartPinnedTk]
    icases Ht with (⟨Hp, #Hreg, Ht⟩ | Ht)
    · ileft
      iframe Hp Hreg
      iunfold memberRestartTk at Ht
      icases Ht with ⟨Ht, HB⟩
      iunfold memberRestartTk
      iframe HB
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
    iright
    iapply memberPinned_mono_ticket c d bl i L γd γf δ p B I J k k' hle (some key) $$ Ht

theorem memberPin_storeFor (s : Loc) (γr : ReadNames) (nid : w64) (j : Nat)
    (hM : (Mlive).Mem s γr nid j) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let S := memberPinStore c d bl i L γd γf owner δ (fun cl => cl = c.γ.cl) p (some key)
    SrvLentAtEq (Mlive).Tk (Mlive).Rm (Mlive).Cb s γr nid S ∧ takePinned L S j ∧ S.icLaw γr.raft.raft.cl := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro S
  obtain ⟨-, hrm, hcb, hloc, himg, hidx⟩ :=
    memberSelected_eq c d bl i π a L γw γd γf δ (fun cl => cl = c.γ.cl) s γr nid j ⟨rfl, rfl, hM.2.2⟩
  obtain ⟨rfl, rfl, ⟨r, hr⟩, -⟩ := hM
  refine ⟨⟨?_, hrm, hcb, hloc, himg, hidx⟩, ?_, ?_⟩
  · cases owner <;> intros <;> rfl
  · cases owner with
    | none => exact memberPinned_take c d bl i L γd γf δ _ p _ (some key)
    | some ρ => exact memberRestartPinned_take c d bl i L γd γf δ ρ _ p _ (some key)
  show γr.raft.raft.cl = c.γ.cl
  rw [hr]

private theorem memberPin_floor (I J : Ino) (idx ai : w64) (b : mvcc.KBReal)
    (E : apply.AEnv etcdDistGF) (γA : ApplyNames) (cl : Cluster)
    (hbk : E.BkTie = srvBkTie b) (hle : uint.Z ai ≤ uint.Z idx)
    (TMs : TMFam etcdDistGF) (TMh : ApplyNames → TMFam etcdDistGF) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let Wlb := seamLbStar c d i L γf
    let T := (memberPinStore c d bl i L γd γf owner δ (fun _ => True) p (some key)).Tk b.γB I J idx;
    ⊢ srvKVSyncedAt E ai ∗ floorNz γf ∗ srvStopChansM (some I) cl γA b TMs TMh ∗ T -∗
      |NC={⊤}=> T ∗ floorMem (memberDataNU c d bl i).γr γf ∗ monoNatLbOwn γf (uint.nat ai) ∗
        □ (□ Wlb (uint.nat ai) -∗ ∀ j : w64, ⌜uint.nat j < uint.nat ai⌝ -∗ rmTB γf Wlb j) := by
  cases owner with
  | none => exact memberPinned_floor c d bl i L γd γf δ p (some key) I J idx ai b E γA cl hbk hle TMs TMh
  | some ρw => exact memberRestartPinned_floor c d bl i L γd γf δ ρw p (some key) I J idx ai b E γA cl hbk hle TMs TMh

theorem memberPin_permit (ic : Cluster → Prop) (B : BNames) (I J : Ino) (idx : w64) (k : GName)
    (hns : B.db.ns = dbNs (config.backendPathOf (memberDataNU c d bl i).dd)) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let T := (memberPinStore c d bl i L γd γf owner δ ic p (some k)).Tk B I J idx;
    ⊢ T ∗ bornWriteB γf (some k) -∗
      |NC={⊤}=> T ∗ runDefragPermitB (memberDataNU c d bl i) (image c d bl) sameImage L γd γf k (seamLbStar c d i L γf) B := by
  cases owner with
  | none => exact memberPinned_permit c d bl i L γd γf δ p B I J idx k hns
  | some ρw => exact memberRestartPinned_permit c d bl i L γd γf δ ρw p B I J idx k hns

/-- A floor advance uses only the stop channel proof and the member
ticket. The cell and pin remain untouched in the returned snapshot row. -/
theorem memberPin_floorTFor (TMf : Cluster → TMFam etcdDistGF)
    (TMfh : Cluster → ApplyNames → TMFam etcdDistGF := fun cl _ => TMf cl) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let M := Mlive
    ∀ (s : Loc) (E : apply.AEnv etcdDistGF) (γA : ApplyNames) (cl : Cluster) (idx ai : w64),
      uint.Z ai ≤ uint.Z idx →
      ⊢ srvRmSup E ai M.Rm (srvSnapResL (some M) s E γA cl idx (TMf cl) (TMfh cl))
        (fun n => iprop(floorMem (memberDataNU c d bl i).γr γf ∗ monoNatLbOwn γf (uint.nat n))) M.Cb M.Hn := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro M s E γA cl idx ai hle
  simp only [srvRmSup, srvSnapResL]
  iintro !> #Hsync Hnz Hres Hnc
  icases Hres with ⟨%I, %J, %b, %al, %dd, %hbk, #Hst, Hbo, #Hal, #Hdd, Hp, #Hoff, #Hbf, Htk⟩
  isimp only [M, memberPinModeFor, memberPinSeamFor, RestartSeam.modeAt] at Htk
  icases Htk with ⟨Htk, #Hpx⟩
  ihave Hn : floorNz (GF := etcdDistGF) γf $$ [Hnz]
  · iExactEq Hnz; rfl
  imod memberPin_floor c d bl i L γd γf owner δ p key I J idx ai b E γA cl hbk hle (TMf cl) (TMfh cl)
      $$ [$Hsync $Hn $Hst $Htk] Hnc with ⟨Hnc, Htk, #Hmember, #Hf, #Hrm⟩
  imodintro; iframe Hnc
  isplitl [Hbo Hp Htk]
  · iexists I, J, b, al, dd
    iframe Hst Hbo Hal Hdd Hp Hoff Hbf
    isplitr; · ipureintro; exact hbk
    simp only [M, memberPinModeFor, memberPinSeamFor, RestartSeam.modeAt]
    iframe Htk Hpx
  isplitr
  · iintro !>
    iframe Hmember Hf
  iintro !> HCb %j %hj
  ihave #HWb : seamLbStar c d i L γf (uint.nat ai) $$ [HCb]
  · iExactEq HCb; rfl
  have hRm : rmTB γf (seamLbStar c d i L γf) j ⊢ M.Rm j := .rfl
  iapply hRm
  iapply Hrm $$ [HWb] %j
  · iexact HWb
  ipureintro
  have := uint_nat_eq j
  have := uint_nat_eq ai
  omega

theorem memberPin_primaryFor (TMf : Cluster → ApplyPhys → BNames → BParams → IProp etcdDistGF → (w64 → IProp etcdDistGF) → MetaCI →
      IProp etcdDistGF)
    (TMfh : Cluster → ApplyNames → TMFam etcdDistGF := fun cl _ => TMf cl) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let M := Mlive
    ∀ (s : Loc) (E : apply.AEnv etcdDistGF) (γA : ApplyNames) (cl : Cluster) (ai : w64) (Rest : IProp etcdDistGF),
      let T := srvSnapResL (some M) s E γA cl ai (TMf cl) (TMfh cl)
      floorNz γf ⊢ srvKVSyncedAt E ai -∗ (Rest ∗ T) -∗ |NC={⊤}=> (Rest ∗ T) ∗
        ∃ cap : GName, floorMem (memberDataNU c d bl i).γr cap ∗ monoNatLbOwn cap (uint.nat ai) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro M s E γA cl ai Rest T
  iintro #Hnz #Hsync ⟨HR, HT⟩ Hnc
  ihave #Hrm := memberPin_floorTFor c d bl i π a L γw γd γf owner δ p s0 c0 key slot TMf TMfh s E γA cl ai ai (Int.le_refl _)
  iunfold srvRmSup at Hrm
  ihave Hn : M.Hn $$ []
  · iExactEq Hnz; rfl
  imod Hrm $$ Hsync Hn HT Hnc with ⟨Hnc, HT, #Hcap, -⟩
  imodintro; iframe Hnc HR
  isplitl [HT]
  · iexact HT
  iexists γf; iexact Hcap

theorem memberPin_rmTFor (TMf : Cluster → ApplyPhys → BNames → BParams → IProp etcdDistGF → (w64 → IProp etcdDistGF) → MetaCI →
      IProp etcdDistGF)
    (TMfh : Cluster → ApplyNames → TMFam etcdDistGF := fun cl _ => TMf cl) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    SrvLent.rmOptTH TMf TMfh (some (Mlive)) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro s E γA cl idx ai hle
  ihave #Hrm := memberPin_floorTFor c d bl i π a L γw γd γf owner δ p s0 c0 key slot TMf TMfh s E γA cl idx ai hle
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

end mode
end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
