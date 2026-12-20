/- SaveSnap reads the live owner even while the defrag rename awaits sync. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartPinnedLinked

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

private theorem memberWriter_floor (L : GooseLocalGS etcdDistGF) (γd γf : GName)
    (g : DataGB) (r : GName × Ino × Option Nat × GName) (ρ : GName) (u : Nat)
    (key : Option GName) (I : Ino) (ai : w64) (b : mvcc.KBReal)
    (E : apply.AEnv etcdDistGF) (γA : ApplyNames) (cl : Cluster)
    (hbk : E.BkTie = srvBkTie b)
    (TMs : ApplyPhys → BNames → BParams → IProp etcdDistGF → (w64 → IProp etcdDistGF) → MetaCI → IProp etcdDistGF)
    (TMh : ApplyNames → TMFam etcdDistGF) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let Wlb := seamLbStar c d i L γf
    let C := memberDataNU c d bl i
    let V := fun n => ghostVar g.γv (1 : Qp).half (BornPh.running none none n r false (some ρ) key);
    ⊢ srvKVSyncedAt E ai ∗ floorNz γf ∗ srvStopChansM (some I) cl γA b TMs TMh ∗
        dataStoreB C (image c d bl) sameImage L g γd γf Wlb (defrag := key) ∗
        runWriterB C L γf g.γb r b.γB (some ρ) ∗ V u -∗
      |NC={⊤}=> V (max u (uint.nat ai)) ∗ floorMem (memberDataNU c d bl i).γr γf ∗ monoNatLbOwn γf (uint.nat ai) ∗
        □ (□ Wlb (uint.nat ai) -∗ ∀ j : w64, ⌜uint.nat j < uint.nat ai⌝ -∗ rmTB γf Wlb j) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro Wlb C V
  simp only [Wlb, C, V, runWriterB]
  iintro ⟨#Hsync, #Hnz0, #Hst, #Hs, ⟨%P, %W, %Pk, %Pkh, %A, %Pr, %IC, %Hk, %gic, %gout, -, #Hci⟩, Hv⟩ Hnc
  iunfold cmtInvKcH at Hci
  icases Hci with ⟨-, -, -, -, #Hg, #Hsv, -⟩
  imod srvKVSyncedAt_live E ai b I cl γA ρ r.2.2.2 gout hbk ⊤ TMs TMh $$ [$Hsync $Hst $Hg $Hsv] with #Hlb
  iunfold dataStoreB at Hs
  icases Hs with ⟨#Hinv, -, -, #Hfi⟩
  ihave #Hmember := floorInvB_current (memberDataNU c d bl i).γr (memberDataNU c d bl i).γsd γd γf $$ Hfi
  ihave Hacc := inv_nc_acc (P := dataRepB (memberDataNU c d bl i) sameImage L g γd γf (seamLbStar c d i L γf) (defrag := key))
    (Q := token g.γt) (E := ⊤) (N := dataBN) (by simp) $$ Hinv
  imod Hacc $$ Hnc with ⟨Hnc, >Hi, Hclose⟩
  imod bornRunRep_rmRaise (memberDataNU c d bl i) sameImage L g γd γf (seamLbStar c d i L γf)
    (fun j k h => walLbN_mono (memberNr c d i L) L γf j k h) u (uint.nat ai) r (some ρ) key
    $$ [Hi Hv] with ⟨Hrep, Hv, #Hf, #Hrm⟩
  · iframe Hi Hv
    isimp only [runCapB]
    iframe Hlb
    iintro !> -; iexact Hnz0
  imod Hclose $$ [Hrep] with -
  · inext; iexact Hrep
  imodintro
  iframe Hnc Hv Hmember Hf Hrm

theorem memberPinned_floor (L : GooseLocalGS etcdDistGF) (γd γf : GName)
    (δ : ApplyNames) (p : GName) (key : Option GName) (I J : Ino) (idx ai : w64) (b : mvcc.KBReal)
    (E : apply.AEnv etcdDistGF) (γA : ApplyNames) (cl : Cluster)
    (hbk : E.BkTie = srvBkTie b) (hle : uint.Z ai ≤ uint.Z idx)
    (TMs : ApplyPhys → BNames → BParams → IProp etcdDistGF → (w64 → IProp etcdDistGF) → MetaCI → IProp etcdDistGF)
    (TMh : ApplyNames → TMFam etcdDistGF) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let Wlb := seamLbStar c d i L γf
    let T := memberPinnedTk c d bl i L γd γf δ p b.γB I J idx key;
    ⊢ srvKVSyncedAt E ai ∗ floorNz γf ∗ srvStopChansM (some I) cl γA b TMs TMh ∗ T -∗
      |NC={⊤}=> T ∗ floorMem (memberDataNU c d bl i).γr γf ∗ monoNatLbOwn γf (uint.nat ai) ∗
        □ (□ Wlb (uint.nat ai) -∗ ∀ j : w64, ⌜uint.nat j < uint.nat ai⌝ -∗ rmTB γf Wlb j) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro Wlb T
  simp only [T, Wlb, memberPinnedTk, memberSelectedStoreAt, selectedActiveAt]
  iintro ⟨#Hsync, #Hnz, #Hst, %φ, %ρ, Hp, #Hreg, ⟨⟨%g, %u, %r, %hx, #Hs, Hv, #Hw, #Hm⟩, Hmem⟩, HB⟩ Hnc
  ihave #Hwr := selectedWriterB_forget (memberDataNU c d bl i) L γf g.γb r b.γB ρ (δ.withPh φ) $$ Hw
  imod memberWriter_floor c d bl i L γd γf g r ρ u key I ai b E γA cl hbk TMs TMh
      $$ [$Hsync $Hnz $Hst $Hs $Hwr $Hv] Hnc with ⟨Hnc, Hv, Hout⟩
  imodintro
  iframe Hnc Hout
  iexists φ, ρ
  iframe Hp Hreg HB Hmem
  iexists g, max u (uint.nat ai), r
  iframe Hs Hv Hw Hm
  ipureintro
  exact ⟨hx.1, hx.2.1, by have hu := hx.2.2; have := uint_nat_eq idx; have := uint_nat_eq ai; omega⟩

theorem memberRestartPinned_floor (L : GooseLocalGS etcdDistGF) (γd γf : GName)
    (δ : ApplyNames) (ρw p : GName) (key : Option GName) (I J : Ino) (idx ai : w64) (b : mvcc.KBReal)
    (E : apply.AEnv etcdDistGF) (γA : ApplyNames) (cl : Cluster)
    (hbk : E.BkTie = srvBkTie b) (hle : uint.Z ai ≤ uint.Z idx)
    (TMs : ApplyPhys → BNames → BParams → IProp etcdDistGF → (w64 → IProp etcdDistGF) → MetaCI → IProp etcdDistGF)
    (TMh : ApplyNames → TMFam etcdDistGF) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let Wlb := seamLbStar c d i L γf
    let T := memberRestartPinnedTk c d bl i L γd γf δ ρw p b.γB I J idx key;
    ⊢ srvKVSyncedAt E ai ∗ floorNz γf ∗ srvStopChansM (some I) cl γA b TMs TMh ∗ T -∗
      |NC={⊤}=> T ∗ floorMem (memberDataNU c d bl i).γr γf ∗ monoNatLbOwn γf (uint.nat ai) ∗
        □ (□ Wlb (uint.nat ai) -∗ ∀ j : w64, ⌜uint.nat j < uint.nat ai⌝ -∗ rmTB γf Wlb j) := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro Wlb T
  simp only [T, Wlb, memberRestartPinnedTk, memberRestartTk, selectedRestartActiveAt]
  iintro ⟨#Hsync, #Hnz, #Hst, Ht⟩ Hnc
  icases Ht with (⟨Hp, #Hreg, ⟨⟨%g, %u, %r, %hx, #Hs, Hv, #Hw, #Hm⟩, Hmem⟩, HB⟩ | Htk)
  · ihave #Hwr := selectedRestartWriterB_forget (memberDataNU c d bl i) L γf g.γb r b.γB ρw δ $$ Hw
    imod memberWriter_floor c d bl i L γd γf g r ρw u key I ai b E γA cl hbk TMs TMh
        $$ [$Hsync $Hnz $Hst $Hs $Hwr $Hv] Hnc with ⟨Hnc, Hv, Hout⟩
    imodintro
    iframe Hnc Hout
    ileft
    iframe Hp Hreg HB Hmem
    iexists g, max u (uint.nat ai), r
    iframe Hs Hv Hw Hm
    ipureintro
    exact ⟨hx.1, hx.2.1, by have hu := hx.2.2; have := uint_nat_eq idx; have := uint_nat_eq ai; omega⟩
  imod memberPinned_floor c d bl i L γd γf δ p key I J idx ai b E γA cl hbk hle TMs TMh
    $$ [$Hsync $Hnz $Hst $Htk] Hnc with ⟨Hnc, Htk, Hout⟩
  imodintro
  iframe Hnc Hout
  iright; iexact Htk

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
