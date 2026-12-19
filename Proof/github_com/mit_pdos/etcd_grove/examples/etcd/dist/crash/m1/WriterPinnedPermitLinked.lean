/- The active ticket identifies the new writer when SetBackend returns. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataBornDefragPermit
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.RestartPinnedLinked
@[expose] public section
set_option linter.unusedSectionVars false
set_option maxHeartbeats 3000000

noncomputable section
namespace Perennial.EtcdGrove.etcd_dist.Skel

open Iris Iris.BI Iris.ProofMode Iris.Std Fs backend
open Perennial.EtcdGrove.Robust (atCtxD)

section member
variable [GooseExts] [GooseSemantics] [GooseInterp] [go_gctx : GoGlobalContext] [lctx : GoLocalContext]
variable [sem : go.Semantics] [package_sem : go_etcd_io.etcd.server.v3.storage.backend.Assumptions]
variable [Sf : ExtSemantics fsExt] [Of : FsSemOk] [Hf : HasExt fsExt] [go.BasicIntoValInj]
variable {GF : BundledGFunctors} [G : GooseGlobalGS HasLC.hasLC GF]
variable [raftAsm : go_etcd_io.raft.v3.Assumptions]

variable (c : DataNU) (eqD : Data → Data → Prop) (L : GooseLocalGS GF)
    (g : DataGB) (γd γf key : GName) (WLb : Nat → IProp GF)
    (r : GName × Ino × Option Nat × GName) (ρ : GName) (J : Ino)

/-- The linear ticket and the linear key each have their matching half
in the same invariant. Read both in a single access. No borrow of the
current database file or observation of the commit state is required. -/
theorem dataStoreB_permit (img : GooseLocalGS GF → w64 → Data → IProp GF)
    [∀ j, Timeless (WLb j)] (B : BNames) (u : Nat)
    (hns : B.db.ns = dbNs (config.backendPathOf c.dd)) :
    letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩;
    let V := ghostVar g.γv (1 : Qp).half (BornPh.running none none u r false (some ρ) (some key));
    ⊢ dataStoreB c img eqD L g γd γf WLb (defrag := some key) ∗
        runWriterB c L γf g.γb r B (some ρ) ∗ runMoveCellB L r.1 r.2.1 B ∗
        V ∗ bornWriteB γf (some key) -∗
      |NC={⊤}=> V ∗ runDefragPermitB c img eqD L γd γf key WLb B := by
  letI : HeapGS .hasLC GF := ⟨G, atCtxD L⟩
  intro V
  simp only [V, bornWriteB, runKeyB]
  iintro ⟨#Hs, #Hw, #Hm, Hv, %old, Hcell, Hidle⟩ Hnc
  ihave #Hstore := Hs
  iunfold dataStoreB at Hs
  icases Hs with ⟨#Hinv, -⟩
  ihave Hacc := inv_nc_acc (P := dataRepB c eqD L g γd γf WLb (defrag := some key))
    (Q := token g.γt) (E := ⊤) (N := dataBN) (by simp) $$ Hinv
  imod Hacc $$ Hnc with ⟨Hnc, >Hrep, Hclose⟩
  isimp only [dataRepB, runKeyB] at Hrep
  icases Hrep with ⟨%d, Hd, Hl1, Hl2, Hpv, Hrow, %n, Hn, Hpf, %ph, Hph, Htr, Hkey, Hb⟩
  ihave %ha := ghostVar_agree g.γv _ _ _ _ $$ Hph Hv
  ihave %hk := ghostVar_agree key _ _ _ _ $$ Hcell Hkey
  imod Hclose $$ [Hd Hl1 Hl2 Hpv Hrow Hn Hpf Hph Htr Hkey Hb] with -
  · inext
    simp only [dataRepB, runKeyB]
    iexists d
    iframe Hd Hl1 Hl2 Hpv Hrow
    iexists n
    iframe Hn Hpf
    iexists ph
    iframe Hph Htr Hkey Hb
  subst ph
  isimp only [hk] at Hcell
  imodintro
  iframe Hnc Hv
  iunfold runDefragPermitB
  iexists g, r, ρ
  iframe Hstore Hw Hm
  isplitr; · ipureintro; exact hns
  iunfold runCellFreeB
  iframe Hidle
  iExactEq Hcell; rfl

end member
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

theorem memberPinned_permit (L : GooseLocalGS etcdDistGF) (γd γf : GName)
    (δ : ApplyNames) (p : GName) (B : BNames) (I J : Ino) (a : w64) (key : GName)
    (hns : B.db.ns = dbNs (config.backendPathOf (memberDataNU c d bl i).dd)) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let T := memberPinnedTk c d bl i L γd γf δ p B I J a (some key);
    ⊢ T ∗ bornWriteB γf (some key) -∗
      |NC={⊤}=> T ∗ runDefragPermitB (memberDataNU c d bl i) (image c d bl) sameImage L γd γf key (seamLbStar c d i L γf) B := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro T
  simp only [T, memberPinnedTk, memberSelectedStoreAt, selectedActiveAt]
  iintro ⟨⟨%φ, %ρ, Hp, #Hreg, ⟨⟨%g, %u, %r, %hg, #Hs, Hv, #Hw, #Hm⟩, Hmem⟩, HB⟩, Hwrite⟩ Hnc
  ihave #Hwr := selectedWriterB_forget (memberDataNU c d bl i) L γf g.γb r B ρ (δ.withPh φ) $$ Hw
  imod dataStoreB_permit (memberDataNU c d bl i) sameImage L g γd γf key (seamLbStar c d i L γf)
      r ρ (image c d bl) B u hns $$ [$Hs $Hwr $Hm $Hv $Hwrite] Hnc with ⟨Hnc, Hv, Hpermit⟩
  imodintro
  iframe Hnc Hpermit
  iexists φ, ρ
  iframe Hp Hreg HB Hmem
  iexists g, u, r
  iframe Hs Hv Hw Hm
  ipureintro; exact hg

theorem memberRestartPinned_permit (L : GooseLocalGS etcdDistGF) (γd γf : GName)
    (δ : ApplyNames) (ρw p : GName) (B : BNames) (I J : Ino) (a : w64) (key : GName)
    (hns : B.db.ns = dbNs (config.backendPathOf (memberDataNU c d bl i).dd)) :
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    let T := memberRestartPinnedTk c d bl i L γd γf δ ρw p B I J a (some key);
    ⊢ T ∗ bornWriteB γf (some key) -∗
      |NC={⊤}=> T ∗ runDefragPermitB (memberDataNU c d bl i) (image c d bl) sameImage L γd γf key (seamLbStar c d i L γf) B := by
  letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  intro T
  simp only [T, memberRestartPinnedTk, memberRestartTk, selectedRestartActiveAt]
  iintro ⟨Ht, Hwrite⟩ Hnc
  icases Ht with (⟨Hp, #Hreg, ⟨⟨%g, %u, %r, %hg, #Hs, Hv, #Hw, #Hm⟩, Hmem⟩, HB⟩ | Htk)
  · ihave #Hwr := selectedRestartWriterB_forget (memberDataNU c d bl i) L γf g.γb r B ρw δ $$ Hw
    imod dataStoreB_permit (memberDataNU c d bl i) sameImage L g γd γf key (seamLbStar c d i L γf)
      r ρw (image c d bl) B u hns $$ [$Hs $Hwr $Hm $Hv $Hwrite] Hnc with ⟨Hnc, Hv, Hpermit⟩
    imodintro
    iframe Hnc Hpermit
    ileft
    iframe Hp Hreg HB Hmem
    iexists g, u, r
    iframe Hs Hv Hw Hm
    ipureintro; exact hg
  imod memberPinned_permit c d bl i L γd γf δ p B I J a key hns
    $$ [$Htk $Hwrite] Hnc with ⟨Hnc, Htk, Hpermit⟩
  imodintro
  iframe Hnc Hpermit
  iright; iexact Htk

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
