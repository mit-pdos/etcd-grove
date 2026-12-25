/- Lean-first (no Rocq counterpart).

**A deployment's member lends its data directory to etcd's `main`** (p2-su-start, 2026-12-25; I-F): `MemberDiskI.DirLend` (`robust/DirLend.lean`) for
the member of theorem A (`memberGuarded`), from `DataDirLend.lean`. The disk while the directory is lent is the member's disk at rest (`diskI`) with the
data directory at its probe window (`RestDBwFNL`); it crosses a crash as the disk at rest does (`imgR_restCrash`), the WAL by `restW_crash` and the
data directory by `restDBwFNL_crash`. Linking tier (over the member's linked rows). -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.DataDirLend
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.MemberGuardedLinked
public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.robust.DirLend

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 4096
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 100000

noncomputable section

namespace Perennial.EtcdGrove.etcd_dist.Skel
open Iris Iris.BI Iris.ProofMode Iris.ProgramLogic Robustness Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist
open Perennial.EtcdGrove.Robust (MemberDur WalAbs DiskImage)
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

/-- The member's disk at rest, its data directory lent at the window `x`. -/
def memberDiskLent (π : NetProtoGS) (a : Inputs) (x : ProbeW) (L : GooseLocalGS etcdDistGF) (ds : MemberDur) : IProp etcdDistGF :=
  diskI { memberGuarded c d bl i π a with
    RestD := fun L w dd => RestDBwFNL (memberDataNU c d bl i) (image c d bl) sameImage (memberNr c d i L) w L dd x } L ds

/-- **The member's data directory, lent and taken back, a crash meanwhile included** (see the file header). -/
def memberDirLend (π : NetProtoGS) (a : Inputs) (hS : (memberGuarded c d bl i π a).Specs) (Hd : d.WellFormed) :
    Robust.MemberDiskI.DirLend (ImgR.IB (memberGuarded c d bl i π a)) (memberClD c d bl) etcdCQ (memberDataDir (memberNameD d i)) where
  Win := ProbeW
  Lent := fun x _ L ds => memberDiskLent c d bl i π a x L ds
  side := fun L x qc D => iprop(⌜x.2.2.1 = qc ∧ lentDataDir x D⌝ ∗ dirLeft L x)
  lend := by
    intro L γm ds
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    simp only [ImgR.IB, ImgR.I]
    iintro H
    iunfold diskI at H
    icases H with ⟨%w, %dd, %Cl, %hn, Hj, #HC, HRw, HRd⟩
    ihave HRd := (show (memberGuarded c d bl i π a).RestD (atCtx L) w dd ⊢ RestDBwFN (memberDataNU c d bl i) (image c d bl) sameImage
      (memberNr c d i (atCtx L)) w (atCtx L) dd from .rfl) $$ HRd
    icases restDBwFN_lend (memberDataNU c d bl i) (image c d bl) sameImage (memberNr c d i (atCtx L)) w (atCtx L) dd $$ HRd with
      ⟨%R, %qc, %x, %D, %hD, Hos, Hsi, HD, Ht, H⟩
    iexists R, qc, D, x
    isplitr
    · ipureintro; exact hD.2.2.2
    isplitl [Hos]
    · iExactEq Hos; rfl
    isplitl [Hsi]
    · iExactEq Hsi; rfl
    isplitl [HD]
    · iExactEq HD; rfl
    isplitl [Ht]
    · isplitr
      · ipureintro; exact ⟨hD.2.1, hD.2.2.1⟩
      iexact Ht
    iunfold memberDiskLent
    iunfold diskI
    iexists w, dd, Cl
    isplitr
    · ipureintro; exact hn
    isplitl [Hj]
    · iexact Hj
    isplitr
    · iexact HC
    isplitl [HRw]
    · iexact HRw
    iexact H
  back := by
    intro L γm ds R qc D x
    letI : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
    simp only [ImgR.IB, ImgR.I]
    iintro ⟨Hsi, HD, ⟨%hx, Ht⟩, H⟩
    obtain ⟨rfl, hx⟩ := hx
    iunfold memberDiskLent at H
    iunfold diskI at H
    icases H with ⟨%w, %dd, %Cl, %hn, Hj, #HC, HRw, HRd⟩
    imod restDBwFNL_unlend (memberDataNU c d bl i) (image c d bl) sameImage (memberNr c d i (atCtx L)) w (atCtx L) dd R x D hx
        (⊤ \ ↑Robust.memberRobustN) (by unfold Fs.osShN Robust.memberRobustN; exact mask_ndot_ne' nroot _ _ (by decide)) $$ [Hsi HD Ht HRd] with HRd
    · isplitl [Hsi]
      · iExactEq Hsi; rfl
      isplitl [HD]
      · iExactEq HD; rfl
      isplitl [Ht]
      · iexact Ht
      iexact HRd
    imodintro
    iunfold diskI
    iexists w, dd, Cl
    isplitr
    · ipureintro; exact hn
    isplitl [Hj]
    · iexact Hj
    isplitr
    · iexact HC
    isplitl [HRw]
    · iexact HRw
    iExactEq HRd; rfl
  crash := by
    intro L L' V' γm ds x hL hL'
    obtain ⟨fl', lc', nh', gs', th', cr'⟩ := L'
    simp only at hL'
    subst lc'
    letI : HeapGS .hasLC etcdDistGF := ⟨G, L⟩
    simp only [ImgR.IB, ImgR.I]
    iintro - H HP #Hcr Hrest Hic #Hos
    iunfold memberDiskLent at H
    iunfold diskI at H
    icases H with ⟨%w, %dd, %Cl, %hn, Hj, #HC, HRw, HRd⟩
    imod hS.protoRest (atCtx L) L ⟨fl', lctx, nh', gs', th', cr'⟩ ds $$ HP Hcr with HP'
    ihave HRd := (show _ ⊢ RestDBwFNL (memberDataNU c d bl i) (image c d bl) sameImage (memberNr c d i (atCtx L)) w (atCtx L) dd x from .rfl) $$ HRd
    icases (BI.and_intro .rfl (restDBwFNL_si (memberDataNU c d bl i) (image c d bl) sameImage (memberNr c d i (atCtx L)) w (atCtx L) dd x)) $$ HRd
      with ⟨HRd, #Hsi⟩
    icases Hsi with ⟨%R0, #Hsi0⟩
    ihave HRw : (member c d bl i (pinInputs a)).RestW (atCtx L) w $$ [HRw]
    · iExactEq HRw; rfl
    imod restW_crash c d bl i (pinInputs a) (atCtx L) L ⟨fl', lctx, nh', gs', th', cr'⟩ etcdCQ V' w R0 rfl rfl (fun _ _ h => h.2)
      $$ HRw Hsi0 Hcr Hrest Hos with ⟨HRw', Hin⟩
    ihave Hic := (show idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := ⟨fl', lctx, nh', gs', th', cr'⟩))
        ⊢ idIssueCrashStart (gooseIdIssueGS (L := Robust.atCtxD (atCtx L)))
        (gooseIdIssueGS (L := Robust.atCtxD ⟨fl', lctx, nh', gs', th', cr'⟩)) from .rfl) $$ Hic
    imod restDBwFNL_crash etcdCQ (atCtx L) ⟨fl', lctx, nh', gs', th', cr'⟩ V' (memberDataNU c d bl i) (image c d bl) sameImage
        (memberNr c d i (atCtx L)) (memberNr c d i ⟨fl', lctx, nh', gs', th', cr'⟩) w .rfl dd x R0 etcd_theFs
        (dirFits_memberDataDir _ (memberNameD_len d i Hd)) $$ [] HRd Hin Hic with HRd'
    · iapply image_gen
    ihave Hj' : |={⊤}=> (⌜Perennial.EtcdGrove.Skel.Model.WDOk ((memberGuarded c d bl i π a).K.αw w) ((memberGuarded c d bl i π a).K.αd dd)⌝ ∨
        (memberGuarded c d bl i π a).NR ⟨fl', lctx, nh', gs', th', cr'⟩ w) $$ [Hj]
    · icases Hj with (%hwd | Hn)
      · imodintro; ileft; ipureintro; exact hwd
      · imod hS.nrCrash (atCtx L) ⟨fl', lctx, nh', gs', th', cr'⟩ w w rfl (.inl rfl) $$ Hn Hcr with Hn'
        imodintro; iright; iexact Hn'
    imod Hj' with Hj'
    imodintro
    iexists γm, ds
    iframe HP'
    iunfold diskI
    iexists w, dd, Cl
    isplitr
    · ipureintro; exact hn
    isplitl [Hj']
    · iexact Hj'
    isplitr
    · iexact HC
    isplitl [HRw']
    · iExactEq HRw'; rfl
    iExactEq HRd'; rfl

end X04
end member
end Perennial.EtcdGrove.etcd_dist.Skel
