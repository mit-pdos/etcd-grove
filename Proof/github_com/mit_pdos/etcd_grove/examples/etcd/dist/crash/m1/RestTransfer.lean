/- Lean-first (no Rocq counterpart).

**Milestone 1, the stores at rest across a crash** (rows C8/D8, `BootRest.restTransfer` at the facade's realization;
etcd-grove-d4 hSC, WAL r5, 2026-12-11; I-W, I-B, I-F). A member whose server is not running has its WAL closed and
at rest (`walRestRep`: none, created and unsaved, `wal.go:131-287`, or with `Save`s, synced) and its data directory idle
(`RestDU`). One crash of the file system is split between the two: the WAL area's (`WalU.walU_crashArea`, with the
closed WAL's representation crashing to itself, `walRestRep_crash` and `walAbsCrash_of_rest`), whose leftover `dataIn` is the data
directory's input to its rest crash (`restDU_crash`, row D8). No later credit.

The statement is `BootRest.restTransfer`'s with the three premises of the WAL r5 finding (accepted by the hSC lead
2026-12-11; our spec gaps, not etcd's): the old generation's `crashed` (the WAL area's invariant,
`WalFs.walInv`, `wal/Inv.lean:3589`, gives its contents up only against `crashed ∗ walCrashTok`, `walInv_crash`,
`wal/Crash.lean:301`), the crash premise W1 (`walInv_crash`'s `hQ`; `etcdCQ`'s second half), and the at-rest
generation `L0` being the crashing `L` in the deployment's Go context, `atCtx L` (the rest predicates hold `L0`'s
names), and the next generation `L'` in that context (the WAL area's crash gives its rest there).

Defs tier: lemmas over the stores' realizations; no proof of a Go function. -/
module

public import Proof.github_com.mit_pdos.etcd_grove.examples.etcd.dist.crash.m1.FacadeInst
public import Proof.go_etcd_io.etcd.server.v3.storage.WalLayoutFits

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

noncomputable section

namespace Perennial
namespace EtcdGrove
namespace etcd_dist
namespace Skel

open Iris Iris.BI Iris.ProofMode Net go_etcd_io.raft.v3 go_etcd_io.etcd.server.v3.etcdserver etcdstart
open github_com.mit_pdos.etcd_grove.examples.etcd.dist

section rest

variable [ExtSemantics clockExt] [ClockSemOk]  -- the clock's semantics (lease-timing S3)
attribute [local instance] etcdNetExts etcdNetExtsStallC etcdNetExtsInterpC etcdNetExtsC_hasIdIssue
  etcdNetExtsC_hasReflect etcdNetExtsC_hasClock etcdNetExtsC_hasFs etcdNetExtsC_hasNet etcdFsSemStall
  GooseGlobalGS.gooseInvGS etcdFsSemOk

variable [GoGlobalContext] [lctx : GoLocalContext] [sem : go.Semantics]
  [wal_sem : go_etcd_io.etcd.server.v3.storage.wal.Assumptions] [go_etcd_io.etcd.server.v3.etcdserver.Assumptions]
  [go_etcd_io.etcd.server.v3.storage.backend.Assumptions] [go.BasicIntoValInj]
  [G : GooseGlobalGS .hasLC etcdDistGF]
  (c : ClusterNames) (d : Deployment) (bl : List LogEntry) (i : Nat)
  (img : GooseLocalGS etcdDistGF → w64 → backend.Data → IProp etcdDistGF) (p : BackendPU etcdDistGF) (lim : w64) (X : MemberExtra etcdDistGF)

/-- A well-formed deployment's member names fit (`typed.maxNameLen`; past the end the name is empty). -/
theorem memberNameD_len (hD : d.WellFormed) : (memberNameD d i).length ≤ 200 := by
  obtain ⟨-, -, -, -, hnames⟩ := hD.members
  unfold memberNameD
  rw [List.getD_eq_getElem?_getD]
  cases hm : d.members[i]? with
  | none => simp
  | some m =>
    have := hnames m (List.mem_of_getElem? hm)
    unfold typed.maxNameLen at this
    simpa using this

include sem wal_sem in
/-- **`BootRest.restTransfer` at the member's parts** (C8/D8; I-W, I-B, I-F; see the module's docstring), with the
WAL r5 premises: `L0` is `atCtx L`, `L'` is in the deployment's Go context, the crash satisfies W1, `L` crashed. The member's name fits
(`hname`, `dirFits_memberDataDir`: the data directory's snapshot paths fit, `restDU_crash`'s `hdf`). -/
theorem facadeI_restTransfer (hname : (memberNameD d i).length ≤ 200)
    (himg : ∀ L L' : GooseLocalGS etcdDistGF, ⊢ (□ (∀ i D, img L i D -∗ img L' i D) : IProp etcdDistGF)) :
    ∀ (L0 L L' : GooseLocalGS etcdDistGF) (Qc : Fs.OsState → Fs.OsState → Prop) (V' : Fs.Hist) w dd,
      L0 = atCtx L → L'.goose_go_local_context = lctx →
      (∀ st st', Qc st st' → WalFs.W1 walCodec st st') →
      Perennial.EtcdGrove.Skel.Model.hist ((ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i).K.αw w) = [] →
      letI : HeapGS HasLC.hasLC etcdDistGF := ⟨G, L⟩;
      ⊢ (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i).RestW L0 w -∗
        (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i).RestD L0 w dd -∗
        crashed (hC := L.goose_crashGS) -∗
        Fs.crashRest Qc (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := L')) [] false V' -∗
        idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := L')) -∗ Fs.osInv (L := L') ={⊤}=∗
        (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i).RestW L' w ∗
        (ImgR.ofParts (memberParts c d bl i img p lim X) c d bl i).RestD L' w dd := by
  intro L0 L L' Qc V' w dd hL0 hL' hQ hh
  subst hL0
  obtain ⟨fl', lc', nh', gs', th', cr'⟩ := L'
  simp only at hL'
  subst lc'
  letI hG : HeapGS .hasLC etcdDistGF := ⟨G, atCtx L⟩
  have hdf : Fs.DirFits (memberDataNU c d bl i).dd := dirFits_memberDataDir _ hname
  simp only [ImgR.ofParts, memberParts, WalU.RestW]
  iintro Hw Hd #Hcr Hrest Hic #Hos
  -- the crash's pieces, at the deployment's Go context (the file system's and the issuer's names do not read it)
  ihave Hrest := (show Fs.crashRest Qc (Fs.gooseOsGS (L := L)) (Fs.gooseOsGS (L := ⟨fl', lctx, nh', gs', th', cr'⟩))
      [] false V' ⊢ Fs.crashRest Qc (Fs.gooseOsGS (L := atCtx (atCtx L)))
      (Fs.gooseOsGS (L := atCtx ⟨fl', lctx, nh', gs', th', cr'⟩)) [] false V' from .rfl) $$ Hrest
  ihave Hic := (show idIssueCrashStart (gooseIdIssueGS (L := L)) (gooseIdIssueGS (L := ⟨fl', lctx, nh', gs', th', cr'⟩))
      ⊢ idIssueCrashStart (gooseIdIssueGS (L := Robust.atCtxD (atCtx L)))
      (gooseIdIssueGS (L := Robust.atCtxD ⟨fl', lctx, nh', gs', th', cr'⟩)) from .rfl) $$ Hic
  ihave #Hcr := (show crashed (hC := L.goose_crashGS) ⊢ crashed (hC := (atCtx (atCtx L)).goose_crashGS) from .rfl) $$ Hcr
  -- the WAL at rest, at the crashing generation's names
  iunfold WalU.walRestW at Hw
  icases Hw with ⟨%a, Har, Hrep⟩
  iunfold WalU.walAreaRest at Har
  icases Har with ⟨%hp, #Hai, Hak, Hct⟩
  icases WalU.walAreaFreshAK_facts a (memberWalLoc (memberNameD d i)).dir $$ Hak with ⟨%hfa, Hak⟩
  icases WalU.walAreaFreshAK_rb a (memberWalLoc (memberNameD d i)).dir $$ Hak with ⟨%hrb, -⟩
  ihave %hr := WalU.walRestRep_rest (sem := sem) (wal_sem := wal_sem) a w $$ Hrep
  -- the machine's roots, from the data directory at rest
  iunfold RestDU at Hd
  iunfold RestDUi at Hd
  icases Hd with ⟨%hd, ⟨%R0, Hidle, Hroot⟩, #Hid⟩
  iunfold dataRootU at Hroot
  icases Hroot with ⟨#Hos0, #Hab0, #Hsi0, Hpath⟩
  -- the WAL area's crash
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
    iapply WalU.walRestRep_crash (sem := sem) (wal_sem := wal_sem) (atCtx ⟨fl', lctx, nh', gs', th', cr'⟩) a W' w
    iframe Hcw Hrep
  have e := Perennial.EtcdGrove.Robust.walAbsCrash_of_rest hr hwc
  subst e
  -- the data directory's crash
  imod restDU_crash Qc (atCtx L) ⟨fl', lctx, nh', gs', th', cr'⟩ V' (memberDataNU c d bl i) img dd R0 etcd_theFs hdf
      $$ [] [Hidle Hpath] [Hin] Hic with Hd'
  · iapply (himg _ _)
  · iunfold RestDU
    iunfold RestDUi
    isplitr
    · ipureintro; exact hd
    iframe Hid
    iexists R0
    iframe Hidle
    iunfold dataRootU
    iframe Hos0 Hab0 Hsi0 Hpath
  · iapply (show WalU.dataIn (atCtx L) ⟨fl', lctx, nh', gs', th', cr'⟩ Qc R0 (memberWalLoc (memberNameD d i)).dd V' ⊢
        dataInU (atCtx L) ⟨fl', lctx, nh', gs', th', cr'⟩ Qc R0 (memberDataNU c d bl i).dd V' from .rfl)
    iexact Hin
  imodintro
  iframe Hd' Hwr

end rest

end Skel
end etcd_dist
end EtcdGrove
end Perennial
